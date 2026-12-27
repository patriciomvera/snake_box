import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2437993 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 139104127590605) (lf 548869) (lf 548869)) (node (lf 6641602578041397330052) (lf 3227975) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 69823350956087) (lf 128658162139236) (lf 69823350956087) (lf 69823350956087)) (lf 1794139)) (node (node (lf 1302663) (lf 141303419347153) (lf 1302663) (lf 1302663)) (node (lf 837765199746654370) (lf 3359103) (lf 837765199746654370) (lf 837765199746654370)) (lf 55531042021443) (lf 140202833862875)) (node (node (lf 2214797333) (lf 1711436586065690716) (lf 2214797333) (lf 2214797333)) (node (lf 8855234388183685070992) (lf 15704342535) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 120410416439491) (lf 59930162520133)) (node (node (lf 12819112095) (lf 3449251) (lf 12819112095) (lf 12819112095)) (node (lf 434217) (lf 100067638165556) (lf 434217) (lf 434217)) (lf 6107603027) (lf 132506789404901))) (node (node (node (lf 873787397950718084) (lf 69826438324327) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 127005338443943) (lf 3440987) (lf 127005338443943) (lf 127005338443943)) (lf 140200686117039) (lf 1810525)) (node (node (lf 1812111379) (lf 1007715) (lf 1812111379) (lf 1812111379)) (node (lf 11611234469) (lf 12080021509) (lf 11611234469) (lf 11611234469)) (lf 1468216364241534982) (lf 53332690051161)) (node (node (lf 50031738724379) (lf 1153060608667254972) (lf 50031738724379) (lf 50031738724379)) (node (lf 12148170899) (lf 12483436602) (lf 12148170899) (lf 12148170899)) (lf 7315628109) (lf 134705812644037)) (node (node (lf 123705863954585) (lf 3326223) (lf 123705863954585) (lf 123705863954585)) (node (lf 103916399648939) (lf 123157516910646) (lf 103916399648939) (lf 103916399648939)) (lf 12544200349672429617172) (lf 109411845445267746617638954))) (node (node (node (lf 1368199) (lf 131407411994831) (lf 1368199) (lf 1368199)) (node (lf 89464347790445215167578120) (lf 3359079) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 35738356260913) (lf 139103322218715)) (node (node (lf 46731190542357) (lf 16980549813) (lf 46731190542357) (lf 46731190542357)) (node (lf 7449468971) (lf 15704342533) (lf 7449468971) (lf 7449468971)) (lf 15638077639) (lf 141302345490593)) (node (node (lf 981871590655615122) (lf 140203773386943) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 134702859460773) (lf 16107315312) (lf 134702859460773) (lf 134702859460773)) (lf 7449747535) (lf 108203214755541699262988326)) (node (node (lf 2886000675) (lf 3522857) (lf 2886000675) (lf 2886000675)) (node (lf 68723570860061) (lf 139650460008506) (lf 68723570860061) (lf 68723570860061)) (lf 9003002018649834291348) (lf 1062978719843958954))) (node (node (node (lf 1286277) (lf 13577312605488510992464) (lf 1286277) (lf 1286277)) (node (lf 1044931881915941000) (lf 3539313) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 1153027620096835744) (lf 9298167940976811344028)) (node (node (lf 7822230218758660702340) (lf 16577781943) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 62126769446959) (lf 12080701492) (lf 62126769446959) (lf 62126769446959)) (lf 1044949476048404616) (lf 6913024067)) (node (node (lf 14832345243) (lf 1157564759124345056) (lf 14832345243) (lf 14832345243)) (node (lf 135801968320663) (lf 131951596797976) (lf 135801968320663) (lf 135801968320663)) (lf 1712209) (lf 9076870068535266394278)) (node (node (lf 55528894275619) (lf 3178809) (lf 55528894275619) (lf 55528894275619)) (node (lf 106115557138605) (lf 138552693194836) (lf 106115557138605) (lf 106115557138605)) (lf 1777753) (lf 68726792429613)))) (node (node (node (node (lf 548883) (lf 8855504637150434525356) (lf 548883) (lf 548883)) (node (lf 8412526040113757855876) (lf 3342667) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 69823216705567) (lf 128658296356966) (lf 69823216705567) (lf 69823216705567)) (lf 104576584825608357357961242)) (node (node (lf 1695903) (lf 141303419314353) (lf 1695903) (lf 1695903)) (node (lf 1053944579064422562) (lf 3473791) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 13758931139) (lf 15101321375)) (node (node (lf 119307280507029) (lf 1711436585126035516) (lf 119307280507029) (lf 119307280507029)) (node (lf 1466419) (lf 16912449543) (lf 1466419) (lf 1466419)) (lf 981897982156300482) (lf 13134550210374361710628)) (node (node (lf 14966579355) (lf 3326217) (lf 14966579355) (lf 14966579355)) (node (lf 335897) (lf 119858847760436) (lf 335897) (lf 335897)) (lf 6107586579) (lf 132506789404841))) (node (node (node (lf 303109) (lf 69826438291535) (lf 303109) (lf 303109)) (node (lf 127005875298467) (lf 3318163) (lf 127005875298467) (lf 127005875298467)) (lf 140200551866551) (lf 51133398294605)) (node (node (lf 5570256915) (lf 811059) (lf 5570256915) (lf 5570256915)) (node (lf 12685025453) (lf 12482723845) (lf 12685025453) (lf 12685025453)) (lf 1695943) (lf 53332555800657)) (node (node (lf 10404368998033204142098) (lf 14093884496544902529086) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12550824099) (lf 14228267092) (lf 12550824099) (lf 12550824099)) (lf 15906480331) (lf 134706081079461)) (node (node (lf 123708011454621) (lf 3424537) (lf 123708011454621) (lf 123708011454621)) (node (lf 105015911276699) (lf 131953610063926) (lf 105015911276699) (lf 105015911276699)) (lf 134704738771141) (lf 131407546245291))) (node (node (node (lf 6198790635083801870468) (lf 140203773452495) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 97318121824393) (lf 3539303) (lf 97318121824393) (lf 97318121824393)) (lf 141300197744829) (lf 121510733455517)) (node (node (lf 86321931657363) (lf 1135041811574325428) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879702699) (lf 16912523388) (lf 11879702699) (lf 11879702699)) (lf 15637995657) (lf 9445746397716005191888)) (node (node (lf 1286173) (lf 1153061708313116862) (lf 1286173) (lf 1286173)) (node (lf 1098981675319574676) (lf 17046839422) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 7449862223) (lf 128108608643239)) (node (node (lf 11208532131) (lf 3309867) (lf 11208532131) (lf 11208532131)) (node (lf 68723570810925) (lf 125357211287616) (lf 68723570810925) (lf 68723570810925)) (lf 14564253847) (lf 68727060930667))) (node (node (node (lf 1679517) (lf 13577312604388730732592) (lf 1679517) (lf 1679517)) (node (lf 58827831861283) (lf 3473779) (lf 58827831861283) (lf 58827831861283)) (lf 5033746499) (lf 1826911)) (node (node (lf 87421443301523) (lf 7919698008) (lf 87421443301523) (lf 87421443301523)) (node (lf 91880723694654925561987088) (lf 12483354682) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 1663051) (lf 15504023779)) (node (node (lf 12684861589) (lf 1157563658807279808) (lf 12684861589) (lf 12684861589)) (node (lf 1107986125593821334) (lf 100066832859176) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 12396716465226540220432) (lf 9076870067985174806694)) (node (node (lf 88253503491431971867082756) (lf 3277117) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 139101174472861) (lf 126458467762266) (lf 139101174472861) (lf 139101174472861)) (lf 6510288921) (lf 132507057873101)))) (node (node (node (node (lf 1335429) (lf 1957999) (lf 1335429) (lf 1335429)) (node (lf 56628003266595) (lf 3342673) (lf 56628003266595) (lf 56628003266595)) (node (lf 96114251527134608588390430) (lf 131957099724906) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 122610379350171)) (node (node (lf 139273) (lf 8892402629997261095088) (lf 139273) (lf 139273)) (node (lf 4094009387) (lf 1106053) (lf 4094009387) (lf 4094009387)) (lf 125907840311491) (lf 17114587355)) (node (node (lf 119307280490633) (lf 141304224653501) (lf 119307280490633) (lf 119307280490633)) (node (lf 3959873587) (lf 10200743953) (lf 3959873587) (lf 3959873587)) (lf 5167996997) (lf 128108474425541)) (node (node (lf 8191210140627843104918) (lf 3260685) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 33539064487963) (lf 128654940913716) (lf 33539064487963) (lf 33539064487963)) (lf 48933972369477) (lf 15638241449))) (node (node (node (lf 1351813) (lf 132507192090831) (lf 1351813) (lf 1351813)) (node (lf 8486322021408760414342) (lf 3440993) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 140200551833759) (lf 68725987057749)) (node (node (lf 10403111059) (lf 2007267) (lf 10403111059) (lf 10403111059)) (node (lf 15906349229) (lf 14227767301) (lf 15906349229) (lf 15906349229)) (lf 127007486173379) (lf 12986944728738332016672)) (node (node (lf 102814874558611) (lf 115457101795695841518534718) (lf 102814874558611) (lf 102814874558611)) (node (lf 3557187621) (lf 15033573472) (lf 3557187621) (lf 3557187621)) (lf 14832738501) (lf 9003074085041039229092)) (node (node (lf 8265006124671624773776) (lf 3490077) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 855787295844221082) (lf 116560715481146) (lf 855787295844221082) (lf 855787295844221082)) (lf 121510330671253) (lf 131407411962059))) (node (node (node (lf 368645) (lf 8855513644349823500462) (lf 368645) (lf 368645)) (node (lf 128104984289445) (lf 3457387) (lf 128104984289445) (lf 128104984289445)) (lf 141300197728433) (lf 139103322218709)) (node (node (lf 117108525670547) (lf 974903) (lf 117108525670547) (lf 117108525670547)) (node (lf 11745452199) (lf 1187847) (lf 11745452199) (lf 11745452199)) (lf 15638143173) (lf 9445746397715736690848)) (node (node (lf 4093911069) (lf 141304359002305) (lf 4093911069) (lf 4093911069)) (node (lf 1499191) (lf 102264782405656) (lf 1499191) (lf 1499191)) (lf 16040730831) (lf 135805324288167)) (node (node (lf 11476983971) (lf 3326257) (lf 11476983971) (lf 11476983971)) (node (lf 106115557187757) (lf 138551351017536) (lf 106115557187757) (lf 106115557187757)) (lf 16577716375) (lf 68726792478797))) (node (node (node (lf 385041) (lf 132507192107185) (lf 385041) (lf 385041)) (node (lf 129204361732267) (lf 3219847) (lf 129204361732267) (lf 129204361732267)) (lf 13356277955) (lf 69825498701903)) (node (node (lf 10671562903) (lf 8389615675) (lf 10671562903) (lf 10671562903)) (node (lf 106114751783081) (lf 14228185172) (lf 106114751783081) (lf 106114751783081)) (lf 12175256455500821782594) (lf 15772475619)) (node (node (lf 1302559) (lf 3219847) (lf 1302559) (lf 1302559)) (node (lf 3691421737) (lf 119858042454056) (lf 3691421737) (lf 3691421737)) (lf 15101206735) (lf 57731273498665)) (node (node (lf 125905424130211) (lf 3547567) (lf 125905424130211) (lf 125905424130211)) (node (lf 9298023808194401697964) (lf 139652607492186) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 14564368537) (lf 130307900350637)))) (node (node (node (node (lf 1597575) (lf 62129856897103) (lf 1597575) (lf 1597575)) (node (lf 96218610196643) (lf 3424597) (lf 96218610196643) (lf 96218610196643)) (node (lf 140200686117051) (lf 139654083887216) (lf 140200686117051) (lf 140200686117051)) (lf 122060556427418)) (node (node (lf 1187977) (lf 1007735) (lf 1187977) (lf 1187977)) (node (lf 4094009381) (lf 10200743941) (lf 4094009381) (lf 4094009381)) (lf 15369674949) (lf 17114587343)) (node (node (lf 972861642219094152) (lf 139104127525053) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 92484965266054652776169490) (lf 12080021521) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 6241787981) (lf 125909316706469)) (node (node (lf 53330676293657) (lf 3211535) (lf 53330676293657) (lf 53330676293657)) (node (lf 94905178124558541550665754) (lf 102266795671606) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 12544200349672429731908) (lf 59930565173291))) (node (node (node (lf 319495) (lf 132507192058031) (lf 319495) (lf 319495)) (node (lf 26940786663461) (lf 3391845) (lf 26940786663461) (lf 26940786663461)) (lf 9371810785588751483038) (lf 68725718556701)) (node (node (lf 1220629) (lf 1859763) (lf 1220629) (lf 1220629)) (node (lf 3288719399) (lf 15301640197) (lf 3288719399) (lf 3288719399)) (lf 14564253893) (lf 141302345490653)) (node (node (lf 120407194820755) (lf 141304358887615) (lf 120407194820755) (lf 120407194820755)) (node (lf 103915996995749) (lf 15436226662) (lf 103915996995749) (lf 103915996995749)) (lf 1695823) (lf 9003074085041038983332)) (node (node (lf 2617548835) (lf 3227941) (lf 2617548835) (lf 2617548835)) (node (lf 1548349) (lf 126456320278586) (lf 1548349) (lf 1548349)) (lf 990910679573102740) (lf 1071986469458690250))) (node (node (node (lf 9887797121271134814212) (lf 1974385) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1044931881915957412) (lf 3408241) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 1153027620231151792) (lf 139103053717709)) (node (node (lf 117110136316053) (lf 17114783975) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040452263) (lf 10201653272) (lf 16040452263) (lf 16040452263)) (lf 14564335753) (lf 7181475939)) (node (node (lf 85837127663781805736280084) (lf 141304224686305) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 105015642841255) (lf 123155503644696) (lf 105015642841255) (lf 105015642841255)) (lf 14966972615) (lf 135805726941351)) (node (node (lf 15235113123) (lf 3522869) (lf 15235113123) (lf 15235113123)) (node (lf 103916399665309) (lf 125358553464916) (lf 103916399665309) (lf 103916399665309)) (lf 135254830153878) (lf 62129722662957))) (node (node (node (lf 9961593105864873607174) (lf 141303419363505) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 102816082649251) (lf 3441021) (lf 102816082649251) (lf 102816082649251)) (lf 15235342531) (lf 12913153249393756454942)) (node (node (lf 12282159251) (lf 8255266907) (lf 12282159251) (lf 12282159251)) (node (lf 132503030833321) (lf 15301640199) (lf 132503030833321) (lf 132503030833321)) (lf 129206509478091) (lf 15772442787)) (node (node (lf 6375596059) (lf 3293443) (lf 6375596059) (lf 6375596059)) (node (lf 450601) (lf 128654135607336) (lf 450601) (lf 450601)) (lf 16174948557) (lf 7584161893)) (node (node (lf 99517413531813) (lf 3293509) (lf 99517413531813) (lf 99517413531813)) (node (lf 9298023808193998979228) (lf 131956428636256) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 15101272277) (lf 132507057823949))))) (node (node (node (node (node (lf 155655) (lf 139104127590573) (lf 155655) (lf 155655)) (node (lf 8412490009117514285188) (lf 3342663) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 69823350956063) (lf 131956697071716) (lf 69823350956063) (lf 69823350956063)) (lf 52233044189259)) (node (node (lf 1433735) (lf 141303419347121) (lf 1433735) (lf 1433735)) (node (lf 1053937981860438178) (lf 3383707) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 55531042086981) (lf 123710025195679)) (node (node (lf 84628054144109948558278664) (lf 1711436586065690684) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 8855301943827497320592) (lf 15704580202) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 129206509461699) (lf 59930162520101)) (node (node (lf 14966595743) (lf 3482023) (lf 14966595743) (lf 14966595743)) (node (lf 434201) (lf 102266661453876) (lf 434201) (lf 434201)) (lf 5704933443) (lf 15638257893))) (node (node (node (lf 1089541) (lf 61030076833871) (lf 1089541) (lf 1089541)) (node (lf 127005875314855) (lf 3490139) (lf 127005875314855) (lf 127005875314855)) (lf 140200686117023) (lf 53332555817045)) (node (node (lf 3422724115) (lf 1007699) (lf 3422724115) (lf 3422724115)) (node (lf 12684992683) (lf 12080685108) (lf 12684992683) (lf 12684992683)) (lf 13893165251) (lf 53332690051153)) (node (node (lf 50031738740763) (lf 1139544861982818492) (lf 50031738740763) (lf 50031738740763)) (node (lf 12550856883) (lf 12885426193) (lf 12550856883) (lf 12550856883)) (lf 14027432139) (lf 134705812644005)) (node (node (lf 123708011454623) (lf 3178773) (lf 123708011454623) (lf 123708011454623)) (node (lf 103916399648923) (lf 125356540198966) (lf 103916399648923) (lf 103916399648923)) (lf 121510599237829) (lf 109412288176133265261412394))) (node (node (node (lf 1630343) (lf 131407411994799) (lf 1630343) (lf 1630343)) (node (lf 97318121824421) (lf 3408231) (lf 97318121824421) (lf 97318121824421)) (lf 4362575921) (lf 123709890977949)) (node (node (lf 46732801155093) (lf 16443547861) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228243495) (lf 15704563818) (lf 4228243495) (lf 4228243495)) (lf 14027382921) (lf 141302345474265)) (node (node (lf 981886983952629915) (lf 1153061708850118878) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 134702322458773) (lf 16912449553) (lf 134702322458773) (lf 134702322458773)) (lf 5302214727) (lf 108203214782563847118569510)) (node (node (lf 3422871587) (lf 3162411) (lf 3422871587) (lf 3422871587)) (node (lf 68723839311925) (lf 116561118134336) (lf 68723839311925) (lf 68723839311925)) (lf 14967054535) (lf 1071985919098699946))) (node (node (node (lf 1417349) (lf 13577312605488510992432) (lf 1417349) (lf 1417349)) (node (lf 1400875) (lf 3359091) (lf 1400875) (lf 1400875)) (lf 1597507) (lf 9298167940976811278492)) (node (node (lf 7822230220957683957892) (lf 2023607) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 62125695672361) (lf 12214255623) (lf 62125695672361) (lf 62125695672361)) (lf 1044953874094915720) (lf 6913024035)) (node (node (lf 10805813397) (lf 1157564759124345024) (lf 10805813397) (lf 10805813397)) (node (lf 855784546461073558) (lf 138548666662936) (lf 855784546461073558) (lf 855784546461073558)) (lf 62128917192783) (lf 8781695141208057757862)) (node (node (lf 55528357437477) (lf 3359035) (lf 55528357437477) (lf 55528357437477)) (node (lf 106115557138589) (lf 139652204838996) (lf 106115557138589) (lf 106115557138589)) (lf 6510288981) (lf 110016382146554406048989228)))) (node (node (node (node (lf 548899) (lf 9298240007368015970476) (lf 548899) (lf 548899)) (node (lf 1368103) (lf 3178833) (lf 1368103) (lf 1368103)) (node (lf 69823216672815) (lf 131956831289446) (lf 69823216672815) (lf 69823216672815)) (lf 104576584825608357357895706)) (node (node (lf 1695919) (lf 132506789224625) (lf 1695919) (lf 1695919)) (node (lf 1417261) (lf 3506559) (lf 1417261) (lf 1417261)) (lf 14295802051) (lf 140202833862863)) (node (node (lf 119307817394327) (lf 141304224719085) (lf 119307817394327) (lf 119307817394327)) (node (lf 3691421747) (lf 16912539772) (lf 3691421747) (lf 3691421747)) (lf 1053955576194228418) (lf 13134568224772871192612)) (node (node (lf 12819095703) (lf 3178765) (lf 12819095703) (lf 12819095703)) (node (lf 11511056562061215858712) (lf 123157382692916) (lf 11511056562061215858712) (lf 11511056562061215858712)) (lf 12470404363979179180050) (lf 15638257833))) (node (node (node (lf 565253) (lf 69826438291503) (lf 565253) (lf 565253)) (node (lf 127005875364007) (lf 3342687) (lf 127005875364007) (lf 127005875364007)) (lf 140200551866543) (lf 68725718605909)) (node (node (lf 10134659219) (lf 679987) (lf 10134659219) (lf 10134659219)) (node (lf 15906250925) (lf 12483338298) (lf 15906250925) (lf 15906250925)) (lf 15503843527) (lf 12986944728738600517712)) (node (node (lf 87421711769747) (lf 14093884496544902398014) (lf 87421711769747) (lf 87421711769747)) (node (lf 12550824083) (lf 14630469649) (lf 12550824083) (lf 12550824083)) (lf 14027432133) (lf 130307497435301)) (node (node (lf 123708011454617) (lf 3162395) (lf 123708011454617) (lf 123708011454617)) (node (lf 105015911211163) (lf 138550679928886) (lf 105015911211163) (lf 105015911211163)) (lf 119311307415701) (lf 130307900334283))) (node (node (node (lf 237585) (lf 140203773452463) (lf 237585) (lf 237585)) (node (lf 128104984289447) (lf 3359083) (lf 128104984289447) (lf 128104984289447)) (lf 141300197744817) (lf 139103053766861)) (node (node (lf 99516071190675) (lf 2023543) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879702695) (lf 17046683653) (lf 11879702695) (lf 11879702695)) (lf 14564335813) (lf 8302034753247350751392)) (node (node (lf 2214830107) (lf 1148553160883421374) (lf 2214830107) (lf 2214830107)) (node (lf 1098977826827436180) (lf 92369177608216) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 14027448523) (lf 135805726957799)) (node (node (lf 11476967587) (lf 3178801) (lf 11476967587) (lf 11476967587)) (node (lf 68723570810909) (lf 126456722931776) (lf 68723570810909) (lf 68723570810909)) (lf 16577667223) (lf 62129722712109))) (node (node (node (lf 1679533) (lf 132507192107241) (lf 1679533) (lf 1679533)) (node (lf 10994520702001000833058) (lf 3252619) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 5570617411) (lf 53332690034767)) (node (node (lf 100615582834835) (lf 8523849851) (lf 100615582834835) (lf 100615582834835)) (node (lf 97318524526761) (lf 12885426183) (lf 97318524526761) (lf 97318524526761)) (lf 58829979623499) (lf 15772459235)) (node (node (lf 14832345237) (lf 3162371) (lf 14832345237) (lf 14832345237)) (node (lf 1107989974220062870) (lf 102265856147496) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 14027448525) (lf 1908841)) (node (node (lf 88255274378863047984037892) (lf 3277119) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 139100905971885) (lf 128657491050586) (lf 139100905971885) (lf 139100905971885)) (lf 1549291054346960920) (lf 132507057873069)))) (node (node (node (node (lf 1597573) (lf 62129856929895) (lf 1597573) (lf 1597573)) (node (lf 56628540137507) (lf 3277139) (lf 56628540137507) (lf 56628540137507)) (node (lf 106115691405495) (lf 138554169589866) (lf 106115691405495) (lf 106115691405495)) (lf 121510733373595)) (node (node (lf 270353) (lf 9445818464107209818288) (lf 270353) (lf 270353)) (node (lf 7315234859) (lf 139269) (lf 7315234859) (lf 7315234859)) (lf 125908377182403) (lf 14967070879)) (node (node (lf 720660063086346376) (lf 141304224522429) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 3691405331) (lf 10201735192) (lf 3691405331) (lf 3691405331)) (lf 6241755211) (lf 128108474425509)) (node (node (lf 1318945) (lf 3293453) (lf 1318945) (lf 1318945)) (node (lf 34638576115755) (lf 131953475846196) (lf 34638576115755) (lf 34638576115755)) (lf 51132995625029) (lf 16175145129))) (node (node (node (lf 1613957) (lf 132507192090799) (lf 1613957) (lf 1613957)) (node (lf 8486322024707362447494) (lf 3490145) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 7084410014100092207262) (lf 68725987057741)) (node (node (lf 12013723795) (lf 2007219) (lf 12013723795) (lf 12013723795)) (node (lf 8707709976289488486564) (lf 14228168788) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 15503777987) (lf 12986944727638820388896)) (node (node (lf 120407060603027) (lf 141304358953199) (lf 120407060603027) (lf 120407060603027)) (node (lf 33538661834773) (lf 15301640209) (lf 33538661834773) (lf 33538661834773)) (lf 15906480325) (lf 8707908163813707907236)) (node (node (lf 8265006124671624741008) (lf 3178785) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 855787295844155546) (lf 119859250413626) (lf 855787295844155546) (lf 855787295844155546)) (lf 134705007206549) (lf 131407411962027))) (node (node (node (lf 368669) (lf 9372026984762365821102) (lf 368669) (lf 368669)) (node (lf 128104447385737) (lf 3342701) (lf 128104447385737) (lf 128104447385737)) (lf 141300197728417) (lf 123709890928797)) (node (node (lf 117110136283283) (lf 8523800679) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819226795) (lf 1105937) (lf 12819226795) (lf 12819226795)) (lf 14564237449) (lf 9445746396616225063072)) (node (node (lf 4093878293) (lf 141304358904033) (lf 4093878293) (lf 4093878293)) (node (lf 3691405351) (lf 105563317338136) (lf 3691405351) (lf 3691405351)) (lf 13893198023) (lf 131407143526599)) (node (node (lf 12013854883) (lf 3277107) (lf 12013854883) (lf 12013854883)) (node (lf 106115557187741) (lf 139650862661696) (lf 106115557187741) (lf 106115557187741)) (lf 16577519767) (lf 68726792478765))) (node (node (node (lf 647185) (lf 141303419363561) (lf 647185) (lf 647185)) (node (lf 102815948431523) (lf 3375485) (lf 102815948431523) (lf 102815948431523)) (lf 13624713411) (lf 69825498701855)) (node (node (lf 12282175639) (lf 8523833451) (lf 12282175639) (lf 12282175639)) (node (lf 132503030849705) (lf 14630838362) (lf 132503030849705) (lf 132503030849705)) (lf 12175328513094859710530) (lf 15504007363)) (node (node (lf 4228128799) (lf 3227907) (lf 4228128799) (lf 4228128799)) (node (lf 450613) (lf 123156577386536) (lf 450613) (lf 450613)) (lf 16174948559) (lf 7584161895)) (node (node (lf 99517413499043) (lf 3178821) (lf 99517413499043) (lf 99517413499043)) (node (lf 9298023808194401697948) (lf 125359358771296) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 1843417) (lf 139104127639757)))) (node (node (node (node (lf 1335443) (lf 62129856897071) (lf 1335443) (lf 1335443)) (node (lf 100616656707747) (lf 3342681) (lf 100616656707747) (lf 100616656707747)) (node (lf 106115691372719) (lf 139654889193596) (lf 106115691372719) (lf 106115691372719)) (lf 999920078253801626)) (node (node (lf 1319057) (lf 974947) (lf 1319057) (lf 1319057)) (node (lf 7315234853) (lf 10201636888) (lf 7315234853) (lf 7315234853)) (lf 125908377247941) (lf 17114587295)) (node (node (lf 972865490711134344) (lf 1153060609204256988) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 12282405043) (lf 12080783412) (lf 12282405043) (lf 12282405043)) (lf 7315529805) (lf 134706081112293)) (node (node (lf 87045020344130017658339344) (lf 3244303) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 94905178115550791936065562) (lf 105565330604086) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 12544200349672429731860) (lf 61030076801067))) (node (node (node (lf 581639) (lf 140203907735759) (lf 581639) (lf 581639)) (node (lf 2751782949) (lf 3424613) (lf 2751782949) (lf 2751782949)) (lf 9371810785588483047582) (lf 105180088500219139439820828)) (node (node (lf 46730922074131) (lf 135256306630834) (lf 46730922074131) (lf 46730922074131)) (node (lf 4228259887) (lf 15301910628) (lf 4228259887) (lf 4228259887)) (lf 15637995717) (lf 141302345490649)) (node (node (lf 120409073901723) (lf 141304358756543) (lf 120409073901723) (lf 120409073901723)) (node (lf 103915996995733) (lf 15704342545) (lf 103915996995733) (lf 103915996995733)) (lf 5436465227) (lf 1892455)) (node (node (lf 2885984291) (lf 3309861) (lf 2885984291) (lf 2885984291)) (node (lf 68723839311931) (lf 128655343566906) (lf 68723839311931) (lf 68723839311931)) (lf 1098999269854716052) (lf 1071986469458690218))) (node (node (node (lf 1286289) (lf 62129856946281) (lf 1286289) (lf 1286289)) (node (lf 8560081976655523119240) (lf 3441009) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1153027620231151776) (lf 139103053717661)) (node (node (lf 117110136348821) (lf 2089207) (lf 117110136348821) (lf 117110136348821)) (node (lf 16040583343) (lf 11274616839) (lf 16040583343) (lf 16040583343)) (lf 15638077577) (lf 6778806339)) (node (node (lf 10805813403) (lf 141304224686273) (lf 10805813403) (lf 10805813403)) (node (lf 105015642841239) (lf 125354526933016) (lf 105015642841239) (lf 105015642841239)) (lf 16040714439) (lf 131407143297191)) (node (node (lf 8338730055520019054755) (lf 3408183) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 139100906021045) (lf 126458065109076) (lf 139100906021045) (lf 139100906021045)) (lf 135254427353238) (lf 68727060930637))) (node (node (node (lf 1302673) (lf 141303419347177) (lf 1302673) (lf 1302673)) (node (lf 129204361715875) (lf 3473789) (lf 129204361715875) (lf 129204361715875)) (lf 15235375299) (lf 12913288357932668928030)) (node (node (lf 12282224791) (lf 8255266875) (lf 12282224791) (lf 12282224791)) (node (lf 132504104607917) (lf 15301927012) (lf 132504104607917) (lf 132504104607917)) (lf 120410282221763) (lf 8634112179769926238370)) (node (node (lf 6375858207) (lf 3326211) (lf 6375858207) (lf 6375858207)) (node (lf 450585) (lf 131952670539816) (lf 450585) (lf 450585)) (lf 132506252353741) (lf 62129454227497)) (node (node (lf 125905692598437) (lf 3342661) (lf 125905692598437) (lf 125905692598437)) (node (lf 1564735) (lf 138553498501216) (lf 1564735) (lf 1564735)) (lf 123709622493337) (lf 132507057823917))))) (node (node (node (node (node (lf 286727) (lf 9298240007368016167116) (lf 286727) (lf 286727)) (node (lf 8412526037914533249156) (lf 3162443) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 69823216705591) (lf 138553766936676) (lf 69823216705591) (lf 69823216705591)) (lf 51133398278171)) (node (node (lf 1695879) (lf 132507057660081) (lf 1695879) (lf 1695879)) (node (lf 1053944579064430763) (lf 3408255) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 11953868503918561476612) (lf 15101321423)) (node (node (lf 88520954929301) (lf 1711436586065559612) (lf 88520954929301) (lf 88520954929301)) (node (lf 8855301943827497287824) (lf 16107044871) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 129207314800843) (lf 13134568226422340206660)) (node (node (lf 10671579287) (lf 3547567) (lf 10671579287) (lf 10671579287)) (node (lf 532521) (lf 105565196386356) (lf 532521) (lf 532521)) (lf 5704933395) (lf 128108608659625))) (node (node (node (lf 73733) (lf 69826438324303) (lf 73733) (lf 73733)) (node (lf 100617059360931) (lf 3277149) (lf 100617059360931) (lf 100617059360931)) (lf 105015911309487) (lf 68725987057755)) (node (node (lf 5570207763) (lf 1007667) (lf 5570207763) (lf 5570207763)) (node (lf 15906218155) (lf 12214255621) (lf 15906218155) (lf 15906218155)) (lf 1630403) (lf 53332690018385)) (node (node (lf 50031738707987) (lf 2089087) (lf 50031738707987) (lf 50031738707987)) (node (lf 12282388643) (lf 12886089792) (lf 12282388643) (lf 12282388643)) (lf 13758980293) (lf 128108474179749)) (node (node (lf 106113677893785) (lf 3227925) (lf 106113677893785) (lf 106113677893785)) (node (lf 103916399583387) (lf 126456051843126) (lf 103916399583387) (lf 103916399583387)) (lf 134705007239381) (lf 109412288176132714901618730))) (node (node (node (lf 9740061023700435124228) (lf 140203773485263) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 92919941079177) (lf 3424615) (lf 92919941079177) (lf 92919941079177)) (lf 106115691421873) (lf 121510733455565)) (node (node (lf 83417800140907063963435012) (lf 16443547829) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7449468967) (lf 16107044869) (lf 7449468967) (lf 7449468967)) (lf 15638143175) (lf 123709890896033)) (node (node (lf 981886983818403986) (lf 1153061708850118846) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 846776247694688404) (lf 16912621692) (lf 846776247694688404) (lf 846776247694688404)) (lf 6375989319) (lf 108203214782563297027211302)) (node (node (lf 6644097059) (lf 3195179) (lf 6644097059) (lf 6644097059)) (node (lf 68723839311917) (lf 119859653066816) (lf 68723839311917) (lf 68723839311917)) (lf 16577716441) (lf 1941613))) (node (node (node (lf 1679493) (lf 13577312605488510795824) (lf 1679493) (lf 1679493)) (node (lf 58827831877675) (lf 3391859) (lf 58827831877675) (lf 58827831877675)) (lf 4765294659) (lf 9298154428528259072156)) (node (node (lf 7822230220957885309060) (lf 974953) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 62126769446957) (lf 12214919222) (lf 62126769446957) (lf 62126769446957)) (lf 1044953874766020744) (lf 7181459523)) (node (node (lf 12684894365) (lf 1157564759124213952) (lf 12684894365) (lf 12684894365)) (node (lf 1107989974220161190) (lf 139648178307096) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 62128917192781) (lf 9076843046387410583718)) (node (node (lf 55528894308389) (lf 3391803) (lf 55528894308389) (lf 55528894308389)) (node (lf 139101174472885) (lf 123159932829786) (lf 139101174472885) (lf 139101174472885)) (lf 53332287332377) (lf 132507057873125)))) (node (node (node (node (lf 9518817198302440767492) (lf 9298226494919463764140) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 56627600613411) (lf 3211601) (lf 56627600613411) (lf 56627600613411)) (node (lf 69823216672799) (lf 138553901154406) (lf 69823216672799) (lf 69823216672799)) (lf 104576584816600607743361050)) (node (node (lf 927837191354318982) (lf 9445818464107210014928) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3288703019) (lf 1105925) (lf 3288703019) (lf 3288703019)) (lf 15369543875) (lf 140202833862815)) (node (node (lf 88520954912905) (lf 141304224719069) (lf 88520954912905) (lf 88520954912905)) (node (lf 3959857203) (lf 17046683655) (lf 3959857203) (lf 3959857203)) (lf 1053962173398221003) (lf 13134568226422339960868)) (node (node (lf 14966579351) (lf 3195149) (lf 14966579351) (lf 14966579351)) (node (lf 1531963) (lf 125356405981236) (lf 1531963) (lf 1531963)) (lf 1744981) (lf 16175145189))) (node (node (node (lf 1122437) (lf 132507192090855) (lf 1122437) (lf 1122437)) (node (lf 6715398561535624495238) (lf 3375457) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 140200551866527) (lf 51133398294557)) (node (node (lf 10403094675) (lf 13651140118577370775602) (lf 10403094675) (lf 10403094675)) (node (lf 12684992677) (lf 12885426181) (lf 12684992677) (lf 12684992677)) (lf 1892551) (lf 12986944728738600517664)) (node (node (lf 102815008792731) (lf 14093884496544365527102) (lf 102815008792731) (lf 102815008792731)) (node (lf 6863008549520194945170) (lf 14630920282) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 14832771277) (lf 134705543946405)) (node (node (lf 7084274890716363292816) (lf 3244315) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 102816351084699) (lf 139650191573046) (lf 102816351084699) (lf 102816351084699)) (lf 134704738771093) (lf 130307900334251))) (node (node (node (lf 368657) (lf 9372026984762366017742) (lf 368657) (lf 368657)) (node (lf 128104447402121) (lf 3391851) (lf 128104447402121) (lf 128104447402121)) (lf 141300197744801) (lf 139103053766813)) (node (node (lf 117108257235091) (lf 1040503) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819243183) (lf 17046741118) (lf 12819243183) (lf 12819243183)) (lf 15638077637) (lf 9445746397716005191840)) (node (node (lf 4093878299) (lf 141304359002353) (lf 4093878299) (lf 4093878299)) (node (lf 9002857884217955877012) (lf 98966247473176) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 14027448519) (lf 131407277777095)) (node (node (lf 12013838499) (lf 3211569) (lf 12013838499) (lf 12013838499)) (node (lf 95507501207548606221221916) (lf 128655746220096) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 16577716423) (lf 68726792478821))) (node (node (node (lf 918828892453732484) (lf 141303419363565) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 10994736874783114616866) (lf 3449251) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 5570650179) (lf 69825498701915)) (node (node (lf 10268893331) (lf 8389615723) (lf 10268893331) (lf 10268893331)) (node (lf 106114751783085) (lf 12886007872) (lf 106114751783085) (lf 106114751783085)) (lf 58829979639883) (lf 15369789635)) (node (node (lf 14832607389) (lf 3187075) (lf 14832607389) (lf 14832607389)) (node (lf 9076653868811560468630) (lf 105564391079976) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 123709085573325) (lf 62129454243941)) (node (node (lf 95119098552483) (lf 3309887) (lf 95119098552483) (lf 95119098552483)) (node (lf 139100905971869) (lf 131956025983066) (lf 139100905971869) (lf 139100905971869)) (lf 15101272277) (lf 139104127639781)))) (node (node (node (node (lf 1204359) (lf 69826572574827) (lf 1204359) (lf 1204359)) (node (lf 56628540203047) (lf 3375445) (lf 56628540203047) (lf 56628540203047)) (node (lf 106115691405487) (lf 139653681234026) (lf 106115691405487) (lf 106115691405487)) (lf 122610245001371)) (node (node (lf 401425) (lf 9445818464106941382832) (lf 401425) (lf 401425)) (node (lf 3288703013) (lf 1089553) (lf 3288703013) (lf 3288703013)) (lf 14295867589) (lf 140202699612367)) (node (node (lf 7969714099905612644488) (lf 139104664527069) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 3959840803) (lf 11274616849) (lf 3959840803) (lf 3959840803)) (lf 7315497035) (lf 130307497681093)) (node (node (lf 53328528793625) (lf 3326221) (lf 53328528793625) (lf 53328528793625)) (node (lf 34638576115739) (lf 138550545711156) (lf 34638576115739) (lf 34638576115739)) (lf 51132995624981) (lf 1080992019110461608))) (node (node (node (lf 73735) (lf 140203907735783) (lf 73735) (lf 73735)) (node (lf 8486322024707295297670) (lf 3514795) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 9371810785588751548590) (lf 68725987057693)) (node (node (lf 12013756563) (lf 2023651) (lf 12013756563) (lf 12013756563)) (node (lf 1433647) (lf 14630821978) (lf 1433647) (lf 1433647)) (lf 15503843527) (lf 123710025212121)) (node (node (lf 120409073885339) (lf 141304358953151) (lf 120409073885339) (lf 120409073885339)) (node (lf 4094074917) (lf 15302008932) (lf 4094074917) (lf 4094074917)) (lf 15906611405) (lf 9003056068993060733092)) (node (node (lf 8265006124671490523280) (lf 3277089) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 846779546229620890) (lf 123157785346106) (lf 846779546229620890) (lf 846779546229620890)) (lf 134704470204565) (lf 131407411765419))) (node (node (node (lf 630813) (lf 9372026984762097385646) (lf 630813) (lf 630813)) (node (lf 128104984289417) (lf 3285391) (lf 128104984289417) (lf 128104984289417)) (lf 141300197630113) (lf 139103322218701)) (node (node (lf 99516339658901) (lf 8523800631) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040452267) (lf 1187975) (lf 16040452267) (lf 16040452267)) (lf 15637979273) (lf 1859683)) (node (node (lf 6241361941) (lf 141304358904001) (lf 6241361941) (lf 6241361941)) (node (lf 4228309031) (lf 116558433779736) (lf 4228309031) (lf 4228309031)) (lf 14966972619) (lf 131407143526567)) (node (node (lf 15235080355) (lf 3391797) (lf 15235080355) (lf 15235080355)) (node (lf 139101174472891) (lf 119860995244116) (lf 139101174472891) (lf 139101174472891)) (lf 135254830153926) (lf 68727060930661))) (node (node (node (lf 253959) (lf 132507192074417) (lf 253959) (lf 253959)) (node (lf 129204227498147) (lf 3391869) (lf 129204227498147) (lf 129204227498147)) (lf 15235326147) (lf 69825364451407)) (node (node (lf 100615985488019) (lf 8523833435) (lf 100615985488019) (lf 100615985488019)) (node (lf 132504104607919) (lf 15033171975) (lf 132504104607919) (lf 132504104607919)) (lf 113813212455107) (lf 15504007331)) (node (node (lf 6375612447) (lf 3260675) (lf 6375612447) (lf 6375612447)) (node (lf 4362526761) (lf 125355600674856) (lf 4362526761) (lf 4362526761)) (lf 132506252353743) (lf 62129454243881)) (node (node (lf 125905692565667) (lf 3195205) (lf 125905692565667) (lf 125905692565667)) (node (lf 9298023808194401632412) (lf 126458870415456) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 15101272217) (lf 139104127639725)))) (node (node (node (node (lf 1597587) (lf 69826572574799) (lf 1597587) (lf 1597587)) (node (lf 127004935774371) (lf 3359067) (lf 127004935774371) (lf 127004935774371)) (lf 106115691372703) (lf 120960977551514)) (node (node (lf 1450129) (lf 974931) (lf 1450129) (lf 1450129)) (node (lf 7315365933) (lf 11274616837) (lf 7315365933) (lf 7315365933)) (lf 8412670172895966150788) (lf 9371954918371161129118)) (node (node (lf 972865490711117960) (lf 1153060609204256956) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 12550840499) (lf 12214255633) (lf 12550840499) (lf 12550840499)) (lf 6241755205) (lf 130307766132933)) (node (node (lf 106113677910173) (lf 3260687) (lf 106113677910173) (lf 106113677910173)) (node (lf 105016045559979) (lf 116560447045686) (lf 105016045559979) (lf 105016045559979)) (lf 12544182333624451366932) (lf 109412288176133265261609034))) (node (node (node (lf 1122439) (lf 140203907735727) (lf 1122439) (lf 1122439)) (node (lf 3288670247) (lf 3457381) (lf 3288670247) (lf 3288670247)) (lf 9371806279240076607646) (lf 123709890978005)) (node (node (lf 46731190509587) (lf 16980549861) (lf 46731190509587) (lf 46731190509587)) (node (lf 3154468903) (lf 15435874309) (lf 3154468903) (lf 3154468903)) (lf 13356277897) (lf 141302345490641)) (node (node (lf 120409073868947) (lf 140204310388927) (lf 120409073868947) (lf 120409073868947)) (node (lf 99517816152213) (lf 15704662122) (lf 99517816152213) (lf 99517816152213)) (lf 5436465223) (lf 108203214782563847118798918)) (node (node (lf 3422855203) (lf 3326245) (lf 3422855203) (lf 3422855203)) (node (lf 68723570860085) (lf 131953878499386) (lf 68723570860085) (lf 68723570860085)) (lf 1098997070629994644) (lf 8781713157805590528170))) (node (node (node (lf 1417361) (lf 62129856913489) (lf 1417361) (lf 1417361)) (node (lf 1044928033423917192) (lf 3457393) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 9445602264933595480224) (lf 9298167940976811344076)) (node (node (lf 6641530511650192507012) (lf 17114783927) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8781505959783715651750) (lf 11275395112) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1044953874766020804) (lf 6778806307)) (node (node (lf 10537361557) (lf 141304224555201) (lf 10537361557) (lf 10537361557)) (node (lf 100617327796375) (lf 126454038577176) (lf 100617327796375) (lf 100617327796375)) (lf 16040845519) (lf 135805189808295)) (node (node (lf 1351717) (lf 3424567) (lf 1351717) (lf 1351717)) (node (lf 139100906021037) (lf 128657088397396) (lf 139100906021037) (lf 139100906021037)) (lf 1108007568620961942) (lf 68727060930605))) (node (node (node (lf 1433745) (lf 132507057856721) (lf 1433745) (lf 1433745)) (node (lf 129205167055019) (lf 3506557) (lf 129205167055019) (lf 129205167055019)) (lf 1017924579749298371) (lf 15101321435)) (node (node (lf 6715326495144419672198) (lf 8255135803) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 132504104607913) (lf 15435874311) (lf 132504104607913) (lf 132504104607913)) (lf 129206375243971) (lf 1876069)) (node (node (lf 10805829787) (lf 3350935) (lf 10805829787) (lf 10805829787)) (node (lf 4362510361) (lf 138549740404776) (lf 4362510361) (lf 4362510361)) (lf 16175079633) (lf 7047258153)) (node (node (lf 125906229469349) (lf 3162439) (lf 125906229469349) (lf 125906229469349)) (node (lf 35738356244535) (lf 139653010145376) (lf 35738356244535) (lf 35738356244535)) (lf 14564368537) (lf 139104396091597))))) (node (node (node (node (node (lf 286739) (lf 9298240007368016167084) (lf 286739) (lf 286739)) (node (lf 8412526040113556504708) (lf 3195211) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 69823216705583) (lf 139653278580836) (lf 69823216705583) (lf 69823216705583)) (lf 104576584825608357357961290)) (node (node (lf 1433759) (lf 141303419314385) (lf 1433759) (lf 1433759)) (node (lf 1053944578930204834) (lf 3441023) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 11953940561512599404548) (lf 17114603743)) (node (node (lf 84122774184073) (lf 14020088513050138345532) (lf 84122774184073) (lf 84122774184073)) (node (lf 8855301943827363070096) (lf 16107233392) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 129207314768067) (lf 13134568226422340206628)) (node (node (lf 12819095707) (lf 3383707) (lf 12819095707) (lf 12819095707)) (node (lf 532505) (lf 116560312827956) (lf 532505) (lf 532505)) (lf 6107586627) (lf 16175145191))) (node (node (node (lf 172037) (lf 69826438324271) (lf 172037) (lf 172037)) (node (lf 127005338427555) (lf 3277151) (lf 127005338427555) (lf 127005338427555)) (lf 105015911309471) (lf 53332555816989)) (node (node (lf 3422773267) (lf 811091) (lf 3422773267) (lf 3422773267)) (node (lf 11879686309) (lf 12214902838) (lf 11879686309) (lf 11879686309)) (lf 15503777987) (lf 53332689952801)) (node (node (lf 10404224882845128286226) (lf 14093884496544902529118) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12282388627) (lf 14227767313) (lf 12282388627) (lf 12282388627)) (lf 14832738507) (lf 134706081079493)) (node (node (lf 123705863938201) (lf 3277077) (lf 123705863938201) (lf 123705863938201)) (node (lf 105015911276715) (lf 128655075131446) (lf 105015911276715) (lf 105015911276715)) (lf 121510599237781) (lf 131407546245323))) (node (node (node (lf 11342651529) (lf 140203773485231) (lf 11342651529) (lf 11342651529)) (node (lf 128104447402149) (lf 3457383) (lf 128104447402149) (lf 128104447402149)) (lf 106115691421857) (lf 139103053766869)) (node (node (lf 83418980732527781374738436) (lf 16443416757) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7449600047) (lf 16107217008) (lf 7449600047) (lf 7449600047)) (lf 14564253833) (lf 141302345441441)) (node (node (lf 981886983952621714) (lf 1153061708849987774) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1098981675319574692) (lf 17046683665) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 7449731143) (lf 128108608643271)) (node (node (lf 6644129827) (lf 3244331) (lf 6644129827) (lf 6644129827)) (node (lf 68723839311901) (lf 123158187999296) (lf 68723839311901) (lf 68723839311901)) (lf 14967054487) (lf 62129722712165))) (node (node (node (lf 1417373) (lf 13577312605488242360368) (lf 1417373) (lf 1417373)) (node (lf 58827831894059) (lf 3424627) (lf 58827831894059) (lf 58827831894059)) (lf 5033730115) (lf 9298167940976408625308)) (node (node (lf 1237015) (lf 860249) (lf 1237015) (lf 1237015)) (node (lf 62126769446953) (lf 12482723847) (lf 62126769446953) (lf 62126769446953)) (lf 1044953874766004360) (lf 7181459491)) (node (node (lf 14832378013) (lf 1157564758318907584) (lf 14832378013) (lf 14832378013)) (node (lf 1107989974220161174) (lf 98967321215016) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 12396644407632502292496) (lf 9076870068535266164902)) (node (node (lf 55528894341157) (lf 3522875) (lf 55528894341157) (lf 55528894341157)) (node (lf 139101174472877) (lf 125358956118106) (lf 139101174472877) (lf 139101174472877)) (lf 5973385241) (lf 139104396091627)))) (node (node (node (node (lf 1204357) (lf 9298240007367613317292) (lf 1204357) (lf 1204357)) (node (lf 56628540153895) (lf 3244369) (lf 56628540153895) (lf 56628540153895)) (node (lf 96111964126363120197550110) (lf 139653412798566) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 122610379350219)) (node (node (lf 1187857) (lf 9445818464107210014896) (lf 1187857) (lf 1187857)) (node (lf 3020251173) (lf 1089543) (lf 3020251173) (lf 3020251173)) (lf 117111747289283) (lf 14967070927)) (node (node (lf 119307817394325) (lf 141304224653533) (lf 119307817394325) (lf 119307817394325)) (node (lf 3557187619) (lf 17046757502) (lf 3557187619) (lf 3557187619)) (lf 1679437) (lf 130307766132963)) (node (node (lf 14966841503) (lf 3244301) (lf 14966841503) (lf 14966841503)) (node (lf 33539064487979) (lf 126455917625396) (lf 33539064487979) (lf 33539064487979)) (lf 51133264076883) (lf 132506789388457))) (node (node (node (lf 1220741) (lf 140203907735787) (lf 1220741) (lf 1220741)) (node (lf 8486285992611741450374) (lf 3408225) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 140200551833775) (lf 68725718605853)) (node (node (lf 12013707411) (lf 2023669) (lf 12013707411) (lf 12013707411)) (node (lf 15906218149) (lf 12885991488) (lf 15906218149) (lf 15906218149)) (lf 13893165251) (lf 12986944728738600452128)) (node (node (lf 120407194837147) (lf 14093884494345342271550) (lf 120407194837147) (lf 120407194837147)) (node (lf 1482805) (lf 15033171985) (lf 1482805) (lf 1482805)) (lf 15906513101) (lf 9003074085041039229124)) (node (node (lf 8264866511433774596240) (lf 3277083) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 855787295844221098) (lf 105565599039546) (lf 855787295844221098) (lf 855787295844221098)) (lf 134705007206597) (lf 130307900137643))) (node (node (node (lf 630801) (lf 9372026984762366017710) (lf 630801) (lf 630801)) (node (lf 97318121808009) (lf 3441003) (lf 97318121808009) (lf 97318121808009)) (lf 106115557105825) (lf 123709890928845)) (node (node (lf 99516339626131) (lf 974951) (lf 99516339626131) (lf 99516339626131)) (node (lf 16040468655) (lf 139271) (lf 16040468655) (lf 16040468655)) (lf 14027366537) (lf 9445746397716005126304)) (node (node (lf 6241361947) (lf 141304359002337) (lf 6241361947) (lf 6241361947)) (node (lf 1098981675319459988) (lf 100065759117336) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 14966989007) (lf 131407277777063)) (node (node (lf 15235063971) (lf 3309873) (lf 15235063971) (lf 15235063971)) (node (lf 106115557187765) (lf 131954281152576) (lf 106115557187765) (lf 106115557187765)) (lf 14966907031) (lf 59930565189709))) (node (node (node (lf 253969) (lf 132507192107217) (lf 253969) (lf 253969)) (node (lf 102816082665643) (lf 3187075) (lf 102816082665643) (lf 102816082665643)) (lf 6644392003) (lf 53332690034719)) (node (node (lf 100615985504407) (lf 8389615707) (lf 100615985504407) (lf 100615985504407)) (node (lf 132503030849709) (lf 14227767303) (lf 132503030849709) (lf 132503030849709)) (lf 58829979607107) (lf 15369789603)) (node (node (lf 8117414157133615939732) (lf 3195139) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 4362526773) (lf 116559507521576) (lf 4362526773) (lf 4362526773)) (lf 132505178595533) (lf 7047274597)) (node (node (lf 99517145063587) (lf 3350935) (lf 99517145063587) (lf 99517145063587)) (node (lf 7084401006900703232156) (lf 138553095848026) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 1777877) (lf 130307900350669)))) (node (node (node (node (lf 1335431) (lf 69826572574823) (lf 1335431) (lf 1335431)) (node (lf 88858040197222780681601030) (lf 3391829) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 106115691405471) (lf 138554572243056) (lf 106115691405471) (lf 106115691405471)) (lf 122060556427466)) (node (node (lf 663569) (lf 9445818463007429755056) (lf 663569) (lf 663569)) (node (lf 4094042157) (lf 1187973) (lf 4094042157) (lf 4094042157)) (lf 15369609413) (lf 140202699612319)) (node (node (lf 972865490711134356) (lf 139104664527037) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 3959840787) (lf 11275477032) (lf 3959840787) (lf 3959840787)) (lf 5436448837) (lf 130307497681061)) (node (node (lf 53328528777241) (lf 3162383) (lf 53328528777241) (lf 53328528777241)) (node (lf 94905178124558541550665770) (lf 139650057355316) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 51133264076869) (lf 1925227))) (node (node (node (lf 188423) (lf 132507192058063) (lf 188423) (lf 188423)) (node (lf 1384489) (lf 3375461) (lf 1384489) (lf 1384489)) (lf 9371810785588751548574) (lf 68725718556749)) (node (node (lf 801725406134829203) (lf 2023603) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 3288719403) (lf 15033475168) (lf 3288719403) (lf 3288719403)) (lf 14027382981) (lf 123710025212113)) (node (node (lf 102815008776339) (lf 141304358887647) (lf 102815008776339) (lf 102815008776339)) (node (lf 11363464594523139899412) (lf 15435874321) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 8707854109071898132676) (lf 9003074083391570215076)) (node (node (lf 1335331) (lf 3178789) (lf 1335331) (lf 1335331)) (node (lf 855786745484361882) (lf 125356808634426) (lf 855786745484361882) (lf 855786745484361882)) (lf 1098999269854716100) (lf 129207851638955))) (node (node (node (lf 630829) (lf 9372022478413690945710) (lf 630829) (lf 630829)) (node (lf 792726454291169416) (lf 3375473) (lf 792726454291169416) (lf 792726454291169416)) (lf 869299194305052832) (lf 139103322218653)) (node (node (lf 117108525703317) (lf 7986798647) (lf 117108525703317) (lf 117108525703317)) (node (lf 12819226791) (lf 10200743943) (lf 12819226791) (lf 12819226791)) (lf 15638143185) (lf 6913040483)) (node (node (lf 6241624093) (lf 141304358772929) (lf 6241624093) (lf 6241624093)) (node (lf 93696104730988573316399126) (lf 119856968712216) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 16040714443) (lf 127008828350631)) (node (node (lf 12013887651) (lf 3424565) (lf 12013887651) (lf 12013887651)) (node (lf 103916399665325) (lf 123159530176596) (lf 103916399665325) (lf 103916399665325)) (lf 122060287819926) (lf 62129722662989))) (node (node (node (lf 385055) (lf 141303419363537) (lf 385055) (lf 385055)) (node (lf 129205167038635) (lf 3416479) (lf 129205167038635) (lf 129205167038635)) (lf 13624729795) (lf 69825364451359)) (node (node (lf 10671546515) (lf 8523833403) (lf 10671546515) (lf 10671546515)) (node (lf 106114751766697) (lf 15033491552) (lf 106114751766697) (lf 106114751766697)) (lf 120410416455883) (lf 15772442819)) (node (node (lf 4228112411) (lf 3285391) (lf 4228112411) (lf 4228112411)) (node (lf 532535) (lf 126455112319016) (lf 532535) (lf 532535)) (lf 15101206733) (lf 7047274537)) (node (node (lf 125906229436579) (lf 3227973) (lf 125906229436579) (lf 125906229436579)) (node (lf 9298010295745849426076) (lf 128657893703776) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 1777817) (lf 139104396091621)))) (node (node (node (node (lf 1597603) (lf 69826572574767) (lf 1597603) (lf 1597603)) (node (lf 100617059377319) (lf 3391835) (lf 100617059377319) (lf 100617059377319)) (lf 140200686117047) (lf 122060489179290)) (node (node (lf 1712273) (lf 974899) (lf 1712273) (lf 1712273)) (node (lf 11879686315) (lf 11275378728) (lf 11879686315) (lf 11879686315)) (lf 1630279) (lf 1843297)) (node (node (lf 1269787) (lf 1153060609204125884) (lf 1269787) (lf 1269787)) (node (lf 12148170915) (lf 12215001142) (lf 12148170915) (lf 12148170915)) (lf 7315497029) (lf 130307766132901)) (node (node (lf 106113677910169) (lf 3293455) (lf 106113677910169) (lf 106113677910169)) (node (lf 105016045559963) (lf 119858981978166) (lf 105016045559963) (lf 105016045559963)) (lf 12544200348022960848916) (lf 109412288176133265261609002))) (node (node (node (lf 1237127) (lf 140203773485287) (lf 1237127) (lf 1237127)) (node (lf 3288670245) (lf 3539301) (lf 3288670245) (lf 3288670245)) (lf 1581121) (lf 123709890977997)) (node (node (lf 46732801122323) (lf 16980549845) (lf 46732801122323) (lf 46732801122323)) (node (lf 4228243499) (lf 15436128358) (lf 4228243499) (lf 4228243499)) (lf 14564335815) (lf 123710025113761)) (node (node (lf 837756402579759250) (lf 140204310257855) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 103915996881045) (lf 16107044881) (lf 103915996881045) (lf 103915996881045)) (lf 6376005711) (lf 108203214782563847118798886)) (node (node (lf 6644080675) (lf 3227943) (lf 6644080675) (lf 6644080675)) (node (lf 68723570860077) (lf 138550948364346) (lf 68723570860077) (lf 68723570860077)) (lf 1098999269653250196) (lf 1071986469458493610))) (node (node (node (lf 1679505) (lf 62129722695761) (lf 1679505) (lf 1679505)) (node (lf 1044931881915957384) (lf 3482023) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 1153027620231053472) (lf 8265136760400524181660)) (node (node (lf 7822122132367603810436) (lf 2023655) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1450033) (lf 12080021511) (lf 1450033) (lf 1450033)) (lf 972891882010476680) (lf 7181492323)) (node (node (lf 12684861595) (lf 141303419248833) (lf 12684861595) (lf 12684861595)) (node (lf 105015642742935) (lf 128653061865496) (lf 105015642742935) (lf 105015642742935)) (lf 8781650092566125297862) (lf 9076870068535266394310)) (node (node (lf 55528088969251) (lf 3522871) (lf 55528088969251) (lf 55528088969251)) (node (lf 139100906021021) (lf 131955623329876) (lf 139100906021021) (lf 139100906021021)) (lf 135254830006422) (lf 68726792429645))) (node (node (node (lf 1695889) (lf 132507057856689) (lf 1695889) (lf 1695889)) (node (lf 129205167022243) (lf 3539325) (lf 129205167022243) (lf 129205167022243)) (lf 1613893) (lf 123710025195727)) (node (node (lf 1253401) (lf 2072701) (lf 1253401) (lf 1253401)) (node (lf 7084346957107568115856) (lf 15436144742) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 129207314784459) (lf 57731139264581)) (node (node (lf 10805829783) (lf 3416479) (lf 10805829783) (lf 10805829783)) (node (lf 532533) (lf 139649252048936) (lf 532533) (lf 532533)) (lf 8855446076609906966672) (lf 7584161833)) (node (node (lf 125906229502117) (lf 3211591) (lf 125906229502117) (lf 125906229502117)) (node (lf 69823350956091) (lf 126459138850916) (lf 69823350956091) (lf 69823350956091)) (lf 15101272217) (lf 139104396091565))))))
set_option maxRecDepth 524288 in
private def p2437993 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x9fc5988af7156e23ac4778bfd17ca141c6558021195b04f430c4c95882e0ec249fc98314790eb6640827d04ee2cc457b8ab7127e0eb45fe88eb11ea2fec5f2813b027a04d40468c8718de01b43dc864b0aba185a1d6c93f190209f413b8b3115ee2adc1d68bfb11de2f9409d813d026a32ac4cc8c8700da185c62ac5350f710eb6640893f07560eb464a8c55195e32b4491891f0f5a254445d8bc711ba32e2656c8af195a2512657cc55190224fc1d68c950f661ea46588c5d12413156640893f07560eb464a8b3115ee2adc0b08c6f195e1ecc4cc8189196222bc62a4cb1923a24cc45d4caf99022cc455b8161075631bc13e8af70f7222d4643894b026e1a64046493f992a32045988af7127e187c5f288f511de2ff45fd8caf196232ec457890d128532ee6588af71662320464a893f0c3e2f9447a8bfd11de2fec6578cbb121e32f646d8942997732c464a893f0c3e2f9447a8bfd11de2fec3dc891d116a25444a58bc7085232e61bb8ba099632bdc5988c81192a24fc30f8be511ea2ff44778bfb0f52266421683b111660c8c18e8cb1123932de2cc8cb58bc21752657ccaf076222cc45b89230f52252a657c3a7085a266464d8935195a248c3d688ba995b22c448587b89937247c647c8af128524fe64a8c8104fa09dc6478be511ea23bc5fe8bfb195a32bc49f8c9b127610a420c891f17422f1c460836f1715326e640827704fa323c5f288ef17f6325447a8bfd195e0ec464d8cb386460c74658c95117422e2c1b78bc6995f1ea44a08937076222cc48e4cad916222e43d6891d12760ec249fc7b9121e245464d83a7127e22ea64dc3b1116e2512647cb3115ee2adc30e8cab17fa23ac5fd8c8f0c9a01b264acc8104fa2cc457b83a519362ff464a8bfb11de2f9430f8cab8d2e1a540464ca9928a327645a87b8993732041d2827716622adc47588f517f62f941ef8ca8991f192c30e4c8196622adc6408c8f11720ed464d8c9d17fa23ac47a8bfb17ca0f7c1ee8ca98c3a328e325806c993b326c6408c8f11720ed41db8b3115ee2adc216842b133202343df8ca517f623bc5f286950c3d326e6408c8f11720ed41db8b3115ee2adc6488bfd085a10ac04684f90a0a326a647cc8116622bdc55b8c8f17fa32a44cc87c319460ed41d98329065632740104ca395ee2cc46478bfd195226643e187bb19022adc6528ca317f623bc5f28505011a10ac64b83b69953323c5fe8c8116622bdc55b842d07660edc194832b0042328c3e08ca517f623bc5f286970c3d32961ef8c6e99472cc455b850709fa326e5f288ef17f60f7c1ee806c991f32045988af7156e23ac47a8bfb17ca323c2838c91076a325e194832b004132464758bfb07be3242647c7c118de193430e4c8196622bdc55b8c8102be325c09d813d190e32644cc8bfd11d632445fd8c6f191d32663dd87c3056214a40364c97992e32065988af7156e320409e80b1065604c409b8be5075e23d44778c9917fa2fec2158c6f011a323c3dd85530aaa323645a85de99032cc457b8ab7190e320409d8135191a008419483af19321eec3e18c6f0a0a2fec04688eb1935320655b8af717ca23d45fe8ca300420ca46404ca3994a2adc57b8c8719460ebc64c8c9d0f85329e2fb85da994b2f9447a8bfd085a0ebc651c323063a2e84650c373171532365988af7156e04ec09a8c890a0e31bc3e18bfb11d6323264fc2d703b532765988af70a0e140c5f2808d11ea326e2158bfc9933061c5988af7156e0b6c04688450aae2ff464788eb11ea2fec5f2813518dd325e5f288ef17f632561ea83db178e324e1bf8b8a99232cc455b88eb11ea2fec5f283dd09fe01b2647cb3115ee2adc3e087bf0dee1be4010813d026e2f9447a8c8d97fa26664238845011926364cc897180b225c44c64c8b90261cfa4b5c96b0019322637b85070f81321e37b86f900413216006805912d629bc4c54c838ef21c1a63dc8f317fa04d409e813b16622bdc55b8c7b011a1a5430b850109ee0084036832904e632061d78c7f8852106463ecc7d174131ce03c856718e6265a63dc8f317fa04d45988ab7085631ec294806d054a0ebc4598323123e2e844a88c7d86ee2f1a63dc8f318ee2ff263cc77911d131de348861698eb13c42b38a0518e729bc5054c718bc223a2637c7f50fe601b2636c50518d71a5430b4c69917e248a633c31d079e0ec2632c8b9116e3102631c8d5080a24a2630c3c31205317e25685d498bb23045c5895106fe2f1a62dc8b118b3128c62bc50108f9314e45788f311f22ff45f2869518a6155c30f861707563156486894698a722bc4a1894b121a31461d58618989f266403c4c4d930229e2625c47508e61ee2624c8d111d21dcc1bb8bce988f25444a7894d17f22f1c1bb8385070e0dfc5d08b7316b22e2c07988c106360da41b3820b044624ec5fa8773119e22ec2ef86d5093e1d02622c0f30bb5310e2568c4184461d9261fc1f706420cf401084930b7930f606c85bc98771dcc3bc8bf50dd22fca61cc77311d130de0fe8734986b2e3c3b98b92985730ac6124c3386fe2e6a615cc27185607f4618cb9b185f0e145b44c2d97b61dcc5ef4c2b984e0de41bb81fd16d930a624c85b6984f0d1c612cc2317360dfc5c04c2386e630861bb8b84983f307c5ff87731805307e3b787791815307609f800f00d9) (ReplayFast.packedGroup 6 0x37ae66085089bd3250c4a3842318f5369625a8da49bcf14d403686571019379646f84b31bc61d7c2ef8839106e03ec0464de3803e12cc3af8765107208b26f0c5310939377e02e805f013e203444b4dd79ba620044018dd69bbb2afc55d8ddb8dd21cd26eccdd30ffe1ff46ebcca300da37561f4891e9ba7246c48e83e71945374630f86170bbe02c4326813e897f176425f85de9b9f05fc0c5845c994719346514dcd9076372e2b988949b93107c4a34dc78356046a6e2c5ff0da1370e1f283489b8312ac3af4dbf8cd224aa6dec5f10bb536ee34286c8999320e46644db98f0e1d826dbc1ab1a1935260b385351a9136d617e84589b67123439a4db18952176a6d7c21904b936b60e483469b57086c1b44da991a223a26d3c76b11d1177634284a90bb9369641b875e9b472b043e68ab89b430ab40364d9f923e24741a4816b18dd3676378875e9b3718c44958d999202365e67e8a729b2b2354200892a9b27337451b4a3d9b262af24c1ca3d1252260c5444d9399ea2ae26c8c079081e267452a89ea9b1f1bac45d4d8d919a23a26a8c53f1aa1362e25684e49b130bc422b4d818056009c6c04d87863a0f3c1a349a185fa115a4bec07912fa26826c2c3bd0731360e45c87ba942f285c53b8a2e9b0318c42d04d7f91a620a44934d7d827a0eda6bdc7f900d935e616a83ae93830f9448f4985930a27026bbccfd146d33d6015802919e935d624c872e9ae71ff444b4d718ff2225a6b7c7fd1a9135b646e841f1a2935ae6268a189ad3205c6b3c6d70e79359636b87409a63104c6984d6384461d826b0c6991abf21244a14d5d8dd2356e256875e9ab3249c6abccfd1459355616b808c9aa7127c39e4d518a82249a4eaca7713a9353e2f985d89a9b19f42ec4d4b94ee28e26a4c7ff00d9351e40b89289a8b20843a24d438c9e350624a85b6935729bc4d54d3f925615244944d3d86460f541d84d3b89ea11f269cc5070c3934de40e89269a6b0bf422f4d3387b60ec2698c32306cd34be19f87369a5b126c0364d2b87762412694c68f1a4f141430f4d25891e16da691c80300d9344e46d8d129a4312cc2ef4d1f8cb2246a68eca7714e9346e20c8c669a3325fc5214d178cda24aa68ac31b06cd344e2f686870bb1344634985de9a1f07f446283469a1b0bf42304d0b8a0e187a684c63d0c3127664c289d89a0f0bf412f4d0587ce01b2681c31b06d1340653b8a1699ff07f412c4cfd95062a0267dc7d5157133e634885de99ef18944824cf58dae1c22679c327064a00824dfca6b137d278e4c389e299e3254448d4cef895a339a676c49909cd33ae3f6891c99d312b43b24a0194d62802673c5ef0bb5339641a889499c7255c2f986870da133861f2846099bf23044a883e5123933765418a4099b714c40364cd98dae1c1a66bc3e100d933062938cc099ab0adc1354cd3940a29bc4f94cd18e6a1cc429987fb00d931ee2ad8c7a999f212c2ad808c999b09fc3e14ccb8db21f1c3cf4cc9906e0232663c82d0f853316466892899871b643e6879c996f29cc64dca83149531ee16d808c98bb1bd40104c538a0e09fc0104c478db21e9261dc529054a01b21d6c3ad17ee23e447688f317ca2fec5fe8c3b188e32dc6298c9b198631ec62e4cc3875a2fdc65b8c3b11f218645f24c53875a2fdc4768c5317f532de1d68bf711e62ff447c869117c932ae4098bf4992714a430e4c47875a2fdc4768bfb187623cc5fe8c47126e250457b8b3111f22f9465582d51926314e1ea8c53178d324e48f88b3075d311e61d83ad17ee23cc5fe88f917ca2cc457b8c47192631fa623cc3b075a2fdc47c8be5188e324e2ab8616988f30ec1d68bf711e62ff44768bfb11f22f945988ab7196e311c1ef806d192622bc4998617198314a448d43a387461862649c3ad17ee23cc5fe88ed17f6251c4a88bc7188e314e1d68bf711da2fec1ed8c92988f0eb45fb88f917ca2cc457b8c47075e0ec416a8c52996f0eb45fb88ed17f623e45f28b3115ee0f7462383af076209bc629c13b0119311e61d83ad17ee23b45fd88f917ca22cc4918c7b0c3130ee1d68bf711e62ff44768bfb11f22f945988af7156e192c326806d07ba30ec45b8c4718fe32dc6298946996f32ac3088cb384de0eca63fc42d08560232629c3ad17ee23b45fd8c3b11e632cc5fe4c4798760cac57b8ab70652008445c88b7075a2fdc47c8be511da2fec3238bd70c4223cc5fe88a30d2a140430f83a91296251c2ad8c4708fa11fc65b4c3b875a2fdc4768bfb11f22f943258b31156e193403683dd11e62ff444c8af718fe0ebc1d882a504de04ec308808d18a624744a68bf911b6252c45d855b187632d665a88e898ff0eb45fb88f318fe2ff2657c8bd19231bbc45d4c81907625344a14a4794be291a1d6ccaf17f632445fe8c81075a1ed43db827d04fe09dc5988af7156e236c65f808d0aa6140c2aa85df0042252c4a180b301da106445d84f9015602c41ce81b3121a05bc0364cbf91b610b434d894a992332bc5fd83ad190209f413f827716622bdc55b88f519222f94283850509fe0084046806d027a0cac3268cba98bb31744914caf875a320413e827f04ee2cc457b8ab711d623bc5fe8be50a0e141427f8021011a01b4657813d065610b40b683b0988f28544c38a41188d32ee1d8818f0c3132be1d68c8104fa)) (q (ReplayFast.packedGroup 6 0x390e35a8e431d6316944638e871635390e7448eb7168a2d2475c86b50cd2188472186b911c623ac7588a73130e2a0449388171d693ac604e809b120a24041dc87d50f92118459a8b3d164a1bac6ff88bb06362c6a721c8e31d721ad45988eb116721dcc47485e91c862c4a75cce89119a2d2275bc6b500fe01ec32386510d393ad67588b389d13016c02f86870d22198c35a85ef1d123ace58f8e4306f62c4a721c6b50bde027c04d80991c853a2604d80991d12380604e809b12a23802758c5ef013e026456a8a97095a33bc26f80f90916008462e832511753abe40986df0e793ab619183ae9cd7127c7354eab81a60d32754c09b01320ddc1c38b1f162603cc2f8811a9d4f03cc6de4ea5870a2c5a73fc0d91625390e08d811d0b9e16c426f4e199cf622ea6aec47f09bd1ad602f805b0d6a1a1c348865e8d6b39fc5948b490d6a2cc46ae8b411c3223347218ea18ed63a6e2f188e89c871f9c04f809d0132387441688971672256c59285e311d239343bb837f166a2c5c58d81fd04c138665a488cd1c31387604f809d112a243c4484e19813a02642f188e90ed6390c59a876f0efa2ce458b84ad04be387470c4e43813e027403f807d117a1fdc44b889112b6215c59288df0dd20dfc1bb88bb1c862c6a6aec05f00b61ad432f860f16622d2473f8b2900fe01f442c8e9b163e238c2f188cd1d4a22f475088531d3223a459c876b1ab93a965a486b516622ca446685e318f22cd2734c8f31cd13a8e11c88629d4301f402e87ed0dd61f0445d8323064a0a0274dcb491d362ca274fc7c50e093a762568b389d37235474d8b390bc612b470ec09f013223a43b5837b1c3a139274dc8d51d33178c61c4d19841e22b439f8d1914c9277653689dc9d2f2a1c74aca6d14893a2e3f687b88d6b3a2c58d86b51d0e3882749c7e710ad3a4604d80991d093a1e04d809907063a1a747c6f10f713a2e35c86b51cfe3a2c58f8e8d813a026c1bb8ce116493a2e04d80991d023a2659283871d0f2c4c742c0f302353a0e02d8a9701e603e406f4e81813a026c6704e7f80be016c333867d0cc939f602e8a97039a080273dc01b003a1bea62ecad5152e1bcc62e4e79813602641c38e7782362c4a73ac895112e20d43fb8b390ede2cd2739c49f09bd39c63b584e69cdf0d2458d4e6d85ce218a735c8110e7939a640a89269c6f38dc70e4e41913a23a271bc5e11c8238dc730ce611691386e04e809906f6386a71bc6fd1cd21dac3bc876f1c6d39a604e809b11d223441c38b1f164a107c22b4e6784521da2732c2290ec9398e320891e9cc3027404c88cd1c9a23a459c837b07121dac58f8df7162d397e285861e9cb3253448e4e41967a39043e68b451cb2396a67cc8db19f139764a6891a9c8339147208e5b87062c6a720c3b9167a1b6419f8e510e0e28ec4c08a791c8239661f28e57870e2c9272ac6fb1175394e410873c9c9f35ac4834c4d989a28ea726c8cf1ca539162f08e45164a07747278e4d1672394e3b788e89c9b0ddc1c28e4d163d394604e80990ed61df41308b169c9f234458f88cf16720e14726cb171c97027404c8e4a9c93208439f4e4583ba392458b81e51c8a2c6c46688d116922c7c6b680f31c79392604e80991c92233c4688b39163e392e11182569c93027404c88e91c8f1dac1304e458efa23a2721c31b163d390659e8b451c7f23b43e689029c7b0e245894e3b8b06161464247cf8db21f3c24187049c73016c54b8347069e0c8406f4e37967233945a04e35813e02743e287cd112e256c5a24e338db21f1c3bc870492df29c44b74e31813e02643c58e2f895a13824c6c98d00f1339604f809d00be017441a8ce5101a2242716c7a50f3e14542784e2b91e620842008cc49c531dbc7144e09813a026c1bf83731c122c92714c5e11c4f233c4744e2586fe2c92711c30d1641339604f809d129a339270bc78b0ebd262e4c580589c0f027c04e876b0ef2381a702ce050bc222f459a88c11636027404c8e170ed61df43b78b17167237dc710c373163d3836334866d1c19381670285ef1651387e4488b409c3b17dc5894e059c0a231458d85f707062c4a70dc25f1c33088c58f4e17916622bc474837f06e60e0446688cf164a2c7c58b8b491672107c70ac22306c9384e061859a9c0b2d1459e8b350f9a1b6402f805d101a17cc59886310b1a23b404f809d01360264464890114e629e44c38981150228ec709876b1c0a1df43b78779162e2ce45a08891102220d45a48965198a0fec13083411341384e59a85e1013e02644748705119e11fc59c84ad0bee13845898e118f16383e1c48b169c1b185c596496d87f60eba4b5c96d12d5382e2f986669c13380458f4e07912e2d02702c76b013a2cd46ef8e038ef22d02700c41f08bd37fe1e189049bfb1c1463aca3b130229e448044eb84ca09a430486070242049427784eb1909292e36c87cd0e0a28dc51c8a3b130e25fc4c08a4b14b229e466188611202144c29d8c74940b29bc50243f388e6149424e43f187e6019c1f84d1f917e256c6fd8d050ffa347a6fdc8bf123e247432d8d6e9bf323ac4828a73130e2a046314d718af635c2059c0b301f937de111825e9a0b0fa46824df58a5e14ac3974df39072089c3b04ded9bda37c632a8801123537b66918dec9bdf06a432b86cc9bdb246c48e86571a09) (ReplayFast.packedGroup 6 0x238c58f4ef19db21ad47778ef09df7253441a88d912853bc677f8ef11df53bfe748895b1c793bee59c88a7166a1b5c3b78e910ca22cc476c8b2d0d6a3bec77f8b489e030cb445d4eff9d221ad47684efb919e23d43368efb124e2a1c5368a450e7a3bf624f85d49df7027c04e88111042224c3f38b3c9d27027c04e807d00fe387474988969df33a5c4934e91968a1ad404f8ed90136016c02f86630da2229c59a8621165a23bc77a8b410faa240453c8a6d148a027404c87791d5227ac5928b1f12ae238c7488b490baa2c4c466849f071235a458b8b391def1e2c6fb4ef592be38f2779c09f013a1f143e68891105a2cf271ecea91649229e76c88a700b6017c3328e3d1dd22c6a778c8e31dc138f6461849919da16f43c880d91c7a2c5a777c8df18bd3ba64f58e87163d3b864f58b1e9da70fec1b24e8b94ea240261fc76b19d9229e61f88a716821e3470e48a79dc23a2c4898ed9165a1ad43108ee9169223d4453865112ba2ca459285811da63bbc3c88ea49ddf3a7404f809b0132139427384ad08fe2ce440b88e90bce2c4c6628a8714da28642cf8eed8172047274ec09f01321dac3b98e9d09c9229e7748b49187e3b64596805b00be1884598865f19da1dac3c188a716713ba6745890f1db21ad404f809b0132016c54b8ad500be3ba432f849909be126445e88db094a17642de80ab00421bbc65781cd0e6d3b8661f88bd1db21ad446588cd11a2233c5a48b1f1672252c37485d906b622ea769c3fb00f6016c20083ff163e2c8447183230762050405885d89d1730fc76c8b2d0d6a027c04d805b00be1884368865f1da62d047458ced813e02646764ed3813e02747694e8b8ed63a2c3c18b389d17027c04d86d1166232f45a488a7902e233c04f809911ea19b44938a87150a29b453b8a45143e126426f849f0e7a1b5445386df0c0e2cf42748e8a9b17297c52e4c3f9dc2362c76c86b5013e026c04c807d00b601fc02f8c3f121e1fb436888510cbe12643c184e69b1701f403f86eb0dd2214261fced9013e026461f8b390f06362a775c7830e5d30fe7708ed90d6a027c04d807d00b601fc02f873b10aa30fc32f8ee9929e1b4261fc07f1dc201f439d88551db230fa773c8db0ba930fe45e8c3e9cfb0c8445d4c3f952e2b5446d849911761cbc39b8c3f0f2239f2770c8bd1db21ad404f809b00b6017c3fb8ee10dd63b9c32f878d1ae93b9e4ac86d09dc31fdc45e809f013a016c02f8ee10dd21e04397889712b2126432f4ee18fee027c04e807d00fe215c4a68ee09db317cc76c4ee58dd207f43c287349dc70ffc4944ee18f1a225a746ce091d1a2c6a4cdc99b00f13b7e76d8e81870e0e0c5928e8116353b7672b8b129db717fc5894ed980b6017c2f7865e9daf232c4688ecf163d39d604f809d0ed639d276acd570d593b4e3fb88929da327ac7548b1f1d9e2c9270dc3891c362c5a767c9511b913b367268b38946728d45194ec99d9e2ce2762c8ed0f9224023d9c7b308522c7c20c8ec29303007409e8e5e8f67260435a87b312aa3b144178ebe9d8b3b141d78323063a308c58f4ec580fa017414181d903ae261e46d88ba8f6726043108b410f6622d445b88cb11ba24cc46c83af07622ce413189871d8a2cf440986df1d922d144a7864716623a645944ec991da1f244808cb70f3d3b163d988dd130222dc1d888b512660ebc4c38613013a026c02f805d0f72243c40784571855261e03f807d00f6017c02e805b0282006c00e82830a121ee44878663101e255c61547b393021ad403e807b00ba016c4a58987075e0ec4762814100361ecc45d4ec5827a3b1445d49819302261e191831d163e0dcc58d498192261ad403f805f00ba016c4c08b1b07f225544ab86631d922374710498192260ee41e78b25130e1b0c4a9898111ba3b1e1bb8b1e93031ad403f805f00b6252c4c08ec70cc926065a286210c7a2cb4477890514f2260451d8b4100fe01f445d8ec501a616f423f8ecd167a21447198ecf8dd22cd2766c6d5168220fc3758b35183e3b2e3ea87049d93252c763c8bb1d8a007409e861f076e1ed42854ec580fe01f456a8a9718ba321c4284987930e2c7c1e78ec386ee2c92760c8db0bb13afe46d894a930f244c1e78b4507721ad431088dd129622ec408896910e620d44178b3d11da2414539898714822ce446786d5013a026403e8ad506ca082c0ea873f045e1dbc13081fd16691ece3d9828292ef25dc5894eb98772241275bc8f1077a2412695c8f11a553ad666e8a72915322a439f4eb390c23ac65408e899506295a721c8550f712b4618e83b08d6b1ad475949eb813602641b9837b163625fe58985f112ef036408e46b59d122d2475b8b4511d63ae435a86690c42027c04e809b00fe01f456a8a9711c6390c5a08eb11d522c9475f86b91d6a2cc4474876b12ee241448083b90f8a115c448841316420ef458d831b069222ec0698c5d190e215a4bbcb2511c60d445a288eb15a2027c04e809b011e2b5402f805d00b62a5c5398a75130e25fc5408a2f124e24ac35586ad10220b1c1fd8d5102e6224422b8079133a25dc4f5840f071a0fdc18d8d1511760d9407c81d5190e0084376880c9d7f23ac04e809b08be11841fd83b912563af66cb89049d77365c4934eb58bc21ae45988e910bd22c4a758ceb10d6939c604f80991ce1))) (q (q (ReplayFast.packedGroup 6 0x29743828d6910c211fc24f8f6a9ee7205c36b8a87151229b452f8a3b148a29743828d6910c2145c23284849c4f238c7134f7182fa056c0d74f6f808e06ac2ff811a9edb361c5c34f6b8ac2137a7b4ca43148229dc5418a3914ae1c1c43181dd1ecf0b7c12b4f659e9a2184744ce891481389e19183650436087c6988e270bc22bc45948ab301e603ec07c8b55011a00842f484af17ae1a142ea4f638a0611f27b0c95f0afa2252713c32306ca088c5ed821b043e34c45788b291566389c3b58c2d0ede2f647b08b8707062d5407580471e5a008404684a3091a15cc2704f6186460f3c6874f5f82620ec27aec8631eb7240c7accd1d14b13d5e24b872e9af70edc1d7815f193135e61b98b87079e115a63fc85118fe35e2403c7fb1af52016402806b100d3d561bf83731786104c5ce4f5391da332a4e5c2e900f2265c4e54f5194de27f27a7c7070e1a1b6c2424f4d8dae234c40b873e9e972bc455987c71e073c0c5ee4e6d8ef639b27a4c311080a0e627a3cc6312523d161ff8b9a9e8708a41b64f4180d2019c4044f3f8c2e0ac40af8cc100d910de374843589561d921b5c437010e10d21b1c36b116e0d8a6b1c8e11ac5054653c8a310c6a24140a886ac9d673acc6314e658dea23847324f3d8ab6224279dc2d505053ce632d865900d93cde32a865700d93cd622483649e6701a403583ee9e63063c21c4f2f86960d1c0b480de9e5b1074795c0ef06cd3ca65dd83bb17993c9e019873494cb29944564f2583e21cc26aac0411aa93c8e41e842b12893c86179883d11293c7e01780330b793c76186830b17313c6e0468c7f1e2d3c662188f178d36251a78ac18b0bbd3c4e36b86d91811265e53789969e2311cc2854d938e7a364c3824f07805e05a46b74f05805e00cc2df4eef9296250c20c89689d1b0b944344e0192a23a347008b1e9dbb10a41b64eb591da1f344804ea191d62402749c76d0e09395e4808d6b0b3128665368a189c0b0c8c45d49a994da28ea48aca6d13510d6647587d51ad23ad4480408f8d6a016c02f83591692233448a8e051cae23a404786671c163a4659c8e818bde3bba047c6b5013e026c70388e3011e2d0435a86c312be3a442ec4e5791c6229c35a85e10bb203cc58985e90bce2cc431e8b289c3b01f402e8a9715aa3c1a702ce05163e1ad404f809b00b6017c4f5837b0cce37145894e05963e023c5a0805b00be27ac1bb866712be2c92679c0d3069124560478b41122a238c58f8ce1813a026c6704915811e2d0404e809b122a2c7c670c37706e62c9458d895b19c1277e4f889de922b023c5a086b51cae177c2ec8e81096633cc70288bb121a2452702c7470ea6387248ac09f013a2454702882d11253a061ac8b49114e19045988647165223340478b411d023a847494e818bee023c5a0895b1db9395e0478b4101e62c4c740895b1cad0d660478b41114e1ad41ac86410c8e253473a8efb16623a665948b391cb7233c74d435986b2023c5a086b5013e026c4a98e078be61b421acc08f16821ad402d805f1662199c1ac8e0699cb00740588e5e86b3236c0478b410ed6382c59c883506b21bc46ad435999ca1ba41ac4e0b8ede2cd42f78c3e86b3339446183589c0f236c70388d1119e2c7c59c88351296107c71e4e0791d217842f489eb0bb21ece58980f3163d0d6646d88bb0d6a01f403d88350f02252c65e876112aa1ecc1ac8432811f023c2f78e069b53107c6d44e07914e2ca470586411662396c58f88d11c0e237c7824e079cb62c7c46888a71c1619045988b29011e178474c8e069e1f23cc4944f0d8f6e0ed2764c7b7076d3a664748e990ef23b22785c817102a2ce43788b3c9e0f076464382829c0f396c58f88d1114e382c3208b3116523c1c78588bb121a22f448a8b351c0e3a6a785c6b50bbe396c047807b15aa17dc0594f07895a3c1a784c0b5027d3c1e72d8b1f11a2229c705864116622ca4782ce9916713bfe409873c9cb7229c705864116622ca472d8ef196723b664678e989cb7023c2fb8e5a99e72a5c56a8cf29cb7238c70586b5162612b42ef80f918ba3b6448688bb0636396a76cce0b1d022c4a705c08f00b6017c7054ed78dd2292a6d4cda9163d3a2e46f801d096603f42ef4a4b8636231445d408f8d6a3a7404788e30bb203cc5898a4b1672233c7458b291da3179c4744e8b914e18f45988e778bd223a2525c08f0d6a238c62f408f8d6a023c7778b38811f2c7c73b8ed1168a3a7435a8621011e17545258b490d6a027c04d805b00be27ac1bb8667164a255c3684a4b963e205c475849f11a2027404c8a9715aa0de41bd8373162e2c4c58d80ed094a00840f7825704c2082c3c88743166a290c3ea8a771d15023e39d8e7711a23b445a28e9d10b2229c300809f0132023c03e805d152e01fc02f88db0ba62d2442a88eb102e27ac1bc8b29162e3a6c26f84e508fe1e4459a849d101e118c6258a4b167939de04d809906f639da768ce9d114e1ad4320864716622ca474d88cb119a23442ec8b49163e3b5c748c0f31db9229e35a809f0136026402d805f1db2229c32f86650da22574592838716260ddc73c811d1d062c7a453c6b51db22cb44538b351d2219445988ef116823bfc5a488db1da13c0e64388ba9dff1de447a88cd0cda3bbc59c86d7102e249c5438a6d148a1cf424f89eb0baa) (ReplayFast.packedGroup 6 0x2acc578876b08a23fc27f9c7bd05fa3f6661684549ebf1ebc30e4c978e5e1cc424681f1192e3d7c01047bd9c4e2e747ec87bc93af29b44eb47bd9fda3fcc4af84550ed62bc45948ab30f793f4e5aa8383170d1ef67c583af0762115c3de8fd302b6088410e88911f9e3f1a7f9cfed08aa2f7c3bc8bd90dd22acc578876b1fe32ca446f8fdd8ec208847ee4fef91be22ea7f6ce27173a11545ed876f1fd73e045ec4a4d94ee29327edcf8b05ee0bc41d88fdb0fde01b47f4c15b08b53f9e1e78b871c4e3f961b98b9c9fc723644a24f8b917222dc7c547bd84be011c3de88b9116e1d827e9c2fd0ae6115c7e988b907621ef40be8047011a088412f4fd39fa608843b184c304bd3f4e7ee808d116e3f4a7f0c26f05b93f7e246847c9fbb1d843af8f971f793f6e3788d8304fe3ef43b1875f048622bc3984fbd8956129c7de4fd988a635e27ebc4970e653f563f787b90a4a1cba7e9c17d07613f460c483b09a9324746a4891e9f9f1fa43f5806c9f9b09dc1d74fcb918224724cbc99700f13f2645789469f8f0a941414fc58d1625227e1c8db0d0e251a7e0c63507962412206c40d1f7f19cc4954fbd811a325c7de4a8194b6295c5368a83148a2a04662837306aa2e1c7a68f6917b13ef67dc83b09327016451489929f7705ac3654fb9826e00827dbc8ed1f6b1f244814fb38c4a2f527d8c88f0a5e22527d7c18308bd3d6e7ad88609f5b39a46cb8ec49f5723ac48149f9917a375a28bc4650a2d25be4b7800c8a2f218c43082e90a2e273c2428a2913f13ea63128ec49b07360c1d74fa794d627da7d2c27d075d37b645e8dec93eb29c44fa4fa38f8a1f545f08fa187aa24727cfc0ad02ba038a7cec1cb040d3e6e02381129f33064c22b4f9783a607441d74f959d62218a7c9c8ef0c4a24027c8c04716a93e3e02384e69f1b205c5ed4f8b992e129c3af4f89877229dc53a89029b3b0a841d74a39902220546ce445588aa2f6c25688df1c4e2e7451c88d118e2176a6cecd9d17b928e67c482f108aa2f6c46f878b095a389c5ce8a3915e22ca42fb804701e21394046854f0ba93e2622a8bdb1c4e1ce65ce8af116521ce451c4f878f1612b422b87bd11be22e43b28da50bbe08840c1808c8e73237c3c584ad0bee011c12f84e50442176c2ea80f10a9e023222ace27173a3e0422a421391ae084c371873e8e671ccc45887389f0b15dc3654f1b8a52202a22ac4551e353df641089269ecb13fc30b4f1b9c4e31fe51c8b9c98a709fc1d747bd87623dc422b445597b21ef455985f7008e046c0cf845518fe2f847b28e27173a2bc45948c5317c6236c4a386991e360dcc1788b87079e116222ac5f7008e046c7138b9d0e762bc422a84531efa1e4c12f8261039208d41688373170e3e0e18e83ae9efb2acc2fb80470232046c0b18453033e3dbc7138b9d15e22ca47be896106e62e1c18e8c671182032c1d781411b0e072c1508ca3004201b449184a5091214bc26f4f7d8236067c08c8e27173a236c1b98b8718ce032c7be85d88f7b389c5ce87bd1f033da47bb4f79891a1cba7b4c1fd118a361a4ccc2df0416097a3dece27173a28e43de8bd913322f8c55980f1008e31fc5f08c531ecb2f7c17e879308b2098412f83cf07a207241034c7f808e17dc5788b2915660f5422c845b05e20bdc0d2808d00da12a42b584df09123784299892098a7389c5ce8ab115de23ac3ea8f6517ae0dcc0d58b87079e116a3dece27173a1ef451c4a418cd217523decbd913322f8c7138b9d0dae235c39d8af1156617dc02380ed18a62f7c17e879304c2097c0ee820b0392008411a84a505a20b6427184e508fe0fcc23a88810e121ef451b8bdd15062084520873e98a703b402380f11c4e2e745ec899917c62ac45778b29156631fc45788b70ba23da45f083d512ba0ebc1d88bd718a63d943e287c712462f740b08277194605027b2c81711ae27f4494892711d20d543528f6498a72bc45948ab311e623d45ee8bd504ee328c62986169ed32f8c40b88590dae389c5ce88d70e762bc45588aef11fe23ac3ea896113fa06ac66283551af23d3417884511ed20ebc0e8823498ff2f644cc8be31c4e2e7463f8be11ef23dee4608f769ef303b45ec8e27173a321c7bc4f75894a17527a5c0ed0bee2bc45948ab31e963dd27bcc0ed0bee235c5788b2915663dd47bc8f4a990f2bc455988f317ba321c7bc88ba98ff2f8c2fb88d715e22ca455988eb0faa3dd24ccc8db1c4e2e745788b29133225144a386991e360b3c22c83cf1eed26667138b9d133228e61bd8b54933325545ef88db1c4e2e7446b873b15e22ca407885f701da3dec474837314722e1c45983cf18ce3df4773894b0952266463f4f7d8d223df40d281409eff1a444a54a3992aa2f7c4a88be10faa255c5eb86d714721c1c0ee8d871eed3c0e16f820b04ad28e63ea88db147228ec53b8a6d14b229e443086a906e624045c3831d1e053df67138b9d15e22ca434c808d05e235e2781caf1156623b47814f7b91b62bc45948ab31022204c4a58bdd0d32321c046827d1af63de618e8f7786e62e1a4fec8170dae2a1c5448f7314da297c4f98a3b148a297453787051ad221844fe84650a7a12827bac8170dae03c402380ed1eea249c33485d5093e12a42528d69011a008410c8f689eeb205c36b8a87151229b452f8a3b148a)) (q (ReplayFast.packedGroup 6 0x270646089c09daf0c947a14a7591c229d270ac8e11c2934ce18e8d329ceb238476b4df3929a39d26f7c6f51be5333e4ae8dee998f010c6674c638de2331a0cdc0930335031e01380c68ad323dc63142e9812a0ba20f4c02903d107ae01481ea842f00e410b44a180761282243c02b090d121601584848acf025c2b34045812e15a2012c0250089031601380c49ee323ac6304f6d91d63312661c8ed19853d561508f9c9af302746bc4ee5918a3b92767c8dd1d9d37860198de0816700fc0594cef91be33ba2bfc09f0afd037601780dc81c300bc07040df805e037a071c02f01c50c0604e830085ff027417f4305813a0c12183c09d060d06b604d81ac8367026c0d94049807a01220dac09b036933561468cd4835f026c0d74c7b808631ea07ec03f01f908ce0208232845b010411640e5805e0392181c09d0605082601882088363026c0d84231808208c211ac041046908be020822e893b00cc24e42078062081a101c031040508160188204840300c41004f1181363dc26dbc02f1f3d367e2928f1087e700cc1f94d79853e0c0a53ac3231c291ce637587ef0e61145e0b68667086f01ac1fc429792b61ce210ac297042a237c5ed4215886e08542098b9d15e22ca420a8417011a29d46db85169993011c08d4a75886e08542098b9d15e22ca420a8417011a257c28bca7517ad085628b843708262e745948ab3042a367a507c815150e3c3a10ac29711be2f7c5ed8c2d0429145e14b88df0a2d27f628286168a2f27f45eb895d17c22f6c507851717b127f614b88df086e106434f896117be104c5ce8bdb185a283c5ec89fd1eed28ee28287c093fb2bc45948437082a105c04684a90dae10645f188170892112c14b88b7115e104c5ce88d507f62ac45778ab31b0e0d240ee81f91992331454389fd14da1f1451d8d7912461c24474825302d611fc2f0806d1b9715ac26f4cc996522acc47988f517ba2f542828ca314731a3c30b473987aa35242304297886e2bc45948415082e023439c8a39052e0bf466487891b953ac625a8768852f2f7c39c843708262e745948ab3052e367e5f08f7707aa3da44608d9f123a247c6c38f410a6a07e40364d9f863a23046cf4297947210dc2098b9d08322f8c5788b29082a105c04683fb087e0e3414b8fea95033ac44944a3994721ce45408bd71b6f10dc2098b9d1eaa0dec5c38b55079e36da7a7c1a908c13d2e3f3891c9c4f14143dc4a8194722f6c21b8413173a2bc45948415082e023453ace271fd5297e0d2846094bb15742a78894948b223c2a8889694732f6c5ef8c2d086e10645f188170e72104c5ce88d507f608545f083d5141e2f6436b8f7b1f46247448f8a3914da28ec38381dd1eaa3db251ccb291566296c54388631e1e0b7c5ee846102ce31ba507c43708263e0210ac43708322f8c40b8413173a0fec21f8237164e2ac44758cc515022a1c5428a6d14ee28ec5228a75042a3faa14bc7d511d61de45938ab109561e2c51c8cc5150e2a145448a6d14ee297c51d8a7514ba240414b851910c11ce621b8a0f0896104c39c49f78a0a1bc442087b8852f1f54480890302ae218c14b80591322263c52a8a6b13d227dc1e683351e9d283e21b8413173a3fac21b8bdb15e22ca420a8417011a283c4af8bd71c4f1e4c2b98e4d0bc217a42548b5519d7011c2724a0f97b610dc20c8be317be205c2258413173a23545788b29082a105c04683fb0a2e2f847bd8a0f1af229b45438f0f198a24bc6758bdd11ea19a45ea85f7095234a42ef80b101f935e63b78a451e9a082c1bd8f9104bd33ae4978669190f12a42ea4a0f97b610dc20c8be30ede104c5ce88d518e210dc2098b9d1eee2f6c3b78437089a11242098b9d08322f8c46a831d1b0e0d24129837b16aa046c0658c871e95145e21b841917c62f7c40b86d70ede104c5ce88d515e22ca420a8417011a14e41fd8b27156223fc47587d512c2331454088611ee61a7c5438a8513ee29b453b8a6b147629d45078705120214742b3421591d6205c46a876d1e9a1b5c3ea8cd91ad2085438289030532145a528ca5f14a110de7f384368f7b12b43de4455917a33aa21bcb2908aa1dac7f68d7915e22acc22c845b05fa0bc417b8bdf0ef22f6421b81a9034601b404684970aee12ac3dec5f309b910de5948af10f7a3fb46bc845b08b20bc471384550ed60bf45ef877917b20bdc7c388df086d3e1e5948ab3117a247448f89f91002059c32f443795e22ca455984369c4f212446c808d0306251a6bcce27173a3e1c22984511af13e1e7ed895f16522bc47f687bd19920bf422b819f02fe3e1a64bc5f30ba910de7de8c9711660ec41d78fb910a60a0c10e84369f731ea4420827f0e6602342468fb8992f1ba464b8fd90fe21ea43f788411fea0eca7edc45517be1de45ec8e271f033e045ce4fd98dd2325c7f88dda9f7b1ba40f882431f7a1d927c5c0470239325e3978731192e125c0fd806c9b4b237c6d247bd88aa1dac3de82fd1fb11ef67c583d116522acc1e9806d0f7a11543b58fb11fb32f7c7ec877917b21ba46adc8df1ab53e2e3de84550ed62bc45948ab31fe60bf417882f717be3f647c583b1075e1de45ec86e91fb63f7414188af043a07c43b18ddb0956125c7fac08d025a01b27f9c7bd08b13fc624b880a8f7b1ef417e8bdf08aa1de45ec8ff30dd2) (q (ReplayFast.packedGroup 6 0x369c835cb7f20cb0e045cb505f8be216da6d3cda720ab2dcc1c08b8a9b4f369c828cb951c170e045be4da7a086369c5b38aa31636417c5c88e0b171e1ddc41086df124e363454385e91d2a2d3439e849f20563a9e4718ea69c17230c3c18e0b0bc217a45a6849919de12b42de810709c5382e8288b669b4f41946d38e0a9d0f200c48e4e0b9186382c2f08f1f093233b42db8f3910061ccc156891c9c1723a43bb8e0b0ee640b454f8d1f16f5369e8329055150e3a546d388c30bc23c7c3b585e90f1a40ac81683811d0e2d2c5bd88e3209203cc40b8b790bb61b7c6a950558e76230c821878d20a9419683290470dd241a67408cef1ab615740c6869ca0cf1cd439782af040141963c19046a0c703cc1b3505f91861fb482f8f39123541861078e48a0bf200c46186eb123a0ab415187370f761f0424985571bd54176502898aa0ab24ac49383ff20aa39a44108c0aa0b722f437587ed0f72246c48e8cc102da197a82cc6df104227c482bca85124d415682a881718222f3c5a08ac72091415655f8b39179641246045051a05a41445c990538efe3632828caa31636347a2e0c0d70b81413e2048407131940ee188903aa09b0494642504b812e024c3585049a082196c32c8c6f1a0a2472596cb2d0032005400b8a1ea08f0e045bb5045890e00344fd44eb93a6326c275879ea08723dc47e8bf0a083246c48f83e918dd40fe192822ea07b3ef481dc9f1150940e6660847d0a6614c448d503792f626d281ac59b14322882819c623153e2c5c4668927102223a43b5877916f640cc5188a19115a1bfc2cc50338d561ab42b08193111a116c1f48d6ea0631df474d502da05a40be1c2837f16cd40b65b68381170940ae815837907022e02815cb6706e62da27ecc8f711ea2eca7a2cf451fb140a613887bea04f16f423885daa04b1a6434d8018a047153c2ac84e4a0433fdc23c85daa03f09fc6bd501d8aca158c4c644cb89961344448501b94e20ddc5375019918e036c1f18348a02f405c5b48389169d405e1bd8379169540565d387cd1745404e47488cd11a22eb2808c1890281403e03f807b0d394036603877d16fd402e0c181aea0130b5416c81daa00f089c3b4500584fe3f3c3dd50039f9e1ee2800c08b0aaa3ffe3e18ae905013ff63c3875e9ff723c44768bba9ff315642aa847c9fef010c01f85da9feb23bc4768bea9c931b7c4698e489fe70ffc2028b9a9e8b24ac7de8f449fab3f547f8cc150f9a301a7f6cfbd175239a45d34feb90261e727f3c189027d3f5660a8fd5180d3f7671b8b349fb73c4c3e687049fb32ebc6ca8b989fab1b643824f559eaa30443e68c029e4f00c47934fbd91aa10144954fb9806200bc1a54fa38df23e7e18f88ba9f3b23c44758bc09f231bdc45d4f87892a137a7c0c48b09bd3dee379875e995732ac5fb4f77863e22ec0e783469ee70d241a7831f04053d563e487d518013b5e0078011065937b65f985e916b535e637b86f900412b866b48ae11af224026f2c5bd02d616da57bc6b50c8a2bda6f1c0f906cd35e648183bd171618945c44d6991de23c45d94d4586020aac14f87ba9a7b036408b4b0f943e18945354af3918e006c1908af296170cb401f804106c52c1e034813e960700c4017834e95ff010c020876895f71ee4574880e95cb072c5724af78c1e1924574806c95e7034c578c34b06920ab41014ae195c22ecc477890095db141c23e4ae98f720a943e14ae585420802570cbb50c4a2eca56ec1e319b12b663798de495ab25746f64ad38de6378a564c76d1ad12ad64698d4480432b1c0104a77956629da538caaf14e129be5538a6e94db2b245364a6b956e29aa534cacd14d1299e5618a6694cb2a8c5324a639536298a52acabf14a928d655d8a3494532a7c5144a239556288a50fcab5143d2a464708ed6951b104c69e408d952e023250eca971439284e54a8a12807b00b401e49ef804627ba541c0311ea901261648d78806b00b40244025812200d4012408d9522023200cc0190119005e00b808c802b00540464021960e008253bcaf1004129c6576802094df2b940104a6d96160082535caf7004129a6587802094cf2c0c0104a6595c20082531cad90041295657f8020946b2bec0104a2995ba0082511cae90041287e5798020943b2b540104a1395a60082041c0830041020604080208087010c01040418082008201ec03d004127be5468020810b0214010403f807e008202cc9ef00b100364f7800c93a327bc4e849bd93de26f24c4c9ef131101e6514807892f328a44bc499194aa26424bdca5512f525d652a897492e729ac4b949b994d626e24d2ca6b1349281e5388a06938b29c44e249c394de270a456ca6d115927c653b8a6493cf29dc50f49e594ee27924ceca831339274e5418a1c936327c44f34159946a05624cfca35144522b653388ac933b298c456499594d222b22c5ca130b150c664e9831882b326c40ac4079933e01e24c8c99d00f101664ca8058931f263c02c497b93220162006c97b001925e64bc800c92eb25d4006497392e60032666c6f9199913ae47d84ea86b31db41ac4d938dae364a6f2c0191bc9378e00c8de29a93026c6a44e19816a3862745c0191d1537a60218de89bb3256c6ec440d91aa10327a6c6eb1fa935a64698d689bbf02746ef4d458dbe35127a1c76d1e99) (ReplayFast.packedGroup 6 0x112705c8f712560fec5a58a9f21b5170684185410b82382c1c1838116de2d2c816902b12b62dec76c90b08c4f189c88745c19c1644241c191150a820e341c08a9f223221644b385c116ee1dcc81588e90bc241bc47180f320aa36f420e85590d3917062e0907aa2332dec88bc95b205941ee815907b11d1170654f8b17117e1dac3bc8b750bfa12643748ddb0e5e0abc48788010b8201b288ac38116954426705838d07060e045a5902b0c8e22fc2f885bb019a035c2db8f0521921a3c47180f30bb611c48848042a2270c94888c6f91175443e0908608a21b062405b510b8312187282ac5f120a926d60cd8991136944267f383250c3a22ec37c8d9ea20f08ac3b45105a0de2d72881c22506c944060ae80ad01b943f65cd895b175143ce8648ba8a1db1e0c6ad4ae187022dc2515c8bd0fda248a2a0c38d14563e742a08b9721e62e2c5c4862521da2e1c5b3838d21fa2a1468e8ae11a561f145c290ef11d217a481590ff91c62d3485090c901e6339c20d841d0ab240c287ecb8b171219b41c68fbd17020e2449583fb21422d3287dc3bf12060a4c1cb50f98812101c62750378d5a1aac0cd851b206d2b763f08adca1e715048768b8716ce43cc87bc389169943ce5b3838d070a2e14879902aa1eb106c81850f3a142432420d841d0d1e40c2878c92b080e102448289010d56369c1df851b1319428655190a0a1df1dac3be8777171a2e3c4618d74a1db2e2c5b3902b0bc60e245a688e90eee42bc5c750319636005400c801714c915068399031071a28ac7ce88ff07022dcc5b8862521ca3adc1fd8409080a101c1ff8a7314fa2da467e8a3316da2dcc5b8866d15b62a7c58a8383169615042f0905591c603cc1b18367064a0c9c82a8b0a9f6718c47d94d758dd235d2875c4991bb543a60b3811ca1bb230c86e50e781e6238c1b350e58c4a19b475b8d97125540c68189072944b1b5c3b887088c7718ec4bd8a24a1bb12642de5031a06228ac1c68f9d21ba0e045b790d51256438e5428d1d1d6e18845b78a9f162e40b481583831696432486c86930d1e106c870c019002a437e00b8a28a1ab40ac1c190d5169543768188381080a2da454f8b6f07f60e341c190a11695436e31090d98be2434286bc78d0e61435633490c8a143238c0798dbd21420d9a869c2fb112d434647180f306ce36f41b188b3064a0c9c2db84710081433e4da819aa19b1e6413650cb89321cca864c8e320e142b60798118a13f1784614c8c31851162e003800b0b1540c68398a2b071a3e7481890830c623adc5398cfd125642061c090ad205516162c280bf0b3540c61c68a2b1f3a40c2819ca47132940c61ff8407080a10241fd88ff071a0e045b98b1515b62da45b686310bc63adc5398a7d19fa28cc1c18b4b2156150635689270d56064c2a0845b08be265c15489b307ee05240cd4da78ce2427a515c38d1b4e28ac5b38aa316362e548188b87210222fc323891b123e40cc79f50c78db22e42862cb93102e2e3a861cb91102a2e4a85fc91f123a200c6515031972a2e2c5b39031217d43063c38d5aa17f2c6c5518b8d13f240b285ec4ad0ed1422636e86db12dd28ae84490828cf325f45158678a1772fe440a8bf6a113422470545838b0616144b750b98dd61cc2859c1d10501422684490b31b4d425e84b8c6f1ba542de5e983fd175942d6192832714d142ce1c08b17153e178c815902d070627e45a58b751c9a42c65bb90af91c203cc85250ad87062d2c855c6692153238c07990a78bee1762852c5f7095a176a851c229096a423a850c325064e1294585506f91c641ba84fcd510d55427640b8bcaa137300c40a8c00a1332f3440a8bcea12f19346ea50958b061b9445650938df209d43dd50899b4e4224705509183061172847c019002a0102846c79f0a2a1e92845c6e90f021cc2844d08921151f5e3eb856510c1422e1c08b6ea1130e0445f8647123e246c782838d162e3cfc816903387d2341466085330c3a40cc2df4f3f923e246c79f8618a10f31bc48e50858aaa367a819c0ad1fcd369e6d39033170e2d9c5c58b9520622e3445e8e9b0ed61ddc3bf902b171e2e4c37484ad0fee3994398891d055a0802819d03321070e045b9507f902a15a283acbf5102e2fe2819d0731b4e410c1c09032a0b70c9c45d50558bb6176425984af0d3a021c11750498b0616144b55033861a2df45b78b710b02188c3369049124e20448198b7520b62de482c8e6916ee2dec37487811ab540ce336892b07fe2db41fd85e30b0240ca824c5e3150e2a2c50c8a330b360e0c35680b920562d2c0c985f701e6045a709c5e51c25369e82a8da7208641ac83a8b67171a2a8c58d8b95171222fc83f8b91209242061c28b84a0ff19b45b386d90efa23a481583890bc2238c5a680f30bb633bc24f8b8f10423be4729507d8b1225ca83ac38120e941e645f9048a0eb41d45be8b17153e2de445f9049205941d68358da720860e045ba8b1716e241e43b5876f16ee17bc7408cef20d2063437986f50d3a41d451450798db241e45bb902b1b1a41ee2f48b4b01e633ba83cc66d1042249c6c68a870bc217a474a8b4b0e7a127c8158c4591c6311283bcb3715fa263283ad02301da00d2839c38116fd369e6d39054a0e317c4837c0f30bb1369e6d3906b0cda2dc41c08b88a0db1b942c389f09b4f))))) (q (q (q (ReplayFast.packedGroup 6 0x27c21acc8eb0faa1b5c3b688d3102e21e44948e890d461cf46c9835914863a54015851d1a96347452d8cd9120644fc43181570532264c22089cf047e0ba2351c81711a623ac43c89270eda1b5c3ea85450d46296c52c89a91a3a1c144808465221614744fa84850b2e23a2351c8eb102e234c43c89270a8a00ec4948e8902f61db436b87d5227e21844cb897d1416280c8ae8705127e29ec48085190d46159a8aec545139b11942504879902e1db436b88eb0faa2a1c5428a8913523a5468e8d8b19b21c1467a8f4310f22404481913f10c60a640dc851d0572055c4b88993139a26ec1748f7103d13a2640b876d0faa0b0c15d8f431d12218a8adcde90ba9456646d86991092252a8abc9571f8545560c280fc9a5b16ec2de816d1a59335e80c8cd6a2a71e448a8c04709c5322e36f8c8a9fff22e47ff514f892a44728a6c017003200fa8a5c6751afd450641687609b7715d46dd513188fe16da895c57b0da542c60d5811ca0e316043044ea381560372639c2fb1125286e45f912a8bd719f489841c78a8231cc1c08b7b0bd642c40e38669229640aa0e3c1c711ee24ac5428d1d1d6e18ac5b8902b0706286c5a549d783760a3c13641c796de2a7458a88f70d3e071c49589290cd2205c5bb902b070623848388b4a838f0ef41868a87150a275c68e89e51d6e240c751839707321f6c3ea814f12f6264c31d89a71376181445681c703d60cdc1c191408bd717ac8588669080a2da48a5c38320de2d2a8a4c77916e917ae2f590b1870617fc5a545eb880a2da45bd88f707062d2c2f5914914e633f44938817216145265a5840516d23adc3158b71143719f483741bf837e07aa2f5cb7b0706101c2048adb162a23dc34f8b6f229229cc67e89271cd2205c40e8b7916ee25f450d914b16ea1de42f588e8a2972a7c58b88c3185235d4329864f0fe201b28a4cb6f07062d2c2028b6907f62a7c75b862121a1451e22d82cb05520c0253fca7313a6181a4d8c9b114fd45060928121018d44ce0d586cca24318f42dd50ff8cae247a819c9271cd2205c6044c73a05a0e045be854112ba2dec56d8a9f162e2c5447b830d0d3e0e3487f86690be6333c8988b710cea19dc8908b750ef245045b78581206644b48998b79102a1b643e389f1133a29645428a3710c244ec3e78c72a067127c256903316ed45064ae8a9f162e23dc32890790d921b345bc8561035620543e38eb322822da2890c5f3199e2a7c58b8ad4a1ff2dec47b830d0a8243fc5b7912116ea1de4815914716f239a436c8a87150a27c44d48e330b2223a28a3d0ff16de17cc4ae9147124e2a141c18b4b035644945b8858113e21b5c8585041a082195c899514791c617cc4ae8a9f162e204440b8b77095a1bc43b4822b04524514667912d226545163448685211d44862f9895d16f62a7c58b912113f22de45b88e690b022a1c82c88ad16ee1b5487684ad11be1e0c3b282d910a61a146678ad4a1ff257454f8b17117e194487f911d20f22dd423f8b79228738cc6bb8e68a283238c2f68ccf226e176407c80dca27f025c04a8866a27b026c04f808f0d9d44ee47b84072273207c4944d239002348a897c8bd22421bac3f6803100661cda35ad12f0136027c35a86d2a26f22fc32885baa26b06ac2fa8e84a0671b5c8198ac8a263333c32091250c3244c479f5133a082421c1f38f36a263068c457813f01623532897c09b013e1b42896c8af0ba944ae328891ea2531b7c4f851258c8219f4366512188aa0fa456a51038f8e1c12876c6e921d943fe2f98651185143be2fc863d1851317e2f98c5ea14318d41e08904a06f0c948814ea3877e2b663ee890290f33d0c3ea8ea319b1150689288ff22422e5c2a0896512c221e4334838d21422b64815487990f223dc1c6892b150a2a2c68e8a33206e42865c58b671d3640ac1c490ff170d40de21f8b1915422e2c5b38777171e44a44368839106e43bc8188b8702e218c42f1890512020e241df83c1206d21e65b3838d07f610145c088790cd2428456cc8e316362d9c3b58777171e12b456c8e650bbe03e45324879880a2e041fd8b67071a21e4850c8e907122d345c585e321422e1a7ccc49911861cba43cc3fb11ee2e2c5b39129102221b443c892721de2a145458b871a3a28cc31885e3120a1ab41dc8f98a2532d9c3bb8b8f0efa2e34374876b1ab543d620e90f4a24b44845c58b95224a2e1c5b38541205a256c5c9877f1d35449e371820d0e7d44968908b67071a40b4815838921fd448e45f911e9aeb1e0c6ba51218b8241ca88fc499223b17bc2db511b8dae303a88cc5f10b75445645f86470b7543360e390cc85c70b8c3ee8862a03b025c80e510f84163d0a885c9ff094144263dc90e3921e185a86dc3ff125543562a6857ea1073f9c30e5081a1922d8a83dc5530a15415688586169c171f9439745c1a10615042e088ff12c221644b2843f07020e0c58a8adb1c162dbc31885e31d6e29cc53e8cfd1466420486d4e0b87060e045a58a9f205615042e088ff12c2259421f88f7071a382c5b890e507f64152705c58d0702438c1c090d507062d2c56d8a9f162e2c54815885911ee24ac49383fb1022382c75b8a7d1466436c473907b11c603cc86490d916ee0d9c324860f104222e48018b78a1b723dc49584070812369c35586ad132e26cc505819b00aa) (ReplayFast.packedGroup 6 0x2b0e1b98a649147228c16782d9154e00b4018837904ae2a7a451caa7011a20ec2ad85511092211445180130022003c52a806300ca2b0c40588bd1f41468e1ea83aea2b7008c017803107ca0d327d0c02306e634667dc8aa2958700cc01887330ed6235c019802d152f31c426f48a3811a211456180130022003c41d802115761f1c4248a550eda01940318809154e0a0c11a85570aba204454b88a323462a9c0098011001e251c457915b1a3223b447d8a6d1f42288a8adc02300260044007915aa347204401180130022003c4a88a6d11da34648adc3110616288c5518b0f879e0eba451c02d002600440078031114630744ab895114da2c3c480837914f62a7c6c591a2961f004c008800f0c42185c5874c1d91b6251a54bc08d108a20ec03280631092004c0088abb158608d40078a550042155c2ad855d10222a9c54b8061083224e449e8aab183a0c4447d8d19152e004c008800f0c3e287c2c08a7722b6177c2f880fc9a331f1c3b688d70dbe00b401888ad1a32296c54f91a39ece218a68cc8130dbe34628cfc2cf06013efe47b84091f7d461e2c0859aa2fb25446f44faf929e250a76bc95112392abe45b841912ae1a044a340239f5e2adc0088013001e3b5c5388023005e00b48c38a6f06362abc53288e9070645f28c3c0110026003c76b8a71004600bc01688d106f623a48beca9b0bc242c27d7c0130022003c0118faf11d223445578a6e9e0b212c0464d3f92ba247a557c011001e004c18d8a6507022a7c1c18a9b1dae29c446688cf159a2afc69f8223151f03cc1b1435d843e106c1b14023802600440078023004222cc45c876b0ef20d72011c0130022003c0118a8f14da256c5574a8f80462a3c55b895f155f2abc76bc0130022003c1bf8377230d2a3e47f8f051dae008c34f89651f5e2a3c4744faf8026004400788b3006600bc2f085e31f5d3c160118955155e3c141bb8aa69f5f16f453b4f2784fa1eea782c02312aa2abc007801100260c6c771c37f14c93b5e45c88cd119e2b3455f8dff906a430254ac8f71dc51c0668e89011a0227c4380859886bb3c9c55d40238022004c007802314ca0d7453b8a95159a0dfc5388a8f119a22cc6388f1e960723ac6ff4a95804622dc5818a951e0a22dc41d869912852c0e017800f002600440118a65116e00b44a28947107a20ec0468183031a044c1c18a6286bb008c45b919f06ba2b345818d3f128a251c41e883b10e23ebc0464d3f8832107c76b4b03a33e0d74566858d234622dc459806100ca396448d917d1a7e107c7678945160620f432f86970119468e1ae8acd233e0044007801300462994031806107020dcc54f8a6f05fa0c8c20f83f708b146860d5845e86bb004c008800f119a467c011835d14c91e6e01680310f352a3e45988b9005a00c43b58f2715761df4547435d80260044007802f005a00c41c0837307062a7c5378a9b05fa098412b876b06ba23a42f08118a33f004c008800f004629948cec37f155d46660c78189076534fe0308065190234fc34a865e9e0b0234791842f1dad34fe3458c80960722dc4a28947107a20ec346808c952b10b42188ed680470c6c8cd919d00260044007831b154e22cc0168031004629dc78f85e120260de43b58a8f953e1e6e17e82608047004c008800f06362a9c468919d159a466418e8aab11ee22cc58183e514da0ee48cf8f05150a34fc7de8cc506122a54547806100ca163401186210cca199c48286010d3e29cc4f18f49072e05e416086788047004c008800f06362a9c468919d159a466418e8aab11ee22cc58183e514da0ee48cf8f05150a34fc7de8cc5061222e454a8a8f0066008c01891a1120a29cc4f18f49072e047c0bc82c10c32313c50f81250b022674844879b1576299c3f28736a34346648ce8acd00260044007831d155623dc4598b0307ca29b418d8aa70772467c7828a85198a204445c806300c20194318862b156e287c30c8617027e022404381a3030e142c140845f0d9e22143dd4f058026004400788f7116634744f289051e92188408f8f050c322acc3158a1ea33f0c7455588f700260044007831b154e22cc58183b90cd2466c1f28a6d1f7a2a1468e89050c423c1455986310c562adc33e8a1ea337466c553519d86362a9c45b919d0d321a6c046883d128a10848cd519d86362a9c45b8947128620f441d808d0846466e1bb8aaea3330c6c553831d155622dc1fd8405159a25144a3883d10761a6c04646db8db61b744b551978166176a8cac8b70d0e456a8c9c8eb102e3d728c8c945231f1a6c34c842101194636017802d2159462e08e811902fe06c28c4c4e321aa139a50bca170d59461e537831b154546162ab861e990b120c2408c84a3072674539518190823ffa8bfc5550c3945f6008800f07ca0f5419643c58fc20f14484517b8bda16ea8bcc7f10fde01b28bbc06900ce20328bac3eb07da01b266dc91d12360fac1f68cda9b43247448d873102da36828b9c3b105460eda8b8c17d0d950af615e81c104d545be56883b505a63f1a8b6c8c503fa1cc28b5c6d522621c128b4cd4b14b1459e0c181aca2cb10a41d751638a2212128b0c8b31f41457e0fe87f10fde0d1c1a5816900d945761d68bb49da72cc400b801514d53a2630c861f02da149c036487984163b4a351c3c90fc2240a220c6dd061e)) (q (ReplayFast.packedGroup 6 0xebc8dfc2a1194525b618e8ab312da205453351bb801e46ec8c688c107ca020c50e89c1123a2acc1558535060201b4404816b03fa0d3a8decf6b146946ee46083e5123e003c1f28461118228748dd9087231a020448e8d230a6a20241578347069e22dc8de810f1fed46f60d7865101bd46ee1f2846111820f940b3891ea36f058c22e51b182ce06ba8c6c8c1143a256c1f2918d05fa0bec48e800f118235bc3fb8f7302d6247a8c6c00f12b623041f28d4908c13dae0108a67102a23343e286fd0db220147b5800f14ce23cc40a8cc507f62334020803f06c629bc202840106e6288c5388a65063a0f544b64f6b801e1de4021803d150e2a244d48d8b0e0a23a4430847f0bc23daa7b3c00f231a2acc53388f3119a24940408043010600f40428a1d11720c2445b831d0636288c53784051ece348c6b7813f236e28d401088530a5214bc36c881515fe18747878a55143e2a1c4568e4d0b0217847c38a769ecf003c460918d07da247c18e8a23063629bc20288b7117223344928ab314ce1f140208083007a02148d8802110a63d0440a8aff1e1e2954544877306f2362c514886303fa3d9a8d8c95b236146360078ab314ce23cc46689250082010c04180850a6a463445c8309116e0c6c53791b70cb6195c3268a7714d6287c2c0866d20b229543b4876510d6214a8dbc00f008200f450e806d055e0aac1bc82571451463600789190a6a230450e918d00da0abc1a3518d923246da559c00f231a1fb450e8c6f07da1f9c01088c11566003c8c68a1d18de46e61f691b7918246d60b583489567247c5598a71070e0d2406a8a629567254455951b38de223643b4518d801e287463783ed0fce00843f688c1063629bc468918d123e46cc55991b0a3670c6c537895123630ddc538518d801e1fb451a87e700421de450e8c6f0fea196c79b904194ee3a6c5354ab394d228744608aa3146a1de400788cd14d623a455985e1116e3fda7e3c8df0ed12ace74d901914ed2a8e0078aa292db003c0418a671f8e25b47874aa392ba410254dc41314e901860078041007e0c24185830d14de288c46e8edc805f107c1b1402d81f60d9a008c41f22ad003e8c68aa3001e1784030802f005a004455985e71535463600785e100c200bc0168383153742b454d4acd8de2210c7934abf907e251255dc86f0d9d2a7e07d836c80c70d6401040338346117a018c45b08ae22244b0402388522512009c94d128d0046011802f0062231c1a5400f80662aec0308063005a00c47268abf2362003c54f822304ae0974166876b0f120c0c56688e8801f46c40198abb00c2004c008800f0efa0e144748a71119a46328d8c06100662aec7268abf11c2008c0098011001e38541b38a29071246c2566c0610046233c4668abf159a228e20f8e148067018401180130022003c45188af118a2994019838306ce46c60798a9a92e71b843718972a33b185c717c55d0f7105ce4228695129502360b98175125500ce45188af1162018401988cf119a2afc566842f0862023471784b50d322aae3b4835f0bbd00ce0098011001e228c4628a65006646723cdc2cd060500ce018803323621ccc3e283fb0026004400788a3117a29b43cd8021118a2994030802d083e104c5668aab1f3a0ef40e3890314e6097467e8223198a205c52a51b18026004400788a30f3623145328061236229c420f8413159a2aac3c881c6a363004c008800f1146231477151af929621cc4a3479b8026004400788a3118a29941bf838114e21e6c54f519b81e634c27dcc0f30bea353268cc2d7045d228e0098011001e228c68c8a289e3f23c44814ddd92aa466a68cc02307023462451c0130022003c4518a55119e3ee45388f1f0f3600846ee88e88f371e3c3cd519b883e25128c6c41f15993c7e03080130022003c2f0918d1e3d3ee6008800f00263ee47714f1f94c6179c78f48a3806600c4451512991da44a2030c06123353c7e78f8a76a35b18ac4778904a3571604315859aa35310ac1d751a7905e25a28c7c8af0bb1456e13e83b69f43173c26f4f05937207aa717c8491e092b6616d843a958f09f421583b6958720547874ab78faa2422030c061004600bc01891a715460f3c1a24825904a265a093c0a1024d0f261e48ad8954f19b447a892b0c120fec08f83b093d312ac270406592b636d2030caa700c2004c008800f14da019456148a38f0a376a032c8c122b501860308aa706f62a6c2ff80648c6f18dc4804065805e00b48584061954e004c008800f156e2b0c47f8aa71f72231c55985e31c5e2b1c4628abb00c2404c3b5877d0f362a7a030c8a3231e003c008801313d2228c0328aa71f4222bc4a2895712aa00843488060a023119c2784e2f91a246a40098011001e46aa030c8d1156e003c008801300c2404471791a923572b0c011802f00620d128d4c06300c20fdc46388c515662aec8c8c7791d3538be0098011001e319c56149e980ca228c4a888db2321228e0328aa70022003c0098ac3004600bc0188fb9115e252c4a184490689019655388a30846469c8ab88d1156e2a8c211808900260044032800f11b61a6c4a38955004215fc7178fb9118e3a6c55943cd92f627a41e64fb980463ee28d3c373154d38be019802d0ed61dcc7178abe9bbb1dac01980310ef21dcc6ee51a58be61b327d0cfa1154d) (ReplayFast.packedGroup 6 0x3c3603e807b00fe1a443438b2d0c4a2cc2778c6f70df2287445c807d00f601fc480890911de23c41dc8b2d164204f4786861c9caf178433488b100fa01ec03f911d0d221a1c2fb8b29165a2cc4589863111de395c59a87d5120229e453e8a19146646ac74cc1010d59395e3748ef098eb01f403d807f00be11fc3488687165a2cc4477862518ea2d0474c85e10bde2ca491985810dd6395c59e4e998c4a23bc23f86d51d3a37f459a86e90e2233b474c4dfd8faa37f263ac687166201ec03e807f0d222cb431288ef08ea11fc45a88b100be48e43b58711166a48cc2f784bb0f0e16ec2ed80ab143a1be459e87cd18ea3f6a91dc9530d6948e604f809d112224dc44b4e578f92395a91bc62b120148d642b8890a463027c04c84df09ce1d1c59c922f2462234c5238a89245948ce23a849ca463027c04c84e709be1d1c24f8ac9167148b67858e69124e2cf447b922d164148be45a809f013601f403d807f00be19a43658b310baa17643368e0d08f22cb428586190df202c450e522d8de22ce446986f90dee287445c807d00f601fc493892f11ea0fec596813d1d921872915c13d0c3948a6343913c9c4b017437a86e90de201f4141808f166a2cf462e88b10772017c9148b45123e248c404895b1c4948a645c88b10daa0ee403e807b00fe23b43e683c3077a2c9459083af076a04f41fd8419082602b45968b49163e23541859229150e2a144568d1d0b022404594862522f62cc2914c92b125219a43368f0b16622d044af913ca44f027404c8df6863325d418c4767916a1d9a912c8e11175488e46380d90b7548864ae895f168a0d645a0521f8fde12443dc855b08f94876209921d02ba319a90ec349118a019c2098349068a22bc1b283af076207440ad82030486115a90dc2fd111d0d3e3c2834ea4330fa46374f8387b63e0a55fc8d9157d485e3e3879ca42b2e645e090611775484e1b48d1906cd48464698f0ea41f007406f520d84fe1f02902c34b068e05a4902520b863a0d1c904c3d707b201b2903c8c5063e1bbc1a583470e621cd40b48533240b0ac403652038ef2404a64fc6f90f4e0abc64f8d7aa4030ca41958a6ea3ff22d43dd5139876a18543e042bb857644e28fec8b707620edc0b682a300d947ee1d783b507f6047c4989071133f267c54551f98dde1cda8fbc843108e2e941ac8baca3eb14d40b6806ca0fb161c83e51f3863a473a8f8c15b027d47be63783ed123d47b62df872b069947ae2be85f90d9147a63c491e784421d828f2cd3d0236011c2a051e3894e1d928f0c9511ac247748ec869b23bf108c4a351dd92a2212c8edc421128913ae47c84eaa3b32c7c00b8015003229ba8ebc6ed0dde29ba8eac95b23a70bf444b51d186421bc445b831f15fe0c6c18e8fff0a5211cc23b875f0ed208b4772834f8f12203a1a2c34f11660d128e7c0d9118e0d228e6c57d12be1b4a386c02b00521c328e5c05914a61f8a8bfd17f0c3147265898017003200545314e0390262e4266dcdf31c05003e0078cda99af003c66b4e89801e3a228bac00f22e945160079144a29b003c8a64d23801e348a8bcc00f22f1421e0079086a0f3003c83c45eb801e17aa8afc00f22bd36860078da09a5b003c6964f3f801e3cfa85fc00f217d434600790d0a1b3003c86c5097801e425a6e9c00f1ba5428e00790a2a11f003c8475005801e401280fc00f203d020e0078082a007003c8014af7801e2bda040c00f010100fe007803e9617003c5854085801e0212020c00f00813fde0078ff68087003c0214aff801e2bfa810c00f204135260078d48852f003c14b4f39801e3ce2403c00f100d3cde0078f369af7003c6bd49f9801e27e27e7c00f1f9d3cbe0078f2e9bf7003c6fd4de7801e379a6b7c00f1add347e0078d1e9baf003c6eb4ad5801e2b52682c00f1a0937660078dd89947003c6514c3b801e30ea668c00f19a101b6007806c9933003c64c4c6f801e31ba652c00f1949471e0b6816107654716294850aa38717f406e51c18bfa04528dfc5250a113dae00788b711720104021876b0ee63daa8ddc15f027d463600788b7007e010c6734f679282177a646c7d519b1287e3bf8779145207f451a496d801e010401f896d0636238c1b4496d801e46ec4a88a69119a2574535918d004223041f28081007e010c041808514de25b421e8a1f12463d9c8df869d191a29ac8e083491176237c007803f0086295476c85d70b4e29da8e0c00f007e010c45b85dea37b05ac32f85b10b4e137a8c3c2a105013d9e8c691bb12a225745378a6911820f944668a6b00420d1c1a788b9116e003c02080431ece29dc74d8ed90ed63dae3b28a549ecf03641bd8a62943f46ec4a88a6911820f947b38347001e46ec4a88a69231a23041f28083143a2acc7b382af06923dac51a81fd1a460c040b1845692db003c8dd895114d223344ae8a6b231a008446083e5143a0c746c3834912da2a1c50c8a1f12462acc8b7815d1a4646f250fc00f01720c740408a1d0c4205ac8df8a1f02820ed41508f3914ee178c8c351bf801e2874651864703fe29dc8c88a3492db003c18e88cd1182020450e896d124605ac8e08a67237e0fec8e18929102e29543788feea387003c50e88f5143e328c0fc8379145146fe007831d1a660ebc8df8140a383003c50e88151cd23c3c33683fb143e))) (q (q (ReplayFast.packedGroup 6 0x17c04e809900fa017403f8c3f150e3a541bb838506fe2c7c58b8b1b03fa0984725831b068e095c3b58b3910aa24441ed820b216639243dd8b3c987f233402f807d00f601fc734892b125e2cf447b88f510221fb45908b2d0f76190451583a5143b19f430c47b3919a2d043bc8c7112ba2c9438ac3771cf20e1c3d9405f987e37cc59c805f0e2a2874919809f0132139c3a384de987f383c58987151be62ce43788fdd1c3a2d046f98b3918ba30fc5a2809b0132338408980eb163d38766f98b390de21c5459a8fdd0bc2026c04c877911d2234458f80f30225383e6f98b3900be1c5450e92331c62383a6f9c715166a233c3b78c710e2a2cd402f8a1d246630fc5a2808f1be6387459886b50d0e25645a492311681387638a8b350ede233c50e92409c030d2c0558f2e9be71c5459a876f119e2874594808f013e026c3658e9b166133b64ad89c0943b023c458807d00f601fc67684750bde16ec7008df30df2287406680d3162638361c190309c0322c404785ef0b76233c59c8c5d015633ba6f9cb3d0bde1c54676847f166a027c04c8df309ca127c2568b390ede38045a088130f8e364a700c715166a33b42f7809f013213942568b390ede127c23f86d51c02290c6a587051c6a38f2700c715166a1dbc61f8b450daa027c04e8e530e7a2d24408894d112937ce458808f0bde16ec6768475116a12ec67380ab18ba28740e781d51be61e4c58b8381071239fc58d4df38e2a027404c82570f2933b64588715011e16fc59a85b71c6e178471247158e2a2a1c37486eb187e2d1470f8e291682023c70e8b311c1a2d246768e01164933b638a8a87187e2d1437486eb1c3e38a45a08e1d166237cc59c88cf070e2c4c2fb8ced248138363748b39119e017c03f86eb0dda142c59e8e0d1cd1387604786e91672233c3758b3d187e2d1470e894f169239a42f9922e9c3b023c89e92291c3938a604f809d00fa01fc3fb8891112e253442b4e1f8ed61ba459c88cf0e2a2a1c47487110e1e1ba459c88cf187e2d14458809f0136178404785b712362ca43c685e316822cc4365894f1c3b19a49168b488e2b1ba459c88cf0dd62cf436a809f01323a5438a876b0e2223a42f0878d09be2d0424f8efe8e2b3a543748b39119e1bac59e86d5013e027404c8df311d2178427384e50e2a127c39e88111026387a6f9c6e916721bac61f8b45013e027403e807f0ee62d046f987f7246930fe0478c3e98eb04f41da4c3f813e026c63a8e1d0d962cc461f85e30bd22ca458990c91dc130fe70e8e29165231d461f8b351c9a3a4261fc6e91672233c61f88e89c5338a470e8c75116a396c37686ef143a02ac2ec4e5b98ea026c04f8e1d0d962cc4318858d1c5202e402f8b35246639c47208a7911d2226473789009c832864720859a9c5331d404d809f1c3a1b2c59888b911621b5402f85bb1652178c3188e5b16260e0c1c4838716362c5c592834906960f3c1dc81dd03fa2c8459a923311e239c44828e2914f22cf44d48ecd8f9a1c1a737c7cd1c522cf272dc09b1c3a026408e4e1d9c3a17dc589809d01320e0c1c48b1b162e39160fe879104c138762f08b351c4a3872714cb351c4b1bc47664e1d91fe387459a85e1117222c436a8b3d1fba39143e688e90e0e233c49f8b3914f638fc1dc8e251cdd387659a809f013a02643b587790ede1df45a08b39162e396c448875504bd31d602f8c751692233470e85e11c522cd477888e90efa2c5c2f792331c613bc663a8e1d0bc238a47668b349d3b22e445a83669c532d24466809f013a01f403f86e90dd62ce442b88e90ed61dcc5a0923f1121387663a8b49119a19a47148b3d1c3a2cc47788b411e1639a474e87c9150a2a2468e8d8b11d23a8435488609de338a463a809f013a01f403f8ef1166a1ba43c6923f24693bc670e8b311c522cf463a8b49119a23fc458805d00be1bf43e6880d1de245ac63a8b4911d623343348a3719fa24ac74d88e907f62ca42f489eb1626434458f4e1d9c522cf463a8b490cd222c403e807b00fe19f435a8b2d1c3a16dc614847f166a388c77a8b409de3027c04e80990ed61dbc44884e50ea62ce2711c8cd2285387635a8b3d119a2ca43158e1d12be3eb45a04e1d919a2cf459485810c5623ac45c8b25070e2c4c7118c5d1c3a2ce44108927150a34744828d2b077247ec5904e23967a23ac46688ff117222d404d809900fa01ec02e805b00fe006c14180ed022a032c8528db720620fe459c83b51c464162714cc751692027c04d809900be1bc43758b39166a0d645a08e29239a2c94778923309be173c73c4ef19dea1ad2714c6f1167231d45a486eb166a0d645a086f70df2287445a88b1013e0274598900f1c5216dc2dd80ad0156187467387ab0f6212ec4484e298de22ce43758b350ede23349204c7591fe22c402e805f18ea1f1472d8b39119e48e491f8b35101a1dbc714923b16623c347788a79135245ae8b592419d362ca2714cc7511fe396c91c8b39247e38a459a523f813e02643c6871509c2170c273523980ba017c40586eb101d396e02e805f0de21ba44064e578f123a9263acc751cae2d0491c878716721e343b588b1013e02743438b311cb62ca42db85bf0bfa3f74589882f070e224c4aa8b24a47b28340224e579162027c04c8e570b6e2ca427384df0e8e2ce476c86871661) (ReplayFast.packedGroup 6 0x355602d8017002a006452a4b3980b6005c00a801914e12cd66e08b1e9653016c4248cc7162e1d9258fc05b002a006400b8afe962f016c6aa408f802e423a03fcb55117e2d8a03ec791205901ee47188ba80bf0f5448f405b80b62cd402f8b291186023a02fc58d00fe01f403d805f167240c2589c8c3013b12642df40999032442a02fc09900be2c5a04cc05b166a027404c8e4480bf0de41c48b1f00be2c4a047c08f00b6447c59a4e29918a006c0fb8f2e9c431e3c8b64e1b865222ea6d4c8dd064610a41b24d7f863635764718e469aa7238c0798e249a6f006c06e4cdb86363cbc700801b24252d2645e891a8ce323343388d369683007409f4b3987062c4c2fb8e28966319c46bf497f81b20d2a04fc3bd1205026e46c88ba80b73574589805b11a22c7c02fc0f3013602642fb811a80b7017c5a4809f00b625446d447158396080a2a4c8c107b6248a02ecd5309bd016e04f85490e2a21644b48d5d1626016c02e88cb11a2466c58f405d80fe01f403d8b392062336c2a4897f1661016e03f807d00f62ce4818809f0a921c5442c896900be2d2404e809b00ba016c1fb8457083e388259cc09f0a921c5442c896919b635745898e4b11d23574589805f1692234458f8b2581e635b238acb4100be2d2404f8955164a336c59c87149c1309fc3dd4b399c12017c5a4809f12aa2c944678e571671382602f8b49013e25545928e0911a2233c58f8b39244e3a92704c05f1692027c4aa8da9964a1c5466dc09f00be2d243b5876f0ef21df459c8b41162e489c4aa8ec3163d027e02f8b491b521dac3bc8cdb013d36a66ae8b1300be2d2404e809b1c12392c70d8da908bd386e5928e1b1d49392e2a48b310bc2178c04792231651386e6ae8b131c360ddc58f831b00be2d2446e8d5d1626393459c82231c8f03cc1b44e0980be2d2403e807b00fe382271ec21b06c938e600d80e29c3b17f406c8f8a9c371524598809b0bc2178c7c580d9165138267049030813f027c5a04d5d9aba2ce42a48b311bbf17a4726409f80be2d2437e809f013a22544178dde99db006c6764db992a22702676c1c91e5d310e00f849c968b25442194b2d8c6237f20dcc6dd03721c1a590c41f06c927ae18d8e1492ef236441a8db8858723344158f6d0586384202fc07f00fa01ec02f9031119a1524598897712ff23a474d85e11dd22ca24bbc05f0dfa01743b5877d162e2cb4728405f919a026c04c805f165225dc4748e4d0ed62ce470d897e92ef1524598809b013217842f4897680bf33b45a288cd0a922cc42f1863118f22d0402f8a851a3a23a47268ea10ed63bcc59c405f8a922cc42f18ced168a3874592809d01362c841e78457119a31e45a0805f07f627ac7b64b218a922cc42f188cd16422c7c62188e89643152459888cd1642178c63c8b4100be15a44f5c8111c9a27aa676c549166238e459485e319d938e670e8b2507ca249404e809b00fa01ec71c91cf23e6115c18d843c9c7315245988b130bd233b670e8b25011e23346768c79168138de00e80dc9c633af44944e1f8c623a8270ecec718863872596cb2d040d310e471876b00be1df43b78b1718862ce270ec8cd0e29384636b873e8e2b23a42f087149c1f1f3436c8e3f0e0e0ee4702c1dd068d37ce0e48202950320545408e6c965b027404c82610392097a58dc26104be072410349eba1822ce235ac7e71235152635a8549165217e458d8099165a2d246148b351d5227ac5928b1f244244d459c8b131abb384470d4c5d91c63812596c549165217b470e48a78502216e42a87ba8d6b1524594863d114d152635a8549013e026c03e807b00fe16040478b2d0f6717d46f946b58a9217fc62e8e31164a387c5a485490f662d1404f809b013201f403d807f0d6a257c5a0808f0d96383c3348b2d0c56216c776859a90b723344758a15143233f453c892711d2216c7504c5d9c622c943d98b451c3e2d244758549013e026c03e807b00fe178435a895f1682233404786cb1c1e19a4596862b0b02357450a8a1919fa29e44938c5d1022205c59a90ed1671357604f809b0132047408d80b90b9e35742cf4e358c722412718c5490bfe387c5a487b3168a23ac2a4809f013601f403d807f011e383c3658b2d0c561604334858d013e026c04c811d023602e474185cf163e365454384df143211fc2cf4e298136026402d811d023602ac0714e2586ce40fc1b14e1f8a9217d470ec09f0136023c34386ca9b9323746e4481f903e102c7b645499626179c2a48b35070e2c947308957245131763d98b4511d6023c04d807d00f601fc2f991cd1c1e2d0459687d5246d2c6e2f986b48a932c4c2c6854918ba2c4c1c18389070e0dec58d8b17164a2c7c46281fd0892238c18d8de31e5d31762f3809d013248a45a488cd07060e2458d8b1711d207f472345498b1a152261fc8f10776240a2a4cb1307060e2458d8b17118a07f471c453f8a7e152443047b3987e253c4ac87b29883141c30b4c3f9dbe1ad259ec78518811ece04d8c5d013e1ecc33486cb12ba2c941c38eda8f6725745928b490f662cd459e83fb08020ffc58f8c3f1641383e04f809b1be719f43654c3f98ba01f403d807f187e28ac1ed8ce186fe40c262ec641114d30fe19188bd00fa01741bf8b1b07b63e0c14181f7068d2cf65a487b3166a22f44ae8b251682)) (q (ReplayFast.packedGroup 6 0x11c8168f2d2055119645988af20622c5c72382cd15562e5c5c0902b184610545c1872708c940064108b908e4f1e4c80044659726400418888f711ce23343c8878b008e2e345c78257102e1b5c1ac81dd0ad22e5454388bf135222b45c385910e110af602d8aab172e23341fd88af116223a43b5846517161c9c40882db057a2e4c61a87790efe2e345b388c3117a12b45c38b950eca3db43188223150a2e0468e837b1d8a2d345c88ec31082062c076914c857b016c39382db102211945c58aab172e2334474876b07f62c6455088af116221648c38c7b206215746d288310aae177c2ea8b8f172239344798edf171a2a1c54288c3117a17dc68e8a4d170e2e545a68631070e0dec15e8b851702160420980f9227a2e228c3c8af031e062c2ec91870bee2d328c3c38706f62e1420e8b808e4f11945c58aab172e2334474876b0e4e2e3c61a877724822d9c91c8573230e43d65a6838706f62e1487a8b80a30f17dc023918718462e0483780f3031e433408d5187a4360bf4226825f0236062c58b472795562e5c46688e90ed622c46ad446595562e5c46688e90ed622bc4588465172649143938b8f230e36948f4876124762c5c5c0818b06f617642fa8b4c8e4f2aac5cb88cd11d249142328b930ed639343bb8b8d16ce15f42f992390e4e139c0238b4d070e490c5c2524580b622bc16d921f0be644b480785d888cb1dac4588859186a356c2f982db243e458a15ece95143224042cd8599120a147c14e81531316263c02c89c31f4e294c24387e30dca425423284670f4a1d141c782bca4870bf47b0523b916222bc3b58761083a48ec58b51879846461c81652418f8a2aac5cb83fb1c9a2e3446188bd0fca2e1c5ca8b910c6223ac6cc8edea473016c5558b97119a23a43b588b1111a22442258b85184640b41c38b8105f22d346b18b8f1c9a2e3445e804712ca17fc27384970e5a01b412e81a706be046a555caab0d3237045c0922918453706218842f2061308674d8b8a95573084218841f085e40c45558849116240b43c58d629557308420f8b8515562e3c61a88cf247130865c088af2486250c4688aab172649145c78c21115e250c458895708461084818924111d21dac6e0524591a21dcc4748c2312ae1084920524391a22aac16d89391846108c8188551109230d4474924111a223a41bd85e1169a48fe0d586d095572aac16d883b2062108c91f4aab915e250c4aa8aab247f10c491b4aab915e250c4aa923f155640c2920cb8b115e17842f485d9169a3b9c07884a9206148fe217923798462e02555caab246e1dac457894312aa2e1491d8b8f0eee2d9c2b98387169a011c25485f709c948ee3b588af11623702555c8af116223444678b81171e12d455541278c1a181c0bc8126a46f22bc4a18955170a48dc5c0923991d20e1c2f0906f169948de457894312aa308a91ac83b128548c63c98896a45f011c26f522d85de224a914c423084240c2913c2fb08c148861bd8b80a43f1a143449030a42f03dc0405211831602da1abc40506220d5a906c0e9010147c60c280b123e13aee4758ea111aa3aea8fdc843108e20cc5c78b9723e70d645c9501d916622bc0c6818f06cd1afe02d86bf03523f3c4494f53952a365c61f49c5843a0972353c8b3051f03dc09c80b682b323b475d8eb4817b18c475a8a7b14a23d4c6618a7313a6362c53c89a914fa1f3436c88ed1bfa1f3c383886110c612040dd828f0ac60adc80e8c4f138a281c2c1896f19aa13c409280bd0c4e0f043538158a3d3063c45788b10ec21d7c8d9c559162d461e6b18b80993f016c28384ff026a04f40368c9f01053bc66cb8ef0a2d72e0c1888b80a2cb149c2855163895a44b28aad1831201452e5db81e516d5450e0c58432a27b187c30b8161027d44de0338666a23f2ef43ea8bb6a1f702c409f50e580b6251c8078942a1b7016c00a914c9d271b5c7494e039726380c5c74fb39f662f5c3158be49c27285c30f861702c214b43334a178a96148c2bf45e587e6187c30b81610a62199a0ccc5e50332285c70950d1843e0d92866c1b10366058c0238118a16710bc84750a58d3242864228942a11f211c4a2507785b62142836c69920b312a48964a6d80b6005c00c801514d940fe27184e50a561272810c2cd04bd403e0c58c7aa00f011c1305001808e097a7f6c2d9011d3f7607d85d8811f016c0474fdb80b61a6c8128017002a4764020803f06d9071e49281c68b830cbc2e04f4991a63d22786c6f71e19394e3cb8fda991b1db46464de391a6394a427c8b5204121361938de28ecf016c0ae806c8ec71d9c3b14661909a022c427465d8cba01a433041c7865e071a7dec8f121f53ee647890e48b8324942e04f4991e641627a3c8f71fd93c3627a921e936b024c4da4f0b957a41da77fc8f71e8d3bd646689269de71b6490b4ef191ee436a776c8f12141189e47e86269dd323e48364ee18aba4002729c6df1ca52b4e46f8ad2813f23c404f4add8ee22b726b0c8db1ac13b7e41092109db720e48f44ec791ea452a761c8df21493aa637a90069d4b23dc7de4e91918e39f26f1c8e31bc53a0e47b8f489cff1be49064e79907e46ca738c8e31f7135d64618d749cdf17b489b4e6d88ce458a730c32322c9396e14990cc9caf0b448594e518396461a725c0b122a93916271854d09cd) (q (ReplayFast.packedGroup 6 0x221e44386cca56f0f4c1e8806ca56b1e0c59a51e587be0f74036498388260d920a2c8bf0bfa16dc24a85bb0ece4ab42458a6501ae2e0c0a290fb027e3f9c79f808902fa185c6cf86f918de09d43dd89830bfa47945cb89330bb147962fe8925119a47924c1c5fd129e2e5c46688bf0ca24ab42db85bb185211fc245849501ae1d9c5c68a65256a49141ee82731246247c1d78d6f18de253c1fd8b9317222e5c71988f3102a260a95acfe721f604fc0be86cb099e046a959c34b20554ac6418883300294abe95786f70df228a2957c7b90f820b5441890de99ef18046b48cf6a55b033488c52aba5562dd43bb8bfea5571dbc3be8b76a43330143be8b7c80b7016c90c51f580b647d28fec05b23f9481602d9204a417016c905520780b6481a8bec05b22f92a8e02d8aa2801f016c0074e8980b63a228bac05b22e9451602d9144a29b016c8a64d2380b6348a8bcc05b22f1421e02d9086a0f3016c83c512f80b644ba8cac05b232917ae02d85eaa2bf016c8af4da180b63682696c05b1a593cfe02d8f3ea17f016c85f509780b6425a6e9c05b1ba5428e02d90a2a00b016c802501f80b6407a801c05b2005005e02d8016802b016c00a401980b60062812c05b20490a5e02d82969e73016c79c480780b6201a79bc05b1e6d35ee02d8d7a93f3016c4fc4fcf80b63f3a783c05b1e0d37ee02d8dfa9bcf016c6f34d6f80b635ba68fc05b1a3d375e02d8dd695ab016c56a4de980b637a2682c05b1a09376602d8dd89947016c6514cc780b6331a61dc05b1875334602d8cd0806b016c01a4c7b80b631ea036c05b00d9326602d8c9898df016c6374ca580b63292954c29d07994a9e02d88b3075e0ec413b813500d9458602d8951083225144909161075e0ec44a382d50aba3f44308801502814a963c38837254712ac3b152a180b6023c00a8019002e010c3b1529f906a23644bb875f09562c5a94ec6d70ede1c1294dc7e70f7d4a6602d86490c8a01b294bc5f10b794a5606c88c702ce16ea949c0d919ad3b3636c8ecca5230ab4103528f92a63f0a946c2af06994a2e4a28fed06d94a2602d8f3910154a1e29985350b7d4a1602d81fd118a45b439a853324094a0e60c8401179d4a0645a9252a413016c9044cd780b6473c1a58cd724ff0ab493ec16d07e949ee15882af06893d3645e8f4ca4f303547b950e180b625144a18d61031e10bc870527780b631bc3dd52758baa177c2fb80fc957721b455d50df80b6006486f500f80b623841b48765201e1d82938c5f724e149ce7ac8860a4e3178461c926f97960e1c5ae526d8aae49ae30f8cf90c2e49a60b090fa9873233c61c5267974a2e8476c8ba8a4cb02ac07e526388560ebc16a894a9fa3063c7e85261916e22e43b28f7b24bb0b64116525780b6193c329806ca36b191430e50a5a14a306c4778bf0a14b23ac47a8bee9e2f305c4758c18927b24f418e91b49953236c852493d80b647bc49e8c6f0cae196c3f387ed1952495444c8fd917622ed45e085e31e2e23649314f1780b632a48f792551fb22f0449e87e724ae1fb45db8c6f02d6246429a87c51142226492e801f0df20c7c1a681dd039607bc8528b6b0a121dec3e187071022211c41f8a3720862ee466e8f1708621cfc1078b98a4bb32a48f792551fb22f0449e87e724ae1fb45db9261108e251416b925d0eda2ee42568e78a4bb016c65491ef127a31bc32b8bb50cb62ec42f1925ca4c3016c65491ef127a31bc32d8bb10cae2ed492a8fd91782178c3f387ed113249844a28943031e410c77086f124c7307c474526180b632a48f7893d18de196c5d88657176a49547ec8bc10bc61f9c92b87ed176e20fc5dc876d24bb2264474493d80b632a48f79255123a0fac8ba83db0a4e3f645e0893d24ba497c45a86f7128e2514511855d108e1a6c00a525f8f821ee416a8280a4bb016c654891d07b647bc1f58f37176a49547ec8bc122ea149c37c87b9105e495c79c8bb1127a2afc92cced9177124f602d8ca9123a0f6c8f792551fb22f041f58f37176a3ce48ba852702da24f492d925d107e495c5dc8ed91761410e02d8017002a00645114ca980b647bc92a838d208623f492c83eb22ea05b448c8f391e6e149c5ea8be5195224f492e925724b620fc76c8be8a4b71ee492d87be927b22d449e87b89953410c65488fd20862afc5f4838d105e3b6492b525d80b620bc80187bf128a496e37c82d30501496602d88fd23de4954843865717ca196c5ea838d123a1f9c92b845517ce22648c85257977a23f45f6525580b6192c3269175210d47be02d91ef123546d602d83db210e46d448f525380b61264614872f0e6a379429a82af00d9443645c818d22194946397873309ce1bbc0238200a49f154c23b8508a49b007c2818282a497016c27f806d0c8604bc30c4ce98f1633a2924c0f906d9491e0f89008a48b0cac1948a64a487212c4a552418ede178c6c650fb830a43ea91dc6cd11021b2a91cc1630359487e0c79186a3d318ac7505187830e186287ac8b31c8f04d41da4465915e22c485e42bd857a22bc2328e47169a022c2f08aab172e43d48158047095244b490f902317161e4c3c8878b0bc62e4c5c68b8f170e0d6445f8b94a1eb22bc2328e47169a17846d8c8af01e636c2723c5e10bd22e2c3428c8688cb43d42f088b3115e11940c581810236) (ReplayFast.packedGroup 6 0x233c0cc936717b609345c790c926f14df62f78c86a6f7233c0cc936717b64d2c46584a526f610bc812937ca6f7233c9b3934b03322f6c9b8937aa6fb17bc2ea537b919e4d9c1268b8f119e4de61c18b5ca6ef087c1b65375885e10c400c53738b7a379406e537181e64324812936f843e0d8a9b2c78b094e31927b3c68b1f5d06669a5824d119e232c0cc8f67171d06669a5936507060dfc9a5824d119e232c5e58b5d083e03cc698884d20c60c940cc8b0aa6db0bc412b535da6621a6c9ae536b803212bc97b5369864e10bc10f92488333233c9a5889d119612942ed85df25ee33e42fb85f30cd20d745f48b5d17ea2f2c3118198a6cf4d2c9b2c8cb1ecd4a8e42492a29ecf1e2c11184ad1cca31943b1935b26be3d9a9b1c0ef06c54d862598042a6bf03ec6e1535da6621a6400a535b953e0db49248dc3261e4d3401f4a9f88622a7a9acc37f17a54cd61739334a6af3fb43b24b3d8dd22cf29aac7850ec94d4e37a8769106e20e400b535181f610741b65329896a107420d9328a69f4d245cb534b919a09345cb88cf2696303a9a6c4b30ed14d2e857934987062d929a3c41307614d06111878926814d16677934381f24c3a9a0d00f1c294cfe74085ef0a9e3e0299ec2cd11254cee0b181aea67308ac1b25337870e2d92992d32516c94cd60c7855d05b64cbe00a801914d10b9e2ae818f05b6005a126c2e7119a4cbc126933387122d92998c0f90bbd4cbe17388cd1196233c6078b7f04463ea407c930f19d14cb620e8b170636106c995d0db06d14ca600b8fc4a64f4c3c3b4532587122dfa98fc8431082436a98dc8371072436a173c31b11960b9c218802ca62f26e44c75315895a177a986c69b01f61d6c2ef52fb906a25544a452a18a0e497a7e2c4b3096a00540214abd84521bd400b88491d610b9e1738d6d049a233c55e926e9f530c6c9744747a5422c7c3a385de957b232c1738abd06364bec1b44f598456023c4248fc4957b0c6c46582e706cd272e34c808e91cb08ac85185de89d720ec7f642e7849a233c465930d16ba0b9c98d84eb1eb203e418d8c67079e0d9478883af1f2e115c168829f007e45341419025262913ae467930d17724c6c1738bf5166e2bf455e824d16ba03e418d889d1136232c44c88e5070e0e241b28bcb16ee4c7c989821b181a453401f85390d324c542578c09262e302c3e493251022155c7d4926b14f629cc5f48d8b14a21894431879f09d60adc132866f13954c96465894aa64713d42af852b08f94c5e4aa931712914c861f181ae9f53232c4a58fed0ab6155c98a926b18123ea45f4531f87ca36e44a891b108b54c763bf8b76a637233c986824d16ba107c7ac42e781f21a1c1738953262e32f298cc16b01bd4c5e41e883b22990b9e2f9868705ce12a47734f59870e2f2a173c8cf261a302c343831b1196436c21792d9262630345bb877f26322f2c173894b1022211c60487c9262e3d6443153198636255c1b28fed12914c5e4658899120630fc1dc926317710c0e12f825d054e0c0a98ac84512954c4e18d90d0a61b03e44658dc3261a4c3c85e531180da126c2db530f8dea1bcc01f530d81f20d7c115915922994c2e79780df00ce080a984c76104562cd2983c2a706014c163c58762a60717ec92b85baa5f323140fb834a849b03cc1264dc39092212c86d454d9182370a126c54d049a4be418d88cb06d20d9c11582290862010458b84b125ed4c064b48942a5ff15c42af52fd918a07fc9028736a5ef40942ef46c78952175a2a6c8cf25f20c6c4659063086210bc6aa86992151093697c92f70636232c00d80eb019635b41b4836708622c5c97e92130d3202dc83785df0bea15342ad86c7049a091412483450696057c4608cbd12d20fd493d8890a5fb232c18d80eb06d20d9c97c843125f72c5c21792fa8d8f0464089815b03621b1c4a152fba1461a642ef52f9919a233c97c52f7919e233446592f725f342bc60752f7863610a483152f5981e2dfc5cb8ee5180d4bce214894aa4971a0c92552f185e62242929c8c324a535666ac86aea5df0c8418f8a68904f0b2c1804825904e2092976c42312894bae06a8348a5d3088c47083688bbb17fc2ee52e7919a23a474d85e117e64b9c5ba8379070a2e8c5e485dd8636238c6bf80f320c63cb42ee8b16a5cf233402392e717920ddc5d18e8511c635fc07981a1043e177404752e7808e371c0d580f11f16035497382f105ee436c03684a90d0a15c426f85310d954b9e0238dc701da06ac7c580d525d244d45d180e7124a095c10592e708ae0f3c1ab8bb6a5d307e40f7806d146a15dc252848909bd4b9e0238dc701e244d458b82d709521a142b8843d225a13941238d86a5cb3a6c1b9838317e62e8c7388b5aa5c718ac30652e1911221ec15952df87c60f8403652dd8416083c6bf8ba2a5b7186430b813509fe01b27e6c3dd1f994b664a78fc2a5af233c4688ba4a5ab0c6c90252d3a5a62d4c1bb8b4ea5a70e1c1bd8b9aa5a32d7c1c38bcca2cf1b4c8b386c8a59f23ec47c8bb2a59b247448d865922e94b2e1518284a593068421880ef03214b1e1f288b7068e24744e082af0a6a2022962c1f10e693be64108ef91c914b0e3298fcea58307bc1a352bf923e246c3fe9174871f2a1c5428a4d115a0e3c3cf52bd84f6005a95dc44712821b3a95cc84b1289)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17147698a130762248c4f78a6c9427005401e920902ca05a48188115070647224f7d32f11d6005450989ef23b205241fd843b125610fc5428a8b1a3a28cc9d48a770b76035c06d8e0d9c1a47229d4c8eb0c62178c70f89050d560dcc28d92a89b3709dc9d4806d026a34a413e827f119622d43dc861f0c3a1f14334867d0d26328c57b91fd265e006400a8a6d07f629dc53588eb1b354ea613b827d04fe237c45a806909fe4ea49d387b90fde14d4637861d027604f499780191aaa29b4031c06314694ea627f82770d1e4ea462a92daa75313fc13b827f1a521a3c2ad813d25b60214298847ca74f01b427f9002a74b0c743dd87e91f9e391e9048e4686af23541ab53a380d201ac1fb53a192be48fa9cfc78d1f314e762f1867d17f943fe0fe834495ab257487f8ad4a737257c0d5939b08c20bd46e286890d0a4cba9cdc5f50356257c96f83e10af644ac36891f50d121a1499782f508be4cd4449532f802e4cba895c95f22554e6629585310da54e5e05e88e8a72b0bc49c9c41b08bd4e4617e878904bd4e361f587ff1f9523468bf8d9f0c390666977834c817b066446880bca70720c441990daa5ef1224270852308f94b5e03692df25d547860f789c49c8314c496f4dc58afa3712466c57d0d9d226e3c7928483bf0c5c4ce40bd83be233496b8bad113602f47408b9c9bff20fc4a5489b8d321a6c8ec40bda5ae12b405e45c3918a22ec18f8321008502f646585d5119617dc2ef85c31752232c4668bad25ae37fc8f08bab25ee2e8c3ea87790bc2226c44c8ae3163a2a945a78e4b271a240453c85f3135239045d087070172030c0ee901717021e2c9c18ba7271e1d7c4088dc302e202f29c7c8b111720d2a9c6c6210c5618645cf52f7919623345d692d71bfe077c97b85f7271a4e1c9c7901726ab1ba410e9354a71f232c0ef92d7119a2eb48f08bab0bee4e3421186e90b862ea444d8899007e4d6c408883f174e1f248ab8ba10c621234762847d14f613a4528879ca6b71ba49ad538d8dd203f46e1801b26b71d7c3b4878504594bde46585de9bff23440cc81df119a2eb496b88cb095a4d6c3c592f70ec6356c4e58dff0bbe03b496952f783324b5c46884ad03be23345d688cb1092476434d93871bfe232c0cc92d711a212b40ef88cd175a21248ec869b270e4d6c674821d14de4bdc9c4c0f125a54e1e07b85dea7071bc441f8d5aa6b723440cc8c30919f17c4911489d918217c49c580d90b7614c479c9175082307e41a241e381e2436a0efc8d1033223345d692d71096077c110930483bf23344688199175a4b5c42585c31752232c9c38b9b23c22eac0ef87d5119d077e0cc88d1119623345d692d710964d6c7bf8b9f03c62e849c38b9b23c22eac31285c31752077c5b4877f056a2b8c58e889d11323e4c53d8a731b16274c2088607270613a45d384ad0de239e416887c2882305ec29f8410a707066446888cb119a2eb496b884b26b63dfc5cf81e317424e1c5cd91e1175618940ef82b515c62c7444e88990c0e18242768177082301e44f68410919f43b45d141e391a206649ad88cd175a4b5c42588cb2705077e9ad88cd11a206645d692d710964e1c5cd81df0d0e255c4a441df91a2066446588cd175a4b5c9c38b9b10964d6c7bf8b9f174243b44688199119623345d692d723c22eac31285c317522da43bf889b11322e8c3ea8dfd1f2611fc53c89a90e0e233c0f181df17024e245ce90172717231c9c25389833223445d1889b0b862ea446588cd175a4b5c8f08bab0faa3e4c53c89a90e0e077453989e3113218946fe8ae3163a2a9444f85e30906120472080b9068a0ee41e78b99209a0e629c3c8d1033230ba9c2c0d9252d4e0e343894aa70303b42ef536b8dd21e143b0504d824241329adc8d1033223345d6842117360b5c96b884b070a2da4982c4ad26094bb60af81428b8723344688199175a4b5c46588350b862e6c4aa8d61128a4bb421091d8a6970b5c11652b5918e261a4e5c69b13954a2e7408cef0d361a6486d4dff8dea1bcc53747578ed24c3c67c45c3887e23344688199175a4b5c41a88cb06fe0e149698b8116d21e243ab87610ec622c445c86f526c2032c07680b706960d240fc815f0b863bec4a5839f07e9170e343869b0b8606c408b4757833223441c28b6906fe2e0421f92d3119a2eb496b88cb044208746ff88b90de61d5c53780cb01da02dc2ef8189139537fe0cc88d125ae23346ff8bac9b831ba495a48cf91360794383424d88621a344a54199919e06649a5824d11a2232c3a3c7470d361a646e0893b126e43847ed88b9163d438634d869921c208ac94588b9064a4d843b4528b84560db49ad85cf1d5143861938015045649226e0c7470d321a6c6e080f9064e0054217928a9b831d1c34c936b128a43841c08dc0a6d71d1c34c869b10962af6818838121bd1d1e55e874727012af600d9331157a10bc2188fc4957b4cc4193894b0eb649223a3c74712964d7c54893610bbd1d1e217843112722af47e28747010a1bcc9b5835f0ed11d1e8a68746a7033724816537f877a027c4d88398a6f70c94040536981e617d42eb8fc3197a10c463d50478bc217a488248cf849a233c5c78199208d4d9e678891f07d2348a0ccd34b119e232c9b3937b03321a6c34c8d55085e087c9b48a55064a418c590926e8333) (ReplayFast.packedGroup 6 0x50cc268866905ae0b6c25d83fb08fe1daca05d40b2765514605693f0a81719a49da8f550cfa4c9c789940f28a224ac54389a90e0a502aa28cc0718324e749015327a752237c0589326a8930fcc30b8691059a0b5c16d836b2866135426883f30c3a12ec1fd847f11c6176c058835b007e11d43b488bb0f2a512446454339ff62efc47d8c12a827021c26a84d1059a0b6c26684bb112624ec3c38793282602f4a28841b281a1134224944f0bb622bc45b943328a741ac2a093f71705513e058944f1c95514649d9402a89f4fc408e5103980a304c8818c16a89b3d54481544b989a30faa24c76b017a3c4c681825703ba1754a0488e90cfa03cc6f65447817a2f8474d8bfaa88b3f5460d54339e260fec23f876b068e0774a0d9409282150a626885d4a83b4b9c5ec508380d201ac1fa4c5198a2487c00b941d286650a484154338dde1c94a13540fa81e2eb446b8c0ea7ff07cc1595083a83a420c468839f18d231446cf86170cd204d490f8017084a10ac20a82cd05a60fec23f876b286602f49699445287e4ffc24a806d03da0acaa22c4d12445510e5e8944186ee2eaaa1fc793205950cea0e8c512106487c00b88d1026a0ca421282d3092a1e2c0368751205550766289083243e005c16982db162e507437787250f7650dca19543d8f923d72a1bc5e1285f1dac9cb541da852420c04382d705a61344a1981dd003631446cf913d285e50741fd847f0ed6234409f93f102b6019c2dd9115118e08247c594130cd219f4a1b543b86e62eb2a1bc0bd1e2650dc495943991d22a1c6f689a90e1150de5fe93970bd22d92a1ac1a900d950ce00d88d127e216ec45888b303b550c65d18373171950be16d80872106006c26884bb1d5222bc2dd93f111a1508e7aa9423180950b65d6942b86e62e5aa0ed41d28531be4a0a541d98a2367c63b508398a2420ca0e86ef0e4a507ca1380170276063c30d8d9f04fe1eec3c1878d10a9509e19482d7284b09e40ed541f885610b400b541da106314400f847f093a0fcc035852b09aa12ec30b818f05ce005ca0e941ea7ff4fec78993ff282224ac54389a90e0a3d54a11cc130f8e305aa0fc18f002e0b34215841504f22c5c194941f0a92508c0ed82090f2619f430e8967073e2482a11c8b112460e7c30e541f9cfe3c4c33483fb0ed64fec05e941f0f264ecc74d82570cfa0774a048bf2a8432f4c1bb8baca83f0b9ca01541d91be3aa2a0dcc07182a1b64a04541196ea2ffc6008ba31dbe3a5c83053ff96fe306c6078c1518322eb47ea820f146e337464553fba2fe5042841c01f00364fec388849d07e601a48418616a7f7314425d84d127f61c84392878d27fe367ca0a8017031e505400b94198316175aa0bcf9d11ee2efaa0ac2db05a61eea9ffd3ff0c2e063c00b8b1705a60b340ed83250c3a057c0ad89230d220dac33e896108c14fee00f849d07e64ff403493faa8273e74a08d3c71835503e46988d5174950364af8892a8173a6c5f95409817a19a438488e9146e33f44959407a73a2f8aa02cded11d1500e3ca88930cfa2592a00cb7f070a2f4a9ffd3fb27fb063c0c3861aa7f7006c09f861ca7f310c42178016a7ef17049fac38116d54fce19293d501b607cc03653f182ba04fa9f7d10127db4edc2dd53eb8aa6134477353e7980a4f9c60b53e9861a36129f3ce3318254f9646c876903a622ea9ecc8bb03b623741194c5198a2022c04493d90aa615542688ee7087a4f8e47185d4a7c3046408d816301c54f7e36f873e86fb2f3c5c9837d16c14f765be837917554f6e46e841f26014f666288089011631ac21e868f27a54f5e6828922a7ab4b7c1a353d391c64f4626884bb0ba94f3e60d8c131df230329dcd3b917b14f363848e53172207945bc4c518d1e31429e3c8eb11e6304a9dfc8c7068d314662893bf0c2e154c2688793278d4f2e209902aa793304c76f8c0ca78f022400d912d26fa175c2dd88e301fa036481553c5980220845ff53bf98a21e349df437196fa2eac1b88b94a78730646058ef918213c4e7898c010dbe2ffa8bfc8eb11da3052628c68f22fe31429e0ce7f0cc2157a8bfc7250e421bbc194808b18ba22ec30c88df0756076c3c8823298a331449df917f07560e7c51c85530c2a13dc09a806d09a2022c04485d51d02238c3ca843b03da0bdc15947518dea231c0f988bb0ea2076a6bbc92b1aee1c129dfc3f314714ef6491891b07aa259a9ddc35917e94ee63188bf2a76b305c60d8c131c4630129d9cbd917c62f747118bde98a3007c34a8c510c2e13dc8f293ae98a34ecc39286ef0d2a10a4194808b276a357c3c8823318a2076a9dbc5e1272d4ed639287210dde1a5420c84290652022c4b484d1099a1e0c3c884970d9608cc0ed839d04e601b40b1834d20594ece9d9839f22fd4ece34a93b31abe1e5426693b509a21b242f253b58d2a0ca48bf8495075604d430b806d0aae07b44a182b3116a092c0ed4c6198c224045e18631178d357e46c8d5ea7671a5420c8969126a185c2a983f30bf217529d8c37f17a14ebe4918c690e4212729d6c3df00d94eae1b9836923b14ea646f85daa47304d40b483b49c1b18f48f585f90afa257c89092390d95284e00c8015007a059c0b5816d21b622dc4578349022638324f7c7c51201232e09a88e3119622dc457838d0c3219a433e86930ba2)) (q (ReplayFast.packedGroup 6 0xd6c45d8257118207741be941b287240caa54d44911260dac48694a391c601ec1ad85daa273018429884d509a248cc6f084cd09760fcc23f91392946063ca5494ab8d1e0062a54d433281319a41fd876b295230146098c1b276a1b6405e87870f2630345be8ef904765022a54c2cd05ae0b6c31083fb0ed619f47e38667017a05ac0b394a71eaa1e4c449811d12ca106c80b54a79e26240453c8a73135233f4a228705278a24a2a51c0611bc20fcc00e949998a2187a89cc01d18a21a4430f4ee19a963474480910298a305840c3813e80c30184a4c8711282a3b8462894a72946063c2688497091a44e2a50d20906995266a5394a1243e3b84a51949900c231442688495091644e6a47803f010a51d47fb884f087622dc465806d04ee0f4489c54a78d22528aa4cd4a11dc201846288415084a5054a4c88b1294b4ab496954a39dc201846288c41195a00fc02184d10bad5286770806118a20fcc9fe922b0c2e5264a50855d00321dac53b8085017a19f474d8ed2a9431efc1d5861ca9330b6c6258082a30f2a147b64ee180c23b84388941518a2461c268818f0d2251d421e518780c23b84388941518a2310426884bb230e27f4995c03f0bad27f64fe80149dc35264030921f29423b8445788b3294610f430b850526553b8662880611dc2487ca4d94a3a932314490f94a1087a1344a3a54a1a9323144030921f18da0064a4fc01521b652760218cf8a9371864a289460a93331440308ee105b6505462588b1116a020c26884bb0b7602ac673549797460dec5ad4ee187e64ff4a3e947f0c2e3b842ae923300d6496aa3fc3f3160e1872a3ec2db2052496a5a0c49700d9018603084991681410674b8ede968331440308725168251f4a3f876b017a525433e868f003200548205495995a51e430b547d81160b4c1668d9f24561874041839f026a1244a3e548f802a15549154eab86423aaa9bfcc13175630348308b7c9f6b24143188bdd1f6a2f7a63bc30d26fd2d065a0947f18ee10f40458d9f00c21c94390948f116e1874a28834b2921524e5e08c1b172e520404f548f98ee0184a4794918f2240aaa47cc5100c21c9439084d1097612347fb85db064202ac1a5548d868a514430e5215977248545b55473a76e175263bcc7728fe51caa45c853163d51de20d876b28ed430e8618b96a9130e045ca4b4180c23144388872111b62d02a2fcbf917ea2fdc5d0945f16e5521e96f834c96831a445a04c7780c2126463b547d856601b263bcc7706d6238c030807d18ee3144a3f843906d601843928721290e51bc065947ca90f51fc21c82d706d61c943909482a90b2f441c28b7ca9070c6c7008368a90330543e48c1898ef1a4463b547f8112367c9fe547d891a020aa3dcc1b11a63032a34cbcd1dbe2f2a63bcc770c32185c0c38d9f1aef022c2194c7780c21c443908c5111ba2d0645d86190c2e02d4a3c406198a20fec23f876b1682487c03088d1027a0e7c63494790c2e31dc20a841308324fec334868f265e006453691d914ce28d446a8d7698ef2d040308c5111a204f4a3c86170752487ca3d8c7728d210eaa3dc4250d1e238c995cb17265551e66cf8473010901865a0921f00c22344a2884d1222951be18d834aa297452c5c154658bda51c2800d001171d35de36c87cd1aed01860308b4128de519490f947b28f216eaa3dd43307f6231c15e88d11e3a0dcc08f8ba317322e9c5d587cd26fd51e6a2888d0a8df51bc90f947398a21dac20d947328ef4edca3ac68f11c6006400a8ff6a8e7487c20d876b276e51c647185d90baa436c07c84af008551be0308b41243e314421c836b28db238c25d848b19ce03e404154698916020aa32c5e10ed6404a9f5c0bd28a536165b5838117050186a198b4118a20fec23f876b11a2047c0c3945127d61a54a328019002a410c5368a67146a1f3436c8705146e278c26885bb118e0af40308d84a8cb061ca28842f08425192a25cf5518222ef46018bcf28963b32a32cc25118e518626885baa7d7185c9f58d9ea80708141594b41a8062d046289460a8c700540105461a8c20fcc9fe847f28ca51a4a31868f002a47643c9946b86f2437aa32d46107e64ff423f841328ca51a630b86690d1e4cbc00c801514ce28d47118020a8cf00fc0208368a8cb518c347801516721e4c1c290dea8c70fcc30b546187e64ff425d8c6b21b633e2a2fc20f1915500e5a083f307f60b6c16b841508560b34212861d0c2e0e7ca01854912460af4619cc23186551765f1945b9d362ff2a01c4cd097611fc3b584d12806502e9fd86692815500e3c38793280551665e1932786ee2e725a0cb41264d504e18d854ca64f0fcc9fe932714722c1a993c3f30c392c1e00c8015160e1272948c4d11fed2d0626684bb07e6314404382db05ae0b3430e84d109aa504c5a0841b28924c9c3ca9459138224849488256a8b31134224944f124622bc2ed544992b6224a5a0c08707e6314430e94130c2e2d041b584d1059a0b6c26684bb08fe512433e88e312ce176c490945782be43eaa2ad45511ee23cc5dd5455978223ec60a5449a8a20fec3b588930f0e1e4c4ac8f1311c6176c87d806702be080c4918345057a02f42a08bc117762edc8a588f328112d0604384211276246c49088c11e66057c5a0849ca8270fcc628861d0c2e504c34894490836) (ReplayFast.packedGroup 6 0xbd444954fb802a04faa69c63d1bc152fe38481dd2565529e30b949b28ef02246cf546991120b72a14d429120a3ad4794545da8ba205c40a8c08a8bb302c4108c10a79319fc2af53b19e2629e453d89a914a21c146008c0317fe23b47f55237863a53fa030d237091a01826a3c2d3059a0aca1bec7c9179d01861be92371a8e122c0304d4788ea11cc3e0941518960eac30f818f297d018603084d1099a4ec491b847508e211cc1be91391a8e4f24a7a866129f6517420a80190d1e157aa2ecca307ba19044b3843b123a0b4c459912d0c220ed29e4d4772811351e1be92372272018429884d509a213349d8847508e218841fd847f0ed6508c9e494f527f6502405e8f13294e3b846068c1718362a146a3540991be17529e4d3c908561a5400c53b1a46e122c9d85225864648929d8d23708ea11cc1be80612812328c9d8941b84ee1f029d8d40906fa018465183dd0c821e4c3c384d1099a48dc2388473003e11fc89c93b1082a3764a0d801911821574102861f075654029d8c3dd27621daca7e80bd07f60b4c166842505660774789945d282223a43848a3719fa534ca3483850bc62dcaa24ce9b17c5502603085310f0e0df491b847308e213349d8879309a211d4310847f0ed650242f2861f0c860eac0368c89225a5122a80d2e105664cf443a94b98abe0062a24c39f0756512420993a12a055126a008f1307f63174a7e9411059a0acc0ee8709146e24fc67e8cdd14f651a49bf83851d6a2de2a04c37d246e11cc23884cd2762018429884d509a211d423f818f27925054625883100314f260c793fb0d1e502400c53b1885610b400c86951076157a91bd44909320184a248dd70a6252e43c985b10b5e13441be847f0ed612ec3c5923725320f4420986470c420feca8293b104ee53c437c88b5117231d47fb53b1817a4feca118f13285a3b84a538a85279148de32392990c420feca7d9507246e53c445a93b09d97301c60c8ecb18354ec694c94fd05b640a430785d4a46f02f49fd9423246e529c9d854fb884a53eaa5cc061289216c42d7837d0a6252e420995010e4a5284815550186fa52e4a248417082a54043ca95099d0233bc34790daa973512424c94b8a273063c89c54b980c20df4a248dd70c421344323950108fe1dac25d879507f63a04a7e8669159a4feca5c5507863a4824a5082a103e60ed409d813d010610eaa80c061289216c42d784d106fa14c425d9501082640aca82d29907a20c74a5091cf05420ed430895039c96175aa80c061099a12ec6eb94490c8e18f4268837d12ca4cf4a7e54ff86520812a5ac8b90df252d2a7ed4fb0876062c0c785d6a9f7109c9f1868f002e51d2a7cc69129ea31ec65e54f7897653d63488ee6a9430c74a50544980c20df46f087210e221c943c89448a9e748241a354f1a82a09dc3dd87c129df141442a54eda056104c8165449a89253a2a75c18b21b553a662e902aa9cb2e9c3e48ba8a89314c4905541999460f7485f4dd78d2251221bec06129ca375c1be8711282a1e0c3c6941929cf183c3dc855d10a9506626884bb27c6506421e54e59bae0df4388806129ca51224d8c8f1296e26c475b54e58c1e25043dc54e3868e0d1419080dea9c328a41bc8a6ea99f22ec7d183210101526600e8507293151262689448a96715045e04dd786fa12346eb54a38c8601b2a3bc18f11be1a3c58b801905b61da26ebd4cf2966063c030837d0e4a1c44390853109a212ec3c8869128ee328ca51836b087a375c682844b05a60acaa3bc18f29ba40ac81694770836537e3478016a9bb19f433394d129b722dc18f83211fed534e5ee94d317c5536675b94d797263b145c854d590223f1aa69cedf17b553460b5816d069952c604494b0a96752cca67c49906f953367628bbaa9974b7c87f54b380c2134425d8ee729961934a5954cba7c6532c32194b2a99714c433381610bae062c30f843d0116367a9eac31b27a953260ed8082a98f25446eb523f92ae48faa62cbd129870dfc5ca54c186420d2aa5fc55d003128ee13a80170df228eaa5ec31b15e152ee0c5818701020c9c05b49b193620e5aa5bc3bd07762e12a5ac0b7010150a65db8d2b17910df625d837d11b61a44a14437d86fa018429884bb296a063c307868f28fa10f400c90db11c6339c24e54b586fa12ec26885d527c6175c45a818b282a10f2a54d2df06910df6a5a8669295201841be8647286618841fd847f0ed652dca5cd423276a240453c8a73135233f4a2280bd125552dea5a818f00c20df431e84cd0c8e52a494c85a30b6216bc298862107f611fc3b594b90f0e02f42458793296e4b7c5798345069207cc45b8ff6a97310e44b2933d85b64cf2a5bd4330a822eec5db8bbf0f9a529aa5ac06106fa12ec32485a3295252cea5793e30bae367c0c594b1811610f2a57c5d7295b43ec30f54a98d220df403085a3289312ec7735439864a0c9c0424ee1a8463b8289cc089030e367c30f437d80c214c423f83f3097613346f09233003a134426a8c512272187c348818f06fa52aaa0dc2fb28910df6326864119461dac16d82d7059a3f1ca5487950cd24ecc16d82d71f8e02f478982cd05a651541fd837d06d6341415981dd03f2506c4958a8713521c24819d2e517190df633482db05ae063c7e380bd1e260b34a2a83fb0836238c0d885db1d0a))) (q (q (ReplayFast.packedGroup 6 0x4a72a8dc4bb09a244b443a87492a6a1e2c6eb89610bca125425d84d100c2547432492990baa52bc2eb93e3116a22dc282951b21b609c43dd82d92a8a020c0769542aa8b07b40ed551b810e03dc42a951aaa87436c0d782eb08be4b4aaa0c08710aa54a2a8ec6170a0a16eca4d951d2a7f021c42a511f92122414478911eaa7b2ef475b8b92aa77211c13887baaa7304e4040553785ee07b40e98256a6f70c9c9bd55358e9221d43ca93bb89a212eca9a93ba9bff23646ff55358de227dc46f940919de1a4c86d931f0f761da41388e56a7771bc44fb8de1093a0fcc03587c120aa4af492f474980c21d24a9a93bb115e54dc2d488d109aa12ec0c48ce721f6056ca85944eaa6f4eec457849d07e612ec03484d1276154d645793d0aa5f1a4477053bb8b5e37829d8c61d21f6176a770c94b2026185a3a4c875284650cc23f876b0e92375c9dd862109a237843249445097602f43c58f1328ba3b8454289270cd252bc9f184e9297e4ec475053bba7764ac626892b0aa4f07e49df55258cfa540aa53cba306b22ea2a3fc359179d402e80592d305e2117aa1ac09f17154eee6eb847f0ed612741f980690f16185c30e8fe71c3219f49c1c8e30ea12af625d83f3295d1d4633493b3276a02f455e8e9b17e64eec5fc4749a86621d4030847f0ed6134425d8dd70e924ac431085b1253202f4a6987510a8241445db8bbb177a1b646fe47518f2a1d4446f93a91fee03e407690168ea30c7c3a881f319ad4ac6a5388d12a2216ea809c5571b3d335e151834c8e931e546f0849d07e601a403586170c3a548482a8fe721f63c2400d874904064aca55ed407202521d643a94ff19ae2af445888bf093a0fcc03486170c3a41543dc92b11fcd2af666b84bb09a221d4a7f86b51bb2248c4398abd092a44548ba816907de424c151952724ed40a65d7840117312af6a7f952e90eb375c55e887529a61e4c9f5853125be378494c82fb19ae0184814887308b140a62988de1253216c42d790932052183c9c187bb116a4f429c1d2df05420d12814d0290f7e3ffc728948690eb2af46eb8cd72706415427f83f30f261344a1a88750f6a54549f588c728fe16eaa8ac1a3239951fe06d80d325be01b49ff8080a86b335c9c1905509a213fc3c983f31bae54a4a1a86190b761a0c9f580db01a654929c1ccd72a2a22bca1a8833256220c49c180170086339ca3f543591622af46eb8cd70f7213fc1f987930b52231c26680bd1b0a50d42a055158f265452a99c3bd0735545666b80612a2a20cc95888311fda4e0c00b8a2906f20d8c8ec551599ae133425d84d1157a375ca9784950b76548428294b52a2a1eeca93c8b52a3d50d64af91cd18e650d2a8fc5db01563fdaa8ac5bb2a421414a5a80bd2a4e09c414f82a1208650342a093d52446405aa5ac6f9257a1eea55ecdd719ae2af42988de10b5e16c494c94d30f261334a8a94b52a3e1ec481694cf2a6222dc5785531863e07cc1a5551faa2e020409c861f031a40b419080b6aa2f1be413a87c0a96b54544b295292126224c040829f054e0aa43dd88b9296a0d3407a902aaa2b2594a8b8893053e0a9c17782a90f761efc45c85052a3d2af63c98dd719ae01842669515157a41541f9952b918e40b2a94c12f02725496a8d806c957b22cc4578abd10664ac44188fed2706437c59c836d06ea476255ec8b10f721eec28284ff07e64af446385b507e22af404182c904e2224c036896502661864360816eaa2b12ec268951520aa0fcc2dd86930c32057487d85d6aa2b335ca8a951790664ac4418952aaa2b335c3c3951509761344030952f092a16eca9085052a4a54a437c87b72a2e2af4118806d05de0b72a97c49d07e601a430e87b921f654b645a85daaa2b335c25d84d12a2a548aa95d0df070a2ce2a94c7bb2a4a4af4a9382711579549e036828101a2020aa92c0db01a601b48498a71070a28a2a91c8e32a0a22ec07c86f9007d548630b95110c39547e1a68abd802a2af2a8ec61929361d9c056951ba1260202a8cd4510699545e034849d0b76036c816551586360c94193950794ca45ae1c08a289e3b3c748b5546986ce0d9401f822521b5335e66b94ff2a1e1344a89849d00d60fcc30e80691fce006c14387870f2612ec03095070462062487d868f0bb653ec457891b10e651a2a83d4ff2a0e544e46891152a230624a285507a9fe541a3a4c8e111761d241b6550f8c2e0fcc45f94a6aa1b06ac8e65215868a40b2498ce971261335e90a806109a2135425d87932a16405ca8684952056231c91180d919ae2bcc08c831f007d543680b8de1093a0fcc034861d1fce43ec0568118aa171a3c34988e32a0a213486d90371fed541e24e83f30c3a01a487d950591c6176a9e9c8e326ed485690a879327a6257ca699502a7a712ec26885e527a644b4a5385b1092a4f4445b901719ae40aaa22cc07182a306ca228c4d1d69540e26884cd0d9152fe5df8c0d18262eac4108568a42b4854a6986170c32367c292854b07e613443c98089011647aca5386cb118e056c1f8806d027e006c102828925c150a65db83ff17913836911861728ee383290acdd70bca1e1c3c993d327ba503c78984bb09a2515423f876b27a244b445b94a70c4216c4a148a7914e626a474a8cfd288a4854a5f93c51dfd54065dd83ff179953fe3238de0a9fb) (ReplayFast.packedGroup 6 0x5374aab85d702d602ac33380df020a1b42aabc4d10a6253749e888b70695517ea5b945f1705549607790daaa0324144808f290f922ef46958bcea97f2dac1bc8b98914f1aec453872112461e4424b91751a0a40b2453c6bb0f1a229a831d37f1d2e52fa66dc31b11c6418c66d539d97c64e74474548d8bf6488a511c92b144654028cec08f21b60d8a511c8212aad229e8ce8a231bae1aecab888a6a8af1f244314f47a5be4efa771cf471dc62eea453c0bd0e4a1e444538f452ab25234a2b902aa91b1a3c6cf948d20553d1626684bb09a219f436585d7035243ec30c48a78f2240ac4b195250f061e4424c9573017a50cc39294570cd21a3c7a28d9f150e2a14a468e951a3a229aa2bc4bb09a21c9439093d1116e1864a2b9518aae72dfc1bc8bacaae3018447184d10976542c9e8556f977a071c5c9556d816200fa85bd0b71781559e5df8bb50c622ec2aabcbb907fe2f2a8ceca23233955069db85d8a33b02246cf90549dc739a45de4a238d761e3435d87831445351606b85ba94471aec3888a23147314148ce4a2380c21aec38887251bae3b8c51187911472559c4b084971a8a12ec26887212aae550445b85db016603b401f831f2055550645d85d12a82005488d8615016e55ac0368163006155ae138956985da0acaaa0d56529c1351604480872a8221546a2845d03061862ab3c67d2aaa555e35d8dd72acd28e6aab85051471555e35d8a230f223b8c39287110e4240b4aab8346aacf125caad84bb09a21c94388861927a2175c45b80b1007e559695e94c8aac74af40ed5561807e01041b14e2f8a0a38ba9acd359172d427684e8bceaabf0c6c1a34a239bae1aec392872109a212ec3c88497017a557c9ea8a232a45557e816831b2a4554d615483f69dc73b8ca9a86bb0f22125c96f902aaabb19f4a2b4ee38d761e0c7715557916e0c7c19094cf01064ac2771c3f12106375ca9a86bb0e4a1c4439084d10976556ca2b8ee3063e555a771c68f07e222ec77185d1002a446c30a80b701964b4aa2bc61928ae175aaadc0892a821a4c30c55578642406aa9ad5351bae1aec05e95572ab31e4424b92df28a5555e26884bb0cfa4f8a511d0b5064a0c9c51181c714c95556282867f0c2d3b8ea6492bd05463b8aa64c7bb1fda532442a55358d760fc418d872109a212eca915533872e54b60bb812884db0e6c1cc82bf04d9544e097806caa1f23c4a9953d98f224f62a7fc01502665296a9d806ca8bf0f0c5d753bb905e2522958cb3906ee47627f4c15f1fd146de5fb8c8b17e945c60b491b69f6b019c0998ee381060a0257fcd9f20261a544a448a7a8661dac1dc879127ba3ed4a2f4875a62e07a23a4cb1f1d522bfa35dc74929fe21d435d808920aa367c27f83f3275e341445f84d1099a246c45389670d0645c430c48a78e9253fc35d905507e6134488a80891b3e13fc9d784d522ea1a5c30c817d030a046c88046bb8e9253fc43a8061114e4eeca8788bf18d2246ca4d8aa30d7619fc890952102d213fc036917509aa0aa415682a325621e54a8994b524ee534c45a88b906ce529477155139fda095aa87d3bb0e9253fc1f995038cfa185a9ddc8a70e9253fc43a84d109764eec45f84951236526c9eb869112cd3b8e7718a70a9a702ac01f53bba9fe0fcca968616a5634eec453c74929fe543c33e874929fe543c43a806108fe1dac45384d10976544c24e83f300d201ac30e813f00360a1c34880bd0cc2515408f90fb1e2619a434785db2a0a53ec457891b1246259c1dc845107ca0b74a16820b28ba47ec4938a87150a3a544f2873f1d062ee2453c74929fe229c45f92b0a3f72e8c5d38e231751229e3a494ff093a0fcc25d806909a2187487d93a88e93229ca6987490d06186426884cd22e11d26453867d0e91446e3dc82d50f811d2643a8749114e446ca6980612a06185c30c84d1099a258c28284ff07e61b2ca4d815b035622c445788b3118e01b487d94fb06ce09c43dd91fb2a370dcc1c18b4ea8db2edc2b48ba2a237534c3408c6d0c2e186426884cd09fe0fcc365817d02b6526ca7d806d116254ea453d51b0d26229a805c5bb116602da453c8750e9254d43c584d10976546c6eb952d092a2584030868f00c6229c45888af1166176c88d806d04e21eec16c9545010651b4805511b90ea1d24a9a878b09761344a8d8dd712c2229c45785db0d1e018c030911b01f203b496982f108b2059422f554daa9a205c5d48ea5177955365dc8ea51749446e43a87492a6a12ec268951b1bae258445388af0bb654b446385b500c2542c07e8f8b034a3092453c78b0d1e018c26884bb2a5a125426a8061114e16ec32492990c1e184413895170f82020ca3688b9016e402e076900a914f1a3c031954d114e0bac13887bb05b2446c45b951f2aa707b412b511baa9a548c88d4063802a018a88dc06704e21eec16c9545010603348054ecb980e446c765406394da355400b8063265d5546138954b0105229eaa6806d01ae05a40688163114d553645a86f92a3d229e45380832a9a22dc19292650bb55536a91954c914f005c453554f85021eeaaa6c083296a0b3c22e92d2a3f72e548fd8b8caa5b378424e83f300d201ac30e90fb1fce006ca96925eaa9708640ed55499752551e1b98b92aa3b0054a8e5543a96a020aa8eca6d1aaa005c51a80210faa)) (q (ReplayFast.packedGroup 6 0x18543a58a3907420edc13b827d00da05a4ad59117291d0e8619583a10106216a670d58b0c2a0ec41958ce0aa5f537c1d852afa4564154957838114c950963c69424a9bf0c8c81554c98c3a0e943e054258e221c841d1908520160c1c35d8061092e28e4348958b0c2a50943a5c3290e95509651c952f116e0edc13b827d119601b288bc18d016d29c634b832b027a2b1ca4743a3a10a402c35d830700c232b430b861925b6563c282827714e212ec26891170f260e8c1d7924586523386ad49244874709dc09d8cad07460ab4a7a94c90df2561a538c307210a1aec96d827700c21c44392911714e20ebc159832305ee3092538c6170a0a186409d92db04ee1eec7f68cad07460f44aa8954519c229c288bc6bb210a4b6c13b8cad00c2445c1d783290646538288bd0850d764b6c18395b0a10b537c3c990850d76537c1839425222e2482a12c3d520594216a6f8793210950466038c15189a306a842d5af060e1aeca08908520aa56b419480612b720ebc7cb8ae503b25092adcd02d210a187409a90550652006c1e8820900da125446480e32b82238cadc55c180361a3cadfd469205556ee5c692e5a5ca2f62a08d4df0d7656b4194830700c256dc3c995b286e350441b88c4d2b45537e80595af1bae1aecad68329060e01843b595bb210a4154a6f95bf12460ebc7cb88b1150650963479424ab7f1dac03086bb060e402cad795ad1bae56ec842905529be56fc457867d277956fe35d8061060e402cad795ad1bae56ec842876b20aa537c1ea8795065238f461254df8cd202f4194847f27f64ed47ea944d07720ebc13c94de9fab29e453989a919fa3f54aded45d124d56ee3ca83292b6e09cc1d782a907a256ec45a95bcab771e540f684d52b7622c4aded54504363092addc8bb03aa095aa7ec83d12aa53f2adcc329256556be35d95ad20160c1c03087912b5d56de30b86190a4a04d403655b5974e10045e655af8e421c441948725092e56bc842861d026a01b4ad9c273075e56c61e8902cab5f0ca430b86191b3e04d4045806d2b2e317411955ad8d765254842922b00c20c1cad5ca652b5300fc020837306c629baa97c8bb0656541a805c6bb00c254bc4fb8acd20160ca413f80172b4f04ec1db558f8d76185c96d852507ba4eba805c78b2a5e563c35d8acd0de20c1c26884bb2812402c470902aa017541c195813d2456523c45d83f3031a16d4805552f8f0e54baad1cb912b430dcc5d3552fab1e1aec18380612b42234409e952f2b361e2cad14f959cd220547ca55a58ab215743b455a38dea0ca44688135092a01b413983af055a565c114902aab3711fca4a86692b3554be46c952eab43563c35d830708fe12741f9806b0f1648ac82a8617041219a4348959b0d1e0ca437a9425044e005aacdca350042299c7118a68ab2f09cc0ed558f8f0a1aec3908711060e5626912902aaa13091c16e548b81060214040948aa5074a0c5d454f3979610045d254dda9ba2f7a6ceca4d0f3d1d2e13f83b6860f1aec030831d060e231c3a585310b624a649048d9d294150465d18bc908025042a1bc31d079e473a3a5d4370e95502e5e487cd1799298e24d94a08e971aec18388c700c216ec06d940b0d760c1c0309223118e16ec06d80d30e96126424a831d241201b41d78273146a29ac5318ddf14a91d2e03086bb060e15243a588c70b76036ca05c31d092a482403683af15a209bc09d95088e97231c2dd874b01a6036c911831d092a1e4c904806d075e09cc531838914511d2e3a580d301b60c7424a920900da0ebc13b82732b0e1a04a4a474b918e1c9424d920a860f1aec18394f31bc10c1ea1b8306868318c45ee4307ab1e127403584bb0d760184ac4922b0a920c74a0587870f16565c3a589612b36415418383cf075e09e41808458860f0c1ca04868f0681566e53b8a35004229acabbc0bd23211d2ea0580612aed0d0618e86f5002e089c13c942505ba0ebc1a0874b1175502eac786bb0a920184ac4922b063a11fc3b5959728161e4cacd8e7f0c2e4154347801704f20ebc1dc83cf2b3e5654a428c4d9ca6313471f559f96ea56761c28bc8ab3729dc5359593817a3a6aa05d58f0d76152425d80612b1248ac18e847f0ed61e54acc8e7f03de508ca7a80bd27f6198430b861d20aa19a434793b500c6564413c821905ba22d41d782df05e24e74a3483b928ba47ecac9940aab3300fc67c9586ab2f1aec03095892a0556565e6838516f1564e7ae9282ab23509410c8062a84b509400b558fa9e61aeaac6ce7f010a562e3dc911b10a953ce3928721063a125ca795589863a14941f992090e421c941d78ad1294204f43b3827704e651e2ac3c083010a0204031558586b22edaac1d4d32425560670c8fe6965b301c60d8c0f18322f8c5fe86d71f3a2cb2abfc8170e8555f6a9088d11b3e0224a284e43a23628e4721557b96fe2f4c1ba8bacaaf3313438254dd982e18c45fc48a78c3a415478446bb8d761c8439288a709a253743c88dd7017a1904a298ca307d6536c1a3557791b253d43a68f7ea9bb1aec3c694dc9de33bc469555759f3a2412aaccd2b1b2e2a52a6ecdd7114e537435d5557902e2a52a6ec4d10a621c9439084bb09321e44aab955929ba4b7c9e89571916e0d1aaacc0bd2ab219f4a295559a7c640aaaabc4cd097613442988963205a) (q (ReplayFast.packedGroup 6 0x14c41b8830724660fcc24e87250bca190c036941b0c3e04ec26884cd097601848968c5d0bae222c3ca86610abe0064175942507ae4adc612488b8c3e392c00f87930462222c4398dc5020a3f548154dd7a2ea0d1a581cff3216d1aee5dd8bc117722ebc7158b98860f0c1c24686ba860f375c18347119f861b0ca7a43078e4a00c42988061060e01b409a816d23fa0ec4194832b0c3e51e42839290860f1e3438887250062018425d84cd091a0e8433083070abe184c805430780c200c4388878d091a0e8418387250a6226043c8848d09a24f4487e88b704e6440c1d746c58d8a11721bec9051202535c58183c306f92c0e60a8b9116062f32445c61f0276222c8198fe1003140ce2ba93c89117222c17794b89fab528418e82a12065312e4178c4a86e30dc401885a329ed0dc601886472532168c392806106e2126425d8795099a122c35d8fd50cc2402c09e8613027617542eb95870abe22d445b90db04e60864aa24fd58c8e4a641d088b90df245cc09e95868743506c13b86130a0a3f548b983a107650dc62458370a20f09bca5c43718e4a00c42d18531093212ec2ea88b7116a4f8c32392990c42018423f876b0d760c1c3c991fd027a184c87e941b04e651141d783b9256e0dc287ec0432655402e30f8fd522e60caca3c420fa81e2dec6058ba9041e4f0a7f3d2b707651c968838691006248dc7f387250c82402c23f876b091a336e33493b3017a19a44748e9b280e2fcc5fc8e2317ed32ce16a82d11f8d003e460800e8e4b441c91680610062184491b8ca31fce362465982ef10b2402c298876b244a1e1c3c992af017a51543348cdb205a23043924cdb817a4e72392cf1308fe40b4acf8725001e2a1c4d4870903ba4ebc66d8c2f21f94abe4ad92459a0a1162659c3dd196548b6018923719463f9c34a8697129a133400c883d245948de80591071fce00c4334862108fe1dac33e92370d224fec24693b328464ed4a2280bd120229cc67e8e9b2176249a91bc0310a62402c33e866702da05ac0338fe7003e18440308691244a1e4c1019237068a4faa91bcad12a5d48962468fe6a42b0c6c45d51079fce11d4018860f22363622805c48b1fcf00c403086bb060e14c430891fd1fce1274805832b24893f9e298861123fa134494c8fd522e60cac7fb4fd5865209cc1db4d898d1e1a4c00c4c618cfe1a0c00c4b2d863a22ea583cba10c622e721a0c34117ed22261d782c908b1221e95b888900d90e8e1fc83ae80630e8c23980310c2d1c868dd9518840b221c3654031874611cc00e8061040a00c430e90551fce46ec0ad8921124631a439088c10d22415430e8b2d0cfa259c583878b27d52c1e3ca8d890d1e2c1a596c95b287d288e74d8b728ea3236495c40318d220e8c239861d040a00747f3815b08ea4214a1990550cd2018423f876b091a288ca1193b50062258c26884cd09161b4c9d9868f0032441c3c580bd165a3f549c1875118c2387c9898b8aa20f02f447485e316e60e145e34031803a3f9c0ad8067237611d423880310f2a3d144b0845d233e209c7e34031806219fc6c48018944701841d1820508e6123430e801d1fce056c03390552376548400f8a230f26080c90a4d9591c2441a511c03112be19fc22e82f500311c965118926840b0e8c24483a308e6187409a820520aa018403683dd124622cc95742058d2208121d2cd9525c108161d184730c3a04d482a820509161224392868f003211d4030806d04de1e2c1d2831d206748241d74d95a46e0eba392c4750e421c943c28491244a482c8154c4d925636547349282911309bcab44205840a0e8c2398475210a187409a90550cd2018423f876b111212242458c4d00da0ee4819831d255f50441d75033a7663c4ca1180bd27f623248198a872b7a3174a16503393521c148194889891a0e8a102c3a308e6415430e8205255d0e964649588840b04d410283a5111212249044889911221cc03094c909124adaa64c965205a309433f80192957087c16e420580c2081418e83af0912504403642058f260812a12c26f2a120aca102c48d003e0814244806d25c2504613794aaa79f30c49d7c37706f22db2957c3a308e6187482a813500c24abc18e848900da48241d7826f053e445c00c52af874611cc30e9055091a04d426684890f2601b4881801f040a4abc00c826f05de0aca957c55d18e640b288bc54f0aba224a881d2b7205936565e68d95174d421682a8a3922360062805c7210e2222ea626d3fb1e265044a2e900b124e51ec4698c09189a2ffa805ca87150a26a468e944d22053b269fd93ce926f2e5c5c78ef917210e8e842900b0d760c1c03083a3222e563c95784bb126e3b24a64852523ca563c42d8a712b3124de03086bb210a0e8cac783071d92402c88b92af0976018435d90850746563c51c93af2456562c3dc8937124256629d7d0852016445c95784bb00c21aec1d1958f0a4a18549d783b106565662957c793255e018435d90850746563c1839424ab1f39fc30a874aa84b5094764c8b511723b249158a65008200fc1b6837314dd3b2645c86151d915096a64852529921854a6f83b704ee01b41e9902ca55f421435d806118a61e4c9574c538652314a957d117097613441d190850d760c1c03092af0a4a18541f992a7076216ec45b951ea22f1e44a12485ba992) (ReplayFast.packedGroup 6 0x204041919ca797238c52553c181b653da9c1c3bd061a0e5a87bc38121ed4d1e31e948c8e270c6c4718a4b0dda1bbc3899583271d4bf64718ff314951c3e38e803080fb080438f871b0e1e1fbc8bc813525fa524403e92b720654bf609a831d241253447af83b49f134adc30e87af0a0e0ed4465832929c131365ca8c2b86e62eaa387c2010e361c3c62e91d70f1a080438d871f0e3a1c3c3c88d87063a4fec3e280bd25fa202c294853527ba55cc30b8669189a2a147c48c2aa5fb0c7403592fca46b517466251d784021c6c387879129d145ae1e882a5075d441e2e88b96a0670c8c9a34d99a53218621efc42d085210ac00a83de99c3523c65643df885610b41ef488ba20e31aa1efd46b23b10e8634a9234841f20ec449420186e2083c45e82010dd61cdc4458ce11b323ae41d08ca314560f7c03684ff245656321d0c6eb055a53c41d08a2a9b331bac3c7887315ca1eea670c8bd28322d2242dc3dd194508063c882010e261e3410788bd10b64ef465183dd217e259c6c393cb117240cc49b485b8c822d242a4885a98eb109c212801684031e441078371117a1cdc445878d040207d46518b49277a216e4ae902c840322f439b888b15ca198410082ad124642fc465864112ce541c5728201055a232c62c885b082e105400c4a138276005a465c32b18e9222e2a481ff1945216e10082ad054e2b941d7888b064604ec9e0420f841e1bac3c6837110b6231418e873703fe07dc75c8d8f142638bcac584ff0c1e4824036932b1195284e3758eb923ae363c96d958d010a020404192b9253213fc509866690b7083c375878d1b3238bcac5850710b650540c7879122d5216e717958b0a0e185430784ff0e96216c6704d998f1a083c37583711d72475c6cc8723270607c4a74538394ca0e043c88a289b331bacac685050e6e22bc4598d9914ca0204041803f00824eaa8ebc32b027a35f4656861f29e2505427f850500da4e0c00a4eb98a0e11f43dc855b2b15366673f827f03b614143dd82d910a9083e05e876b041e17445cb88c5063a366475c86ed0dde1c4c53488e9280e034c1a54eb98ba22e5c46283710e6e07f462e95729b33083c2e88b97118a366437686ef0e2629a47f0806b2415366610780bd0ba22e5c46283710ed61cdc0ff81f729bd17461c0879116fd083e10785d10e260c744628d8706961e4437686ef29a622d490993af25a6032c8eb4a559b3224a22e8c20f0f1a4fec05e95090cd256f45428d1d0f1a0dc4462873703ee07fc18e88bb27f602f41b8876b11d2178475c85b714aa04f47ea833f0ba202da52ac31d06e229547ea861d29da482252ac371026a18540368537098215dc23e8a55004229dc76c8a6a9d730c74310861125324ae47ea8eb9288d54261078371118a1cdc0fb81ff017a1daca6fcfe129be23a2a7bd2990b7d3f8618e813d1fc232b2a6fc5e129be186430b813500da53b627d8523008600f426f54df8bc20c747f08613273a43f2107c791041d5326a6985bca97339c45a954a38c32185c09a84fb00d9511624f8eaea7d718849d9c4e90c2d083ea76820f116a22e43778937027a0edc8b9828305a20d948154d7d827a32b48b983b10c3e4a6495c816d0a4e199a49bc6ef0dda22e445a8725008228a41b6837923ad083e3b5878d29da0dc46be8669126e1cdc572820f02765112107c669126e1cdc57280bd27f656f45448d8b29da517433093b304020ca40e483b7075e04d4308861507f24adc29b85610a9e005c16e8c5d05be219c1074937817a4feca768936a787098c1d74937916622bcade8a871d2a40ac1b2820b278624dc1c08b7719162de26bed4ed06e235f409d93eb0e6e2b94a22c88b06520eda9f5c8b322e64faa6becd7d0e4653a2a12d299238716fc8e185b6a8234ae49da53b395ca0ab49d953c184620b7400c53b3a9da537c1d74c5998b202126bec78d06e21cdc45988af06e253b49d993eb027a04d40368d7d003e4f04adf53c98d92114c36553c18ad613dc25493c09afb53b49f593c91af94fae4598e8907614f2609e8135010601b427d939d894a11f26bec8b3273a0a0c6be53b386e201ac03393b3110e40b29dac6cf09ae1b329d9c8b329da45cc09e95b3273b22cc457822f18b6436c86f836d06f2476262dcc5b0109222e572888b040145ae00b801522d640c29c1c18b02d602da900c32324013c9e4198f26a65750547d252b98c7e528a957c5f527414a4628288310f7148de31e85b6a45b2df41c48b62a44b0c74461801b027a32b40698fe10c8a07fca504ff391c64cc47f95137a2e64a62883c5010109440e2808018a06704f41d8500b80d644da7f9c8b50e4a177a7f0c61f0a4e48247eacad1076a0b4c1414e2b8e4a22ea1fcc2ad07f1222e15683b28e4b1bb4377803e874b006409d861e86e312ec018872509a25022183d4090bea3a2a018c4d1097653d40184061928e22bc48e403186e20c1c1f980310e4a222c326806109761344a57406186e20c1c1f980310a621274392888b0c3e328c2669233097601841ee941b02760e943ca86610abe00641759424874b0dc418383f3006214c424e87251116187c09d8ca307ba134426684bb00c21e4c1d2912d12390e9643991070749222e1b88307006212ec39280610bca1c440188371060e1c942f2864307e6134425d94af0062))))) (q (q (q (ReplayFast.packedGroup 6 0x42361d883af026a3832840c8f722b933d63f4837119e941763348b9d21522d5275acba121522d6274fc31b11c612a4252932d109a51a2576c6f715d931ce2be895f18e64e8436888311066068c8e44e53a9722e6a639c57d12be394c3f58c729ca701b40d494109c6b4b7c18d8413243a0ebc706c27700d933d63f484ff0c7e14da28ecd1d1a961f7c94e851d1d41290665192da8b2f13fc29b43cb879638d211dc0bd0ed6290411d859716f256541bc8389174e2d7c18d938b2ad2473a623c5f9246d26563b5847f1d3e00c22cbc59716f11c5615087148b2f2f7447494ed0bc2179c1bc8b5f20de2e9a2a2c8c70bf218f4706448389061f7c382423b91e6290403e80bd0ed608ec5bb8bff0a8a26542cb8c0d118237644f6c38517952656542892b06f20e241fd8ba516ba1e9618d90e68b2f352c68e8e531d6a11fc474859707122f6c9c58b5c8a8b1dac33488e90bc20de41c49105174908ee4798a4100fa02f43b5860110424b7411d8a9d162a15144938ef9150e082c74a8de302b22df44608dd916da4ebc1c38b691afe2d2a0acc8f3124e2a145268d1d150e26a40ac8ecd1ca638fc661851d0532055c2a1905d2021151633487a5118237645b693af070e2da42a28b4a8f4b19a44108b7d11d217849f58a43150a39246f18edf06aa127c9f18b68847723cc1c28379071208ec4608dd917362d4c3d28ef9041635fa3d2c6690a8b23a4207c5e120dd08ee1bc88211e2608ec334840f163a560c5a1423b87120e1441088f3124e3be4543823b13523a54766870926fe2f445b1847f271653a2207c379070a20844798f130c0256242a28a43150a378c76f9081146e24fc64d840e8a8b0de433483890c02352c68e8cf511d217842a286a1975641bc5b145459ca62b7475a8e3f0a3a1a842cb81570c75103e2a2840f057e311c8468469094213c450389fe881f151401d817b00f2266c4f68a01081e4e14250899508d20e4c3d250818cd20e24724823b1d9a4dfc84094e8ab1319a44108bd11736560e18d93eb11c621e29c2c54508d711ac25052dd80fa2dd4520876b25ba231c1c2837907122f245d18b5b0636473c9c29569a5be14cc0184e0d9c1a16da96ecbd907122d6c9e192dd1c9154664af8dc5835637129e1ca4913be4b9a520d51914824f0aab2c17d02b606b2830c57d0be61b22520c8f3148202f43b58821205a376445788b32aca2d9c15e9061148e2a24474902b124e1784ab490f6a0c32d9c724906104160d945c05565904223cc1c09565148e2a24474902b0706249c2f08b4b2ad319a483755659c92082c815838306d203cc5a553cd8b7e17f48804a41a0a240b403e876b14824f34a8c55098c7a47aa9e6d3c3205616349fd8f13017a180441095652a12352c68e8a4d279a3b3467a8eb51c7e330c28e829902ae39b44f989fb140a01640399010aa1320845218a851bc6249c24f86692a1155965ba952f87022e32520ca412a332de41c08b90948329049e1cb7722970e045c7487994862a1472488791dbd290681593fb1e2602f441088e32296290c5428de311d2249c24f85e11481452e4108d4b1a3a2934a8c85412b763b3471f87cd22960ee43cf832308264f0aa8cc8210cfa4facadd55098bde4f8a9f5ca4d1a3a3ad49f58cc2aa0f34242be85f90c7a47ac102887b02fa056c1b881ad09be04342dc54f7894a010aa76cbdd0cfa3a6c5fb54e996fa511c1c485dd16c553867388b50a5ab4cb41b35235a5aa420caaf49f9870a0e1c5a5471386fe2e5a100c20103fe328c5154201855a1fb437581f722ea13fc92f407da46a080403e88bd0e1e27e418d871303fa0d2caaf83ed22ea348c3258737116a1bb4377952129a613dc1b38d03243e2c5a389c9f90e2648d24fcc791040201f405e902d13f22574a2952358f22524403e870f246a348c38f83ed27bb537c80b5235917a48d449183e5279d48d645e864b194645d40ff873711720d1a8ebcbbd0ad22ea235dceff0d75080603e88bd0402200438f920b23ad457e5288a88a20f0e145e6407d8f22457c03e8713220d457e3c8807d2ae5418e33e85f30bad27be30f816122f1163e0fe88c50dd6457c39b438f81d600fa03ec79100fa1c4c9ee407da7ba231403e94170f1a1c3c05e876b0f220e3c37594bf11d2178480b8c3d0b1e2a1468e906317562da45ce838524ce27bc5cd50638e1e23143b588e90bc230f43758379275e2df45b78e9b16e627be33e89ef29b6418c38f87ef2409418e37588c50e6e48d40ff81f70a0a497a2c7c76b202e23a4a70906306f2163c40b8b76a9c31c3c46285e1187a1dac3008569198a249c77f8ae3163a2e742038409291e14e491a871f0fde45e496f94df81aa0d1291ac6eb118a3ae439b958b29b607fc27f92d6a0c72ea440b8ba48b1f0de45bd438f8c02517483194bf11d2178480b8c3d246a2a1468e94df1f563a84a708ba7174a2e7436f858f071d5386188837916ee2de45b7858f2251537ea72837916f61f245bc5235a8ba56f491a8569080e10245d38ae3163a2ea45d294e5173a14fca47ce9b0cf114fe29f854514b63a546f14e2f915e38bca35c5df098a1762717c8b301f203ec01f95650a0a38bc89e541982c2187a4f7cc411d7218844f753dd80fa1e343c893dc9fcb3f945c353dd817a40ac6c281c70a822d9c73890f6a33b) (ReplayFast.packedGroup 6 0x81403e80bd2bd5579eaf39190abd757ac8c8cc0b17fe2f6c8c88bf4abd7579c6018bf31db22f62af3c76b28b6579ca2355e98df2076aaf3c3592bc33a6c5fc4c23840a258c03e8c2322ce56ecaf095e5abc62f228b3c5f90c7a231c9a391210b6e036c2669166abc70dfc5c655e1a98a0d64aefcbcf1a570dfc5c94c238cfa34ac61195bb971e0dfc5e54c239a56081403e80bd18461dacadd55dd8d9213049f14c23a8b61dac05e88e90bce308c6128e531ce20dfc5a64d2b9a565766aec8bcaaaaf0c742f995872baa1b2490484c12aae0d1aaecc38706ee47c65ae8e71174934ae102896300fa02f4aec8d2b180630145e48bb7102e556431091f09a575764102896300fa1e5405e876b1a5622c445788b311d21784aea905923e251ac8968643257243ec26084a503f2187c368850b02fe06b486d80ed2aa1555e2f9912caa2f058c0b283489a570814a2d95d912c601f405e876b0be647c43218abd11d2179c69551f18be64ed436484c120c647c430c4f75916e3dd4a6d4d2ba57201f410289630be6575436b94170f2a02f46958a852a2e39c4a7795dcaa2f2d445a9955716c134ae95c86210be6352c68e89951a5639c4a779501288553be0fc887d29b653b4902801b0df2545c849955129dd5776a2e86ba9a572d445a98d2b16c55766102896300fa1e5405e876b2bb223a2aedc13501bd576618e85e12baa4824ac38345241622c4457912d20b251ac26084a529a61b440bf9590ab0f07e40f792b9294632b4ac355d58c7e15dc364545b97be0d645f0542790fa516c65693b50c324b6caaa958702fa0f5c0fc80630df2509c629545b863a18fc95c92090a8b07e41a342058f2608142a2807d180e303c05e945b178219f45fe85412baa574eae98bfca8b701f4102945b2bb22ff4aed906b17fa301c60794372bad576e10295d3817a574aaecc67d0a89516e1029400a737256c4908461034a35ba2a2c793040a516c5fe939b0a8a2f0403e8c07181e02f42a095d5abaa233caebcddf16c9575610280bd0a821dac94c88e917fa17a45b2938b01b2573693d8030a8b74e6cae6895f2a114e6e10280bd0ed62f8ca2d939b040a57343c9895f2bad4e6e102939b040a2f8c05e876b2baa516a0efd04903be25aaaeac7932b9a4ae417d863f25be257c1028b7f2baa1182aebcb7f276a57560d593328a8b08142a2939aaba31fa4a74539b8f2641aa2a2c2052b9a01f46038c0f079e4e6ca1b8b652bae57442a295d4abaf303c31e95d59bbe2ff29cdd5cd040a02f43b58be311d2179c5b2939b28b5164e240859313e20c5c18a896aaba71daca2452e184e607cc97055978652565aae8ccad188229a413f832918a60ed40c381351f9e560aae6c2052b99573e19483b4ab9b1e4ca005091831e4242ae5c8b321ea04d4ae4c2d30761571e186899c8d7f0bd441986beab8b09bc1d74dfb8c8e22fc6fd86b5123635bc783815f11a216faae1c7ff07ce2482ae0c0191da556fe00d80deab7b07e412b55b99cf60cac45d4f7d91e63df2ab0c8e31c7a2134ab055b3812e024c35955b1917e16da71ec3251c7951d61ae9474ab5f0c8c20995ada56e4232ad4c2f92b5156ae17e895f25be1162ad4c3e112be1162acfc6330fbe3a829ffc7eb27fd08163c98204ab33231c1eb81f9063a0d1a3f0c7e1077e3eaaac7c0850a155636480809f2acd562663885b8ab071be49489583002d4a8600f86f72541560e41994b4aad3257c686552f83da09d4159552b83561182a83c6f70a0e2ba2a76d0fd29b6032c076918f069553a627f8e7ea42313fc0b5806c9afb0cac6be9211002952e672384ff0f8151860b58344a82304d430f4e47863a391c03653ff87ae0be413b81f905654eb68ba891ea29722fc88e501f8df20ca480f4a239cfe314c439c4ff256d08ee1958d7c840b01f411d8a2310e62dd410287eb1f9e452ca97420580fa21cc5ba82052a5d3e2694c92da840b21cc03e823b144608141b880bd0ed64e2ca024af384ea4ffa43ec6f70a0e4e72439c23b1446441443987eb10f621f47e7929915e602f48a5854125323614816813507a640cc7c4514ba532231c9e080db28c12bce2fc86d30352058ca95912090e7288c4398b7722960dc49c5838916b921ce3b580bd0476288c8828371040a21cc5798b73275a15045b592b72056104c191908ca75b4e2c6ef8b4a95e71dac05e807d0476288c8828371040a21cc579854120560e0487b93859706466e471919a95e71dac1b88873118e4e2c47485e1202e16f44718af306364fcc7c88ff690e74e144398b72a70b40b49c5838511d22f1c2f48b52a5bb0c74904908c840b19f410251058fd213fc2bc84950c8a14da439cddf205a4e2c5a542058bf218f468491eb040a5554620887b10e6257c0ad817d06e2541c0d694b50b72033402150df802a437a29ec53d0e7933d68468fcd275931ce46091751245288e11d80bd0ed644145b78a2316de1dac2be8cf525ba2db447485e10bce19f463952dd887e4ebc1c38b691ce22d2a882c385017a1dac8828bc306f20e041c48b9d170e2d54474831b0bc2238c87392dd20dd44161c29105017a1dac1bc838107123a6c5e38b8b17422d6475a88e30636439c96ec68f265948de4cb86b122bb282c0225105847602f41c28379071219f42be8cf50ed623a472985e118e5)) (q (ReplayFast.packedGroup 6 0x2621a1c0470356047448083c70c4207e41a186cb079b15dc96b43c597a60ddc1c38bad078339c45b2429980fa08142f9867d00c6306c6038c0f1832352c64681dd0dae26543b58ecb1a3a1f545868acb168e1e5405e832f078a10fc0bc8be30906147414c8f9d0782361c20b841520b24cba14ccd1d1206240414c8639079a164c4c5451d8cfa17cc7ba81ab008e046c07883c727f63e7443e8d8729da22c482c9590878f17cc4818901077218841a386cb098244b21e2c32f00fa08142f9867d00c6301c60786d71a96265460d8c19191a34743ea8acb168e1e5411b876b17a6258c61f91672baa2f045f192092aae120c31092b9156e0f1448083c727f6263c43e942704ee26e489688cb03d206dc021406380c601f428e8c23040a1e5405e876b1a5623a42f08ded2862011c4ed4d2b80c601f428e8bf3184602f43b588e91d3637b40ac8bd8957b573494c451d840a018c611807d0f2a02f43b5851d157a366c6954e4197f617a45b14d9b817a01f410287951846018c28e8abd0ed617dc6cd8b9506e62eac83780f30d1e1a4c1ae8a6c9b370d645fa8b8f11d20dcc5d2904701e61a3c349835d1aa92af65c98abd1af30e0c5b04abd8bee011c1b98ba913b741bc0798e8503061a3ca82835d002a129400b80428a3b1dac4ed8abd0a3a0564695cd7906b238ea28ecabd0ed614748c841598bee4e2c0ac848b29b52af66058f1717f22af460586d70ed6366c54389a9132a3a6c6954d9b8ed6249c74d8bdf286e056418d954c9a574e2c5ef49db8ed6276c6958d9b1c772fd473b8b5c9b371dac1ac8d7997f639dc5b14d2b98162fe455ecddf16c1276e33485f71eea0564af347e186b22fe228ec359288d05669c588cf1c82473a031cc23040a01f43ca80bd00c630144758bff1806205c3b581591dea2a1c4ee88e90fc219f43b58179283a14745ec415982b21f865c687e1103f0e0c5ad47e19ce250c20acc67d0ed605e45ec8159150e277497388e90a3b179c5ad41598be619f45ff8c03102e30147b683fb02b20f04a3693e311c6213425484a51c7a46721e0c67d079e561c568823b2bb60d120accf6d02f60fec2f98af916661a7c30081ab008e39c408d8ba328da03c440f83cf15a219e40ac853921b5018e611820500fa1e5405e8063181630343ea851d0fc217cc33e8c0d11d6302c3b5817917b623a42f38b5d035639c41e08ba51d763bd43108a890d96362c2b088608a3b303460587d50ed623a428e87e1971e0e0c1b991f08a3b17cc3348c0d11d6302c3b5817917b6179c5ae81ab008e39c408d8ba501e20f0428e8a85151234746c5890110c218842b086ca8a3b2bf459b869f0c02207c7b6856907f605ec5dc8679079e14e463381591aa90f0602385f30356046c078881128ba17cc7ba93470356011c08e811b019603541e086f715790f06a6981ef0df234ac87d8d290c323554aa892b882b30bc40d58047023a115c20a945080c7308c102807d0f2a02f43b5806311d2178433e815916c6179c1c18be102f22e520acc67d182e205c36b876b02b105e628e817882b306ac0238e71023a046c5d580ab01e20dcc5ca8159150e2a244d48e951b1626545648f43093e082c1e041598ad205645df84a9094a010cac390db081708649b643c18bfe06ac023811d09be03542b0857710ce01b416f95bc82b317cc89693e3175615a45df95871b0d018e36b8c23040a01f43ca80bd0ed618041ac88eb167e2b14031863d0bf20f042058927150e26a474a89951c221cf462385b90416056445788b3118e30445c9955507060dcc5b08ba9019a3cb41b4836508364532205c67d08150f061ac8669078214762fc863d092a15dc62385b90d96231c68481ab2201102e31e945d0c2e13fc1e0c17917260e0c1b990f316c105e62fc863d118e3dd47a38c472b0e3d12031c8eb06b21b5c611820500fa1e5405e876b28b6018c47485e10bce19f45b081ab008e39c408e811b1752039c07880ed06e62e4c7ba81790782249c51b8a87150a2654205417981aa19f47ba80ed01e2039c738881128ba35e455e94d3215a07bc4ee8d2b150e5532031c20528b623ac1ac86d7184601f43ca80bd0ed619a447485e10bce2d840d580471ce2371c08e8ba901ce03c4076837317263dd40bc83c1146e26540318a87150a102e4ee8e9527d6384439e8c1106a6127c6bc887d115a137ca6990ad0b2215c40f790092a39018e5d48669160a2cfc34f86011eda475c1fd817b08160f3c22b867905ee0bc429c92b92946018a1e0ccfd19ba3db41aa8e1082f30d64a2d876b11d2179c5b085e1008e06ac08e8e7117520dcc5c980d50cd23dd46e380ed01e2039c5828ac5167e23ac36b860110225174414882b1af2523c0bc8abd29a642b40db81ef13b634ac68e89e50a3a2ef43f08e8306220f0471d89f0957b21f428393d1157a366c3e150ad8be606ac02385dd1b8e04745d480ed29a635e40f78d2b177a4fc41ab8d290416558a695cccd0a0a5642611c20500fa1e5405e8c232bd634ac6018bc9070e0ddc1bf8b5b17462e3493890ac9a571dac6958c0b17962fd4474927106ee17a41bf8ba516ba42b45c74d2b9a562f44a618d2b17f62f443b588e906ee17842f48bab215a2d8a695c359179e2fe469583590ed623a46ef83770bc22d845d490ad81b2011c85655eb9846) (ReplayFast.packedGroup 6 0x69408e811b01ae0574694857f0c3a18641f98fa098432a0c03e82050f2a018c0248917008e02641b88c691242248c45888af11663ae47218a3909fe556c7268c211fca3a14079844d06cd30862f18c2117163b4c1b99415206e499a541c07d040a1e5403180490c8e328c3fa82f72a5e0dc403e82050f2a018c0248917008e026443e8e4d18423f9474280f3150641ba610c04701fe178c5358b8b01da0dcc08d92671d6a2a0e0cf9474923304f404244d7817a1dac6388205017a01f43ca80630092135c60886d7122e1dacaf08bdf0c8e22fc95685bb0b6e035c24a848b2afa2654acd8a37065233f476f803100da0fec8b544d792320f54682805b0c9613fc1b8853709ae15acac588b1123654842298f8a92331dac638891717f2011c3b58919150631bc0d2811d01ae336a541cbf90ed631a466d49198ed6191c66d491792ba06ac2ff912480bb1dac02e4049840a2a0c4b38e2f0ed602f403e80990092018c7a3891712320ac47a083ef00da3304299922b21ea50946104f47840a2a0c4b380bd0132018c7af8f47123543d687a8f5f117e417a717c0bd040a018c04c8a8312ce1dac7af891f116638ba7afc76b0c8e3d7a87ac76b05d53d7e175876b18430dfc5e18e9b178d0bae6108b8680bb2a1c54489a91d2a362c02e40498132018c7af804918de0594add807d040a1e5402380991c9a17847428c248093081454189671ebe012403e8795008e026403180bd0ed60dc448d88b11d72390c27f91e505d6418c1f7816521e705a4856c5f71f15418e15682a904ad411e45f8c469ebf012403182051506259c48f8f47916602f43b58e2f98e201f41028795008e026461290e701e63a1490f90cc9b3704d47af90f4950702647388c248b9b035c890405d90c215843b586d7102e265402e40498132018c03e82050f2a02f43b58ca30c821fd42e6804905460aa4644804704ae0bae0238c25043623a402085e101d6046c4268181219901262e6820500c619044b38ca30fea193403e8795008e421c45880492a5e0acc12b820500c62a0c65187f506e222c475c82d1046a539c71740498fea012417592770f82155c42a4cdb9d362f7a541c8b31162328c3fa864b29e233d22e6c20500c619044b38ca30fea193404c807d0f2a2a0c12382ad210e22c445788b324ee1f042ab8855282a0d946124545aa0619f42948f750a8a2022129c3c112ce276c35d409980c6230403e82050f2a02f404c83e51b363d1466d89231e82094c6c38347068a0c84453831f01be51e488e42538ed6094c63885cc9e8b23041f28abd008e3b2e76589231e82011c2fb88cf0b9a361c1a388a729b6285c1f9847709bd17360fc81ef00da14bc299852909be187430b84a50b9a38647fb4ecb87ca23043258ca303f20bdcade93d5068e0c7c11a82d705a2116448782b29b37018c04c807d040a1e5405e876b1846336c6cd8d2a9cc73a6c5ed4d2b87ca23041a38345063e34aa6cdccdb03de23a42f08d2b0a9a504c45b94db1eea129434991969a570f9446089230fe631bc3fa8d2b019e5484283896c9a5704d47af8e4699b70f944608647194619340fc94e298470f9446080471846248c63780d5034a17dc08e4c2387820f94460864b1946243c0fc82f72b7a55ac9ea952f04692af64ae8e62956f4ecc77946bb8c82230463783710d76248a4edc5ff01aa069c7c546bb918219048f791751222165e2bb85968133018c460807d040a1e5405e809912ce0f0428e86470bde44742dd891f07b655f228ec063040a259c03e87950a3a0f0446086bb1e7e246c48f8f4107b645d466092d30c3a238cac046bb9182192c651917503f2557c9694639979e164e1c38b608a3b018c10289670782230403e87950ed6011c2fb85930c96328c326851d03f211fc25d83f32416336ca5745938782230479f891b123e1a4c7a083db22ea06c46609521023914762fb80471182192c651917503f20d1c45c8321063e536c62c84a5078f15fc26f43c1918249548f740999182190433e8619013217cc33e9347188e12ec83193e31c9502662f9867d1eea1904a8183f301320f0403dd2d3118201ec9f18e7b08f21bec0e78f2e878317cc33e8f750c821864a8188c110fa13fc8ba8c730fea31bc3b38133069a07bc87e40998be619f47ba86410c32540c4608e71013206f41e0945507b6152409a83470a520f160fc806c8783517427482991de6294454489290d760fec7c18549026a30ea14ccbcd06ee2e9a0decbcf06ee2ea204cc5f30cfa3dd432086192a06230427f917529de1d9c1a4406380fa1dac0318099037a0a645cb934900c61dac05e807d040a02645fe8795037a0a6474d8be30bfa50b483780f30d1e1a4c1ae932e86872ba47c4429997fa301c60780bd1d362f8c0ac95d6837b018c5e9871300c602645fe807d180e303caeb806301322ff405e876b1d362f8c9c588cf01b22af204cc063013205e65cb942d07060f0204cc0bd040a01f4031876b11d20f143ca809916ca179c5f1867d02f1026605e820500fa018c3b588e9078a178460d8795268e06ac0238be3280e047408d80cb053203c47ba8a4301323e74ac38d87116244b482c84a52b22010a04cc5dd175a178460c8c0718361f5460786d7161a2b2c3b5834314f226a47658c8d0b22120445681bd06a60c4c39f8d6512de))) (q (q (ReplayFast.packedGroup 6 0x2f4024876b1e3f3c7c4744f45885e251278fc5e129ea1a4446d90e50bb130f6348818b1d9501ee0248691009230f44a980bd0ed623a404c85e11cc61e4c03d906f275e2e7261ed43f0092231c43d8371017a1dac47485e1187a53d42de88db28d64b4c25484a5235e4fe4a694ecb91b651aa75cc1a90d9d3ad6215901f01053a6e46e90b29cef52dc78f4e5d928618644578e43a8a216fa667cfb5027d308e4578c2319463972652c6f70a0e4212611c067105e22d4457927705463962389c8c700ce4f022a2c8af116e0d22129c6911979081621186971291026605e8c2111d101f6076803e80f702f474d93af0d223ad2031c6910bee43f4076946a80930814024807d00c602f43b5807b17fa094c04c8e9b17c6191c45f8545172e1c4c9a485fd223216dc299957d28762024191841322d51c4e0248545172e018c3b580bd00f62ff474d8be30c8e0dc4ad885fd2691151603180490ed602f403e82050f2a01ec5fe825301323d142a24099809201ec5fe8063017a1dac3898b97013231bc3268e9b17c622fc9a48a8381ae446248bc0470bee4f82175ca471b16206c70882b910c50266389825300f6018c03e82050f2a0dc448b8647117e16fc04c82ea922f012403d95d291a309dc5418c8914d11c4e024807b17fa02f43b58c230a8b39dc5b24253809201ec5fe820500c602f43b58bd312ce1c4c46086bb289101ee02480630c8201ec48b895d13824d3a03dc07d0092301c60782051832018c3ca80bd17a6094c468871317a6190403d88cf266d01ee33e85f30a8a3dd403d45458bfe230432095030a8a14a48ba48d197a61dac1b88713182a204c32088c10a9231cc49194550aee14dc2748ef3149e3a547578e4d093e1784aae425380922f4c389806300fa08140248bd30f2a094c99b46bb8c8e247c48d83db22ea14cc294851daa4216fa024c06300fa08143ca80bd0ed6012435d94050ed602f403e804917fe08143ca80630d76234460085f70a3a32946678a871d2a378c24f8c452861333e7be866920de50c2652c04711820f94765451d80fa01245e495e300fa08143ca80bd00c6012435d889d0a392346024807d017a08143ca80630d761dac468940481334ef44588eb90132390a468c04900fa02f4102879500c61dac0238c23171a23446528c6f034a23a42f08e852861329605e807d040a1e5403180490d762fcc6118b8d194a1dac1b888e91d361784ad88bd8994b1dac32392e49847018c03e82050f2a308c12946bb97fe1aec6008ca516b6333c6cdc3831719333e4608ccf07ca2af2667c3871791329648b8bc92bc6245c2ff80470c821dac9a389db17b24f0c6f1849f194a333c54389dd25cd333e7be8edf0cd20feca148f831876185a652c64106e231cc2bb84de8d771aec5c6881f0d762e3448b88d186fe2f2235dc8c10d762a8c4ed85eb97920e1c5ad459798de19346528d9b123d0bae9eb84ff2a41026627f85ea8093012404c8ce10ed602f4031809900920bac2cb8ccf224a22fc72685e10b762344ad84989931227ea768d1010b75333e3b580bd00c6026402482eb0b2e333c726837f0bc2546c1c18b5312ba19f4aee4ccfa1ea443c45f85f92242411c468d10111a1165e3b580bd00c6026402482eb1da2165c72685e12a36238c61088bf2296122c25d93d12a1654141ad95228b2f02f403180990092165c6378ed11c9a0dfc2f0838316a619f46674ed18ed62d34887876b1da22e1c45f8aa3070e2e12175c6470c820baa2cbc0490132018c102876b06e2165c82e8ce1017a3d7c8a580bd224b3934610ce631841443e67a88e89ebf517482390f51af2443c89285770a6e13a47af895d07aa374ca2a88af116645347798a4d10f2546a8a6c38316bd44966828f5ea21f24844ae8f5ea1eb2e1c7688b4ca0bb012404c80630ed6191c32080bd05d53e861c18b549cc717a42f38bd68b2f012404c859719c34de45c745eba7ae22c451c8d05254e105c2f545979cc6012404c8063017a3e841b8859722961dac175c2eb070630865aa8e9b16b117ae682892127ae22cc45892a726562c5ca78801719c200f4610459792ba165c2f9892123ca17aa7d0c04901323d1e7a38f5f87060dfc5a94f47970a0e1c5a64ed38c3251ac05891ba9d2f285c2bf85510f71398e03186410c8e012404c8e4d19ea0e0c717cb550bc62d6267acb8b0bd22d3266dcb8307062d42541c277119526566bc8b9289af0b440e8823480bb3a5c564404980fa08143ca80630092026405e805d171e26542fb891717ea1dac26b8e9b06e62f6c5d288bf0b76452c8cd957c932b1dac6388917008e26543f98c6f0c9a336a4cac91717ea1dac1b884d72296398a26bc6471cc5017605e807d040a1e5403180990092135c5418e2f0dae245c02380ff0ed617dc67a8ed31d3601748a58495132a202451b82f7055e337488782569c5f02f4102807d0f2a018c04c804909ae2a0c1b88917008e03fc3b585f719ea3b4c8a58e2e9da71dac3238e2f9d36017640b821517ba2ec43e3805d1efa15a482e4cf5902e2fdc5c587c700ba3df41b986691d692a0e05e876b18e22a0a610c20704ae0bc4225885519ea553a541c20500c6012454183d51a0a0fa402d864b09fe0dc429b84c10ad6562c45a93b0950701f4102879500c6012448b8047150630843f98c6f19b7) (ReplayFast.packedGroup 6 0x442430c8c4118da487c3dd84ff29fe52d46674c21971a1b5c5c7407f809201fc01843fd96720ff48ec407f80fe02f43b588e918421784837914318494f466a38432a2870f0446d93d110fa51ac7bf8fa3228600fc19080b11176186430f87ab1946244c0fc8d46992f328c489893783f2557a03fc8bf0c8e186471d8c410c2e04bc27f8c6f2a5100c60188937284a012403f88c5283901fe018893700fe0124a1388db192d509e49b94250092507681687232055325e2f98c9728d63dd4a148e2aa7b7156c2ab847d01094ace044808710a11c8e4ab8dc8849b17d407e407f926e00c438780490dd65094a13807f115e22cc391824d108e50728f8c95723bd01fe02488db009201fc423893700621baca1393da9ebf45e43d386431ebd01fe49b803100fe1c3c04391f10fe2501203fc049126e00c43759425284e1c3c03f88b711ba50ec38f91790c861864a2892b2a8771bac39b87b90f7647c427f850705423fac95c861880ff012449b80310dd6509438789431296255c03f8643205a310445d8619016a3e8c18d901aa84f211428286a12572185a555c6c31a99093602480310dd61c6c71388c5115e24dc4a59415155601244a18957284e0934612542786fe2ce2713c8451c4d501695c924b0c2d3d7e097861a926f00c403d80491ebe501449b88b111661c8c9368851201222bc05e876b28d650a401f93e3894a31c4a7a4937a7c601ec7af9405284e41dca12803100921dac46d946b285224dc45d80bd11d217846108f7520de40aaa14c0b119ca187c2938618a7c73d7c03d9405284e214404380310e1e012472188db27c5509e7af804924db156c93654258f2200c2a02cf5f00621c3c02486eb108a211c3c89405115e22cc391941d90fa51ac86d818501ee03ec01f861f04661ed40ed54058092236c0188f5f0092211c42293db8e1e1bac43e946b1176436c0c280f7007e187c0e687a70e6d4f061508c8893df141c62089ef25413d7e03d8f5f009202f43b588e90bc2495625494f4a3e31bac8f84feba96a53fc0414f5f809232f47af89689ecb1b7c7f54f5f91b63dfc9e0946a996b5364a66953c8d431414574407fa2f24952031c8dd27b6252a018cf5f017a01243b5803112ae018c5e888e9070e0ddc2f086a080c701240188cb5017a1dac031943311d2236c05e804900f61e544ab85e11e26576403f894b1022214416782d929ea1dac24f84c90e7a095c52181dd1a963474a258c8d289a2edc1dd8bc880ff17840248957009230f4a7a85d91eca2c5c26484c1059a10bc03f8257184a07e495c4063809200c44ab8cb5017a1dac0318847126623a42f08f658bb2436c07d938880c70124018895700f61e5403188b5115e22dc46e92d3184a276c9d8834703f24ae47b2806ca763326415183f4a45f2f248c8c3771745018e024803112ae32d4031894a956f06040c5811a80c701ec3ca804927a217cc43e8c3d28d653d458b90db09920b3421792d3184a018c0f7825680ff186436590fb034e392a018c0310ed6511c03d93b1100a0dc47898031196a1e5405e80490ed6236c03f9191102250cca118e13245e293c53c89010c4253749dc8ab7216548be05e8e950e7a23a404c849f0bc248ba9d8c031196a01249d8884712665012a0cc619030a51aaa02c76b0132078ca3553f183de0d129d8c07b196a012446d807e98ab13fc62a407f92d201244a584210846436ca354031996a01ec0248031100a0dc403f8d092762311c0438187115e21444a5407f80f600c44028371196a02f4024876b00fe2144499808727c61864a289588a7c702f43b586490c8a4f8647485e11cbf51aca7a90fb094a397a03fc07b12d2012403f842322cd01fe03d8969006220141b88cb5009201fc30c9451049717bc2dc407f8c921914823842122cd00c665a807b0f2a012403f89570c7a185c27f80310c7a185c6208d090f4e1ed43d883712762311c92581391166231c04083f103da076c125952e806317e4684863d0062061c0be894b0d9622bc2668c46806318f471d93b1115e00c426a894b101e2c5c15582af04ad01fe65a807b0f2a012403f8968a7874dec1b2506385ee115a71dd49b1c8501fe2c6876b11b617bca3593d129ea21f424f84c927823dfc408884721b603c407b80fb030a43f430c861f1b321be413a81ed0c421e9c17b82b32a6e0ee48318987041638ec53c911f00fe0dec5d54e3b817a3a543a18e3aa783108461e90da9e53347452689031e521e744098bbd187e2f3a64bc8db0952325a65ac0bd00921dac46d84a919694ece46d937ca76318f468485f928a216e263bc8f118ed4e0e41e842112914db6216823b01014a463759290a5e705f40ad94faa5cf04cc00a84f700d94b96293861ea5c323c49c152a78c3216fc0c394509c87390c30c52558dd650548f8c7bb1ca21cda8d7c505232e506463643438a0a0d0a8cec3d725c1308e4a6882f0fce308c4a151979f9e4a428b3c8db1efd23ee47d95c6a29b20f486d4ddd87f625221d0c8dd1bb901ee024807b12aa0e8289bc017003228d21d0c691074144965c8837f1799443e3089136a1eb231c2df8af1069607cc94c50b38682304a842c8dd25e5417664088dd20b90e8646d825328d60e848d7883d29d54176044808b107610cc4a45047a9f6006472f4fb5a206142a03dc07b1ebf)) (q (ReplayFast.packedGroup 6 0x4f0e20e93c2a7bb4f74815530d8b6255f23acc75926194cfe254933e9a2f23d468b53f3918e4fca971c8ef25c5498600f9260a4d71a449354b2991b22ca28b0c3d522c14a7e3c3929e98f302f463c4d2d918634b285fc8c1217d17362fd85cca9db19245414f7d91a63df29f0c8c527c13ad64238eb4a3e31a348f854e785ee56f260ac73b182929c65388caca673238499c54e3861a543aa4cd49918814fa647893e8a6bb236c9ae52c98d1a4b2256ac8bd15a9317e46f8c5e9ccf1bd47334a9f91b62a7a966c8c125994da63439368a9b32374590535191c64d42944c5352511491e37792469b6317dc6d8524391b2490a940c8af250147be46091eea493238c9244ce991be33a290ec31b243946564ab9194a14708ac85150058df24012581c38d160533964628ce4a99b256cae1538392aa4e0a03fc6ef00fd531e32395b09d57231c75546bb91821aea619c32f1865505e45e94c6a663238c9984b3d91c22cf297cc31f25f14936045924c927b230449e50118a2240428eec8d923b944be4ae912ea66b2494a0b51f592824cd28dfc473237d42e615891f490371fb485c42119036084439f50b9917a42e2948c7e52521530e050826ca96f1bac3f682010e6124464888fd722e952be29488089e371cbc78d847ca95b481c0fe826104ba0bc411a549b83fa557a903c1f7240d4bbe0fe92850e6a12349774a61904244a45428f0e930b2614530548f8dbe460aa3ad11b1ca21f02a36cd77129551a60e68730a8c7005400c913d1e3e01a4293813f0c311f865fd8bf317ea1f845fe545ba8b62f6206fc0ad02ba037aa25c5350a5a225aa24c541177150fe5c687c7172150ee70c9439803a3c7c30f50bf8c96328c8ba82af1239339685f8ce522e9509e157927b068e02bc06f490794e6241aa12d56f1831507616b8234a8330224a9f53e38a6a203a9f0c6ef1f3d4f4604080850106411a1e3c043010a0f1a9e6d46d180d3056a2e881318294f1600b94629c530c7c71453b5a9a62bc2963c2a705520d32939d2731201485690a8bc0a26f005489b526986222e6a90ad5851779450e0e480409f930c6c99694689c1f352c68e8e0e9f5f154c6384f7fa0022e5a769d3c5180d397e5ee882117c5374e32388bf1e7d32be46d8cbd195e251a672c8010c962d22657d26d20ed2aaea818aab18e3185c934861e922725447e49096898b3104a9c861883b3315457d40b591ba485203fc8bd100607d439b40318062012403d807f016a076445e89132566131479f86171266155c67286170c323b4c638831b195d339603d807f009200c405a81d9117a3394a63902c898b01ec6728049006201fc05a81d9117a244ca63864b0c9a4acc46d926d1cbe374c2628ff3279640b278fc5570a15244e018804900f601fc05a891303b132be45e89231a461c7c6574ecb979e2ea41ba8b7a99cb0124018807b00fe02d43c881d8995f05741a64a9783fa51ba489c049117a531c46d8f7f152e32bc30c86171d96244c6bb8c70995f012454b88db1efe22f4a63864b0c9a51ac87d861f122635dc672491391b63dfc61e80f906b6440c657803e816b02d4320894f0c2e3cfc2ab88af20ee251a0ecc07b00fe0764959804912263c7c30c86170aae31c646d8c709e3f244c03d807f03b24acc01880490c9619346e9d26d19c9244e03f81d90092244c30b85570c2e186446e80bd0ed651ac87d806927c6142a489c1d900fe00c4024864d0c96237405e876b24da4f820ecc0310092076445788c1128625444898c2498e351ac87d80b100d249d4252850a9227012401881d9115e250c4868c3d115e02f43b5914318e241b20ecc07b00fe00c402481d91e3e244c6e94f1f92a24b1c4a1491383b201ec3ca803119460fac0fc955f0092328c46d8cbd1efe2a5c48793d083b301ec03f80310092076479f861912a2244c6124dd38c32236ca358a9721f63b4c6e9491391ba244c70c91bb027e374e7a0892283b300c405e80490ed607644878f1e9aef02246bb41d9806201240ec89511ba5076602481d9187a3092672c8db28d6397c2fb8ce501f930f646e842f12950766018864d0c9601fc02481d9208e244c6124a9791b630f47bf491391ba10c44a541d98062193412a81d918490956044801d0a0204fc30f41d98ed601ec03f87950062012446e8943122602241b8864d194602f4a1c88bb1cf61bec09f81d9039e187c1598a170aa6095454b4ccf9456186415683c182be01b203fc03100f601fc3ca8049117a531c37587ed0e1e1cdc100902c80ff00c4024807f129e19049da80b5108a211c9798618816b19044a78faf115e3cfa03fc031017a01243b5807f12a23c7a03fc04900fe211c4228031016a22bc45988c10782186430b87a7199e30928a1d46b2832436a667cccf1fda005486d91bb06da24e44904ccfa43e06141b343c18062012405e876b121a3c7a05ac04900fe00c41e08f3f0c32310430b89330f6213fc3d388bb124631cc05a91bb26f63092647d3cd2b610f06024807f108e21140188ca30fea0dc464783c112663e8ca358ccf196303dc86d4c8f809202f43b58f1f00fe30940188913009224cc49c8ca30fea0dc43268c8f19620c941938ccf90fa00fca354c8f91721ec4a56836680ff00c4024807f12a2323c84b407f8062012403f88b1115e250c4a5890d1216) (q (ReplayFast.packedGroup 6 0xa261449402aaa344f4881963b2b1d32461928c909a4f22e423e4695935232321a1c695108a14141a1861f0dee2462532cd271d6a299481886f70d2a21141a1536d802a006401e4d2781125542532ceb526da2994818813d1a4d574e47688131eb551a637592528ef71dec6fe43fd87fa410a768cd9925323b42196c6eb025e04e48bc946906594caeae98fed265540866bb8433162e4082b29c0cd0b793c06a9085ba928310cc4a081870c3e459400e801f08f63c028b8c6951abd1d46210875081bb45c406e4d278d2a349a8b4d16910c1479e42191e6aca3588c23b9626a6174c2c578564f8a0e44f2b1fc8430f85574630f861702c2095234bc13b085a1a5c0438989063a1864b1f900b2ba13dee2538f7aac9b10ac92145179946145ab25c43b131137be6f780169d7b23ac75e8926ac9315642ae875eac8f13ec30e498993120edab22c2d105aa1d82b21c2770fd61eea84dd09b180d260609e8981195959063ad8890ac7f145c30c443780d210dab1ec50510823332b1dc5570aa6399a972c273076926069728980ac73589c58b8c7b0ec158deae48d7cac6b0b6c42941b591e606d28afc81511e61f1c36c81b58f3a457c7874191836a0642b19c04100861d92b18c4b118ad58be00c80172bc558b637986f52bc558ae3b2875f05b2214a9abd3570e9149862539260a17742ec5fe5629995a185ca4a8043007a285c27056278eca3fb43af5625894e123457656238aae154c3af43a98c3e04f41d49617117558862ab8e1b0c3e04f4b0b93daac3f154c26e52db80d618fc96d561dabfa2d8a3cfc6df0f3d586eae488cb0652020ab0cc6ed0dde020ab0bc6ed0dde0212b0ac8eb1256365c7d55613916e22d413e8d7aac230aa41da4e3191d638c2b07c2af040d5836ae2806cac1747f430c4f278fca1bac7935609995a09e413794a30105581e3e48f94ac0b058c23056038dd609dc8bc87c0ac0357d4397852900d957fe4758a54abfb2d745b0835916b557ee95c92daa07b40f45e555f9a8ba24a2afbd0b9076957d639a82af0e5d57ce5d694a71749553eaa7813b04761d2c040554f810e0224aa755f1a00e2d92af7cc190faa301a8f9cb8f172e2e548f98b8cabdb030c19b558985ea106cac44e5f80d2019c4074b3b85b21f0a560ce5f17b526365608b0116762632af5cab915f22ccc4c655e78a6a202aaf1c043007e177a1d2c089010e04ec04083a50506149c7f34ec9a8f63b22af0c2f3043e097a1bacbc717420dd45b94e1b8dde386aae4d5c907693fde2ec85d501da12943928e1b1fed57763268d6eabb71f345c855d981f6436a859c9051f5642cc3e693b8a2230ca488855cd840e54faacdc5d50bb2566c25495ccabab1394271852b0afd574e0478302aba30a0c1d955cd9c96459630f91650c31571e0ea836cab87138c23a903ea0830c8c21290d09bc741046f155bda87e2e4a6abcba3174e1f1c5d446b18d62355c7be55b18c9a328c69181fb0e61566e2ea85d908ee5646725861ea6570b3c12f4dab81e636aa42dc2ad2655165e2cb885aab13117c22c958782ca06baac2c5050c394e9618e86f904fe56149d28831002e04ec1da95d124115616419827d2749555e75a8017283e555aa2dd45b17b5324e40793e319254db634b936cab031fe47ab557d80d2019c405522b80ce07fc6684a69a45629a2ab7c31d2412482c1a481ff01aa01b2723c7ef1c8d480639b83710e613b76047801921b647649008edc931345cc1414025804a262424355638d2e557621689469cf739ec82d485b9236216c48e555b885a555a75aceb5065604f4563555782761d2caa8c0870d2e4db4aa7c50707493ad6423827d1d6a1bdc28387c2a8231a540b98505108a31ac30f900b27c60eac3df51978a0a50448cb54a7a94e2eaaa2dd45b17c551fe47888f7183540f6a3f8bc88e1f23dc188903c8d8307f4903953e84031fb410086c10e1e1cdaaa6cca30c3154fe130825d059608d2705c6eb1c1554f61a381ff25ad54de0fe8e00aa63257c17a87e51066223aa8ec13302dd543e5dd9043211f1084847550b9b2e3a92a80c6eb0fca5052a7fc52f0afd53c617b81fb200d53be2ff81a10d9933ae2ff857d19d535ce2bc8d7283cf1f640f38cd8a96f011ca7753ab915e54c23a3c8df0e8d4a4e463929295031f1c54052e3863652da713c1391c4d26c619789b0a4f3436c9d54c8f917e323a870c42f21c13be64798ef89fb7236c7ed524987c649e268bc0bd1a2d48762c092e2982b216460a4e6791c2399a878c327249137c61ec921c9ac320fc12986f1157e358446d89430d362c7c16987c3282a14a458b924f0ed125664608959271a3cdc95f4ad5917a257456a8df11a09412e82590f0a7ef02f49fb4f1b8dda3c6a6bec13d1af953be2fe8118950323cc5404a6191a629821e3c03d078d52de4608dd69c4f389ca7f49b1861a26c27fdcffb2a014eae04793aa828b233c0a24eb391ee3aca647c647191d0bae3b682ea860f12cc1834889882a22227eac31d1fa9513e0c2944ea57724e495d50e1909643829f2c6f527c9239647188e48eaf237c3ab4ef991a63be264fc7af193d3f6e34c8fdaa4f3019c93c42c38ede0b0a8b7c31d22dd368645e8da084231b8c10846c1918a52da35fc6c10d7d3d7e3418f5e992f243464b51af8d2a46ba82ec94d20b9) (ReplayFast.packedGroup 6 0x7d434886170c3209e4647966b110e0a144578a1700d213dc09f90fb25e6061c4a58a910412284e2dc875b8bc217f4b554209916622c42d69101199208240ed874f0eb61372443cc5b110e01b4ac7812f0031221e03484fb010204fa13cd05f2d2d07d63488887238648945338fb509320c7446392990c8a07fc1eb8a1324c607d4a5082790032169c1e34fb58d22470c44384990e264f648b98a67244a0c7446386170c3216fc09d90df00d60f5c93181f51f69437e09d876709ee14a486f91f983ee47e286fd4a314de020cb14879106f2437a9ecc6471a4615228e1c887118e1a448e1848b092a4f6494c85a30b6251b4a50813d03e643f29ecc495118e5254a4895b6a387221c46391c325321914ae093d9027a5992ae0c8c7292307cc90553d9910e0c748e1929907ae498c509869127164ecc00c95c1239244dc01092a78bd231e2931c42b2b89470e44391a9918e447262cd609235123b6323914a910f1a4444388c3093223b43238c5922e7299c24c88c311ba018c191842911765884428823b2c313166348888714ce230c24c88ed253217bc2de8c5903ea04f4066861f142e154c26e84df0f2200d262cc5ef110e3164a489280a21f00641e34c598d2226042f788871186126447686452532386c1e386ed292257d20fac08b0932230cb0b8c592bea07d4139832927b1299e24c88d90f065982476c619195a04d48e148878d22498c94c86450c8e221c45788b30b4a16bc7778a1314ce23b4214823b128e25a495b95cb1cc221441398c5a91db1a4493188870b4a22bcacd869124c6191444385a50b5e191c4578eef253222cc5098a672d5a2604476885094cf21242bf96b6942710b409d9172910f498c3239423100a191494c86490c421a44533848b0b460dc45098f13183e221c46e8323085222ec4a386fb03aa25a41399684910f313444393b3254d221e0458087110e260453c80832d222422509c8d92c9a3bbc80988490c3e284cb2c4a6794ce5ad419184290bde443ab5aca671fce307c93186470d224edc9b9823b08324b4a7f3c6911d01299e93186470d2217f42de80cd1fce299cb5a80632d5a2142b5ac69124c6191c2fe9299254e5ab477788b518b209ccb5a841918495ad677788b712920ebc1e88968ad5b156c2a896aca54f498c323869110a2236c7774a678d22498c7f380cd0c8e10ac47688dd00c60c8c16c836491db498c31086490c8a191c60f808b253209bc21580871e26508c4028c4d110e29e44848901077223b413c83af0766299c30984a51a4d221e4d49431184a1c1c0ee88869fcf17f432386452532236477788490afe5adc216813b2ac625a47f392b7033e0a7c22b52638d22185c30c8cad02765ad445888af117e3bbc8099263220216e42f096832c9a50bc95352638d22186409d96b5115e22fc77786170aae3fb48098811284622cc50b84e90bfa5adc789885120ee498c1b283b9189a568c65bc8ed0f3a32dca2656b7ac9a331c00b936d09bd5ad63488619026a185c65691c32cdf4ecc6cf4aff8dda1bbc374961915fd1e8e46c87832cdd1e863d087a2ad6731cc7a088091e125aca669ce6d19a64042b59cc7322ea4a32b58d02d205610841b356af894e11f2b56c4dd09be011c3ca56aba72e546cb54cb930ef22e32b06c03509c1572e45995cb2c195a9e06685fd0b715a963c58258ad470b2472855d18842211c4a44fff915e4c04210894a9f13590c7c44cd7a126231c04585052ba202143df8fff01a6394466b56a19882185c30c84ff025e3f3ca94569fa2ce32f42118968ad3b1bacafa569b981a5a6661c8c16868721142828ccd06855a5e30c91010b7d5a5632388bf0fea0f744915301915e22fc980569392a241e2a96d52d073544ce3df829f11212bfe6aa8c3900412abe2fd913281bb255c31e86171a12106409e8aaf12922bfc4a38557115e21442db85bf2c120b3c2fd83af079e0372b48c3b904f15a3e4b48cae9dbb10a476e568d85f207e4130568b97965a261bb8ba4ad0f3aac9e84edd86a22374191908522e620f441d813b1db959de4aa8dfb0c32252441d92f328c604bcb3b501b802e406ab42c3231e6a39826e9c9511ba55a0e60f9396ad0303641a2567f91ba3242b3ec2f904c20abc44842798652005c13c941f075d59ee1bb8bcaacf30dcc5c7567788b654d422f55518d22236404584b528064cc4aa8535782724592953c84911b258c466393568f4322843d04e3b9bfe2364b3a8e3b254d59d641f88d9128637fc37892990c8e1a84b35896908462c7a71dcdff107e1bc446c8c6d0c3238ec0c38b1eacdf1ba4b118d9f0e5e55f4b0052a78c2e4a9cb3788b12c4559ce60b8779180959c637986f5010159be30c92a7030e22c4b1c471d8e3a0dc2144c01b07e20a22b36cc1718f23012b35c8d91096490cb34c943084225a2b33c94f1ba538ee46c80871096490c71d8943084222fc4b44dfb929a37eaa1ad43517695996069946cac631bccb188018acc70ca48c6488b91b2222ab30c8c30dd2386c39795f511764a24a51832b2c65222eb1186f51115597e0cf8456acbb08849b5565b87022deab2cc9812cb2122c01e80432ba959662db8645078e15fcb2bc4a709b95956638850b22ca01a487d54c784421d8aa36c31d29420f5c15083b4a8072124a36510fa98e16dc9b9910f0475))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x169606988c70c8e5a4c6399175255a06cca8e8c6e828b1a440a280dd0b52236c9d985ef0bb203dc2d280148f47389ca9d8d988d4f3ad464745a98d2205143238619015a17bc88a43718efa2dea0f6cb7d0faa2dea0a2c10d01ba1a440e98145115e16bc2d483710c3207b40c285d889a330145128b7c83db436c2ec41d386862bea0a2c10d0d22134424a848b01ba0514353955b010200c437c8e190e9217bc7738987097a074c81581ed04b91d26a898d988d4f1a44086848b01ba1a9c46d85ef21fa176470c80fc8d4f0514348810d091603742fe88db21fa005c2d2c8470ea9051608684990d22134460f848b01ba191c30c8dd30b4a04ec0408e1927de191c30c8c330289169634886470c32043424a80dd0b4a019ca7685ef1da116960369695027d134624580dd11b259d46ff86f1107e31b490f963909761d22086c0dd0d22043494c86472cea134446386a701a616f42f087a30b49222e85c928c8f473ad41a18d7c8d4f1344463869101ba236c2f7887d1f4643f22d2c0312d3a5a0a268c0dd0d22043494c87a309a216cc2d2888b108a1a9c00a488b915e22c406e930112961a8421180148b4b0374348810d2cea134446185a5115e1e8c323864511162bec43e90fd0bb2005c07d80f12d06546c67a44d18d2204343d184d111b64ecc2f78cb10bb1323e1a1955b002929962fe965289a30374348810d2cea4a642688a6500625a7426893730bc2323a70cc8dd2225323e086869101ba59d4b414a6581ba1a4408687a30c8e0d0caab955b23920e0c53244d18d2204343d180dd2cea191c32285fd11162bec2bf84d095f70224282913c911703741a195572ab6443a3d1c0dd0c8e211c3adc8db0eab59a44a544d1806217f42de84e7020e3b02086d1a902190f1e0438eb5027d0436348861901ba09e41b8810d027227f2086c6910c320f1c88085b90bc2037413c88c3021a38ecb41410d8d2218641e391010b72178406e8279115e323c6208c6d02763bbcaab883f021a00821e3c279115e1864647861701ba13fc6208c6d0bfa5a9c2dc83c701ae555c23dd0fb0bb10dc64238ffe860b01a40338afb101e141caa142898f224b12104c42f26ed07d6a8d92211699043606e8eb51872355206ec1f50c7a1a042fc8d0921de599c30b880501ba12548098d9f06e2022404585710aa61b2436584e512ae056c0d6806d268e011c182810d051204fa086d085184903760fa86810c7a34242fc8c470b7222bc45988c702ba0374a2890fb23e2061c1b38c2481bb07d431e86810bf216e46848c47118e440408680dd21923092086c6811a1204ec2fc863d0b72311c4639101115e22c430b964d2c620824285857109561b2c08684de84131a04b2684f70aee5adc58f41f5841207d4348847b11b61d5424c849509a2231c3ad864920be404c959943b22791d6e24c88c70c2e18642d68e1928f246ec7bb47558932125426888c711b21d6c031831b202622ec30b86490ea91d6e24c849509a259ac4028371261a122c46387a30c92168c4458a170c26367c3ad8a13254651e427294c111db0914116488b91b2231c30f888b027259c47cf80809117187c46c88c729f63c24a5494028f47236430b8ee11b3e44e4219888b25be0c841a444d1a61a231c32386190c2e51dcb59447b8412231c0fa86910e2623b43d18fe711ba018c18d88bb0eaa134473d92b30c8a44f423d8f1e8eab018c46e966b10921bcc3aa91652caa0db40c394fa8f471c4c46387a30062437c45a96012bea4a6430b50df80621c4c46393e121be4a6432281ff2bea1ccc37690b92d0d437e30c85ad1c851e8e46388d90f461e0c37493e12d5e3a44b194fe791b63f9c268864511da07d41048713118e1a4482f92b3287644f409f8a1324e9417e4638943129625a4224842108463ddc8238255010a1bec74844d1a3520826104849908fe07d434884d120be18842d78fe71e26307c86f88dd00c639ec95990132279437ea118c4d286255e465a505f84121a4449cd66f0c2d1346104849903ea4c3488a85e12d06082434886470c2e367c80981f5261a445426884b91ba623643b19403044640b2104c6910412230c13c8645253207d444380312bea1bbc32486ed27a2191c49c8063256650e4a2885ef0b7924e63488209118609e4322929903ea221c01895f50dde192437693d10c8e24e49d991649273230cafa86ef116a221c05685bd0bfa3c4481581fb0e6642e4155905f184a118449c8456a0bf250c4a5896908423ed611a825894cf07ec12c48878f061ba4afa4209841207d43488fe7183e00c44438a170c26284c9db84dc9427154c23b9164910f3f9c0fa86910c3e31c444380ad183e4edc8c785bc910f07d43488fe70412191c89e92b32d3d1d6e00f850b1e3e154c9f242098d2209e4457861903ea082460f85ad28a24edc2dc45ada566061c4a542098d2209e445788b10c32323c30b81f52cd6082403580670b5a58c4a7d813f1e3e154cb11801b00c61da43c5822c8b5b1a4430c81f50412019c87d806b191e09e445988af0c2e285c044818702fa142c4a3894b094e25a42d68e1506da3cb401a874f09c116b630c806721f609e450985ad2202332481542098d221864647966b0c2e082409c92e684131a4430c8c8f2cd609e430b81f5110e007c10487670a1616e4b1d875a8413) (ReplayFast.packedGroup 6 0x4a647e782052a0e0bbcac188b1116a22442f78ee70bb212dca64424b8d22037405a882f1d6a021c8828c410c32514421b88c71c8616ec125813302be020c2a28fa2886f02d434880dd105e30f49c18c24878f021c04588d91bfe1bc4b1c427985f6223a125cfcf00da0bbc26542059f9e52920e9c88305921eea05ac0dd1bf6131434881d3016a4e0c4aa83c70932122c24a824b25be10dc30b861f0c924a6417d8dcd04f24bcc628845c836346c422e40b583a6231c34880dd098a081432492990c8a0f1c24c848b0b6216a40d888dd063602d444592c7099e20d4809883b0df631c49fc95c6899f237406e8c3d1296224489c8573208d06c634886a70d22074c1028645078e16c42d480dd0b4606c4809883d1076187c63892f31a7906c634881d3040a4a6432283c70b6216a446380dd098a06c42b98d77129622dc44592c7112106c634881d3040a4a6432283c7091616c42d480dd098a45940d89139027202049d5894a8363122cb2a91650b62191494c8649118e06c478490472382222c17784cf112116a646384d9863a48241a443c7840a4a6432481d301ba131426c8807078d13662da81d3040a1914324869101ba13142d488dd09b220f462344d9863623743228649118e037461e894b0862411c26c8e7b01a616cc87a44d98c9209543229299118e44f49e884d903e6169ca3745a983a64e2c2d445b583a64e2c10292990d22037476e86a6840b1a4430b966f2352074e34880dd098a37ec0e98499092a08149c18955049610dc30b861f0c924a6417d8dcd29f644e460e443792aa404c6cf85731b9a223417d880c849703744aa8419183908160e9849509161a4406e824b261a0814809883d1076185c30f8c7125e61924a7d902d04f244e49e884370b5223749bd821b06d910de02391c0840b092c0e984950d22081432484370b52237461e894b2272250221bc20503a6168c324824b261a122c34880dd098a40b40238437011215cc2da8faf09c910de8b296550b6a05f48e0424b83a61a4406e824b202620f441d86170c3e26042d1813b14e1092e0e984950d22421410286490b6225fc3d1916708564ecc86d42058d2224e40e9c69101ba13140e9843704962554102883b19621924322904708463072658c0dd10761864b3b818728c5081606e8955040a397432492990c8a0bec6e6904694cb15cc4484279a6ae411a125c27904961914324843703a61a4406e85a911ba29944a58c479076411c2f78fdc94cb10dc12582790b52191432481d30d2210c44a0d3b3208d207eadd850b1c9a2e322d9c223254516a634886a684f31a4486485fd04961914324843703a61a4406e84c504f220ec81690470b4a011c273887711b6251c8728941030216cc8e0427984961914324843703a61a4406e84c504f240b42d29167030e11ee509861e84f317f406e8433208e252c26c88af14ca44f2125c4370d22186413c88af08f64404125450b9c9a207a23dc5fd0b72035c23d44378d22037421b89550832251c457827925320bec1e88458886f0374348843725323b7428586a6886f074c34880dd1bf6185c30c8cad0276440c6238f1f0aae01ac21b80170b520a0c7304c478d22142c84292d28a17074c34880dd098a17f428586451962311c09d842d12fe187c8fe8947142621dc26e4cb1930204f426c861e988f1a440e985fd276629c600c801721f925fe09d842d23fa252a2d4c0192035142e30b8619195a04ec88184d9002e142c021936d0af23e1a26cc5732c3d074e06e86910116021c41e938303a6192426c8c3d0b520074a14916528a21e8e2da86a791b617bcacd45b5836217f408b45a981ba131441e81d3010e1a4426c913d0c9204fc5098c3d270640b42d280fd19f116962fe915089b3037441e842b22cd074e34880dd270620f4043808b098a37ec30b861904f222c445788c312960b34217842b253e51442dc902d03a6408409f84d9003a471444844c58f0e01ea1e3c1ff0e650c1646e842f044a0c941b6428f808e57820e9c2f300ce45dc44884d92b9a086412f414585e652aa086c8af211d037606e810d0d0218f46848c6d0bf205140998a71015a04e489094fb115e231c423894b08420af42178c32828b037408686810c7a185c27f90ef2cce34246208c6d0bf2074c463934722f60514040817d1c321b344ab92d2828b0514a2892dd083210a495841d381ba04343408d0921de599c31e8c6d188205142fc81d3060a5014040921f02fa061437c82751bfe1b2c36684cf12ae0f1c45788b30b6a4704147954504364b4a1e3c10d0d02037431e85f91a1205f436689571c323092182d0db1a25074e06e810d0d02342487796670c7a31b46208145188e22bc45981d3030a344a147ce251849074e93c9030828b021c42383c701061be4182410d81ba043424c8495028a1a440e9832101a6131435385a50b520a3c00a89fd108a335c94c45a9821a126424a814503a6037434884c50b4a211c3d188b50ea916962d4880e898b006c32384c50b49074e0868145118e122c06e81d30102236c7d14721918e25fa0e9c10d028a1a4439080dd0916074c86d8a25802e5272390c0dd0916125451281d3118e12640438eb5108e020ca5a831f101e0ac41578721069a16c430c4a25918e191c639917518de2acc06d831f069116a615882af1d55)) (q (ReplayFast.packedGroup 6 0x13ec333816d02d65aac80b834508ae090c6744a4198f22eda509c18b030e11ec67c47538d2201ec46d869722ce004c428875326be1d6467c8a9121e24d823a9c07b22ce1a4446d801310a2251c4a880610d2e284cb2a916519f204e43a99361184a23047cf4a1380f6459c34888db002621444a389510d2e12cc4c0d3891a211a5e00a962e874b236c52087f504ee0f744658c891426314caf1406191b601ec34880b51302284c8b3894700c20e9442889552c5e04ec34b801f22c90e96348807b1302284c8b380b515fe31ac09d91650c32007c80583a49427236c216941f0032578a030c8db00f61a448b3801310a231ac09d861f1426344407d869100f6459c46d801310a231ac09d861f14263444078806125a531ae86d8cc719f12bee2828845016a2bec636861f201604cc7e7925a8503141445a86a10f862bec00d828098a304a40dd839a9893252c8d38946988f5a0c58fc955277524d646e8dff107e1bc42188b1e8b2f165c4228c471285165e45788b70b2e290449a8fcc988f14146358a41121e09dc3df4c2fa00e072411a45b5a72e16d49334c1d82520e6a57fc8d91296251c41a8968952f23742189375002a519a538cbf51c9a2fca536c8c5152d289645886f515e127f60fe873280c3254420c83d5128e018445788b722d6328c02f475b91761d6c30f47cb85420a0a3adc13d2c2d0b9617287cb10c51d5618d8f2a8b47088c9b544cfa72e0dc612583711805092e3bf9148821b00744fe407b8d2202d40868847187a01ec9c1824b078f51642f18c7c85df2ec42f18bb48497043403d88470d2230f49c191672a0232f44a086f1078e21eca0a407b8d220434423807b0eb504362d1808b0d2223a4086883d270630f426780312d160bbc348808b11d22502086c6910116168c03d88e911b6021cb35875500625a3c83b8fed059e043454790f1227a367c353824b2d051a9e0459655060a020a125c0b51c26132c270803529b2299c4598f1a821b168c03d86912cd6236c3aa82cf0116021c7f6803111d204346058ba92d060dcc5c98cff16f61ddc9cb410d8b4601ec348966b11b61d54167808b010e3fb401888e918722e94b3c8c7917fe33fc1bc8b7680f71a442d1807b049604344238c3d14da00c43538c1f144a236c57f8a71272e17842f385e30bb203b45ac4aff8d22211c65e88db187a0434043808b296a242c7d18c2494e3021cb27808294db1a4403d824b108e236492186f105ae42f203dcefb00f5092e2d1808701161a442678caf12a223a41258c3d085e3fb48788a6d179e4e5c60f837f2c324f2c5c94a6d8116021c34885a3049610bc61e8fed21e223a42678caf12a24e5c61c8c1f2b7658649e5424b8d22022c2d188e9099e32bc4a8824b0d22022c2d188e9099e32bc4a88a2524ce30e4b3d4a25816a5162474c8db0bc253d42ec84a52ca9133e46d85a3010e022c348924310960b5c2679655095a33e22d1c42b0b4620f48b345a38b4610ac043808b0d22236c8b389471fda0b544b49685085602d42d188db0d2208ecb268a2511d22f7c5d485e32d065864538954691d328942d18691085602d447488db128e25a476c8a6c94e323145964a6d973a08541bc8b6e944b23a421586910b4608ecb268eb5010e2fe43d18ba117ee32ac46d894706f225a45b98a251ed23282512cbfb017a2fcc9f58a431d5e127c93a48e988561a442d1823b016a593405e808701162f6c5fa88db22ce178c4a3883d1fda0b544b48c0b2d0a31e45d28bff15fe49d44fe88e90b8616d61b98c348b471a44043808b0b4642147f68da88b471a442da85a3184927f6252927485df1bf49cb92d30eee309417785a71363011c360497f86ee2f224a0d39712735a2c3b7922e8f472fd43b98bf88b5333440fd806c8b4f0ddc61745a3885625441ea8947116e169a03dc83d00f625342d185a912851a9e043808b108e1bac3f68f4d2a764a847f5954c8b6b0c741ed85a68b530b34457888f2bba3cfa2d3cc5924c6328a2d1c83d129a2522267c01d0de61da4265c477227912de6819030886f49645de410d92a2043484b43fda6de40b21fccc3f1761059622c845f256e4b7c158816507ed0f7e05a8205840a2f7a1a1c77f272d0bbe5e48b6d05e607f41308259008e087c969427991ba3d1212dcbdb1c9a2f62125cc0b18922ea2102cc3917b503763c594c6816b037405a868112a6542205ac0dd016a20bc262824b0c924a647e7820512aa09e2102c24b2532037405a882f0c923f3c8499507040a1a448828dfb04b60bbc1a180812a520c8406980b70316252c45a93b10f763944755434381ba02d441784c504964a643248fcf0686424ca838205293d0bbe12d80dd016a20bc262824b253219247e783432126541c10291051bf6556c64785a926da010c2d885a709c5096e125929901ba02d441786491f9e424ca83869104b6020446d85ef01ee176212dc0b501ba131434882050496096c41792990c923f3c1a190932a0e188417780152bc50d0e2b9850522650bbe06e882f1bf622d446e91af0f760ff4818904314da098c4d8425ba532037441786491f9e424c6fd83431f12556c13b88b51172023c9b687bf1296184c1ef83b505f20fe412d424b816a31b4102869101ba20bcb5090db13fa310451242058d22037426280b5220a20bc043824b0c92) (ReplayFast.packedGroup 6 0xbc4ab8681039a1a5c50981850272353467c85f526c22a4496940f78402236c01780b50d0204f409d869704a612a407b4253805e1a0412943a98ee63aba196cb6d07122d4a183c7db0c6d0a160178681085a04ecab1960b0c7e186213cc5e7272d094e21490850aae156c3889502816b00bc34080b5049b3f0c16d8cbc8477159c102c2e913a22842100c8db005e1a0430c847b0d86175205ac8db005e255c4a980870d0202d4738842f187a490c16c90f104021a9c26585d50bc208145b0968325fa094a102c02f0d02236c93885d4840300bc05a8681187a0b646d440b5805e253c4ab8953016a510c10081bd053250cc05e87c92d161b7c3b9820514863abc938849f29e908160178d1d1e523fec27486212a05080646d8087011600bc34083072caa35342fa92d2832300bc3408c5e816b00bc4ab8299005e254c4ab81bd005e255c4a78681010e10ac11d80f7093e510c05e81910ee63abc5218d1d016a0c746124191805e255c340964d2d1504fe1bb8bd081ef236c017868119f209342ea40b5805e1a047628fb70c420ee462c407b833e117a031c83d04f101863ac8a9e805f236c03d8691005e018407b926d22ce0644031841f15f6073401880b5095233e4935935d1fe60d6c079835f09ee152c280958f117604fc0ed8285053e1fec448413f8e5a07c4b0640b581ee1a44017926d22ce064420f806100c62bec0e68031016a022446d807b0bca12a467c85d524d64d7407985e109ee152c2708035027e1864805927d0cce20340b58200827f00d4a2891bb027e45dc100c891049e0d1440f41cd811212d4aa884f724d506460e68691005e03dc9368cbd032225548b38449016a022446d820119f217542f0832d0bee499405982050b6a23141a4432d8d22236c10080f7039a00bc936807b26b64f849aa902a839b1a4401780f724da32f40c8895511b608042ea85e12d0600bc07b869124da32f40c889550402236c2ea85e119f2459c22480b500c202242fb92751c964994059801b0c32402cb558349068a22c470b820282132f7c63c8bd881ef02d4030802f11b61a4407b8429210a08ec8ac883b0aae156c30b861f19f2175409a80f30bc2199c2989683039a4bf462d81091329094e1c18b92821310a461c90f71c7a2dda07bc061005e236c348810901ee21149488eee81ef0184017808911b61a4410082530d22236c0848061005e03dc8b38947107625a207bc75311b61a441d48e1b0a0203da0b9c6e90f021d7a084c061005e236c05a8109108a141469481732822333409a813d075602147e78c8882130184017808911b61a44100810904a7106411d927482131a4446d8201016a01842f2802f011204244588c5701ee006c93a41098d22236c1008109005e0224adc9274821302d403086910bca00bc04488db00f6456425a884922e258c420c8cf90baa3bbc07b801b0dea4d4c9f281c901fa1d7c4648109233a0d141cf8e8881ef01ec34880b5010a32b480582831fc2145c4654061805e1a4403088bd01ee07349368cbd04a61414375910884a71a440178061117a03dc0e6967f0112236c03d82011ba24d7427b85012b1d0806254802e839b236c84283230aae1d6a07bc061282e00bc34880f7032349b46bb916681ef018445e9417005e236c34880f711d2175207bc8db0ab6154c1d4916680c300bc34880610a0a165c254926a80c300bc46d8691190202240308c1f01ee064465781cd0aa651ca0e6d13d0c2e243473d41918d2203dc030802f11b6320460f90850ab651ca07bc061005e236c3488c81011201ec07b926d195e2d148b340f780c200bc04488db0d2203dc2548cf924ea392c65695b90c3e24342ab825281ef00bc2fb925480c300bc03d9159096a212467c806126ba0d7c3ab40618d2200bc8b8895125a6236c25a85f70ba900be46d807b0d221a5c017843101f6018467c402f8d2201ec46d8697016a08041d28691005e01ec46d869701ee556c0c8832d039a108c58f83df0b864e1c9358d110a0e00fc9f085b48b871a4403d88db0d2e00bc0c8832d039a108c58f83df0dd612942e185b4865b1a4403d88db0d2e02d4100832d074b398c717432d805e1a4403d88db0d2e06440e68423188d080646d8980839b1a4457f4191805e1a4403d88db0d2e03dc41f86f121825a7a07bc69111b601ec34b80f7130210c421192d281ef1a4403d802f074a23b401888db0d2e459c4a38913126a308c45e86eb1036080439788bb1302123424b81cd26f6333caf1832d0c9a03dc0c84c238d2200bc4768c2300f6236c34b8c1f18d603ecaa04c6b805e1a444898aff80f6236c34b92d3130303c485349358f4e438a476c69100f600bc1d288db0d2e37fc3788d61126a5264211921f121a533c612402f8d2201ec46d8697005e03ec67c8a1300c312949bd8366805f1a4403d88db0d2e284c8b38947005e21444aa89810d2201ec46d86971426251c8b3802f10a2255403084a52caa1764474c5f725a51d4e4628c24805f1a4403d88db0d2e284c3a9916715fe23a49af8759005d23a634880b500f6236c34b8a130ea62bfc97d8e1322ce018447486e9095a49ac6889013030a595430c801f0f06402caf3876509c223b439948e980c21a44474807b11b61a5c5098753016a2bfc97d84ad270e49ac688962d02fe03c40c296550c32))) (q (q (ReplayFast.packedGroup 6 0x1d5c03d8461031605a4089475790ee22049ad88af0e2111d6064875687e701a40358579040e125c403964109c10f362bc88e9106e14cc4484361819625b2020c5f7008103a67268bda8093011c617825e808303a402381191992032c0cf804100920f342eb84a521f9012602080e90d8d01061b080e9008e046406c8dc70082408c3b587910f261e2c34c875c808303a4664819f008e046406583cd29ee011c0748cc9033e0f346e3811901962bfc0248040879b07bc20580168083011c0748119019603646e38a7714d6213c0208ce91afe0f343c88793146a55dc01043cda95a40fa024c01f0032213c1ae93a90bb6236c34e80492a7e4bdc1e2436181d233240cf80470232032c06c8aff1b8e0f944608a1312da0f34252836100da07e417b900725c61e2c57d8aab0ff61a721e6c3cd01d2011c08c80cb142612944b643cd81d2175a1b0c48909c6137c3c9856b29fe14b449140e9808e17dc0748361155603b407980f115fe0fcc1f288c1142600fc2528b1f1eea49d42a68347116a04140fc825100da115c24483cd08ea137a58fc5f701d20d84555815915fe0fcc0768a13007e12943fd83e501e203cc0238afb21b61a74178895d2a552bee045854f046a137ca73848900d91fee1f289511b723b9c7e58687099b14d432f43f38ff60fcc1e6c0f101da03a41b08aab0bee2bfc0a080f3008e133457d82f105ae095ca7381ef00da00fc24484fd094a0f3423e4afba1b610f425483cf063a0ed413b827f00da00fc2448dca899b108486d84bb89522d121f9c7fb0bee0d84074879102b203c407687930ed6011c4028b1f007e2bec0f784cd09760fcc20590db168a516c330855f0d0a174a5a2c6991dcd2c7e2fb8aff01e603a41b08aab008e007c25283cd08ea137c24492df00da07e4a738d4704692bfe06a8a9f834a3e2a23ac4cd08fa148c2a5850c879b129407880f301d20d8455585f7008e22c445a88b908ea043426f854f21b62c5c21094e7079a1a723fdc36101d203cc05e879102b203c40768aab0f261dac2fb8047153e2bec00f84a509be158457f806900d615dc2b585230282436c23e82f1116a1bdc0868c6728460a1c3348b1f1f16115c1dc833f04ae082ca2387fb14f23a545a29593236e2fe25a2cbdb17be574c5ee4b1f917222c436a876b032604149c7834903ba091c1dc82dd10222c7c6a58d1d0e0e1fec6024b1f945e296443094dd0d5e2fe257fc5f715fe3e2c0d285ca95ff0354082891295f7536c01f81ef0816436c25484df0ad6153c96f9059068d2a7e07880f301da056407483610f261e443b585f7008e2a7c0d58105034a2bec86d85cb091200fc0f7840a95f7022c57d801f091208d4a73806c95f7536c01f81ef069641b43ae4a9f82b20d843c884bb01d203cc07880ed0f261dac2fb80471f160354489848929a607bc20590db15f6516c2e98685153d2bee46d869924e92aae0178048953f15dc26f8de10d95284e0f7831f137b0f9449ac8c1068d1d76a2d85d3ab261f821b0c0f10bee1d742e983610952436a1b0c5f70ba60d84178900703de03b425285cf2bc51d7607485f7008e036406a81051232534c3ae84a509c5246600f81ef240e36bc00b84a9207d1d76a69848925be01b417b875c81d317dc023878b23c2243407490db0956174c27284e301b2534c2a8848d2b86356a074c78b008e47842fb80e90316067c0408f8b094e035427284e30a56244e96f906300d9243611082f104bd23b6121876491d312ac2b584e09197532c24b8ee48ff73ecc88f475d8eb6097c22b835f04691d6e045808705e2097c58b84568ba7011c7c584e509c6069429585cba5be1044036444f83de086c12e43618a8a011c1b0825f089e42b21b0c5cb115e22dc1a5824303de1514a5480470356067c22983610bee04621b0c04702160d84110875d011e15ac272436186c208d404582d91f62174caea45cb808e044c2e58f8a8eaf03a40cf8f9a8ea73854111900e8e231ba477546c398f23062353c5510aba1b4234bc58117e11a4632a91748d03132445988b9008e12f483346378dd645e439b81ff03ee497c293806c8bcb4f0495045c38dd23fba083c1070bad16d61bd8b5c8b2f30e4607419183222fe228bcbfd04a7564c5f14191ab262f7a07bc8cf16c902d60dd853b0ace07a44de8a10805f02d4017868101ee094c045884503220a044a1425381ee094a265c1ff0e61094e017868111b63f0c12686970316094a07bc0b5005e1a0407b808b108a14140c88281005e1a0455541918a0a21140178681199a57ec30f9507123103de05a819101ed0a1600c93c4832300bc340819111ba0a1407d8696896f436c04784b687bf04a41364191908e30f207bc0b5032200bc4ab894f01ee1a04018828518e2141c265938921b6211c8b38b17059a0f7c61844cb805e1a044ab894f01ee00c41428c710a0e0ddc9c490db108e459c58b82cd06f22db41efcc2525a6097c12c80ed03de00f2142c8db005e094e2f98d4c84031e148b640f79d6a556c95840b5805e1a0407b8201016a49b465e40b581ee02d4017868111b63f0c5098696840303dc05a802f0d020a1409c88db1f8632f434b8c7b29f2155c67c85f52b2107363e887d3131d04e646e8429128d03de05a80f70402236c01789530d0204e42d686970be6495209cc20111b6) (ReplayFast.packedGroup 6 0x1bc445d8c6f121e3b440b180cf01721bc48f387ed12ba256c4a883e500b61f1418f831d06360cf455993611a563c243af8765011220443d3847d08fe3c5422b82df049257542f0859d14b62a1c9e68f3f1e56475a79fcc191e571de44314a359fb2249a2ceca19272e37bc2d0859d146a1604794c77917d93c560c78f149da31bc48f38c6f11820f941a2834927e20c741908ab326c23c243b2819d04863b4278fd203292d3c26378803d2ca2460277fc6e92509020e45c831f0642522a02dc05b010a14cc29485351e12020c1f293bf03de3bfa263cbe718f22fb2041c05b010a14cc29a8f091dca231c041821d03de1bd40ed8f1b100a1ea42db878b04ba131c3b14f1b8f120bf412c4f09918e034c2df4eff963e0202775c8e1265a27aa041ceeb010302040414eeb80b602142998529163f1bccb574085a0324b7c58f405b917222dc18f83210f1658cc245878b116e0c8418f88b92c663b74042878b00b63b9440282fd116e0c8418f88b92c664b7c25396af0ebe59444368eea810b1e2c02d88b706420c7c45c96331a3e122c7728eff10120abc0424eff91723b72042c80905ee096411084a72d5e1d7cb118853005e1432041c085010600f2777c8b7117200bc4a8850d1ff2250a775c4610302059202dc05b063e22dc06986f12c66122c25396af1dc31e9c3af4edd8a525aba02dc6f1118e1e2c77088b723ce016c9438edc9dc3231c1a494a9217214cc2df4edda4f6532ca54880f105a474202dd27b118e016c79c854d27e20c848c6848b0b7d3b460b78eb5830e115a755c82d0de2430274cc12f0c393a266d2803c9cf74adc20b845c9cc7238411187891c5d397641c8837007936fe8a285de9aef22bc6bb4cf992ba341422d46a18dd614140458089108227dc25586a10f8637048bc87ef19f222dc72b95ad026a0fec6df861e9c8712ac7fe4e3b817a4fdca594e2f8de24502713c7890459386e5098ebd17f63034602924117c1386622d845f1fd254d2709c9570ea137ee34c869b095a37de06e803c9bdf2f643bc8bde9ba70a7c1804dd192a61a1c4a44a1f8bfe011c50f4dcb8fee38826d0c1c90459367e2c091549233129448c45b3885e10c42d9803c9aab274c53946c1808e1e4446281fd250a481c3608ddb116e35526cccb5325a632ac1c18b849afb011c83780f31d0a060c8664d77831e260259ec8df0b46294c1118b3d18f6062c1b484b326f53556190848d2c6534f634d86990079147694c851c858f249c163892a9a131e447cc4d07807a1a2c8504b498dd61fb45a4872f0a623682497c431007924b629985b68ecf16dc2dd85330ecd226649788991259340e81195d499ff0c741ed8fcb123e1154691880302c253440fb8fd48e3f1c7ca6f4b398faa3e4a126c687049929be1f58fca945331bc4914a1f8afa1e4c272428585fa1e4c7b04043802a0a1201ec03d002b178400b8019002a010c86d8a2916720ddc50f4a298bc2005c00c80150086436c5378a292a0a47641bd8373239201048184a6f8bc2005c00c80150086436c1bc8a1faa0a29ba047c57d09bd00f600c8017002a00f404793970ed60a1459c8cff070a0dfc6aa8a2920621dbc12e81fd226d0a169cb876b0032005c00a803d011e287c6aa8c390eee0a146838a28943f1dac00c8017002a00f486d808f1a0628a49c8825d0042287c7b5903106e64ba45374d038032005c00a838106f240c453788e11f9133fe00c8017002a0ddc1bf8a6f11c212da67cc7830ec5335e4ad8f4a999f16dc307847c998f17cc25685d69963193c7c249198bee011c07880ed1232010a657cbe30c62306a655c31b2509328607880ed1bde00fa647c8df0ebe4e04b164c8991be173c0c6962699035924b13818d2751308e18d831f01664d846114a91a4ba1d92534cec3218203c498d4a53967a12cc111878511be1ba421a85a321e258cc1928a91248e5762411c8b7116a4a12380c8b7118a036c8f646e58bd216043118e990b3516161f287f712b63f2a0d6c6c90da2059c0d6451f86364b5a276c4ed10461e72199c8c3092616fc187d0b90e6d054e6528a6881472cac0178b468013347468088ef0b0246b44808599053a054c28f898b12f601644d389fb14a600240628333061e1b944f840098012028c3808486861f34042cc851f0b0a0c3c4b54c71983619b45f74c6da54a436a635caf101564c2a583cb0717552c0e85b8b032051316e80a8baa98b33fc460d4c5797ce2fbc3e68bea988f2f443158bc2987b1a1c3644c31843e5362617d209092a4e2a28ac8eb1d42241428a814d2551308e0c685d4956f479455b83b0968b3bfc814892896770ca49724b1faa4e01b257fc1ff00d92bee1118ce8956f0cacb314a7793524a749cb847f0bc216da11cccd910c606e414a823910e903de5fe85e901ed29ae8f78c6907ca259a51acbd917ce188c5f94a139f662fbc5fd862317c11f8e47188b320de0da41b386890d0a2c5a363c6850d8d0f7648e891b07ba3cda372c6db0dca1f8a187c441061e1f8c37389f092db395c59d4877a9e22d02427c25f04ba0bdc10347fb8dd2358c59e841d18f51d76253848d09c11d5e45e806d1a463d5a1f9c047121a0bf49c89007011e067c1f982ad20c617dc55b43f3808e010417e9391200e08741f9819f1bee2434036820708ea450c253848d09c2)) (q (ReplayFast.packedGroup 6 0x429e1dc80bd21422dec0e38b6b06460f5499c836516fa2ddcb0988eb0ee6205ca1e8b78a143107c2098b7f038e2daa833cb4b0356424c833906da0da3cda833cb4b0356417c833803d0aea424c3108b67017a2df4850845b07f6107c2098b7f16d64cd475b8a7319fa24ac33492aea1432df45a581ab20be419c01e85752126188405e83b9217242841fd841f088a2dfca0688111c6142860b68b4b0356428422f50679696424c0d5841d20ce116c22f816d21430aa41fb90978646439a849c5ff2a1941b61f39226a0cf06ac20e8cf90caa15ec3fe86cf203a246a82fc2f527251a2e46e8dc923e21a2a823c1ab0bfe1b4a818c8151d652a46548875e99cb00bc4b38ce4a0530f94810c95d1241133648f84cd12393fee1f68ffa8d171a2c01e4f1999523a6c78c803c8e3f1c7c8bc501b81aa43a280acbc717fa2a545da499f933e1822715c99f0c0d03ae0758e2a90ff0f946b787ff10fe58147b9501385fe224231bc31f06430c84040445599fe1fb48f78455001e05b431b40cf819e0202265c80309951a36345868c8d6319b4358500b95fe0d1a7d9c45b08c20b341804eb184c61efa346c68d0079075eb0d95c903ae0cae19580809c37386c85a8eb105e53dc672e930485e7088c3c48e1525d2062c807931b0dea088c3c48763254a00f417995e12d4a130cb0788909d63386c85a82230f123ea44f59343201d386e3c488e104461bcc8f14c85911a223c2ba91bf2d461efa53fc831106600f2435d24b20a9206653f89008a7b1db440c853d10c10dae3c9825881ef1f943f48fcf0fce1f141fd8811106620c4416886b10da21c43d3882f007a061c0c780f71c36503c1b58c05181a3ac430f90a519093ac60c084609cef178426e47a9863a0ed21b5c82f105a1f9c7e787e50f4e20cc418803d0fd203dc70d8181030e21c4436886b0f5239dc230836b1fce0ed411a831d2c1e2e5c12c90729cef20bc41687e71f9e1f943d38833106200f43f480f71c36503c0c0818f030e20443e283fb11d639dc30f8a550c4205bc55d8a1301ae4b4a73bc18110e221b42304e1b817a0fec3e2881110d621c420e84271c363ac473b8c0f1f66301a758c4271f3a107440887c507f62ebc5e08eb112522e0c5428d1d1ee13ece36b842707f61f14408886b10e2107470d8e7717a630fc3b78a7913523a5466c873f2802077410582589cef109c7ce841d10221f141fd8eb11252365c73b4eb1884e3e740c0818f030e20443e283fb14aa18840b793fd1576036c7d94e1b98363014606947b266a321636b8bd1183624a43b78a8713523a5466c873f070a07741058c7184b22df207bc181031e20443e283fb077242e49fe8abb214a321420e842707e202f407b890318362fec6028c0d12521dbc6388a871c36231c53b40f7817a29cc67e8929180e2ff4607876f2b264e5c07b8be2990b42941dc83fb1d624b7c642890318993216a078c849d630dac1ec8c24990b29cc67e8929285931964208eb090eb1eec3e185290a111f6629885bc8c5b10948ad44398112022c21c462998ca4ba20e1c1c30eda1b5c314862d0472321443a870884731db40f387d9047121d60e1833110e93ffe1da83af030e10ea7fdcf4112393fc6216842b00793fbe1d8916b02c201b2656c0d1010131066208cad010135ae8f48d6b2355376e3748ddb0e6214cc9024feb904e117a7f4d517035d3f9e13f95ce905720ac2038cc49d73257c75c4fe18846108401e4fc98606021c9954fc389320a227d7c4a71f3f122c26e4f9b8de612cc7c4d4090d0a3e169d48c892811370e92b93108ca7231c06d86530b75308e5b2881516bd16765b085e717bd02ae1d288df095a17842ed9409031a19f43428687015600f498780fd18463bfc6ca8787108658d499c40ab81561e2c46f85e1095a176c07c901681634c7c3dc8acd09f200f2055c5e1095a237ca0485db031a00740558f85016203e41908f6b0cd23bfc81f88b10de200d47cd824506924c141dc855d1b8600f4b1a80bd0d3a0b541db859d25be45d45818f888b3b51541dc85770f7a11fc969854d0b3a2a1c54289a91a3a51349f34f9b895a237c2f094090bb6063477f88b1064238027c4d4231f12179ca2c4f8996ca58545b14f859ed61e1c72e8eff207e1d8c01a8245271d3dae37487831dfd3ca615782029dff5924b134d2b8f0a3bfa611cc231a553b867948be695731bc4294924f1dc11c363868ab89c9f46ac3158e4e91db22bcab8425184a223b27abc417075d3d36421803c848f1d7c12387689e97105c01e4f4580d2019c1f180d521fe203a79fc04101053cae3af93db2c553c2612884609dc701b432f82f72a550d8645c86f30dea0d842a64ed18ec210d442940839da21e2c46f808311820f9402d89c10a6a4c641a2834927e2172c45c936102ce1d9412184609da3020c46083e5064215341a380cf055e01b429a89c09d17237c98a40838f16020a695c8df063e4d842ed408391be020a559cba902c70dec5b0408392b6254446083e502c63ddc55988b906360c8404193612c560224b248e8a95670f944608f77121e25744ad895100b61f142a683471176170c06f81dd055e1b54379916f295e534ca9092e9262a19a42ce8a87151626a450c8a33292e1c1c6418def17da2d843728bf88b3b02f4771824996ca0dec5d641639182) (q (ReplayFast.packedGroup 6 0x17d42ea86cb0986513a13dc6eb064a089447181db0e5222ea113c6eb080209ec28287a70502005c11388df27c259743b0871b222640aa140c27b0fe2492a13dc4010fe24ae41d686eb04f615342e280890cfe0a046e045c5a0aa005a2a6c40110823d7c00b427b84f658fa28ec8c30a0e124c28e44018802589404044018fe24ae48bc813314390eb62a6867d07590f0e3bf8b7e875b171450a802f0fda1f944b086c70a9a19a43f891790fde1f1437580bd07860eb4200961518322ff4ac987730efe303c5bf942d15364d62200c135077210040c7860f2b0a00f469c81d68c1f063c1dc860f2b922702307c60f06560e9c3e182db1b110eb68bc854d026a0fec1d6840187720ecc1d8832b04fa36221d6c6eb0fca1fbc8bc87f10d8e153433487ed005e258450a85c5078602f43e283ad14e629f467e8a3314ea2e4c5cb8b8b11d618c42f195930802249a1d6c9031f56242465783ac94eb1bac3f287ef22f21fc4363854d0cd21fb40178961142a17141e187c514ea2cd460c8bfd192f3b646074b35817a23ac7d58a7319fa249c1bf8373213a56bc9334a7587f602f43348a7511d63eac5398cfd124e20448764a75805e0e04a168a7516fd100642e86aa878702f409a802f0f8a2f7c5c38be311d62cd464b83fb07863eac5398cfd1dea204440b87c317b609f41fd802f17c60e0c5aa8e47178610048578b9c9c8f4adc10a81a5060211721e1c13507720f0c1d98bc304fa085430e830102cf059c22e4c97805e2f8c5c380bd2c2a0f0c5e195af042a40aa59ac7c50a0e1ebc19583b7076a0fec1dc96148b8b15348bc81350fe2230c2e24a158d8e1fb42a68a1522f1171694c861d0a0e1ebc19583b52472363c2e28d2c942b2e5409a8373175634a409a83230c5a00f47e8842702da0edc3d78e988a9b45e409a854d1fce05b430c454da2f204d4685832b0fe21fb4620854d010242e40b596368d8f45e409a87f10d8e1ebc30f9179026a1fbc904831d2b923f444e0cd2900791b1e3758e4729711536620850506c3187c0b0813d00da3c34040432b86520caa185c48d2cad0a860d590b484ab00f44208b34810717cc363402186162e4c46083e504aa34fc5fc802117be0954184830b17260f9446083472b261dac04181ff03fa2dec1c4877716c2302c97583610ead020e1f288c11806307c3be8b7b0082020c491402197f20c2c5c982551b720c241f288c1068e153406d91cf01a628a45b085e9272e1dac1bd838917522dec0f781fd010a008460f8495094e33cc4708f2a84ab0c241858b9307ca0a8412a8f39239e549c313cb6108f70e245bd42a18a9a0f94460834712ba270212acbdf06120c2c5c9854d02d6188405c83e517f2178c81a8a151a0233f44e98a2f2b26095460c802f12a2467432f425586162e4c184854d07ca23041a382a1177a0c445d4816b0c4210fc44f88ab114a3efc6d3825508f607fc0fe8ca300da2dec5f6850f071219b431382c7231d11ee6018c1f0efa38545bd4255977a0c445d483090a9a05ac1f288c1068e227c45283fb083a106c68b892b28a200f45f686691a52238c65190bf04aa325c7bb847b03fe4ed42ef42a1817227044ae895117f23064150841317520de41bd8b7b00822d8281ac8ab0bc6166a150c62111560c2445291a318ce0a8408f8ca31e722fb45ef866d0c12178c81a430b861a2ef41858ba908260c2c5d483090706439c5b051a787aa017c8cf891c93830f944e08fcb02d642fc69182af18de14d46f392890cbd1a2e46e836505961a2a8cfc53508b611640b382ab00d93cfe1f28f3f1f9546766dc85351f95463e59f8b05136a48da0eac8b511720da40ea9212a31b03ac9095181859a4c1a8b9c0d91b724b3493d8f388fc703cc3f1517181ae19242dd4f17982e23bc78b802f17d9459e06c946ea2cb0c74617cc2f239d3dce1f68f7281db03b498748e5a65210743b28eff06be239266ac3e308ad27ee0c7963892d727cc4fd89c3132e25ac02c8cd50cde1624313514981b2462a679c8b919e645228adce5d0ec545462308459030246c28a4c6f30dea0202899cb9111e62e5a7facff52266304a8a1c2d7046545063438cbca27b40f45e85139ac3a2d9289bc699107632f2899c8f917dd448642288470079447e09683b6a21f19b47be510d843a33a2712c03d01de10747124a97a7f22a5a884cb710b022dba881c06b00ce197ca6650ff8112021c42b40b7816e020287ed10d2ce1431e8638b8ca1e3108c22e40f597820c345cb403f81ea00fa5f5d2cf177623f45f546978d2e2f8a877c49d09b943a62ae8f84a1c7251c211803ca1bf020401e8dc1091a4f6a86dc1ab12be1182866c0872b1142f63c695809aa7018c3454b0b85ea108422f47478b0a49246b741c7838e2d9c1c18b4b06e640b481580bd161642f45b5854112aa107c03187471aa542f65b38383169640b48cd902aa16f39345bb44519122114444650a196f21f345ba4fef8a6a42e47f74b0ba05640b45b38383169602f45b390a101e6238c873884d1a620c945859097894a419e2fb8c44838f2d9c1c18b4b205a40ac05e906712be255c8508b7f038e425c5b550b58bfe1b2a853c32308ae429c14f83aea14f0c8c18082c9075d419e5a581ab16ce02f483390a108be116c16f80bd21420aa4180919f104e429c5bf88dd1289) (ReplayFast.packedGroup 6 0x3c466344378cd2173ca6a8926874310dc5d888c3176e231c5c189ef173222cc458872d16a20e8463c8bbd1c9a2ee49a093f487430e8446188c7219240748578bb9242a36c45c1869d002a13141478e3a8743230c5db88c7170622cc45783a101e636c4864869b002a0824b5843a1916622bc1bf8c79175e2ef4796841f074213ac1b2472d886e2ec44638752886f27bc5da8b990bc629d421b872d17721d4c4628a839c9a2eda396c4370e5a1d4e1c18b828e5b088c45988b113d6403c3b59592886f1d4c5a8858d11fe0cbc21b88c88e531e143fd44378bc622cc457939706fe1dac5d78f2d0ff610dc17e9007051e011c394872d24f215cc79e84e08ff71fec70a47538bc622cc4588b83118a2edc9cb8e4d0ed61d4c5dc4a75976a2dac1c08b83118a2edc50ac77d2b2500266808009235527be5cc8bbf11822e0c4f78a1527e929560179454942b2ef45df88bf17622ed42f188bd176e22cc45893411c9a2ee24f7cbbf117e2ec45da88bd2aee2eda4f0c94f06063a6c34689469397543c4228f6692c72e8c3bc8ba8922f1bcc37a94d2921317bc92948d5890e167a468c957208d21f62f98f8890d717d4837423991d6412a02bc057047121963cb8cb690bb4f1c859453d8dae14f20a9c02f02a5213601788d09057034ca9145ad831216b2387c8d50e1d1fc631b93b48f5f23dc41544ed8dbe13b21fec3fd1849074e16781d2864b0c946d541e78eda079a0edc31f03b51dd618d92ea8e4b00bca03462d864618b2193c83f1d1d03869b280d3864a0382040c0d3010104c60988080825704ac0404137826e020207cc0f9010103260648080819b033404040cb8196020209ec13d010102be0578080815b02b404040e1864e020200ec01d01c1038e00e80e2828300740a04147803a051a00dc01b028103f600d80fc8b8f19c4714831b11c61dd4343869b0d322c5c3d78367109a00d42e385cf01021c9424684e309be11f43c68a168eeb1dd43f8831b11c60d9c426872514951fc62188b168f5f0c6c46281fd043e380454b83668eeb19c4714831b118a238c044808b09523fcc99890df1e5e07f4117471b96aa2d5c8d68b628d8f2dc43158b6e8d43311c5e246718636439c0798d7f086210bc58b89cb0b8b12a42fb85d68a9b30e45c9451d83e21e4412c44b791b6176a21ac8c524151006343896886eb40942ea43039d3610c468341db83ee076a068ce911f22020204ec4612302116a00bc09d0dd64f2c04e88c5005e1fb43f28017075a089c3f891790fde1f1437580bd0606034455584010bc210d445b84b7120229cc67e851d074a4a1496b8ecb2af60dd45a285e31f19147694c851c896f17844628621096e147606d85ba896f23141d28b07250a4b5c9d744358bc2231437588bb069e536a200c7e522f21fb404e80d115561fc43f786eb086a22dc9cb84010efe4a143b98b76886b027446286eb1cfa4f84040834f891a21f2190ccaf17f9034604e83ad0fe20342181c09d0fda2eac1bd837906ee2d8c5be804117a1034637580d10a0e27bc2598d89196658fa068c8c50dd6237c45d93e10641027618188c30fe24a648bc8a830dd6153418188c30fe20eb428e838b202e1fc418188c30a9a1fbc3f6834f013a07c4875409d8fe20eb4181851d2532230c8bc808101a202721c5c8e120b6444c0404255a3ce0952181c54d005e1fb43f28017075a089c8bc81490fe21fbc3e286eb017a10d45c98b97172a2e2c5c18adf170e2c642a08e1f0c62178c1a78a7314fa33f4519959322763efc338899713c212dc5a6804706062e041bb8569136a21743594303846e0d4447082230716479c21f8302896f58940178b97017a1bac1c3837b170a2e0435088e10446479c9e184b6886b1fb42a6843520a22cf4615447587062d8a21ac02f002e1fb43f289610a9a0eb48bc843517622ed41bf959307022ebc66d83730ed62dac0d285c5173110d63f6802f002e02f42a687f10fde1bac2a0834f086a546c1bf88e1044636648f382552c4a4f0a21ac54d017a00bc3f680170a821fbc3f8834f0f8a0eb411387e52b1a29cc67e896122f21bac1b9837f086a06942e28475175910d65cd88e11ac6088c02384351f9111d605e86a1008e243401e847501e2245a2e2c6eb11c21fec111939526c609522a6c02f0fda1f9400b83ad0fe245e43f780bd0a9a17145c9942506e60dfc1c18ba9179e1b1c5b045c58b8a0e9461c8ce08b8b02f42e28b8f28920dccadd8ba50d8f0694023860f8bee3a122e2c7730a2e17143b98961044e1f14363871b07f6183a38dc817017a24a452a8a852ace347461c809f286a178c5c346c7902e1dcc05e945f12063d6c5398cfd1872249c35290148c1f1f140d2816508b60b7c1dc91928b8b1dcca23454d91864a642a688c30b8a2e3c61c85e122e233d22e2c8c315064de484f8c388a9b2e4c1c18a8316c1147e95c886a880323142008b7b19562ea41bb837b179e3d145b04401870a0de41c48bcf1752147c5b0428190c221943ba82e8802f1fc495c91792a0619f400b86190a0e04ce099808084f7481c0678348844f51fc7ce8bbe802f089c3f892b9075a00bc8bc87ed0fca1baca81867d2aaa492c3d78619002e057c0ad91a512c609ec14088b7080215340fb902a8a9b076c8a1882708ad10060f8954a850319f430c8d4f1c96))))) (q (q (q (ReplayFast.packedGroup 6 0x2682022cf710f9a427c3b793b91ebe30043e98b3315f23c6c8bf88ff18b2112421f8da30fa207344c58fa7008a04040ca89970ce629e454386b08ce702f450c90350b42425424340458fa23d5442c8da30f9a427c3b78c010fa62ccc4b88a0d008a262c7b893b91e361d8c7698af922fe23fc62c8449017a10fc6ac86b30ce628bc51689971a3a33f4358c85d0f5e4aa230dc1931e2246c40d7861b0292315c4b8923d0d6142862fb8047051e3a140cf906f204600f20c1c7cd213e1dbc3b192ab0ed63dc42248f550bc2178c6f68f5f008e43241478e852046060c00a509f91fe3dc42248f55272e564c22285e10bd23d7c3c98e9902b2011c795837318b64324742828f2046422e0c1803c9e5f525c02094309e373d54797938312aa3dc422487630f8a23fc8458f1b272e564c2f48f5f088a3a6417e879321920122845c8db1eaa3cbc4aa85731fc2251a797cf5512aa1f1469e82f5107a223c3c98f2e991f257c6474f7191fe3dc42224ff3a4ae47aa7b8cf5512be1f14647c2fd0afa48c23e6c7630f99083e2ba820e8fbf1a1474047638ec6502c47f8f7106ee316a3b1c8ff1eaa1d8c04487df1ee2316c222837b07e63a623b1d08b007a3d5472e87df11fe3dc462d84b51b4a1d8c37a822d1fe6153c647837b1d31422e7aa88ff1ee2316c17a844506f608843938e98a0b715cc01e47df9eaa23fc3c484448fa31f7c3e88c00a09715642a98616a087399c47080f906be1bcc3b45025859a00f280ecde10d913dc647f844511c23d5411180e11ee203ec2568f1506d93dc61118f70a02b088c95280e10f0e3854974818b007a397416695e101ba130c4484ff39eaa0bf43e287931121083e4aa820e9fc7107c3d287528ccf0214a54816b0ccd3f66349868f0079215e01788570ab61a3c2ef4f67911e291442b47cd97fe1f346044f2f91fe111278dc76b23a64aaa764c2fb24ad3a3e0f78f1a81db237c9d485d501e203b477f4ca1896612d446f8ca09b6339744484a6581e618a497484b301a5112e17e889088933f645f944459d9242841bc8c5b1d963d9c22494231e5e0c6c22288e11e5a4ce401e8e5d1a2a0d94114838f0de6390a224d423088a3b2c76490a106f2316c7978f67063623847968e5d0f8a4cb47478f2f1d9242841bc8c5b1ece1114470932d28463b2c18d8f2d1cba1f14225878714c911167b38ec921420de462d831b1e5e3b2ca1187c50f4a35fc7998d19039211142248db0888b35fc3d28d1903923ccc079831b1fc611146d8cdb1068d3f8e88b85c49fb31f345fb4fc9a5564e5a7c6c4950b793d9e76490a107023caa7afcbdd0f9a2f62764cb7d29122df4764837918b53b267978ecb28460c6c90c8ec912be1e942248f5ba39e511a764cecb1e5e3b247994f458836107401e4f3d86364b52799c8e3265a1e92764cf3328463b2c90c87c51e7a35fc2e2820b0cd215747478ec89e7b03cc7654f339d962c94797d4852142567485087cd220d3caeaed8b8c9d9748b485083891d332d7c3e68b5a9d23257c96f845b08b206a417d806c92931a344a44e8f8f0e15cc4464e7d92aa20d420c8fe29c8f37c42098d3118ce38ee71d8185003538eeab68185028136ae5ce91e9173d36660d190f09b13403c1b24d398f0a2aaa615c5f518891f8e95e80f887430e843b5939718562fac2f08b83118e2ec42f387e316a130ae1d0832f0ed64e5c1b98cdb0bc21f8a1d0c3a117d630aa683c1ab12be34d2615c5f318562ee43f18b5119b623144638bb717621dbc13c43a187422fae1bb8beb175d32de7f08d3d128d30ae43e83a1185632ce4588d5b095a43a48b14c2b8bee0dec5a8487d895a22c443e4beb86a20dcc1bd94bf170601045a8438b8de20e2a5dfcfa301012cd6256867d28112c1e6558a6d240e295637680808fc72e643f183a0948317fc2b8923e93c31e4c79047f5927a1fd44e5ca5517d524f65df8227005e35a23fac7f51782253c4e58b348feb3f6432087f5139624f44f0892314822e0c6398a9789fe540a520c32f1e6629024f0c93d11822c1c5c1493d93962ebc49e837f1705272e3fa8aa312ba22c44e58bc11fb21904aaa89211a0a0f9c27f851f2236410a4e5caa3115e25743cb89ca8feb1e5c3fa8c6f1e6e2784551895d035222bc54b8bc1139747c44e54a979fb219f48d249e1975e2a5c4f08bc11fb21fcc6378c2b170623048ba877514d530ae1c194e093c323744f04a97952e2e6259ac93d175e2cd40178d69177e27845cc893d06de2e0a59ac8dd1849290647b8fd9266a19046398a4117052c1e47b9335148325741bf8bae8b9b23dc49294551fb24cd45208bb50b9a191c45f8aa3175e2cd4a9084ff06fe2c1a59ac647117e45ea583cc731705173645f8aa3175e31bc2e68a6b870e2d42520cfd9266a23dc49294550d3e2cd45838647177a51545208a6b19b5290600b8a40960f1a7c7ec93350c8e22fc49294552232191c45f80d72a4231bc27f8b06966b191c45f869f0bc217a4780911516a213fc06b8c6f160f4f5c4b3891a952f0ddc1b98baf170629d64608aa293df35fc435821f2289225e3be93968ea70bf44aa841f1ada1cb469a817f26411cb620f845880870bf42be8793050a225c3f387f70ffe35bc6f38eb903521574848845d05b6010a275cd71117a1fdc682908b124207ec79b44c58d12) (ReplayFast.packedGroup 6 0x5265fe88cb0ff5049e60388c5172e0e0c0938bfd180e2f8c19085e30292168451886ab10be4e5a0a4cc0708fe1fea093c669118a2e5c4598bfd17c6178c19086eb18361f743e487db0f8a10fc5a38acb16ca05244c589ab140a05d42cb8d011a3a279c7ee8eb71a5e049c34b803d0a0a28e4a0d8e7f06c11a5e20a911b09fe56b2093cbe318362fc48528697235619ac093859908ce13ca697c669115e26022cbc5e3145e1acc42f959282930524ac987fb07021dac43b8b7e82eb25ec0ba90ce8403301c1e18c1917fa08042cb8be30ff7564c76c876b0efe303c5bf8ee5285a174607087fa8b2f301c1008c191186165c69785e1223a379433190e90ba134be60c8c071186080461c9397181e1dfc6ba888725ea43a403683831a5e37922e8c06b11862ff46ba8c0f187217842f48b65223a4e2c2968b970ba24942874c8c30a6a4472697c5fd16c9165e60388c321d608042cb91070c8a44722cbc20118322ff44618c1b017a325c8748f991aea1ccc53c8a7b0daa34bc6078e951b16165c3b9873f10c64a6411e81fb16fd441e1008c1b017a306400b93fb1016240464b88872bea0aac53c8a7b181e305436a8e951b161dcc39f8863041608f45338b7e8b2f230c2db85e10b2d43ae1908c0711860804310911c9b5f1cbcafa880a8403080424c83209a5f1ba43758c148403306c1e18c1917fa232c53c8f9312022fc47ce917f002e1bac24c8be30bc64e5c3b9877f092e303c5bf95af040250b2465c47f0932168650c8bfd17c6178c2d095931db202e43bf8c0f16fe1ba44658afb28590f0e60c8bfd17a60f0c6978daf180e43ac24c8be31db20ddc6078bad1cea4d62875cc3906fe4452874cf9312022fc48bf8c970dd6005c3974daf878634bc6d78bd29a5f2ff42f485e316ca2f8c697849509164d6431b88cf22ca4a4a697d38b26b1325e3c18aaa8b2f35d42cb46bb8dda032a1e1d35911820cbc5e9896718322ff435d90e9180e34bc5f185e3192e45d4875865f02d63b6460786e9222a441c9cb8201078544561c292f4a20f1cac2468198a1d723049d64c97980e200424b8711192d34be460849900fe16fc52a80db1a4634bc49050e9a6b230645fe877921d22f8ca0093970bd222745b250e998321de4ac98bfc8dbb1b74672c31513391aee9ac896718322ff467286bb180e55dc5f150df91c24ce4a928366a17f18f409d90898d061862825c0cd0b793f767ee8bc09d43007c37c8f70903b0ab40b4806c8ef7238c1ae83671fb23d1482585de8b3f1f547508a7319fa29e450c892712560b1c40e8177189e281c2cf8511090213ca2cfc77b0b3e02848444ffb9ff6133285acd9723d142ce2bb849709cd206e375881b0fda51d439791bf092e12340458e511ee11a5634a8b38a13f0c6c9308636a12b14b426f46958d2a29e281ac15328364a6262cc0d918b13f7675b8b969f3f0c74068827f19323f9a7b8c7bb0f82155c2844855a01221527afc3af084e109401e45b38b6627aa7aac0cb016d3d3604083489e5f22e437a86f301022892795c6f30dea020278dcf3921720aac8a84ef3978a18945e84c15982a303a76fc31b118e0d24a90850709fe4fcc0404ed381ae16e274cc32301e6439c90981d504fe31d42e282e70aaa1f0a70ec0cf016d386e3b78eab181d36be21f86fd272e39341bb94010ef2303c5d68e1b183132ee65d95c90c3218742aa803c997704ec65d4da391e620547794d378bf633aa696c8b30b6d33ae079819721920d74342803c98b723041f2809d068d316619981ff118634b42de8349092618da199c8c306960ccc1a24c57818e001ca614c018e96407cb1e813b1e990fae96e93a509fe1fa4322861d194a04f2199c8b9066618da03fcf3907d601fa52ac6ef14a901fe463865b1e72348c0ff807f069a22e431b8b6789261cda03fcf3903fe196c69188c70b621cdc03f8a54941b237c76185f701e23daca0449ef91b632f44a2842b1a79246671b8d372a3d24563158b9e90af0c944f747d1a8ba22623e6c62f131d14ae03692570d9214ac2db476385b653aa339c1a308b6117c1f083008c372d9c49291f3205642bc87b44499e8a439a222c6f301f1002631580088307236c69e93b3130200f2012cf5511fe11143c981831ebe186c2f18449004a502c1c386731d311ac625284a9008e178448c81190236032c0d081ef1b5e0052339c02528163d5447f837706fe316c0ca8f2a8c370094a0583871d321d8c7aa88ff272e0ddc3b592ab06fe316c7958195089f17dc6be4195808e113c2be85ff19d6139c23880cb071e04620c1c02528161d8c7aa81950ed64aac1c3837f1d323cac2fe81828b4b12947cf42c58d0a4df20cbc8e30d123f720cac02528163d5447f9397088a0e1c1bf85e10f263a6479581839c3a011c06c92952d1a462c92b948c82071d04162873c804b1d8c3e6909f0ede4aac0128f2e8183033408c4045894a122c2d240258ec6427c955876b0f9a3d5447181832142142c79580251e8a3cf498995d8804b3a643e6909f0ede30043e98b331eaa1d8c95582fd0eee1dac78d917f11fe31647b88449017a368c3e888590f8a022404585390ae622442ae855726fa3d7c9dc861b008a065c0608195143224548d590350b42315c84a802510ae039c08141958f9a3d5447f8a79150e217476f83b907f6)) (q (ReplayFast.packedGroup 6 0x2bac5e280bd13e21b546e886e7179a1eec13189fb1bba0e5a4fdc30d077a23c456589531a3a027c61e80bd014624142908aad15d600bc5e289f10dce2f343468e9b18651b9e47886e70fa627ea6e8c82f106a2f348948bca987b347447883bd120a18845658953005e279447f830d06fe1a845e2860507321a1c2f68d1307f630f43668dd10aea05fc8a64ee9a1ca3b9a742c4592746059271bc8af1baf25144a184210d19328e5658dd71596254c4f2882f1c6e328c4a44e3787f61084970868d04c647fc4a14dd792a6375a6ecc6eb105e1eea6ebcd532b4134be3c6888c994715f4a7e4c958f1e486a63bc78f219527ee4f28ee90f3227ea567c60520fa06eca714acb877a0e3468e8acf19ee23c4482802f11fe284c310837306fe0e0c5d08bc715962d62567c8ff005e347447883bd120a284c3108be506e60dfc1c18b9f1de62d5c565c41f21b12a4e1b98b9e93f741341cd46db8db627c23eec6a30fba300a3a4c29b262e06fa381d64913f50e2e03b8128814727541de830d01460e2c05c838316220dfc5918373163a013c025807100e601340378c952bd60cdc0f081dd07022c5405e8acb164e2b3c54989e51a3a23c404f89051c7e1f1401287d50e06188459f89f105fa1d24595860520fa271c1364749994a0c84066821b04b1028e697804f009601c4039804d00de3254af58d1d061a23c45658b27013e1f5459f83bd120a188401287c5116622bc4588381162a27946478b2f0c4a2cac0518a390e9200f453f94150f76098c168839706ca101458e4749877a415427f8087071a3f643a4861900ce047c87d8e830ef62c721c5cd1d18ee0e341de8d1d07162cac67b8b2f1596328c5934d758f12486a1c5c04f009601c4039804d00de3254af58acb164e347447883bd013e24140128621194a16ec2f0807300e201bc027804b009a0dcc58e838b1c9a3c2a64ac0bd15962c9c4ea8d1d11e20ef4186838d1aea2cac051809f120a1f143108c950b8234e46eb88c3070644645884dd7918602e419b81dd24021ccc375930c9aeb34741de838d19ee2cbc64acc951a5f0dfc5914c95959632545934ca3a2f6188475b4c958bda0e0c1c0837316222c546758b1c98ef1f1404f4acb9a3a3adc315838316222cac3188b2f06e639c458e41bf8e0606fa465c95d20f1217e17a895f0356436c22f90b926791f6e03580670cc91c7618d8d7f1a32439a361c349068a231410146bb805e00c460386bb17fa049c3238be30bc61b0a35dc02f181e00c455592b90c7a2f8c35d85e716ca39c4a1680470bc207e4358953f003e40fa35dc02f0062393460345d1891638dc2de45a183f20c6c1a5844b9f220202075c67d18bd00c601786bb285a1aec0178b9720e600c49ac80e58f0a1742018c44b00621aec075816b005e168471c8db701ca47d49ac91851e89112e45a88af0e3900c6075816b005e1aec5cb90730b46168471c80e526b23d1435d802f172e41cc2d185a126b203ac0b58e3901ca112c01845a1805e1aec5cb9073155603ac0b592990b6218f40fd85a1100e1cca072c0e501c60e3c0698366889700bc35d8b9720e62aac075816b0cfe153c2d088070895168655585a1005e192c09345a181d605ac01786bb172e41cc03681fb024e16846918732806303ac044841328a200bc35d8b9720e6168c0b5861f0062149c03682f703f60e0caf840eb805e1aec5cb80eb07062d949ac9073285a34e445e885f0fb503ae07587c5005e1aec5cb9359285a0e0c5b2871d116a22e437686ef071e02dc1b38d31023e04cc1fd8bc11a4631dc60d471d805e1aec5cb838316ca41cc69c942d26b256c438e92b90fb51c7601786bb172e41cc69c95b10e3a57d2075c02f0d762e5c83980eb240207ec6518d390e3a1cba075c6ef0dda1ba445c88b5005e1aec5cb9359285a0e0c5558b6501d602dc1b383690266232c39985a10e39232e01786bb172e41cc0fd8243048a328c95c806d0226049c226944a8d7700bc46286bb25f232540ff81fd19464ae45bf812706f20e242cb88cb15962eb45b290b9067214c439788b50dd2463264ac8c5271e0d1485c92008d7705ac462802f192a07dc0ff81fd194601b495c8b7f0a6a14c409383890b2e2d9435d872e992b05ac462802f192a0d1c45c831b24022eb400b8d23100e579c1bc837706f62dfc5e98b651a7253c264ac8c5005e42e490086e90dda1bbc55580cb0e662d94298838725be2f4a565c8c5005e232c90490b925be49fc9c79200919723141a48345063607f4ab947fb86f22dfa38ec02f065e0e0c1c09359285a2d945bf871d0ff6217ea7892b88ff700bc3edd0a1024d1686298802f117a168445c87191bae2e5c45e8641005e191c2d086e917fa2f8c607832f1db230646ec93588b431c7445e8ca3005e56c4265906a8b2f1e04555436182763252190c789155508064718ce681fb3a04677818d01f905d618d93be824f0f0c60c81270ef22ff49cb95930bc217a45f18b6502b22e5ca168381219203cc7538b7f0952011c742835d2115049e60d83c318322ff460382010f8a520437581271aea34246078b7f187217a41c08b6502b22e5a0a4c5ef271644742de8de5006a020403684a52129049e6038c1b040252043758c1907862ff45f18321024e052453c95931db21dac3bf8c0f16fe4bbc7ee8a9b2859) (ReplayFast.packedGroup 6 0x33dc71f83de83cb009c0148d1d013e23c41de89050a420a6c051897b135e262c06380bd014a2794186832f0d3e257c0d583810e9227c40e38d3507f64b849f481bb0152181431d812900ea4122063c0bd014a06fc1978b05070205545f680c717f239c4aa440c7837e02f41c08b0502aa2fb447f838d00660cbca128d1d013e23c41de89050c42009c3e280a50d3e537406386fd289a3294aa480d301e61dea063cbed0f8a07746018d39219502960df8d791a3a0ef41c680a5017a170411b80c7039a33dc57a8154839b0e0c5ab40c7814a02f42e08d1d11e20ef4482809f0f8a009c0ee80c7039a31dc7d041cd8c620e0c5ac40c7aa363474052809f0f8a23c41de89050c42009465280bd0b820c8417e802703ba034c12c821b01f21dea052c0c711fe0e341c0895f065e546c05281c682ab009c68e809f053623c41de89050a4200a405186e70f99031e0638027005206fc0518d1d11e20ef405e809f120a148414d815507062b5c5ab81cd0c5e472c4c781e50dcd05563e28597155627dc01240c78aea257c01381dd1a3a23c41de809f120a1f143108a45111a0bec418855d004a3ae45a08732817f17fc08b40a18356028486d40a585fa3d147428c8e814315d4522889514ba42e455d402793aa0c341de8337004e06fc05189e51a3a23c404f89050a4205541c586fd014a02fc4bd91cb135e269c05e838313e21e641cb839b02ee02841e48128817f275418683bd1a3a23c448289e5013e3ef406395ed0c6216341fd87d305160e2c3e280bf11fe0cbc1c0837f06e6071c3c7829308822d645af871b16a64a44a98851f007911062c683fb11fe11046838e530d411106318858d07f6188447f8a1317ee329406990e685270cbc1c081c706e61b6a063c9d5061a0ef419b88f113ca347404f82930736028408f8fbd02ee0fec3e980a5071624140aa87c5017e02e447f832f071a02f41c0837f06e60e0c4f881c7018e1b544d189ab0252180467b84410db72e845cd8d072a3511062208b551786341c509459592be4682220c78f071a230c398872f03e2124c06980b7071e00fc5ac8b5f16a629fc4af8c84814b275418683bd066e3474478890502aa027c05189e50b2a029422082931f7a0e6c0bb8605025226b44d286da888302942ca81550a42009c4bd89a70db50e2e4ea830d077a0cdc68e88f1120a055401380bd0716165405284410db70e0c06344419a3a23c41de8905013e148401980a313ca0c344d189a7135625ec35182931f7a301c1cd84090c0a04a21c5c38311e20c344f88d1d013e00943cb89d5077a0cdc48281550a4202fc01381bf0066028c4f2832f07162be460391cb070250c41498fbd038e398c1cd8bff01421b8c370897512f226bc4d389c9183a0f268d680c68717347447883bd120a055404f8521004e028c4f2830d0d4611044bd8993135e269c4e48c5704da18ac1c540bf93aa0c341de8337004e06fc05189e51a3a23c405e8b05013e24141c1852102aa0f240128c030fba1e5c4bd89931316269c4e48c570b2a02fc36d43c9837e0ef44ea838316c20dfc5e7830d066e3474478803311fe2414310838d017a0cbca1280b9079253740d590ac8793230c88c41bf814627944ea8d1d11e20ef4186809f120a3edc1e48521138e16344b9862f037e0cdc013897b1326269c4e48ace837f02f44b989e51a3a0ef47db88f10792241404f8521014618bc01489931392328c30289bb061a27c41c081be938f2c2c4b9cd1d013e1f5447883c9077a3edc48289e5017a25cc1c08c3d029e538c65181bb1e0a271a61ec0291a3a027c3ea88f1077a241429083c91f6e028c4f2830d12f6264c3a489af137627244f881eb194602a40dd95328717347447883cb077a241404f89e5061a165405f89f1025205dc1c54973817a347447883bd006623fc42c89050c42027c29087c507923edc05189e513aa0c34197838d066e0e041c1802702aa071c4bd8993131e26bc4d389c918ae165405f89f107160fec60e8b0d29262fc4a168ca501a638544b98c0e983b101c2048e5b18390e2e97093e90716396a585cd1d11e20ef4482809f0a420f247db80a313ca275418691ad0c5e2ac4577897b1326263c05e89a713920e043738337159f0e0c62b46e79a3a23c41de89050c5e027c29080a313ca0c345678b0a8067347401780330dce30f24ebc9d725c1328e47883bd061a0e64a7182bf13ad30f647883bd120a027c3e288ff065e0dfc8168bcf0d423edc3ea8bcd17921bac6844b0b8e9227c2447c957211e223a557c68712ae57445574acb92ae236441f8dd6911f255c4474aaf92ae236c447cca923e200f2373c3bd11e2347456586e7111d27ee61c8bec911f255c19783810706071c482888f0d1a1084178845f03562d7c74d951a911f18841b98957005e0cbc6e4951b173e2abc8d68fe48dcf2b2c4ab80331a3a0ef447f832f071a3edc1c0837307062dec5d48b61083e06ac8d08e1908b64e5417b92c907ee1a3401e8949041f05b42a886ce839b028c68e88f1077a027c482862f0dce0732019cacb1a3a027c3e289fb19461e5c0128953065e0e040e382fd0f1e083c447883d007a108c01946e78a42028c4f288f1077a0c343738acf13e12ab6585868c93f70dfc61e8d1d11e20ef4482809f0a421f145658953005e028c4f2830d155a))) (q (q (ReplayFast.packedGroup 6 0x17745b2412faa724222094c637265a34541a2836503a2534a075cb7f20ca03ac3788005105a1eec4fb8077025209c401e8fd92d4104a607586f1000a20b43dc84ff0f7601dc6528007274e395c0a7812f013e033c3b5900d039604a2097c82d0de24e9c3dc84ff194a18dc09795830266186405b85cf1f8d053e96f88c70e26036c0cc84990e2903ae5bf8077000a001c1c08b9701d605540bc84ff2a42053a0bcc8c7194a01b496f871301b6066409795830932080a0aacb7f181e1ddc04f414f994a18dc82a958324be22c43758af0825f01b496f812f033a05ba075c00716fe303c3bb8381172e001403b80eb013d04a6462873081d701ac65292df0c6e3b7c8e7901680ef00140038bc1017a01dc075863d253219147558aab029e04a42d885af16fe15041bc92df175a054e18d8348829f03ac94c86450c7a00c403b8005000e2f0405e8aab02522dfc2a088c706f22eb418d93d521ea07cc2f2808082530bec09492df03f205d4a97956b1f6904a65cb942d070642845b240f58c6e0212075c031180e01dc70d809f813e4e5a063d127041a35942a384a0813f2f8c39285e30bce2ff4a8c8b6480ef00c460388ff013d001647f8017180e001403b809f9832049c63c863d0bc22f8c39285e716ca41bc07581eb175901de00b8c071f9e386c32186490a2d00ce5fe85e317c5001600b8c070f8a001c5e08005017a00cc7e78e1b00ee2e5c07a809f14f229cc9cb89a91d560e0c2f08c0f16ca1b5c94e899d08fe16447698be280ef00cc7e78017180e386c03b80c70f4e1414094932f05365a82094cbe307c60bd4ac98bfd12be3d3a063c03300ee005c6038e1b0536185a03bc017180e386c7e788c701b64fb2019c8ff024e287400b88ff024e00cc54b880e8067001c01988ff024e0aac1f0927b28a2068c75a403391fe05e4093400786c2001c01986f70df21eac3d6813d2bee1872019c00711fe00cc13e8415076e35ec7f78c9f1066540c0934033800e23fc01980771fde56b462084ff0fd218740938c61027901de0198007002e301c47f8417265e141403b8ae90f860e741d58cbb0c3e079494c8725015101de2828417000e23fc07b91f5024e187cafd8293027900ce00388ff04fe00cc6668077265e29fcb1e855d0aa2306409380c708262eb41bc8b7f0d765552063c007002e301c7f783af2792028e2f08c7880ef105cad340338f4e14147a5901e800f001c19486f9144639fc34b84170a0a4cba003c07717c623fc0038bfd0252049a003c155029e4ae4195813d000e21cc65d400591fe3e748bf90a5018e0014019814f0656028c73f800702aa4ae2019c8ff1f3a45fc0638005214a054c01981bf002e301c7e78c190ef20e2c6298413082a2eb499795552c7a07aa0dfc8ff214a45fc00b8c071f3a031c0028fcf18321de401981bf07174adc96d829b8e4a4e5a0dfc8ff214a45fc00b8f9d018e00147e78153037e0a6c1b0c323063a50b214dc2932bf6318413e8415075d0a4e283806b2a0e45acad7841523ea2eb49978617108207ae35d87fa83cb005c6498277076906fe195813d076a0a946494005a14a190c09a83d3000905561e8884c82a71a0c20b954e829f1bdc2838ca528364ae2063c03317c623fc852917f1f3a2ff409380c7025304a46038e1b2b25028e27f80a3256e01b434b836114762132094c03125223c9c6528007265e0cac27f84172b59031e2f18017180e02a670d9396814b0f3c18e93be80673e740198b7f07022e5ca1b933280ef01dc37b86f9027a028c00391b525324adc42640a38dee1be409e88b90f6e13fc95b83b480ef01dc34b80a309fe141495b83610079028e73f903480ef0cac1948507206900ce47f90a522fe00cc60387910dd6005c7cc403391fe42948bf8f9d00662ff4093879305fa441475595af181e01dc20a80492bad01de1f5942c806723fc852917f1f3a18f485f9555265e10540199041175a50b41bd934716c900ce45b80332b5901d617b806c806717e44578d42804f01b492b8d40800f39fc0a940058c3a32ec283832a800700cc00190730066000c1978005014a4d62002c077046e00cc00180bd004e00a405189e51a3a23c41de830d071a2ff467b809f120a0a6c290897b0e9226bc4f88075000a001c0dd952c814b00cc0df800318320bf4197895f070650b45b28d071e8a1e4c0504077806606fc0018c1913ca347447883bd061a0cbc4828eed029e2ff41cc838326b20fec6838b64800734744788003046e02941e580768007000c197902c814b347447883bd0006241431089e5061a08dc03b814f07320e0c619837f07f62d4c86c8bc280ef02f468e8003013e23c41de89050a42009c14d802901462794186897b0e9226bc4f8807508120ffc5758155000a001c62840759a3a23c41de8905004e279497093e9037618140024003814a009c0ee89e51a3a23c41de830d065e241406380030c6a18bc0a783810732071c1fd82fd0b2a2f9419090068007347404f88f1077a24142908027053602f401480a313ca0c344bd898f132626bc4dc89c903ca170411b874913e2000c0aa8005000e06ec1cb839b081204a2002c0271a3a027c14d88f1077a241429080a30052264c4e4898f137225ec4d789e5061a07ac71f826d015204a403b817713ad000e478838d000601d40028af503d6) (ReplayFast.packedGroup 6 0x1794582895f15ea1a843b590a08d4302f401c803b2b264e5c6b28aef0bc22be434bc79128d1179605e80390076179231dc95d12b62bd45828ed915de18d675380710c5f129406945e58ee655fa2e0cc9904fe4ec22d7cad70f4a2b8a007c1fd001e1cca0fdd0cb03f63ce22cbc8bd169116561bf8ade8b231bbc376904a8a8f1e0c37484ad1ab613742a88f848a4317d491f451f8636088c4f58fa9201e245c1a445179042378c23481b4826f35a447e8bee825b09fc13b8137025a13f40364449810e02247af8ffe88830f947e543eb8f26486a1efc4ad14190f2e46185ef093237921e4c64f22550e6e3748ce887171e4c2be8f210d1a0a1464782fd107600f40d18d9921721b3a120c2fd0e4d08363c881fd068e22e40f2cdb30c6d010e64780430ffa341202fc3d5116e22bc02f8fef123905e63c89280829f04c403640a1835617fc3c88f6f008e3e2ca7880ef216601b40b4816b0eb600f42b89023054101ce6f285d080e303cc8738201219201be2ac8f4480971e44583401591e624aa003c04b16460ddc58e838716220054003844f1629013e0fe80968097012c59f8015165e001c58a804f16320e0c1b98b11163a08349cb85e10bc62c9c47180f3064a311402384a50181013e0038b1500de0c6c027406f800e2c540258b3f002a2cbc0a78c79166607f446293970ed61dcc6ed8b368097012c58c838316220dcc58e8007162a1e4c00390a11629012e0038b150096013e58e837b02f1012e0258015000e3f8c58a404b800e2c540508b1106f62c740258b37009b088c9528eea80972d1c0038b15002a0284588837b163a07945a188eb06362cbc0a7807300e201bc027804b009a0904312863116562c9c1908b071bbe57aa120c015165e001c58a95b3145e3474726890516660ee468741e585fa504c1f2895b00ca118420e933a802b005458e837306f60ddc58c8b111646028600380411629005600a80a116220e0c1c38b19164609040038b1500e601c4037804f0096013417e895f03ca4e5c3b582931e161dbc59988c503fa35c49ea4293906e3baa0f2c007050a2c52050c01503ca2c641bf8b230142090659f9397041b001c58a87790ee62ccc0728b36814300540f28b1906fe2c8c0038b1505fa257c6838f45285e02820f5c79119550796003819d162906fe06c88c70e4207e49814015800e2c5400a8b23070e0ddc1bf8b11163a2c640cec8e310ad00560038b15002a2c741b9837b163205e60208b10802b001c58a801502f22c440ccc047226905e62f08007162a0e0c2f38b19164e03d44638d42802b238c2f08007162a12940cb8c450baa2c443428383002a3d149898b1882ab0bdcaa9412981a6122c69640a9a0da4732003c06f00e20134039804b009e001c7858777272e0e24588838516460de458e838101522c62075c3231305025e18d89bc812b231c8b3409391ba0c6c590409191661d1a03bc48b0b6d001e003838106f22c6418d8b1c800f001c03b804d009e01bc0388073009603aa03bc8df046e01dc0aa84ad01221e0c374804d00e6013c038804b00de26347fe87651022397441a883903922d1c6d088f3017a024c04b80fb1a2236fc100931516562cbc59386690c463562048c1dd167e1e0c374877f0252025404887650ebe082c4088241130a44fa0aac007009a013c037807100e6012c0aa80ebabd603ac44b415581d62314a178dda81d70de41c28389163a2c8c58880a9829e17745974077825201dc00380a901d605540bc93970bc206643788f9b095a3a04a678efe8333178437880ab095a356c2628eff263e175a0bcc00700ee02a4075887d02ab2cbc9cb814f8bc617a45938159162103ae3bf8eab167d02a61c28b2280ef01dc3b583811632231c9cb80ab215e03aa03bc14f02521e0c3788237070a0e241bc838116462c4458e8b1907ca504c924831b068e31bc796871500ee02a43a69276829f053c597838507120e045918b11163250bc2f18159164d053e5a1804d009e01bc038807300961e0caf5838507120de41c08b2316222c7458c814f0faa05520a7cacb168e23ac3b58095012e053c53d8d8b10d205563c38b3e829f0c6c48189010772473c593862b1ce22caa099c0fb263d04be24585bc82532384075c379163902a63788769263e0da203bc6f10e9e08a411580cb007a140c3dc400787022c62002c00500ee329400388b1116a1bac37886f9180e303c0548b6501d639346ef85e117fa16eca698d4c81d702a45b280070dd6301c04f827917c502a600386f9117203ac0028077194a01f43bd8bad008250aa003c007172e4d2403b80051472001c652942d01a6112204fce1b0ef23062003c0eb000a01dc652800711fe053c04f81fd03f251d460384ff25be03d403680cf026618640b78725035202a4093409f80ee00140a78a39194a23fc04f8127025e4cbc88d84ff25be0d14ab580cf00d9027e03b8005029e28e40758ca506420bf47558259013e0f84ab588ed056604a411a409f800a03ac7108c071d56303c3b7814f00ee3294003809f24bd053e075800500ee329447f81ef029e0c8417e8eab1c4209646078c0703a21dbc3e0809f89fe03d404f414f83de329431b812702aa55540a7415582aa0f8428f41558a3e0bdc579414fa96a402499740eb81d623fc0938b7f07022e5c1bc8389175a)) (q (ReplayFast.packedGroup 6 0x6ac08880b116fe00bc67189570fb615dc96f8fb28163010402685e102b22dbc2f18b7302222dec0388b7d01622cd431f92b916ee4b7c1ac8b75118a07fc1a340b1808201342f08b6902b22dbc2f18b7300e22df4475811116f6188405e8b710fb617940588a731d8a24045bc81ed16ea2314375834706924b5c0fb85310a4e4e7406540b1817a01045b4815916de01342f085e316e601c45be811116f62dc42f287db03561144475862111ce33f438894bf0e9202c43988cc514b20fec68e84571d8a0c0416782c909891d2645888b5068e3fdc7bb82028e6301040388b7d11d604445bd81ab016233141fd845705be0c0416782c928ae13166bd8b78816301040888b7b00e2204440b881516ee2de487684c522c6331c9f180b125ad1c4667e8b690ad2205c31dcc5f16ed1796475862107724b7c1e790b9235a149c5b58a73062210146fc8cfd13c62b0c1cb88111d622de2228cb7d16de19a433e86b916e21f6c7d9844587720f3c8d6950b16d504462be93a110be02a63428689007901c60d5804112ba02a462d404d822201c40268445272e1dac37a85f711be12b46598dad0ec9111602090b716e90446026807102220d24458804116ea31e45bd939714d24aaa185c5ff21b615f49d082f518c10446065804100e204445bb86f3094e4e5c3b588df152104467268b7480e3010402688c5068e0d240fb81ff01964b5c37690bd16f64e5c61c876b16ee37d43ae8111061501360ac804d118a4b7c02083e516fa0f3c5b588f107c60ee45b4807114f229cc67e9397088a201c5bd877307be2dda222d3970ed6125c18880bd0e221cbc5bb86d5187222b45bd91090af200bc2288b7f102215a2038cb6f120a188431886c716e606ac2bb87b2809b01045ba93970ef24aac5bd8a6900773b0c48b8a24806f17945758445006e2b8c1bc837b00e100de01d8445009a1794575803715fa1cc456b838915b6016c07290150c762be2222c5e515d600dc57e8adf07020dcc1c18adb15c62b5c3c5804701c203941118e15088a213a026c5e515d600ec3a48af50e9a2b7c0ac8ad707120dec56d804d15c51d2601d85e515d600dc57e85e915ae05643a490af20551d7e93280b306991d6684886d08e9b0e0456d803b0bda1794575837307062b8c6758ad68e8f4e0c01e463b98f22c122f2c63b009a0e1456d44458dea403a026c03715fa1e2c111803b19de12b42228ce880771cc456b803b0bca2b6c01b8afd009a2be43c28746809b01345828aef0e622b5c2f38c788c5312b43c58afb0c5211167328444809b1cc456b85e515b600dc57e838315be0dec0268ae28e8f00dc57e86e90e622b5c2f28adb07062b7c1bd874689d70bf43c484ea8e9300dc2ca8afc8e8f32ac5714731806e2bf42f2859515b51c9e4708f2d0dcf397498446e18dd2427c46290bd24564b5a2f2c03715fa0de41c48ae3215e2b5a2d7c4ad11b21ba4876878310921d943ac96268b2b1e2c25685f701d90ff64a28cbd282a34f2192cdc900c7018c69e407195b6010456b4037806e2b8c038837b15ad01c601b8ae306e60ddc1bc8adf15d6010456d40398d0a21aa01bc0390bee00dc038427b91c60c92038c0390bee311425284a901a601c456d90e71e8a35f2038c039070a439c7a28aea806f03cc01b808300e20684344811b0da2130c2eb407181e600dc01e80710f4a0ff454782cb234101c67a28b1715d635fc2ca403995ae00e41c48ada80732b5c01c838315bd00e601c8071187239345828af9070e1c6c575407191c617a42f38af515de0b14996803b870e2baa01cc31b11c60d9c9898e3d01f600f407c84af00724e5c726876b15f21bb465540398bc217a42ea868515e900de01c8037017a00ec56f80710dce09ec3708af90e4e25744ab8b09161a23ac40b85e51492291c4ef8a89272e331449385e107f619a42d78adb1ed22b9c1ab8ae311c634549898e3d01f651c22d7c38906f216ba393caf504f601c401d8adf1db22bbc0ac8ad70bd230e2370c27b00e200ec56f8e4d0e4e2bd476c85e90dc11c9e13d807112ba255c5848359161909ee373807100762b7c582895f15ea09ec57c95931bbe1b86577815915ad09ee582803b15be231439886e103fe1d1c393848d092e18dc13d806c8e4f00ec56f86e103ee07fc038871b118a257c57a86e70e4d1d1e01d8adf0dc207dc0ff80710e3623144af8af50dce4b7c24b87278292564c57746e180e200ec56f86e10e4d1cc63c68b048e4f00ec56f88c50e4e123431b83468e4f231439a873311721bbc3768807019e0d3238dc8c5041a1c4e3c781fd0dc11b9e038803b15be1dac3b987770ede2c1456d8af903fa231410686e1a5be1a863fc8fd680e32bac038863b86ee2b8a038c03b15be18ec57c80710d422c2236dc6ed14951a864718aeb070e0e1456b8adb1afe215c192889d14da171c06589670dda372a31dc8e300e22c24575803b15be0e1c1c28ad715b6215c44e8e4d15ea178c577407191fe2bac01d8adf070e0e141bb8ad715b62b8c338819d12c900ee31d803b161a255c4aa8af5160a3b641c1807106e60e045778ad715c62b6c20f937101a501c601d8b0d12aa2c144ab8af51db20e0c1b98aef15ae01c4571463b86fe2baa01dc03900760dfc575838306e60e0456b8ae315b6466c573863b1612000c5218ab51602) (q (ReplayFast.packedGroup 6 0x23ac5528110829b01341bc80c512be2ea404885ff00e22eac0588bad11d62a9405e866902b22e7433e8b9f0b0204463158111174605341dc92df1d7a125c40b8547174905364628347069207fc0fb92d70196125c37684a508fa13a427e94e51031044600380370c56160447587d5103224045398cfd13a639a42cf8608818b01341bc85ff035605640628111175103160268859018a19a41bc80b1175a02442ff8071175606ac02080bd029a0ee496f83cf07c215dc36986210a6a149c75e8811102e20545d28ba70de21efc72b84ad1f8d0536183809d1f66116c6a3818f23b2153c33f87db0da5031604885ff035601043688dc50aee15c496f8307013a3ecc22d83471a8e35dc01e40b1812217fc03881ab008200bc4ab80b10d0e48fc366857725be473c14e40b192ae06ac5568dc4812301341bc812f173a010404880b12b262e82058c1ab0bfe04442ff81ab00820c74a5f80c511e201341bc80910c6e22e405e8ba90162053484f878317461f540f68bad045a20443a7824b05960c2c16f845707f652c43b1843d2bfe046c0c7862109b61b2a185cbad175222e405e886314ae33f47ba84371d850b2e3ea83b925be240c7ae848914f208fcb5789a909fa3b345d3424b90222ea45d187d523ee0b6c1678ba708ae1b641dc824b25bd08b65d48041213e1e0c5d187d50c6e129c18f88b711721da411682d126960b2c3dd8457174e0ee496f86d9102a092e432848909d25aba0f6c8b712ae47c46eb87510d4e47620a6c5ff11fe05348ca95f2829b2e940588ba90bfe06ac478812f173a18dc45988b9008202f424687370e5e0ce419e809d155604744ab8b9f09922eb42c0862b1a4e205c2748f750cd238ac49340b18bfe06ac47f8637116622e402080b125be0f8419c833b217215dc244852903da0474468847d2be6132439a40b18f8a2ea42ff81ab11e223fc0978637063a0c24020830712ae2eb40a681ed174a57cc40b848d04960c2c5cf80b1257213ec03488a6861723c45ce862b24e6158425284dc84972e943e28b9d017a2aac38f8b9f1b562e9c2c0948e83db18dc45c909f0f06203c2448edc829b01040d5830712ae17fc47f812f173a18dc18f831d116e22cc45c82ab08ae0feca58934b029a123423895f30ed2427c3b184d5023505365d687c5175223fc05e814d174a57cc40b95f5192e2454aff414d894e221cb5787690f4e2012062c04d06f204bc5ce88b300822eac1f280c5174206ac4ae8959061504be31b88b30bfa04ba062c04d06f20104ac980918ed61ddc84f8ba4809b17dc020804d018a2dcc5b482ed16de05345bf802f16e244240488b7d03da564c31b88b311721dac84f8f79255507b6311831d16d623f42f18309017a1f147c9915514f228642cc95930dfe1dac5ba909f16ee3b6436f8b7b0fca2de2048c02f11660f944a884cd123a4f740d280910139053602082ed16de18dc45988b9029a2a1468e95930ed6427c5bb92ab1db212343978b7b0f8a024470f8b7c829b0c740a68b6a818b18dc18e804116d206ac2ff82ed16de03141dc92df07c60f9419d8b7d022e43ec8ca8b7f03da2dc431f964683db0c745b591ad14e633f40a6c24b1d4903162ff82ed00822da40a681ab116607b418080c512ba0c2e48e830788c20aac7d943018bfe06ac088c11123990bb631b88b3025f036409740c580822dc42ff81ab01fe10fc5b780c516fe23444ab829d8fb63eca062c31d16d60cbc1258b7d0b0218ac062424b8cd23dd2062c0c51d4907b631b831d1166010455e830b16fa2dec0f680b100d218fc27d88a683db07b45ba40b1891a02c20f6c02f16fe17fc1ac8b3516ed05360d58041063a2dac31b88b30ac215dc2b8857d25be2dec0a68b752492092c036829d16fe0bb455e81ed1d6640c4408950716f10bb62bb88b300820534924806d25be15f42b881ab0602118422d809d05da0aac1a2803d1f9603640c787db29dd0c062ff86bd1ee90a7645b895723e21184812845a829b15f42b885770c6e22cc45c8ad5091a02c40a6850d1b5e1304693414d835617fc14e85770afa2b5431b848d016201045be8b7b25be158445b888f029a2dfa14ec637091a22cc45c87370e5e0cf426d811c829b0c745b588f111721f1438f909f24a62ddc3638773102e49ca058c8b31172325c39780171b5d0136020815916de01342f085e316e606ac0388b7d016247345bd830116fe053459a867d16ee1b2c1ac857716ea4b7c14e414d808201342f0815916de178c5b981ab01620c045bf91cd00e21114365857725be05345ba829d918a54f20a6cb7b16fa0d6431d4125918a55ba062c00716fa23bc5bd8a9d150e2a1450c8d1d13ce241448083070c12181c14e814d03da14544c7870f024a26947d3846f018a2352222c04116e201342f08b6902b22dbc2f18b73035602c41808b7f00e22df43348445017a01040ac804d0bc22dbc2f18b7300e22df40d580b1239a2dec1808b7f16e2442436386690d121a1401e845111ce115c16f82cb059e0b24232960716f1119605e803d08a223bc5b484c50f8a47a475d8a73102e33f45bb8ea511be11943788b2d297d13166c187bf16d613a47158ea488a323bc1fd82db05a624ac5428d1d13ce3b14480860716f21f1427487be8603255c34386cc816301342f0804102b22dbc2f18b7300e2) (ReplayFast.packedGroup 6 0x108e29885250c2d09d637684730e5d045e0af8e3a80f7108c03d4107a0f217c43019693119622fc42b93bd07aa3ce432c864704ea09dc083832b019a01f41d7844d022d041e2f8848b094a1bdc43492971d2e1e6408384de90af17c442b8b8310e61294622887597d62e62439d0790be2180c43980d7019a09d443a48738be241e430188bf0b7609d403e8381296e2daa301c8bf0c0521a62578f6290af0e3442b88cb10d2011c4328c6f10ea09d443986f710fb033403e811890eb22fc51481c11a0921ce45f865904ea3a5c43992970232122c03e4873819a12948de4869ad2602f4465854090cb035c54f4857917e191c8b88f01145213fc682484f9d02237c25686931dfd213624c8591273d09d632c8f390c8e09d4750483b917e246a0adc8b10b75045608a815b016d20ce1c78368905b011c80d9148895712ac2b984e4904b05f40c2811a8b23230c2c8481991f2204c7b2879f0fae218c31d8e6c8253011c060803d043e097c40782cd00da1254273852d025216dc45783648ad703bc66440c1808e15ac0368e450916203c10d838f0181203e12e82a704bd15ae24a856b09cd06563c9819490170de42ee8b9e8b831be42e047fb82be18b23f7c4770ff5138eafa872f09ce138c6fa880a89c71cbc27384e30fde43523b0c6ef0dd21d823fdc4af2b151fe618e8b0e8d2347bc3489086842f11444df82168fbb068490681148b1f163c24d80848fb7341481047d9a1823a046778787106e32223e9c18f23651f3606980f924251ece3e38bc88f33466434e477b81a60db20fdc79103f51da63c8912303f70f2c69181fa8ecb1a649d947618dda0e3c0ea4751811620ec809474f87f6378a18fc31f0dea22ea39ac1ef28dd1aa618d91ce8d4f02042dd4603921e3514637453f87ca34fa28bcd6f12423ce417d91508a2703640fe833289e3126c39a444391c21d82201c78f160d0ba657f93d4857f10bc49742bb8bd24e5a148ccf1123a196468240b3831a02ca11dc38916e9070624a914a82af1be43e040918bda2fea000c77300021b7c479881711a614fc4938a87150a3a54526873d0a863d92000c8f30ee6205c46982bf05d239a40008a51149a29ec52c939712022184352809080031dcc15d823b02f611444df84371412119447988171eca1e7c0008a7914f63a546c58e4910c60d540e0823d042d00067d5890102ae0a4428986030672000427842e98ee62a145448d1d149a362c9cb89011eca218428986a90acd0afe11d8773057623cc40b88d31416284415f844513a2249c77c8f9508062a1411e8d1d149a0ba47d582910f3d08ee3b982bb0dbe23cc40b88d3125257fc6f181b5150e2a1454485130a863a5468e8a4d1b1639249cb8fab0f3e218c43086a90522110c11e823a857f1b7c4698f51088a05ec6f1851709410aee36f88f3102e234c3a78a8915860aec15f86a728ad1d3e40b8d8b148e218c15c8e488e9b1bb437780ca8e93178c2f38bf7033a2d7a3a3c81128ba168e47085a28d4323140fe86a124151cd63fc87328e6307bc052471f918e17842528cce8e233934a4b46ff87a2115a363c02512011b0e13f95e88d7b04f430e46a79b3a296202fc9510832017a33cc8b7115e488ca1b80d90fb24a4a187c6591e7234147434037915e22d4298830e801324c47084007806e001c004463b806e001c4b545e5806e001c6c84057800e015a0e1c037000e070a2cfc0372089077e01b81de8b07001c01b86788a8f00dc00388248a33001c9544515806e41f226dc0370b05135601b800721f113360038037209d131601b89b4847300dc11c400d806e0032237c03712dd119601b8007189d114601b8007133511160038037132d10de01b800712f90d3e01b80071321016600380588677001c4c74339800e25c218cc00713150c2e53f9002860f2ddc5ba835916f503de45b88b50f821f0c7e780f7223e29fa176c03706310b8e92b917a85bf1e4c26e42cb8f86155443a429d805e23041f289511ff509563c586f104a90a0637986f5242d09b690794d2826f04dc49e424b8eee302a116c955226e1d1a0f6cc430405053603680d50d8504462fb8a69095a2b4c9d486f500f903161f28fb3060e29ba058c2c91ba5024628c856680f317f4038c2ed239d01360ac804d06f201040388ba1173a178cac988970ed61ddc3bf8ba3174a1b845d44071812206ac2ff814d00e2473c65892de80e305340268379018a257c04880b100f22e7c0d585ff02224b7c0388b3503da57ca088c5770c7e1b2a03cc111009a0de45ce814d018a257c04885ff00e22eac0588bad0c5619d433b807918be57ca03cc037000e05340268379018a257c5d4877f012217fc0388bab01622eb4475869f154a010421f80bd03da0ee496f83cf120a143c24b94bf14f229ec53985471d2a362c67e89e3174a1ebc40b897d00f2313c89382e3142227244e789710ace0a0409088670f9208f4454826c83db23142ff81ab068e0d240ff81f701964b5c3768489094a15dc23e85270d9504460268379173a03144af80910bfe01c45d580b1175a02f40f68b9f0b0204420f6c14d009a0de4062895f175202442ff8071175602c45d688eb017a2cd45d295f31556205c46292071dea2a1468e81ed0c420a842bb92df2a7907b646288eb1d7a24041dc94e506920d3c06541119752)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b3e1b9838107062e7c5b886cf16ad0e6e5f6877f0ee63b845b8839b17d121c619190de90df38347b846cf84464d8a22ec86f10e2257c3fe8d6f1a0a195c0d4845d0d9e111e16d818f0aba00f20a7c57d1a5d030603c8bef12ba03042238b8907020e0c5b88b57136a411a096c27d04ee04b401e84f9249a053a060c0c1039b01e45f740c1888e2e2406081cc80eb25746828cf908b206a403a40c1818206ac2bb8cf88183111c5c480c106e60e041c18bef173e2dc45ab895d1e8a26d42b89046936b257432886571e6e19541f38ee2882b10547a5444780f2111a389c8590e263b824b5c0df20651ca646c89571c2647c43948dd68e6b23644ab896b1c2647c4394c84900791c4e3bf823916e11b8618a81de888f2fbc2238097173e19e6026837b16ad111e5f78ad507c3257453a88c1088214fc1578de6858b231c7408cef22f61a2493242ad8e362dc2149c31b1e8a115c7f4817f010e3cf41b188e1045d01e647f80c10dc20a4c5ea88c70e262f1403c8b7107120de45ab8b9f01b217ec62c867922ce0c6c0a982ad1be64b7c92b8f350aee411a03cc0c10dc20a4c5ea8713178a231c03c8b9f06f62d5c0edc0d926060f842084079888e0304370829317aa1c4c5e288c706360214327880b0e621cd40f7821b277e01e42c78a550a3a076c17892ca80f3030418d86e105262f543898bc5010a111c327880b0436024c5f8807917da2f9c1ac8be911c20b1477544478dc20a4c2fc8bd480f30304370829317aa1c4c5e2807916ae0dec1c48b9f16e217e418d80850c9e24c44af912b0d921ca4223880b11c638f2405c8c71a4a1a9a19fc8c7067e16ea394c31b010a0bf446384591e8a24b488b4079835617ec1e492df00f11c4e1c28377070e2dc45cf8b57063606fa149c0c105262e7c1bb837b136a2f12149c6e101820c6c38989bb05262f9c405838916e21ca45f4871b13f5202e5ab80c10dc21c4c4dd829317ce02844058b709377179c4e28b5685271c4c37080c113760e245b88c7917da257c17e8931272e1dac3b7889505262fa24ddc9bb112e2dc24ddcb570e26010406047138dc203045e2838713762d5a370c0c117ca1c4c5b8838906f22e7c3708be70efa277c5ab88c701b2459ca5e81c91afd1b863898b71070a2f141c48b5717ca0304370959313922f52370c6e116e126f638e88e301e63ccc3d293291ff2177a389c0c10e2628245cf4713818226f45f381fd17ca275c5ea85e306361c4c5e2838716ae25c4a1792848e2707f4462955f06362f94394871317d227de76c8bec937b030447f86fd13ee1dac3b78ee117d228245cf831b137a40544f58fa911c2088c8bb818b06be4a9445889171dd600f41a4927b20820fd2504c37706f62f140208b5693ef2f944eb89dfab262f524ebc0c117ca27445ab85e9070e0dec5e28b9f00962f9c4eb8bed13be39345f449f19e2226824efc05b2029275e06089d116ae0dec5cf804b17ca17a442c84c693a30104416c5fd105a233a060cb8906fe0e041b9838316e22d5c4e88b9f178a17f4432856b01822fb4094878b0f222fa45f3835917e203cc1ae8182825317f4432856b025103062fe8793018115ae0cf856a866b1c1c19a890293a30e0c5ab8373173e0e045b8837f178a2f54079835d13a22756054886a93a32f942f195930ed629945f48c3921422fb24e7c2fd21b51b063c881fd12e232ac36046e18ed61dfc3bb8bed0dc22fa24e4c5fd18b1034646380d0938f1a344b449b18f2226c24e2c5dd009901c62f085e30bd22f540388b56875f045c1d749bf97ca17a42278b5680272374009905d057d26f63be876f16e2398c5f449bb870a0ddc5b8819d173d26e64628d8e936b01345ab49af86ee2e7c1bf8387171206745ab49ad97ce00bc60341138192044a381c7830dd2236438190ed1652062c98a49ab8f061ba448449a79cba37024d2d64505050d7e1af900e93471e0c47086e9095a03ec07c848d2ca211f24cdc7c10f7650642ab8fec932f230c3778fc2932707c43c289c4932322fc514498f8b6e16ec24a8cad00d91a9e46386a6931b0bf422c8d0d2436060472e48ed918e18dc06841038dae3594081821690333d9427684ef103114665d28c390e221c6c5d44239918a23b20a8c8eb146229e454381510d56240448282390a3614624c5cbab06f62d8a426c5fd1099261688b905c9307236c89b8f23007a34f4aae497da5a632ac196c9f9065925ee4628c3692f32dc40178b7e92eb17cc47184ad0f0e39947cd80f90bb5079646281fd03ca4a124b9c48d0c6d25c63a6938e92df113c5ae4847908e34f24b5c8b71bad0306060828f007924f646280d50e9a3342498c57b0aea3d14748492f88ae220c22d46e59442279c50c8a2f0dc924562f78c28834300f434281ac82370684077811a91fb038c03e4233846208cc8a182d9203d17968708d3c82ef19b467e89d312560b1c598860902ee1792478ccfd13a62a9a476c20d1dca125c96f48d78cda3b5475248d58d0a4162361c21b0d8523469078e5491973544222915c91530c7c04040598ace0164508405da0de3114334849f00ba249a453c55906d2221e0c78b1690e7126442bc59124a51db653692128427235c3b68a4314b2359c109853d0f3311bc885422f839208ba301c429203d1136017842b04fa471c3df85270cc5) (ReplayFast.packedGroup 6 0x2d8c5ca8bab0f6a292c7aa43d18f6200bc11383d1256e13fc66686bd10822922525c02f044e1ec407c87b5999a1d2c2828c748f6300bc113832b149613fc28287b10f6a1e9c1db83b5282a1054904803d084e3092525c61f005e089c19584470617292c1db423d805e089c2838d0b0c3a0c2c420823d2a0d210695c929917f6178c5f0423d8aba1bdc13b941b05620ecc8cc82db003107660178227026a184c532813d0dee298c11e900303b108f6017822714ca04f437b8613027608f400c82db223614d485c908d25ba156e1918c4c847b00bc1138a65027a298c09d8a7f2ce6305c4088c050dee184c09a88a1017a21042ad8c0d15562bb423f853100da506c15582af0f8a1c1451b8d4b19ba296439f8863041608f46384a658c2600bc113813b026a306c450832904fe1be4666815714fe1f1429a90b9002e305c036908d180a59cc157959718f6082c58b963d0aa230345558f431486352c382939708fe39da316c38716c50c2e28386f7005e089c1858a491a161a4c7ec827d0c5a446c3e190b914220eca185c5070dee00bc11381350276298c185966c94c704ec09a85070dee0eb4b01911b00da3c3401e4a5d805e089c09e8135194a3f3c00b9673272e00bc113813d1882141c52b8be10b9e122c5764a57805e306c2f195032101292601782271a5210546338a49272d292e13e8fd89493089c5ca837f07020dcc5e881c717562a6c5248c0d0ee6305a524c227214a292453f8a47007a14146668a4a864342941138323064222d437b8d31016e25940b58fcf1119292e7ec8d29232e1bdc09e4a49810e109c7ec954e948f09f421281448e434e2c29891cf0e422274904927e948b2f4c5cd913d25a6309436093ae934f088c47080e10dd2362241ec9a71079112e017803e816718dc7ba84a50166339a19ec33d08951f2e03380d51ee500ee45c803a8397072c3e5409d9e12027251dc10f1fd1289e33689c320ad288e378827d159a2ae4b1f492d8a6a24b2510c5350a4e1efa50ec509237e149c2df4a11a2422b6208bc1d1022e3e5a504c3231f22444407c49c39a3a3e4a1cfc39f016d06e60dc88188f433ce403b426b9386281413590110f4126fe1ed91750fe6272a1e2c31b06d233b490940c1867248f203cc6f91c1100fe01f8bc506fe2e2403c8bef11820ddc1c28387173e2dc45ab8a09078a0c6c460946f018200fc4df93970ed628444b892849423030401f89bf17ce3b847268f07202a2fa21e2c03f178a03041bf8b89078a01a44df81fd17ce4e5c7268ee117d235bc80a4a09818200fc4df8bc506fe2e2418d8d0f17ce4e5c726876b0a3e2fa21e2c31b118245d43ba83c5068d27de18d88c122ea1dd4805471994aa231438c8a6293bf17bc86e49b980fa36f23b6c6ef0dd222d43a6838f0ed926d603f8914934712a401e48038dda2d9a367c945198232720e6c94d130500fe01f81cc82cf10646ff403f82ce2fa44d1803f1712200c367816717d2268c4d388df01821a7425a8f6a9007059c5f489a3134e00fc5c480c110062fb44ad89b50d3a2b8417e878914b926d60b38be9134600fc5c486cf831e1b3a401cbe70ef2200a4d3d1dd1a79268e0b38be911be00fc5c4837307020e0c5cf8b7116ae088c0798a8f2652177a41ec95123ba23646af90e29037237c378822318ca3d1470a836301a603ec98f934c82cf00fc5c481671036104c549481b81822f9440d8bd513ee01e45f7895b00f22fbc0608be510362f542f181671c9a2f9c45e91a6903701e45f78d1f17da1dcc401c03f1712200c4da8b9e900700fc1b98b888e27254433cc8db1952423c65b416782ce00fc5c4838316ae0dcc31a8b9e82cf059c5f3876f0182277c5f241fb869e289a0b3c16703f603045f28bd52b2601e45f78951117a1dac3b9877717da2dc43fb82fd1cb235cc682416783f62f5403c8bef117a00fc5d9873b01822f9405e85410f22206cac9877317da256c3fb82fd22060fac7b38d7305b63414036816712410c3e45e8951061e0e6a0fdcbb300f22fbc01f80c1017a07ec48a439b917a25449b341fb917a3ce40fd83e710063b5c2a042ad821a01f2116c31d137108ae1e7831d069101c646d895500e234f441e91da80e3255446d91df045900fe01f83510cf100fe5cf839b0e2601c401f82ad134500fe47184b5096608a41158fc5007e3cf24d1c0c117ca564c5048bd516ae43242ac8f3280e30e6c5cf831b01822f945f6807104462fa43b9959314122f545ab84c7919e4e2c298808480e31c4c1cd8b9f039a03045f2809707ca23040e48071098e07fc413877d265234623bec31b11c61e9468a845701f63fa2389cb9f0e2603045f2959314122f547538b568e271c4c5f482ad0ee62fb2389c76b07362e7c4718e6504461c4c1158b7117da1df45f389a713463c5468a439b973e0c6c471839b142227ec9a88bed0ed63d1415684b522b50ab65f4876f0eee0ab45f34a11973e35fc5048b56941b0f944608cd6873735fc5ab88590736282606082bb17c927ee18d8364936b03045f2959307062f5431a8b56935f3984842894784fa34f2030c061007903060608bc5136a03044d78bc4860723741818946835b15f42f981ac931f22bc6a7407780ee263a4ebc3db0a3d1a9e46380770d4d27261918f5f022f045c1db49bb8f4a27e24dac38516e1)) (q (ReplayFast.packedGroup 6 0x1be437b88b9195a02dc0e6c07d25a504363f48fcf027e0064417802f11b632fc4c181cd10f6220c44081d9044e04347f8803d0466407c13e88b90dee04c41db410d997e236c34c937d0bc212a408690ee846717844178cbf11b600bc7f8803d129609f416e82cb0f8608cc23b847305bd076637881d8844f0ddc5d182079c9a2e920ecca231d11075e69e893b1f49073684289af0ff634f20b6c82f039a25343f382070d6a39640b683e703ae34120b6c94d040e1ad40ec87e7039a20bc017816d07de0aa4151898524ee1bdc6f5929a840f1f9c4a6882f116222bc1fe41d98fce25340e6882f271a3f2c8f788c122ea075e367852724b5074e39088ce830b2e347268b8e827f01c409f414795062ee209fc019022e04fc7558bca827f2f2409f8bc7029e2f0c3b7873b028d053e3b79592828f2e6c5e3814705762d4a0a3c8dd01e63a9c864844f094a34f418287cc827f2f243b78bc706a24e5c2f192d317860d4461289d1275d04de3028398822f254c41791408063254c1c540198032254c41787e5029d0066375882f0fca1ee401881370031007646d8cbf00f209f401e8d3d022d00663f2882f0dd6236c1fe894d00e21ee4018802f003a252ca80813f085210b41d5839d074e00f40d980190a06154c27c85df0cba21bc932816e827f236c417801d129654043f286eb00e200c472890d7118a3d1a00ec7e5105e1bac46d83fd129a01c43dc8031005e1a6c69e8699036609f40e98271237e1e349cf88911c16197429188c50a1201b41f8801d028e05ba09bc78d005e01c42fb81370a46152c9278509237e09d48a98733118a2b9209bc5f711220b2414f82ff008e139427384a9237d045e281855300fa177a018c7e51bb1008e191802f085200c409b8023022e36a209bc02f006210a404589c905a236a2018c8dd064610a41b3402393120ebc4c4828300ce38ea00cc8c3130d00160028ff5005e4fea00bc4fd27390016002803f11de429400b8137224210b400c80230062061409f4023800a429409b8017224210b401f88ef107e30344178f170ee60ec40c2817d00462eac1bb837306f62f445ca8b6308b6255c7ad413f80462eac1bb837317a20f3c5ca4031800a00fc47790a5002e04dc890842d027e2eac46e802c804723741b34019800a00fc4778137063a156a00bc005214a04dc00b802300321bdc4a387ba8033006400b8005026e42941958ac71a79006600b8005007e23bc0188c050046006409b90a5025a22c437b86f1015a30343b786991a7a1a1c13e87bf143a511a096c7bb025a1ee209fc37706e62f4468d8b94802f001400b8ebf2149005e0028137214a00fc4779085002d00c6002803f11de04dc852803117a204fc8429440827f001409b80230dd61eec13e8d3d214900c6002803f11de429409b80230dd61ee43dd827d003204b40188bab1a360dcc5ca403188320d441918fdb2109008e0028137214a00c409f90850046100400290a511ba04dc191803f11de391c8288c311a7904fe002803f11de2eac09f837306f62e540268b62827f001401f88ef2885027e55f89c71bfd008e46e802280631fa4002803f11de04dc852803106a20c8c2149085013e291c7ed409fa0a248244d74031800a00fc4778bab1f9e04dc852837916fa04fc4aa841907a636d200bc01717550066002803f11de04dc85286031756407c00bc419027d00160178227006204ec00c832b027a09fc37c80050f8635ec03c8c9f0a0a105463a843a800b00bc1138031003204f413f80170c2600140ab4017805e089c018813b14fe027c00c832b027a23ac0938135002e1e9ca81409f806200bc1138019027a0cac09d813503b2027c1d68016813f00c40ec802f044e04ec53f8f17003204f437c832b026a180445288a1053659cc00b87c50f4e185c173855d1802314c42a83b9056207740368c83272e14cc51f85e1047a27643b385b9118e02e419b91f2802f1be4a748a3900da00f442d9008800b005c0178227006204ec53f8019027a0cac30081d921724f8c4758c53055e001450886c317a60e144bc4019805e089c018860114c60a6c00c809f03ae081c9cb41d7805e00641138031026a18446528fcf0cfa049a00cc8eb005e089c0188a63026a07646528fcf2ce6007c6208a5d0a0e1bdc09d939703ae01ac13b95070aba111c00c8fed25ba58fc1b191f306e657ca14dcc0511d626b211ec02f0e4a516c4758a56840f00bc11380310276075ca838a7f0a0e185c0ec88eb024e001462f86bb2801075e28386f7005e089c018813b026a01b40eb8617084614d462a847d14fe12cc3f741d7805e089c018813500da298c28386f7003e04ec3088ca50a663fe400c827d2c7e1f0c5558fed059e075c4758a5717c21c7c103825920a1075e37b850700da32942998ff9003209f43e18447005e178460d8725000a34b438f83a2806300bc0eb823d11d6089c1b08031005e075c685830b044d00c601781d7047a23ac283861d0062301c04f8d0b0dee111c57b829a83af00bc113832b0642075c1d883b51fce09dc65d89c1031e062c30f9211016d0c8601783d111d60c840029358864300bc1e888eb0f62089c30083cf07ae48241ec8bd309fe17041c2838706ee1af44bc8b65175a4ae42968c55071e0c8409343d18f6200bc113832b07a22f441c3837f06ee) (ReplayFast.packedGroup 6 0x13e6427906889db243c78d41118b2a04420a4c8c7029113663c387268997238447244c98562509a261c0bd1689009e2fc802686bf1e3c2d4435b86b60d7a25dc8e30f9912e647086e6896f034c41944ab8f1a1a82224cf57089111563c990a0889b0d843a9444792ba41b2219c8c31b850f363c383cc885f1e4443b43f38f160fca215c6e9144910a6035946c805700ac2cf442381525192200c41b21a10a4645f829087fb22fc3d043f18c6e1db2194c3290d850fbe7a2887087cf1bdc43443d98bfa21921ebc78709550ba646282e887a32304348420d918a08321dac78b0b650c964aa8324875f255c6eb43ad92ae36621d5c5ef0b490e9e3748f2e87470f948ce439da172467a1bac8db06e9010e4ae8042873322c4679438b92a245ca1b6c8371c850d8e46084ca86c325546a9433791f213b2193c79129e10c8646092be86171e0c3ae420991ba0822147c793051d0a263778288860b1bc48f342ff918a48aa02fc05f22c1004e767801285e7230c40142e78be6235216ec9571c6d070632c81c085a71bd488642d191be3dea167c8c108a90b364608cfe859723642f242c9937e0012151c48d22a50a6e8168c25043e2e141c18b53053618bc6ae429b970a0e0c5a981d91856309208dc0470bfe046c14d41cd9cba073214dc223008e0a6a14fc0f304f909de023878b04ed08ce87388871ab90766119837f070607645a9429b81c21e2c97482772bc231b213ec8e304464ba41b188b901a612cc9a684470bbd04e630f803e8027253409c801284ef088c0708ef7101e1e6c70a4271984a40b45c28387169a075c09b42598f261e448f941d781e621ac61580a9043e4dbc6ae82d305b622e406984770f8504de5c294c5000a0e1c5a695bb205a02f46128b9103ae00fc11988e301e621ac334868701524d647bf821f26de410451a8d5d07f62e0ca2f8a85061255644f2813714c108ce5c28387169a0766816844f1849075e5c28387169a40b46128e71089d07363c4822311c24dac6b181b391720bca0c3c84d093217f44618de5100d05be37686ef01f105b63b9873e827f23dc495411f81e64dba08bc07d194d045696987110b6a1462086c1ef2a95033e1ae841b1a2a1502017c32b076100765ca862517150066086816d022e20bc0c3823304b208cc417810d030e075c4c181cd022a04fc0b68117003200bc00e86f7189621a2017c02f14260c7446d80051fe2252c334811f03b2301200ec573105e045c09f843f021a061c11981cd27fe00bc0b6865d003a22c413884ba803b236c34c894b197e01e43dd87b9025a0e7427c801d00da06cc067816e84e31a64017811702da19740e6818704664ffc417810d00f209c403680cf09b109c627c85370972157a12cccbf00f217bc3b286a7089a00f2119c18703ae08cc09f4187839a045408b813f087e00640c38c250032045c09f8115039a061c8c881d9ad1210fc72692d313a209c20c3c43f03b2061c13b838704b109de21f82751c9a0e1c4b74275889e0e920ecc38703b109662278b5a83b310fc1bf844f1699075e0e6882f210a291c69e418791b6231c7d1802f06363e4407c8bbf016e0d9c1a4818725d9047e017803f1a7a075c13e8ac707721efc08f890509d2355430541cd839a04fc2d389bb205d07360e6808b021a20bc04394b511b604fc21f816d005e10aca0a82cd28fa22c445c86f70a12420c291933d112224eca35807d29a60d247a341cd91b604fc4178d3d1296073425482bf0b4d073646d882f1a7a252c08681cd03b201e47f885df04b21bdcab682750ae6157a13ac2591172043409f843f105e152c3db88912c221d4212cc10d027e10fc41787b92c8609d20ecc8db105e34f44a5813f087e076446d813f04b2177a13ac54b0ea1096607989f883b33c5421941cd8ed634f49db8ee6822b0434417802f11b2045403c8acd197e34f47e281d9210a389c73c4115821a0c9c41786f10f76236401781151cae01ac9278ffc822b1bc44bb410d805e1fac086811511b2358443d8ab91c5e395c631412b9c9a2d7208ac10d0fd61fa40b68117027e00644178115025600bc0e685e104b203cc25b924f0f86395c46d84a9094a0afc3bd425984b209c621f94590bc632e212cc233025e4ad2119c43f1849073611381cd0466425c069423d8be2035c813423381e6236c78c802f130e23248648dbd1a7a24ec927896d06d9073607988db1e3200bc3d28d7f1276395c3e1924f0bbd04ae0b6813f0c5a00bc01f8019022e04fc3e2810d11b604ac78c8881110621ec08a823314f226a41c38b5d16b61dbc36b8e4d070a1c1c2f083a516960dfc0ee85a504b233d410d88ec825710fc96941159f9e045c09f843f00321be437b8115195a032406783a5103d045646d812b1e3204fc21f86f90dee073446d812b1e3204fc21f811525a508c62f785ba822b3f3c45c86f70df220bc46d812b128a250c69e82cd0bee12dc08a84c309922252095c82f027e10fc7e788b90df21bdc09587ab110208c434c84a90abd04ae90b812b016e03240678f46846300f4440888310f61bdc37c87e91f9e045c09f8019105e08c421780f91d3908c621f8231044d08ce61f8f93176908c601e86f70df2236c2f08231127607342ec42318bc21eb437b86f905ba08c411e8cad046605840ad423d8bc248cc7c783a48467))) (q (q (ReplayFast.packedGroup 6 0x129425485cf00fa00f458b8fe105e2102ca16825f03e21304a53895d0da119960fa902b184a1994a8c8a1f0fa609023aec135007d1d4e46385ef223a4e2c2568e81006a137c296854f0afd16461978381038d0ea64d5817886fb4e5c61a838316ba0e0c61c8b6084131e4424c85ef10ae546a0bcc7690f22230c24c911d0c42242445c89df14aa265c37680ad0bde05e4a8f849f0952534c2ec866904120df405e83a91c061d4c2f78179132e277c3c889090dda534c2ec8d3d2a3e12a424c859111723f849e9951a8ea7305460c43a98ed21e4448486d513be29542f784990b22265c0bc86ed2a3e127c461911d0c42534c1048995075233843b9873d1486347465a94d71d8a34c4ad043a988ea2e521bec00528ba02f44938a87150a3a5468e837d182630341d48c1686fb3af465a83b9082a0ec2104c5ef02f2265c4ef879112121bb4a6985d90cd21da452a88c309324474310800504122494a2e80bd124e2a1468e837d298908262f78179132e277c3c889090dda534c2ec84990b22295445c82091a264d62104c3c31a7a0824969475191c64ce4aec83668e7f07f4a4145db91c61e4430f85db02de3de407c4733857e4b620efcce503bd1b8653c8a730dc222b2393c06b00ce18f2392c6e90f0212e2391c5a90b6a01b2390c1a31cb91c7e17a82d911251c664af85e503462332389c5b30a911c4696f857b255d11de23b907a8c0b1e3c302414da17a0bfc96f814c80c3138c03046ef891a1d5c089c1a502251b9e47082231da11b6e3768fde8c3f1bbc792449391861bb4249872e8c0b07f471087190e65052630f860480ff230c2f78499223a1af46f2807f029201ac30042ada0de17644c082ac8d9f30944d885a68d870bcc04046bd918a47e235dce7511c61b6c25d46b5913e22ac452866d133e249a302c60500d9072e3d495c903951a8604381cb08911a7646083db1a66037c1a4469b8f0e044234cc6030b4200f2349c8c112b60f9404b94130d221914490816b0c3a01ac1018df31afe56fa348c91d12361814682468f92b635d20c4c18902851a0e2f888df0bbe440425988a88cc7185ca88803e8b5f230418d89232abe0d248dc81ef03f23ce446844ef979e1ecc5e644e3857e212446e82cb096a11be82185de860b1bd4379831b071e4ba401d406191ba0b2c8ac894b24860182108c21104e205545c283870b2a2d3204fc8d9060a027a108c1552059018e25089ff140611bc108843680272534031801284e3138c148827117150c0e1818e9b0d19138e1488b8b129e05545c28c25070e4da45a6430f8f221cca138c15504e10a460aa869f03b105563318b8b0b5e01c434185e119ea178c5c3902b008e0554461830f09321e442c884e282ab198c3418b8b00e22e4c67a85e3170e060c2d7868b186a40ac1788047171e236c2f080bd08962e3461081550e2600145ca801d16721a546fe8a7903ba11fc74a840b04ae082c6b2849f09be045c50b86f708f905562d780710cc62e2c5c9868319ea178c5c3868b18422e3461a902b07b2011c5c7818311b6178405e8aa108962e44701943f066e127c1488f811f0e26e4036821902a90a4603885af0cc62e2c5c9868319ea178c5c3868b186a1d94225856129fe21841488a5913862e5219bc8f91d5e364c5218e951a96279c5268a5b0e0e1e7466583370fae218c2778e6d0376014a345c59520551a0e0388b930b5e30e40fa8673205519fe246830b142e2c7a33ec8e9007919ce2ca8b8e8b5f198c2d780711725198e34387230cc519960fa8d072055198e8ab81f508421a3452092288c5f40ac4ab842105e2197a2d7c8dd083e21645c585af2d5218ba2d7cb8b11ba107c42c85af186a18beac99397170e33d475380f30c5e0d9a32fd1a103e9197669e80fb01f23b9c257803c8cb30cbc1c18cdb00062d8a1f6c581230646b201dc6e900750d6e3c3831b0c9a23841b48365254a0d6c0c588b10dd21bcc48b803d0fe20d24212901507da1ff4841464d91c21bd41148d888a37218c28d886687db27ac73189a7202a0d6c93d88b100da20341f6851e8c9708848ad46498be602a4643803c85af35fc16b87a4851f0a3c4ea429b970a0e0c5a98c2503b20a6c4ea40579c9a2f2a029c2b700ad014602980508c8f007c4de400b8ee2002a2a5c8c10a9519163c4898c8c87104c85340b38bde02ca276c65109d9044685781108993019c264412d80f204b2000c7c9000110ae45c842a8523254414843f18dda0fc21d1c9510745190646d8f188c031804331463f8c021a7231ec6010cc91876300865e8037180400d41418c020502286c6010a19050e3008142807f187401f46178c2e00fa30cc619007d04f609e803e8a03140401f463b8c8a00fa316c649007d187e326803e8c27184c01f46158c2a00fa09ac135007d04ee09d803e8c23191c01f44fb89f600fa302c64b007d180e349803e8bcb1a0c01f45c18cfe00fa2dcc67d007d16d6321803e8b67190401f45a98c7e00fa2d2c63d007d1416282803e8b431a3c01f44f789ee00fa283c507007d13fe27f803e851b23fc0028fc080af0a3431d405180a2015a063c8c70b41002e00580c68b3f231c7cf455b91c63a622a9c31b0d15152e43d887e8a6f1dbc53b4523810e19ca239c4731ddd146647f885c816704bc059450991de289a27ec8c7177d) (ReplayFast.packedGroup 6 0xdcc3c881f5008e3a5405e83df171e30d40b6899910c501ee2fb804700f603c408e803d03c205a43ad420984222e5c05e87c505fa1fdc5ca8f6d2bfe2a143188d1d1716240c1dc90da840f105422c40f181e201ee2fb8cc8805f002403d802e83e30bdc158952a820b4e5c06bc595186900be06b81f5184a041481583d91fca178c017954900120dcc61c8672820b00bcaa4800906e607d4a16902b184a348c8bc8b952b4600045c78785008e0c9c21788e900d9035e0178009205607d41b98b8b020a230c06b91790751035e03380d705c50416612902b00120dcc5c581f503560414ad1917903c7011c3c885710bfe3e2c8118fba820b3f940048373184a2e2c56a8b9503ea50b40179549017a1e5cabe810502ca01b4af3856d054105960fa902b064e3092082c6690b8218ac7d6409d87d2297a017d02b0f1e309417e808b03ea00bc024407b86e60842017c6e91b4900260fa902b0c5e002403d954903ea02745d0802f2056309408294310f2205942fe8872820b1cec5d086fd2be6341476c81c11739002603d954903ea02745d0902b0b2a2e943b9818903c611fc08281f5205616545d2809d174201ecaa48c2500120694017942d102e060ca1886d72be61dcc2fb8047017a2a942c6810722960704ad18d570c2215fc739833683c701ec01781f52056165404e8ba12a92309400481a5174a50b440b81832be650c43b981e2820b01ec0fa902b0b2a02745d0954900122e943b985f7008e12a40f884df0a9e175c8968105252e06220f8c07b005e07d48158595013a2e84aa48c25001206945d2942d102e060caf994310ee611fc0f1c1e3020e568c6ab91fb1c663934352916883c707d404e8ba1205616545d2807b02ca55220c4d5931fc9060e0fa85f72056011c61283270f2210bc03684e70a5a24540b2ced91fc9002603d802f0216060caf98ba502ca07d48158047184a17dc664811d031207848a58f390516418c1fd800883c338e447e4009a86201ecaa4802f285a205c3b981f5013a2e8405e8aa5184a1634083914b2b46355c30888f3158619b40048a87150a2a2471189a913ce29346c582eb037106260fa902b008e17dc08e8c25199201ec017810b030657cca188ba502ca5524a1680bd031201b483183fb03c2041c45f85b12b46355c29b8a0e83c3038c24e4189892a122471c807c830705940fa902b008e30943c8842f0eb617dc6648e4503c505960fa809d1742309481583d91fca178c03d954918722e94085c68b03e901ee0fa902b008e309417e8793048209840e4807b0216201c39581a502ca24bc52f941d110227a41f9416583ea40ac03d8c250216201c0d290f282170c9c08787930482011c17e8261039222442b9857907e601b4a0e81a521e6115a03dcc25205607d4087809d0f26090402382fd04c2072403d943102162c6a087c2410f260bf416c8049106e0fca085c0470f2659f42b983f3040d01ee5d080470bc2178c5ce804510f9017e3c982fd011615cc6d88048805f07d48158047184a00bc17e87930482255403d8dcd04c23fb47d88b170392486c0b287f72c1d00be22581f5013a2e848158047170202f45528c252a92017c0028bab0c4a00bc2f188e70b2a2e745d28209030650c417887d516721a5436b8a7914f607740f083311d2a362c12b91550a7a082c2c385890f323592017c1f5184a00bc0d2819f2a9240ac0238c7928620c9c3c8842f00da4e5c3b98ba5121a19f202fcc2503ea00bc04e8ba12056017c4b19593173a25440c181c105e21084922405f92a206942258047064e1e4445e839b085e348c03687570c3e14b427384e100be22d445c86ed021e042c6f48189016d00beaa4809d174240ac61281f1005e08647f295931db21dac4b18ba5064e0e6c374816b0ead0866017902b184a060c0e082f10842341422b402f889602745d081f12a9240ac0238aa5170230940028bab005e16341ec85fd04123324a1889630faa2ce453c8a7b14e6165407881830eca26a46c58a5113a62e9415a82f1084232340f3929d08ae07740f0840b04ae206403e84d71fda568c37b8c98805f2e842258bab0c4a001405c954917023f946db85810bc6166c63c8a19286229e476c8eb7120a2e945cc83b90e0619fc01741f1a15a40aa04ed02b008e30940d585ff0cca07c408e809d0aee01d410c8bad12ae197c22d82f702d24adc1fb421983e215c4332809d2056011c61285ff1b8e06ac49282190b2a03c45d2803d05e2097a10cd02b184a199404e81f10aee01d42b880470bfe371c0f18221043257cc368807c83e307d4332809d2056011c61285ff1b8e06ac12e942d03e208d417882210432117c5d2807d12ba529c368c4a5054508d605485ff008e06ac08e82a10da205ac4ae8595046a57cc4cb8e3883e307c4317c595174909760fa8c250c5e1a3491f41f18bfe011c0d5811d04be0bdc26094a70f2242cc272825d09ce01b40f88471019113064ae8f370da5097e12f845f0f222574a53409d8bfe40ac0238c25035604746e3818b0b2a2e94260877119c6139426f876d285a1e4434280a9294e2c5c178895d273202723b8d02b184a15dc2b8803d1fc20bc4a168b17013b097c12b8791103a529c4ae809c8edb17fc02382a109ca137c0b585b10f22038c6f044c1a056011c2ff8c250356371c0c58595174a)) (q (ReplayFast.packedGroup 6 0x246c0b5866912560b240ec416b9236247c15886170c3233041e041658a0a185a096c78f13f9044e46f8c810ba9043e462949a8217231c31b92c10101041646388b90df21bdc7a640ff83fa163c179863681e318ac6cf40ed825a319a06bc13500f6401409e407b8a0e1bdc3dc405f833e03c2022c697075100be815811300890026612902b03ea00bc022800906e6017c5c9810f0d1d017e42c805f184a07d400483730422041407f81072185017e42c800906e6309481581f5005e017c1dc804917163f9406b959280932574a95892105ee3cda022c05f077240ac0048373042200bc0fa8c25171e0114aa48049286247cc03d8fe524063b642f08b8b035625747b78f8b124205ac0f0407b80120dcc1088045009247cc5cb90c5186a03fa024d02b03ea30940b2804900da0f64004837301da40ac022954900f62e3a076c0ed2b460594024806d00120dcc0228c3500be0ee4612912f14562e2c32d818881db0594024806d205600241b98211172e0114aa490c5186a2e3c01781f5184a00045ca80ff272e3f942f08a9f1db205ac3ed8b8a809340ac004837304222e5c0229549218a30d45c781f50092568c0008b9501fe4e5c7f285e1008e1e4476c90b3171501260b2800906e6011461a805f07723094024912f14562e2c79c8188809340ac0048373008a55245c7804900f73f9476c8b8b0f2201ea024c00906e62e3c0229549205630e42f08696808b00241b98b8f00be0ee401781f52056309417e80450ed61dbca188047021e0c9c024875b112206942bc806c808b40ac004837300be0ee40fa8c2505fa436c5c580450311017e004837304222e5c02f80ed0216011486241138b2a07d2076c05f00120dcc05e802f03ea40ac612816d0ed603b408986652d51044e2fd81ab1186124c30f8113019a2e540cd85ba81db05b43b5805f205600241b9802f03ea05e40028b9501da347448286210376230c249861f019a2c4a0ddc8e700120dcc0fa902b184a50c4b548e4d171e011c2fe83d707e503b6004837317161dac8158211172e02f401781f5150a15a44938b830cd219b42f880ed1186124c30f832b00fa04f406680b681db239c3b5800906e607d4a1896a91c9a03b45c7417982da017c082c76b184a347c0bc865b020905e63b5802f184a347c63483e9020905b602f902b00120dcc10881f501fe4e5c2f0816d0b2a47cc34b8178833708445cb925705ee188492b8df91c622e0c1fd86fe82db017c022d02b184a0bf40fa87930482011480381c900fa0334a5b40ffa05600bc0fa8c2501fe256c0a5c10f07d5044e4ae8651107503fe0fa902b00120dcc1088b972a9222fc550802f184a1da42ca8107038250c46108b8f2b4644ccade93d70ca218445c5910f02da0e34029405fa05600241b9802f03ea30947f2805f01fe2e5406b9593272e2e2c2f081ab1ede3e2c0f0816b00d21f6a06bc1f5205600241b980d6820b00241b981f52056309461a96a90dd20c9c3ab40ff81fe07d4004837311fe40ac108859504b103fe004837301fe2e2c47f805f00f707d4612902b00120dcc0d585ff1f163dbc108859503c201ec0f191f281ff40ac004837300be3f940fa85e30209017e7f2902b00120dcc1088b97017a00bc0fa80ff184a10fc17e811321b62e2c2f181bb000a2e54318890514e629f467e8a33272e369c3b5814b1706017c22b81930d661584087889080bf40ac612802f03ea105420b805e829724145398cfd081a29f451989e3080a0c446fc8e83072e20441608891088a15844d986b30296066a0ddc2fd21b62e2c1088b9712b64e6c03284610c420af40c982970d22235c5c141139fca00241b986651716178c8158c2505fa00bc0fa93970ed61a6c087804907d6022c229807a805f07d48158c25005e044c17e81ba81db237c0768ca10bb1027617e8d6f12b602720ddc0470f262c6c1578260830f06ac0c388048307352c68e8334822700bc004902b06e60844089859523e5044e017800906e65aa481582112a92309408995a3218644cc8638183171606ac2ff818792ba07c4404852f0981060e815800906e608445cb8aa1017a00bca1887c502da0e340298ac31cd20d5433685950bee2e3c7a18ed914863f946a588bf0c2244c47194053950e2a1454489a913ce29346c58e331906564c6d18ccb10c621843eb8467052a39b415b81bb0ac627cc029826a82db2a8405e8f1d1706101483f903122be2a1c5428a890ac615944d488ad13ce29346c58e332b2611b4665886319a639b41348052822740ac0048373005e5aa46128c6f0fe60f647f281132b262e2a089caa3057a01d2017d02b00120dcc1088b9702da060c3f290c5184a07d48bc802f030e1e1402385ff121a264ca7f803d061648340894187a05630940fa81a5008e3e2c664899329a6129c151418382da40ac004837304222e5c0fa802f184a430c1f9900082db07d4815816d1fca060c0c383a8830705b47f281f5205630941ec917882db40ac0fa802f184a16340b69179034a1e4403d416d82da40ac3c8800906e640ac1088b97080a2e0c2c681f5005e3094104954900f616540d581a5171e060c5c54209808e0bf440383f3009206941e9875a82db40ac0048373042244ccad18b9703ea02f43e28c25041255245618a871512362c0b686df0ce505b681595490012) (q (ReplayFast.packedGroup 6 0x2436092d2801f1e4453681fd021e05a44888d23001d01663c186e9134e40b4196836313ee01a43ab40518d824f3a004c0b504ca00e40048bc317a62f2414d88c100a204cc9cb85e716a6075c07987cb1afe1c740ea8c6f03a1014614d8039178602f45cd92d3279e276c2ca8c6f1796427416482630dae23d42c08baf2076130a004c2670be602d401c82bd070a0e1c1bb800900c6045c028940103ae2d92028c2b50b0204cc02c86d7017a099434f8817052e0adc0908a95150e2a1454489a91d2a22b44f38d8b147a0142090cb6b03ae2d4208bc2a1040a1e9c16440639e8e075c816405985462d72004c377070a02d415e8267017a099434f8039175a002496985a7173a2a9408b859518de2e9416488170dae23d42c0826309862e645438a85151226a474a88ad13ce362c028cac91e860c5c0e1805100c6016433b812320e1018e47a86750a86181a02cc317062a085c03182e108d20164090821884c7230418e83db0a92098c1a342cb8b721752102c8e30b6616e41508619032e059483785d90a0e559407c86cd2226242ca5a4133840a04cc42180a8826708140998cc68547075c5bb42058de2081214bc8e3052e109c2128648840b12b46ca820484cf2f3c0de837f070a0e1c16c8b9284cb17cc3b58c1f095a1bc47c4426383f23cda110c6f115f5045e96989db0b4d016628d8058816b00e408b80b504424d6211fc4ad047d02d605a95e5224a02f4aef85f3205a0b2c2ca8f46847f0374102c0a918bd02d605a8bc9070e2d6c1bb8ba3070a06745ba40b5816a307c1b8877905a902d64e5869f016a2f0c84c8bcd179e13bc5d78263150e2a1454489a9149a362c3e782f31b46332c43088630a76099c1328567047e0812131c0bd09862b0c471831b07f61e941968367262603ec32440b593961a7c151830b04c60cbc40a87c706562a1c5428a89135229346c587cf05e60e146d18ccb10c20b9405a432b902a02f454a84c315860fec3d28a6a86170ddc5d48387070a0b665b0819d16f50a8e151838716a90b565e781bd070e046c5b04117822e4d6408b822197a650041c3837716ca06745d64117822e088405e85f32bbe4494af282cb91e651747a395bb00ba00ba110d02d036b12b42f98c5f05a61e2c34480a91f364ea406e832b2ada03e416a8ad9076d045e2f988c1063a0f6c16581170f8a13bc2a4871307ba088435c82d906ee355a08bc2cb28ba198460f81171e2600e40da826397ba4e5caca8749053106d605e803904c62f245ff8377036a2e8a131c0bd07b60c74460826315862a1c4d48e051905098e47983db063a230401c83fb1f060a5c13194f30f3e293c4d48cd903ba309a165c3db063a23041a382cb1e820f6c18e81cb055e1a8403694af0aee14cc15087bd00361e2c10142f38db2320a08bc3db063a23042f98bcf022e1f142a4871307ba0b2c35c822106ee2ea416cc8e318ba175423c86fa822f300c60886d9179e02f401c8117183e1984a2e8c0b06ee2ea40dac29707f6109421381b51bc602a401e84e9093e4bfa14bc31d052d045e1ed88c10be612b416581170ed60dc44eb859505a64ea4725916e859723042a483dd0d72317a08bc03905963d0446f84ad07b60c740e582af0d424e5c03694af0b3a14cc1508b1f0036045a165c3db063a24d2164c5b3054213fc63942c18bca00f202cc05910cd0af61c2838706ee2dd45ad81d717450ade47b87f4856b2dbc0eb8b54854b1ba43c285a314a60b6c37342a397860e141bb837f16de2e740ce8b86854316e42d986168443248c79b865704410a5e3d2869c82f705ec2c1428bab7e037c8b7425f9df620d46fd406191b2018416584e301a6252c259935f0bbd07ee0fd867a837720444718cef1d0212b4857934501f6399c70b863f01f200d499f4039837600e40ec4225811618fa06bc25f178d033606b813b14fd00e614588e3052e03cc32888bf0bda16dc622847101a6065c01c803d1cde03341128368852f06ec7a3429586fe0a6a145c1bb005d09ae03383fc84bf2ff41ff8bb484bb0dc41da8c1e83a307444cd425991be0c7a12bc8b7016508d68069396822717bc0898795231108c679587d8822717bc25687531e561e2c089422184e62cec224801a83c307842a44219914a22ac3064209901601b20f8cee91d8106ee0e081ba83c7202c04085ab0b9234ea0f0c91f1ade259a02bc057179106ee0dd831b117e45d43548349277e036c03681f90659050e0a180b683774b4c44e93ce831319bc232417996c238cc5af416d9d024a2c4258dfa82d722ac1ca860882bb12b42f988df10721e1c2be82d101ba3aa42728117006901be86490d900de3a9a00ac0bd117e345c308816b002a34141ea83e90b9a24ac49486690c2e186429284ff21f616dc2df868328b9005668b816b0c22249405e8c6902ba24ac44c801502da17340bc87d1182226ac7a0909b0ef206240cdc5a1082906263088c69031218540cd91a30656067e2458b1e833722fc15293b70ecd062601f8c3b076505e63088c69117e28a43f981350eba15542838415156d057668b86690c2231a430c8617117e05e4514815d046105e629480bd08ee05e474095f882f317342f785d50bae22dc4718e4b185e00ba0b6cd170c22186405e892b1132173409a89911d0251720b5c611124a02f445f8967123e) (ReplayFast.packedGroup 6 0x17842f1805d0c6a2f6a029c01500ea00240298131a3363612029c77902f2041c03a8015017a0a7ca2e8f130262272c5dd8aa90f8e014c855892682f3041c00a8075009202f45f9908121762e2c1c08b73053e2fd402e85e114e1041e03a8015009202f40bc8bf302622edc2a0810717b2178c110968282630054098807482f3005403a8049017a00240bc854100bf03cc833805f06ba268a0bcc18900ea00543bc81790262564c5d84189820e00520bcc01500ea012405e8009210204c45da854118f2178440d8bf520ea0172083c107001104c68cd8008802b04c40248015074a31e200ac0150263366c5ad4015834207c402481310b9a07540c387790b1a01d405e800911c606241fd8f45083600549be8a87150a2a24334869913523a544f38a4d1b164e5c51e8cf50bd24de45af81791916079c3e38f95057206e20f8c62900e9075603a81a1117e002447181890bde444c7a283fd0952019c2e8882a831322fc47185ef2ac238f413585d0826322fc03a804900120f542098a8d22023c4409881a120c63ce49de8809092a16fa0c3cb5907062e2a098c32300122a3420983d5117e314c7e68f39132216fc245813080eb01d4004804d005d053e34c814e80eb01d480b41658b02188c4784163a72e3c7c0b140759566012403a83a51e3d058e0b18962829f059430c813b007901d603a802e818b2d842f48bf880eb00240e08257010901260048ad5009200244ae8075018a06ac07980831e8a46848a38a8e818b053c024818900ea031432b81a10012504c055920f2b7e12ea062c189009201d40d0800912ba504c04b80c520523ca40d495be80eb053c2f081d511c600244ae81870d92195403a8c871e890756471800912ba02a420d840106ba558403a88b91166173c81c4187801215c42bb8186834343dc0e341879e8a01d2024c009034200bc024800912ba061c80b4049805e06240a785e10012257446083e50092075479b84c90881075600488c10a7d068653a802e830f06ac06240498012061c0244189829e194445f85e10012257450d891b125a34120a7c00915aa5a0c0a793970c520dc20a7d683005e053c00489c51e3d053e5d4802f001225741bc8f3f16f504663268f28801f245c0ad40098012003c088c2950421016633581888073392ca6984291fa9003e0048039001e01640888671074904462f08009129e4b649b48733049a10c42b881a080b3003c2f08039078e002446d894f0d0e07c2028c8dd03fa171c6bf9482801f0164028831b0012237408888c1272e1dac903800f231a0cb202cc05100b20442028c11100a24b4a088c0090222004c0ea4111a45e0444004811917360de45b6939704be1dbc5e54119801239349e7837704be2e9208bc32111820f6c18e81171ade53440b081ca8223053c01c811117922fcc08c8bd8840b0f4432b91ee829f00244ac814f03ab09749cb414fa45e2564088cc79037902be5ee85e317ed0026057800903b2053c47188bd1922003c35d40af801207640a780af0fee22f40888b9b06f22db471081fd25a622e43a6834a822304440a786cf25a507462ca92d2829f002401c826303a22f0c0a78bc683a3098c004803903aa08141c381d12b264aac133876f0431099e004896e84cb2fdc7be8bf4840b075410281d083ab2f645ed8377070a2e740ea8e4c84c702bc004811111c20764460831b11760c1406b832c8223044405741d197e62fd45e38e4d070a0742119d0af0749053e5e4814f179508661c3959316b6113c9554205a322178c726968882234f3c96987890221035e111835a815f00244b380af040a0864057800912ce035c102c2cf03b1035e06b8039046608145e1423381ae02bc01c82332b260464110837084670e141bb8b6f04422e7208cd59306ee258a06bc009178e0e1c1c2837716b22dcc13b8ba0815f002401c80af01ae04645e18bcf1db22f2a08cc009015e08cc13181190ee61dfc1bb8ba516ee003c0ec41198072002405780d704664e5cac983a503b24c9c007811884c700241c38b61070a1b3c0ec800f16f5035e5e38bf917ea0ddc61c838501ae2e82119c0af0433002401c8c1f272e08645e185e3178d086660f9397070a0744ac9932703ab09d45b741d198fa035e13a8b72815f002401c80af0dd2035c5e18bc7179e564c3b5877f03b225f43608b6c81af02bc37480090072035c1c381d12b2607643b583df12f907465ac90af1971035e1c38b550b2a42bc9e740af815e02f400483c30072074410c81d5070e035cac9837706e21de44b181e1853e2d6a06bc0d717ee2fcc0f08b5883ab0f0c0e881d504332f1c102cbcf2aee2f220f0c59515022dca0eac387037a42bc5b041d1817a2f745ef8bc3264e2f646f78bb107fe2a045b78275272d02be0048967015e0b340ec40af8012259c057811703b102be46f800900723d040ec88c107b60c74057853500da222c12c88bb05161bcc065411787b63f2a057c00911820f6c0f04009822e002405741c3851e2d72057c0af205904ae0958b5a82673d1c81692e901de0732004c9590011045e0048959005d002608b8009205902d62f987831f36034c2e14009822e02d400488bd0636170c196811993ee1c7440084970d79045e05a8009001e02be2f98f4701e609ec0238c2b10d6046404184a5015e08ca05ad3cf005e))))) (q (q (q (ReplayFast.packedGroup 6 0x1a61bc806880fb01341d24075801228344ad811680d32e845d18a15173901960178013802a004c18d800900d21614032406980120f944ad91cf2032145a032c009002a004c4ad831b11c6025ca0983e5118200840328179006a0f1407d8c6b1fd256fc0f9846100d246e40f689210a96221474f84e080cb002404b831b00421a4c2a5811880270024010801323360682009c01500260084a2940558a822e0a021c8e30bc20e942078c4501e6229c87340338012256c0194021801200544ad805d00ea00843fb878f0b2e0154032804300f90156004895b0f1e165c3fb8c9509d6015203ac00912b623041f28d491a19008600480151a3e0054004895b00420274032c05f0295008600a805d269e005402e8043004201d403e87ff00120bf43c9895b1ae634140328149123e22bc459802f0802118434c8f110c3101f600482fd0f26256c6b98d0507d63d9c49090ff05b606c2032c01500120bf43c9895b1ae6341401083a50086096c010801500120bf44ad846100ca064c1fd81870cda188c76a8d1680eb002417e879312b635cc68287e719ae0fac8ea88af14fe373c84884be80bb01c4004405580120bf44ad845d1ece475416d857b1a0a1b143ed40498346107422f4043802a1e2400482fd12b612b46b98d050086397444a80dd20b5010e6e790911d1500ce34887ff1ade05246ea4021802a010c0044015801200cc01083e5002a337c6dc8f3705560eb456a83e1012e254410287291182455c46d8687228245f483b85510a421d7c2ef40338042002400a89511b720e8c22580330c3a337c46088db0cf20a7402a88bb12e6012202ac8b90e2e5342024c009002a254433c88db00420e8c460844b117618dc252847d08e6155c2864033804200540048cdf1b720e2c2764021802a08442c88009002a00bc00880091d9e23744a8841f128a157401080332566214408f82f1272a561c3964033801225443204021907a002200ac049002a306402a803300420d0c5bf404f834a035408e4021809e0024089802080ab013c4da8020809f0084024801517fa3064603877900ea094c00483e517fa1aa49538b648043008400a906a8043005460c800900922ff4010802f01ca303c0838ed917c5008600a804917fa3064603877904a600840178635001100869a78015801200540ab802100aa0fc40279413012e27dc0fb80cb0922191a02ac157004201340044021805e008400a8049017a0704a298157005e017c00440539b4e1aac35688cb00aa1312010c0150092002402e805317f22e4c5ef866d0b0201f4608802f00423d2460582a52cb501f60298b9302ae00543f686eb07022dec0c4802e80a701740ab8015009202f403e8541005e014c17781b880a700243b088bd07aa0c8c3218053034a2b9469193bd0e6e125c30e407d80ba23d40ab8015009202f4004807d005e1d1c0e7866d1dea2a1c5458e95146603940ea80af0bc6419c5ed8c2d28890756023866d18722f6c31186ad0326183a0e7c0e50f464e5c2f0856b11c609ec83382ad095218fa0c4c8bd00120c9c3c880470c3e1cbc377848d071d01f600a86eb0fda00240ab88bd064e1e44023861f0e5e1bbc246807c80bb01240ab805d005e02f400481318a8204c2083c1070751055e0c48b61002a00240ab81cf009e11ea0e7c9950313055c00a80090312013c04b81f70d7507265ac838916e506260c481a0838322f40048a8d0646014c09a813b1a464ef40a4861304de09cc01e813d09461b6a0dcd05316d5062600a8157009206241d2800901ca363461c93791869062600a89b5031106467a28750831306840c483a90029062600a8107136a06820abd017002a0024017811387ca0832083c6eb0fda342202ec769002b01240048075002a2fe402e810707ca1aa45ef85e30082133a083c0151726596c004801500ea0174024829f183e18d40c8405d802a012406284cf00ea002402e83e51182012400a80c5020e5a0a02ec995002b002400a807500ba025c02090af02f101760ab805d011708ec5ad405d801201d400a809703ba01740ab8371006a0c6c38a80531396044c78987950312238c04581c906c9062605e83fb1e8a57e454389a90e124e5c23f85e11c89022e03a88e302ae044c3ca80350012005404b831b07ca230402482030976484c15380fb0526022c25781890bc2340ca38411380ea238400a8009012e055c1b88049022608a40e789fb1e8a56947408098822701d44708157006a002400a809728260f944608049040601ac1538293096a06242f083a52a3e122c0894189899e055e03a8009002a0f944608049031237b40838156831301740048075002a23041f28779020e002404b81ef11c623041f2893728260c6c2d788bb1e82202437d9397241e178449641078f16147a02ec015020e01745ad823b00920054083805d1bda01d4004881b02af30e45ff410780ea002404b941306360f9446080490eea1aa46378a29020e1c540c481f302ae149c96b41898e2a032c10186f700d61f0430e850682f30b5c1178d7e820f0104004405d8ef201d400a80490132238c0048097282623040e093f30679014e00484132345005603a8049017a002400a817900a6466c5db8541053e307c9cb85e30c6a2f62029c179020e005403a8049017a002402988f70a820a7ca2e80bd18f2) (ReplayFast.packedGroup 6 0x5ce2be81ad0612060494740ef8c4a2f5a064c4a51fbd02fe4af81ab20be0324044841d01de012422d80bf05f605a41f78182819323843c086e91cba00f422181730aea08a4258888d071e201c06480be805b109c0164203a16a080a003cd01000e46aa190c6890346257c2f683c90d9a3b2473d4317900e1e3c1af86eb1ecd0c2e0d1895f0afa0c263448e0686071a6c1d2429f91c634c406080d52ac205bc95b8501095e124423e40d58826466c06a412991c61e3c24c81290bde0f2c4ef829f123212a47a2429f8f1e230c2de8de5100e3a8c74e872e8233046420980c1095e5582146c4131d5904fe33b813e845f236c65489ef1fe2211c14f4117845e567c14683388223044408b42f7818255842b983aa81830c8c4718d3108025762029c8d314622a1c15c82ab0182119404686ae800b001402942f5800a1b820b5c00502d503c600280f083bf00140ef400980121c9a179c00507d90bc6004860085cb002431e42e18012196216dc0092d3504de0048136803b002400e42d98012390216ac00914890b4e004898a859f002472f409180120242166c0050d8d0b2600286dc824f002409342c78012199a15ec0091d950ae60028b30856f002489c42b580125a62158c00922790aae00282c6854b002462342a3801232ba150c00909a10a7e0048c48853b0014afc429b801257ca14bc00923e50a3e004927c85170024a2d427b80121f82137c009290909ae0028e2c84cf002491a42638012511a12fc00926fd0976004942284b70024841425380124e8a126c009243109060029154847f001477a423b800a37f2046c005011908be00286a2843300248bb420f800a22b2102c0051339080e002892683e3001430441e7800a181a0f0c00912c107560048964839f00245d541cd80122f420e1c009172907060048968837300245b141b380122f820d8c009182d06260048c0c830f00245fd41858012306a0c1c00907ed05de00483f482b700244064157801230120a5c005120105260028902827300245be410792be041a09ac0050b0e1894279860a823f0014312817680bb01741d895c9082a1a642828138823317b447183230802046208ec57d050a39ac16f41078b4a16e48f5406592be01949618c8e806717e43c3857d0066041c92b82b10556225472e81a30eb1027e00488d90f160954216809e823720d44aa8d74823302a42ea41178f121f6474084ad19de0a04325869882131e1c08441118bde002475584f91d0233bc6598281122e056c2de8e5d0c7e14c42b9860122ee2242084c0051d561f642f78cef19661b1c48b86210b75030e3c485f90afa3ebc16980c3047d003e3ec8cef0bde003a083c95f0f0e00cc2be90d324ad030e67792171cb900ce3c385f92126545401a8e5d07ae3d8417a803c802b005401980c3170e0dfc5e1838116de04241d280e380be00ba061c0150186307c01980e32b262fca071c0150186307c01980e303b200bc2c8959300be061a074c009183e174a061c0c3170e00bc7e9829f0b21030e0618b8d005e16441c181e08187005401980e303b200bc2c88223020e0384a6c40078186001a071cb8b2aee2e4a019c009002a00cc5c3837f1786038ca2d8011005d038e0198b87002a0dfc5e18729020d00ce00a803301c60444004829523e5038e019802f1e8e046c8164033801203a4225858112ae084405e8015022e00bc2c883830606008c20f8f132846038c3158033035646849ca845b05ee1a344a483f7041e2142071c009005e03a4108859111ba107c71e895707062d8c0d58f6f008e0e3c2ff845b216205a407141178e5203a60048015022e03a401785910706017c89c411781d20054083c009005e16441c188e115362bec070822304421bd43798e15096e0fec5b18b650cb22d84611918681d32e5c004801517262e340178c790bce2d3402f861a81ab27c48194015802a076401780d5170e2f642c880dd022603a206ac01503b200bc06a8591020e044e22a83a4820f00540ec802f01aa164406e838300be142c5ae40dd83662bea06acb8b0bc60614066c02f215e18a40d0409785fa0a144af804906d6238c10f8fed0152321a03ac0051c9d005600a8b87012e3f4a00ac075002900ce0028b5f00662d4203ac21107060dfc04b8b530062068202ec1351f9e033200ac075002a01742be80d50ed64aac2f980dd0bce2d6c0238a1f09ce12946f0909317920a3c1b78ba281bb005402e807517fe025c28540d5a72e179c04b8b5a813b16e42f9857d20c21b2c30c895f2ac901d602e8075012f0a542c89519143e09043e98d0680eb017400a802f269217cc03480750ede4de203ac0050afa02f47a381a10706257c64782fd050a070c3e288110dae060c5428f6d124e0fec3348459073a4f22034c00908e901962f9857d20c21b4c35f80a880bb005401785f3172e238c02e80f300420194180806280cb00140048b950c56308405e8025200203c4aff830907f6439a02ecb4d0bce0612019c3bd11f6241a010c5b90bb100564ba802e8027257c17e8049039900160028009817a004c00489590029002600a8013001200840d584472125008601081a08027004c0048d1f0029004e00a805d0012005403285850012004c032801500ea28344608033004201a45ba8b7316fe2de45b48b6f16d619b436c85810e1d)) (q (ReplayFast.packedGroup 6 0xc019805b191d003e0c18003009a26ac46388df0fb23aac2f78231001e042405986d5004a16f42988a7908fe521c4d481dd0e16525a0ccc00306360c1426c4183a68a1f620c0c00302e7171c049415f8006255c03382e900d6000c463802682ab000c4a9857d0f2617fc50f804713c2139c238968d0d1a3fcc80e41519136000a0a6c671000505160018121009904fe343895302e504de00185e1063623140fe810f14da32ac13a8169127a483c45a873f1c0255840cb813381062c5a098cbdb0bce2d72097c76b020104a600181fd061d0486001878d240e0c6c46283f10299047e1258b7a8203000c4848a5513bd03fe2ee800281d719b45d040e58006231418d88e300ce0ba403589fb21ce345407d8e011fd207f47f540e380061c6c462831b11c60c041e2816f1175019e001831b118a019c1f19517021e3eca03fc003122a14d403f40e180061c6c18d901905d2201c24d86bd0d75037600181fd0666036c8bc80fe819b000c5dc87770ee62dac38d8bbc81934f2c00140c780062ed42f4815916a102fe09781be813b000c2dc804d20c2263c64784c90e45008603d8021013a16d47e7402191c617cc0cb82cb004229fc25484a5296a03e205dc00311c60c6c60f92ab016f1004185864881431f140128a7f1125025e00188e30be6065c74f82ca812b14142af408d92be000c2f68653118e065c0468f4508361a146dd94710a56193c0f993d4811b000c49888e30bda194c46389fb1d2201ac496852b0e3e02a2039c00303f207bc92b820880df000c17e85ed118e56ac6da8d350af6193c496833f034636eca068fed06d501a600188c70c76453a031c00302f20252030c00311c60c6c4638f911176444c27e810501f2031c05b815f02ed00be5e58bc9178e377c5a9402b800617bc471831b0802034c34c85d4803b0cbc001c0cd0056000c00e402b8006076200ac27307650016204813e8007000c0178005215e0682002c003000a039411180150fbe3d143a888b919d10016017800500c2000a008cd811561001605e80050a8200bc2c89385034100160018629005d000e00181c3000a01a2003c8e30be6034c2ea40058006070c2c8802f000a028401540058006005401580070385000e001802b005e2e3c2c8838303322d72001c00300c600ac1388b9700022e4400282970ee600bc47193970022068489a80f301063d1471290e7206e1a046154011800a075c5a685e7008a2e1a001c0030b22018c3b9802f082600ac47180c12ac21a142579472800700bc01580030b2206641c1801116c9000e03783830702018c017802b102e00043b98351017a238c046800314862a149cb823f0f5e3b1c2f086690cee175424f8072811b04845dd407b8b7221aa039c7430e7a071410b406f8b2200bc015800511c616e4435837d0bc2034c16540658832455a022c5f90089018e0028b930b2200145c9802b005e0e0c5b080a1000e005202ac5e1008a1672015c005005601540c482d90569015601581f50056068402a841f00560014ab0837d0bc20e94069848b06ea30c4459807280ab00ac0028055171e33d42a6405580aa00ac0d04055800a049c015838316c257f45ae8c390bc201141d2402b81c640ac071802b0b220552015c0e3017a04c2009c62b029629cc4e981f0800b004c0178005026603848164013805600140178013038e43dc01780050056004c4af80bf00660052015c1d9000a00bc015859117160a44002802f005616440d080bd11c215045c1832301d634c4114838f0de61362015c0e501b900160028211052a0014192802e800b0014017801d06020684015802f0602068400a85ed0afa019464780d3012e0b7c29982af02b500ae2be85f3191e034c04b872b05bd00760178063052a04da003c02f0b2234dc14a4005817a00bc1a881d9087e01bc37e8055034201ec0028aa1172e070c5c58b8f169a33d400e866d02a228640948fd30dca16048d581e70b32040405d851108ce00ac35684870dc628b44f981df023d001603d81d900aa01bc21f80bd10b20e0c5b28b5903722a643368625011a0e947e98007145e2a1435682ab000901ee0378055017a00bc0ec81a103060bf408b878f11c6034c0c0816f01f601ec07c848d019214047a2803d219a100410f88b314ce1cbc143886d0289045e10d851c80f703ec0b787e514fe045c03d87bb0ae61f8a0c0c02f11c6060434c85de8307104c14f41178fca29fc44840d3894a12a47a29560811b06840ec8129005d01560ec802f017a466c046845500a9023601781d908aa1642002c08d000901be00a806f022e034c00a806f0342076401788e3017a0e0c5ad8b6516b22d74336876f03060c8c0168413018203acab0820b1df22d7c37b8a7f0a06400c1e980d483070e0c0dc8b5916ca068401788e319b60b847dc8a8507f6393488795610bc22d7c252848b07ce08042ea80fb0c7d034e00a806f01a6045e5c68b8b171e377c5a640d3802a01bc0ec80bd07062d6c5b28b5916ba06842c6802f0f26034c20982f681a71dbc36b8383153206e487b802f06a2336c170830d14862a1416182b91f7e1144232834f1402045c53c820f0b1611ac081406f83b200bc47180bd01e643248cd806f1d4e15647a290e71166034c11e81810d32389401e82f105fa094cb2f418183b200bc1ae80cf1b09) (ReplayFast.packedGroup 6 0xd1466887c507720a3c0d381d7003d015e01793cf25a6040c0508101044e00bc9e792d30206028402b8101a5a64f3c069c003143e1e4c35840a1800617d446381bf0a260364467938b116e18dc17184710baa0be420886690d121ae435b80a101a500be017810101e9040e0e68377039d040600192d313624f3a07ac3c7128100be00192d3105a4f3a010c005005e0084030832c81c327b45bb40618006238c16b80f30bea02a42ec4021800600bc0028021039a0e1c0ca81b88043000c030802f063600140ce88e3004223143c78151021e07f45368e290e7e05bc12d826702d2087c6df806d025a12f4b46402180060014017819d24de03840018005005e0674066926f00c200849cb80cd11c608dc1a880bd0bc203ac1c38b5116b62d541ff83bb0dae18ac718957505e63bc44148a79062a19a433b8e951dfa040a075cbc30bce2d4a010c003033a49bc9cb800311c606742f0819705960084324849f25a21d3c98940e18ede17aa030c00500c200ba066d33717a501ce00188c70bf21a9c329821b03de009c17c836a80c3000c18d85ed032e194c03993bf02ee0be41b5821b043e108a017c005005e010e001832d05ae1e9479890a8805f000c002802f031207341c381b9008609d49cb876f0d82055a021c003105a06e2017c003000a075418d88e300c200bc4628151021e29b41f8873f04b605a410f817705f20c5a017c44f005e0e1c0218b5880c3000c002840300060c6c05e8061004a012401792d1070e2d745b28b5110423d4a024c1d30005001600280e103720e2409c837b039e0bf4075895f0092000c18d88e3019903ae0018005031203840dc838902721c6c0ab876f01c70b649cb40e1800a000c02680410242271400180412556098c001804100c60132069c3b9003d02de2e082c0813b2d741bd8ba4803f02f4b0a40058006007c029801f000a023404b80e30013000c07f8035011a17cc1858e9f011e0274004853125be0b940f69460813b000c2f9830b1d3e03fc01a808f11c6257c8308dbb01523d1481b8e91091212ea00fc003000a02f438d80b7013a034c124801f18fe01be31582fd12be15f4142830b191e028440882032bfe19a41fd839d20c1007e00182fd12be17b4329807300de0daca58941d162e007c0d183c901e9034e00185f50356341c4e780d3031e10f496f857b10be44aa04ec0b7000a041c00185b901a6257c04e830b20c2323c932927b0e45034e0018711139d02de00180050636238c05b40cd8802192202fcb5106f62e62008c04100050016001801100a6000c00880050e36017c063c115000502565d0837b16b1017e001804d0023000c00280111f9203840908e290d7500460028011018d00ae26380028023000c18d88e3080203ac38d82fd0f26034c02f8011005603bc0958a71017a02547898025059a29cc67e89d30202345c284866d02d603c45604095819a1f1404a8d971f2503ae00188e32bb23cf2066c5731062224204ac0030f8a3f3c7c983e314fa28cc0808d170cda0fec3568193125d010e5ae8b6516b649045aa402b800617bc0428579092a0b7a008c00300be034c3c9871b0636238c200802b0d32177c07d803d0a7215cc0958043019a20442ab801114e60b343108616802333f466e801117ea2fcc5fe8265058605ec7b6401199fa3c4c05e809514f22864080801101d504066078ddf180d03ae0018c9b19ba33f447180bd1f7e3db41fd840709aa55844fd8451140e118c1058a0109421d146048bdb04d60e4c13484db04090336001804305fa22442af82190a5214042e595bf29a502560128eed059a05241518631068218cc1df8fbf15620822021c8310129001600180c7000a010c029c04d202d010e001807d0bc2000c17e88c7017a01343c98249001602140348579092a24b41d58891223a16f4408862102160ee46fc80eb1d79002e12b8002800b031c42c80cd000a1e340a2810107490016001814702260c6c47380bd008637b41d288c720322d745b28a9916b22d2c36b86250cda001451b8a7315ba0b347768cf72b3e0c6419c833b07723d4402981751d2a077438a800b0e12145423f820f223a0e4435a82f110222882002c66d0c4a1b5c05e8cfd19ba274c1618ec7000a345c21b845102d6280c102800b0a29051e1c485e916e5010e001831b00c6010a089c00311c60c6c02188c702b201a480c92df27aa01b415382930b424df2066c003063617843c980d3022602142bc849509b9031e0638147019a4e5a0a3c147018f031c17742179a56000a049c7351146024a108c0030f0a0792061c0030bf21e1c2be8faf0c6e231c11880c30d3603f457840cf80061e1c1008629019e245c2154209863213342a38f0e819f2384067869903e100ce4af8032834306840a540938006255c049420180060c6c6d284cb0ea107d600187810dd20792049c41f0126148c7ac41f180060c6c46f83691a2a177c20e90a283cf237c994846e83b333ec38640ef8c5603ba0ebc6692475032e00187a51afe08a458b80cb2975071e0358084838b000c18d88e1118e4d1445d41c38b4242a20d6c0030afa17fc36080472d1a139c299815a83430a9431583f882bb000c2be87870bfe011c50f91e107ae129c0ae80cb0fb9057672e92f10079035e06b800282130a1439095688167317c0ae80a88067))) (q (q (ReplayFast.packedGroup 6 0x159c746402b817e000a014c003000e007e4e883c7272d002e0018011000a00640aa89d10b2a001c002844b020600941e380bd28b23c4c11380f124d22eba003c005000e002c80b801f00520d840af8180805300a40018005000e002c80b8173003d00a6001800b000e405c03e801f80060014003800b202e107c01a801f12ae0d8404985230aa60dc43ca845925be4e5c2bb85e11d3e139200fc003000e002c0458005202e35b401a83250c4e31e42f083a501f63a7c3b280570f2a5752008c14d0009002e001804d00062c94002400780060014003800b0022007c029871b013a2acc3b98099000608343c892df104615dc24b8129075e42e495d9156803f000c002844b000e0044169800b18fe18ac2c0805f017a525c00f8029156631e43ea814b0156179c53c8aaf1e262d3c188820e80530014018801f800600440039497000a112c169800b18fe18ac1d28c79156600644aa82fd059a4e5c53c876b0ede286404e91ab023620d405c82191f62172a005c0030016037438d83a8801700140b68007003e307c015809d1566525c00188c7000a002c4ab85ed0d0e465432981c70a55002e001800705a61f5436b805f118e1634002844b017a02543128b390d2a31e411d8a7914f629cc68e80290bd23a5429b8d8b05d6274c0058b4f0a7a0b1c188850f040a16242c38485042627cc4fa8813140a111402c8123026900ae00180d9000a17c4467938b005614c431b92df0b9611c4b4081a5009e0dd4127842108ad007e0388004800f000c002831b1ada004400f8007118a54da00fc0030096001e00180050636228c008844d183e237420f8e3d186235b49db865c800b001c0028043279d00160018007003e4b4c002810f14da05a40bb82a903fa231413387910252098426984bd0bb500160018007003e4b4c002807f13d63ea421c876304464c1203fc0cd05620e1c15b4067837a258c3bc897e803f16540018007003e001416a83770d820a6a00fc007000a09dc00186c10006067400f8005008303a4145401f80060c6c0e980078006001c00f9017008201fc03388c5016903163b9931c81532dbc1c48b548083000c020807f003e38a4003901709761bb40644067800a001c00f901700fe01040f080670dd20e94072942f0995019e00f8041074a00140038627272e30e498e401f800601348578005003e010407f81b3030e178c16d401fa15e03fc001807f000e001409381e100ce0ba400183f10636231487380f31e6605e41fd8347092e17141dc87370cd21f1400f407f80060104003800506e201fc992807501564e5a03fc003009a03fc002800706e2010404c8045800601342fb8f3309523112020c003000e010480b831b2032011417480a900fd02b62f684328153193c48a407f800e01040228003202e01f618d901905d201fc0344045800e010480b9325000a01d402287df00ad01d601095fd07120c1a022c1c901160dc480b8021264a02f49cb80c50226051c1ac87d516ba06ec284404182b2000a003c003000a01040038045002202ac0b180538dd20842022c00700a60104001807d00160b1432780848083014c0028007008a010400181fd017a01343c8820d04920b4c7148c7f03ca0ee496f86ed0dd64e3c24b8577015a517405c81290f8a14a485c803f00ea080c2f08669279101060018007000a01040594045800e014c002807d008a02ca03ec003118e076a003c0030636014c47184010152001a029c00300a608e400180cb00a6001402680cf00fa058a067c0030f16231c2f7800b09f23cac7c68084819718a4029c005024e02f4008805305a60254059800303fa1e4410681e525be1bac9c7849728ba04a43e285290a6a142433140b385360dec15b405380060c6c0088005024e02f402988c5021e012c3c881fd19560ee496f83a51c021ce424b8e9d02520fec3e2829d150a34740a482da80a700440028c1f04f60aec15b402f80061e244ed815d1f9e06b2002c02f00a600140e893ce811338740014053800600bc029800501660222050c8370ade2242044c003005e0044169800503ea525c12482fd0f12237c05e84ad1d560444012807d18fe022445c86371db6356c6d2962710223c540508e8b02fe33544d089130772122428c8b1f14f613a427d8a51198614245fb40a18cd2080c34c4089800631fc75584ad05a607d4a4b80a105fa1e2446f80cb01ce0224067818b242e05fc14082d119aa268467488111226483c1dc820b09124bdc28c8b1f048a29e453d84e9069627745288cc307420d5c5d3408980060bf4044836d254a4994458938f295209141e640cb9d1619a475584ad0f1202f401280cb019e180c6b582030172204487e90c0819f39746fb40cb9d56009404488370ae6168416888911ad6086405c81428143000c10e8e8e805f000c017831b000a035c19690e705ae10e479880f311c23484065402f800a00bc001831b060202343148057011220dc25a86850e4a399c0f881e718d603e474888b1264500be00281830c52015c0448725046608d4002805701121c943148199005e008202bc00306360642017c003000a18a40c18199011602ac05e87871d560af4100889708562dac5b780b91ad6033a010c139071206e2002c00500422c0ca10800302064b4c9e7802f0bea015c462878f03fa25c48b682ff127a) (ReplayFast.packedGroup 6 0xa0a014c0050052007c10a808b0016024c05e803b008a18ac2c0814b14e602cc12488f100de0252022c0050016001c059403b800a007c10a800b0f8a4e5c2f3803b2bfa2d9201dcc8f074900a6045809311c600b407c80c10826039cab0903320820f9c0a08531029d007e00280290076007c00580050087008c969403b91b6024c0bf844b0116055403880e1025a041437d85ad028100a6005802900fe00a400580050166029447184130076090c0b54029801600a4021804725a6238c0224047801617aa022c0530016001404980cd25a249bc0878878808700a400fc00b003e0012014c0290016001404982fd02aa021405281dd00263c4c01d9497272e1c1c2f0893f02f229ec310814a8083001407d8093010a0554045800b020e18ec27d80f31e22185c0cd89a08077022c0298413023205a2017c05302e500a6012800b000a004c00fc01725a5007692b8072802f014c049802918ba238c50486f7020a0d9c0ba839e802700140298093011602140b981050216123c00b400b8016013402281028023236404986f1107e01e4068400b800a007c0178045279e05dc005400d818a047a005c04d008616540268043009200ec0228011009a013c028814b14f251642c08c1f1352002c53d8d8b1d2a06f400f80410d0e236c2fa80bd008e0ab40db801306ee2f245e586d7253a14f4120848106260d4c006874114062732009c059036e16040088c1f008a052c53c89a9001629cc4e98a7b1b163a540de8925003e1a7c002838d017a2e8c5d286d705d64a7429e824109020074053921d002613a40fd817100c20a6440993df1e06515a030d12119990146022862b28b101060088040809f013402293cf002209743e2801f0bea0014027868711b6011c1568079108a44847f888250e95013e00895ef0022013414d804506ee40f2026c061003d012600f85b918be004400f807b0896010614d804506ee0b5200fc041003e16540214041a15e007a01cc053012622ea00fc039003e011402793ce807305dc00fc04500220704002801f007208bc01180f480730044020401f808a0014049804900c60142008c0050022007c04980450032008c02693ce800700e4001419183c6000a0c7c1cb0005061e302800281db03b40014105820a000a0c1d49b0005060612c80028217042c001410d821a000a0bfd2b500050346068800282f728ec00141799016000a0bbc6c1000505d627e800282e708ac001416f92fa000a0b5c9fb000505a63be800282bf0a4c001415d92f6000a0acc22d00050556398800282a70c7c001415185d2000a0a6c7f9000505260a98002828f12ac001414583d6000a025c04b0005007600e82ec814b0294001414382ea000a09fca55000504d62cf800282670e9c001412d9a36000a040c081000504ae21a8002824b0e6400141238ca6000a055c0ab0005016e02d8002810b021400141218b96000a08dc7010005045e5368002822b4fc400141138a8a000a087ce0f00050406ad4800281ff4ffc00140fbab32000a07cce35000503ce7ea800281e3528400140ef93d6000a075ce29000503a6904800281cf37c400140e5a416000a070d019000503767b4800281b72b4400140d99b0e000a069cd150005033e06d80028197319c00140c9868e000a05fc34d000502d61a28002815f0d240014093863a000a045c3cf000501f60ff800280cf07dc001405f83f2000a02ec1fd000501660f7800280af23140014053918e000a008c01f000a0064011804500224f3a028c003008a001418e8049279d013e00183f10191013600181fd12e2054200fc003003e001402286c1279e000c46283f1217a049200fc045002209bc008804300c2007a017c003063a35fc47190e701e600b4099401f80220114a0080450022007c01793ce808701149e7402f8006001401d80430f0e2384182802e808703bc955939700060114002831d017a439c2ad83fb004a02bcaff882101c100ee00191650009007e0228011279e000c002801f0ed64aac01d88e1005f12e42138754803f4e5c0018005003e0c7418190e70e3a070c63a401f8006231c06c85fd119e16f4316863b091601b4a5081f3027a10a2008c003000a0c7400881bf003e034c9cb401f800600bc0ca8045127100460088045003e165449c401f8006011400f40318b72185a014c00303de0ca2008c045089d002e0ec8ac4800f000c1e7831d00b900160018005000e002c19692d3002223140fe8a6d021e099c0b481770552045c02886c300050046001801d0086001c005832d046e001422580bd0bd600a400886390ef21f549cb81a1074a03ac0558a7914f629cc34f838724de26a474a8d8b15322d445aa86d709063234749853d0b02120416482f50061010e0058007005707341c381b88053000c00280070016004401580290bd500ae09f83a48023001c00585eb000600440058007000a00a6969832d076a393493740118bc2001c00592d3065a001400188dd06361d9415f8e3d262619741b3400b800e001400880030d82001c0058005002305349e7400b800e00440818237000a112c05e800b00ce06f491787d500521a7c2ff802b034229e453d8a7313523a546c5870d11b616543439459055a16040db88752d1600743ea8c8d0dae3a4c29e82050906120418881df173600c64db8a0b03d2)) (q (ReplayFast.packedGroup 6 0x6c0068c2d004200743158025005a29e454391ad02960ee4a40818300560a72016c00b143246ac96980b9022d0096000876b00161bac0b7401d802a006c0088001001a005c02b800b000a007401285a901d2060c9694025800a017402b800b004a03a407880df00710096002805700021dac24b815d051204a4376813d0a5200fa010c001001a004400580470ee6015200ec0110036005401281268037005c005832d0022051c00240178022006c00ac011025e0002008c01700024aac002808b183e002c04980150022257c1858db5082a0b9c0419265015d004600080112556002c1d280c6802b000495580050116307c005809301ce104c471802d017606bc4d040118022000460f8005002a0064011801c802f000400585eb0ede49ba00ac015002200049558c1f002e007600592d2802f17bc02980010ed6001404988e3005a03ec00e9041007a07542b9937d0aba2234496815a802b004400092ab183e001407f80530126005c00486f9222209fc08680f71ffe03a424a8527223900262f7805300021dac002809300ee0024074806d02c23794ae480db091610ec0c58088801317bc02984950af200242de401180a600049558c1f0ed600140498155010a05cc2bc800987560202000c0050002002c00880430022002c969802100110046002800100ca01140058009000a03740008419029a0044058803b083204b404580930dd6314c068801501da4484499817d21e1005637580930116314c06891791fde046a008c0710003002c00082d30002002c0dc80150012004c02b8010800300240058005012600540008217202e00ce019832c80030054004800b00360334937832d25a600d400080090dd6051201ac00900160cb4969878f026e4e5a012c00b00364b4c1968117000a015c0c180df00ba03949378147006a000696880250002164a01ac4ff02b200dc01f401b8016015c00280dd0022405a00ac009001600d400a858d0012002c00280dd202e104c00d4035865a012c96940158012015c00580050126005480b832d01ce022c40380af027e4e7a019c0050116015c00588e101ce0524075826d1a6100aea7995b500024a0a012cbcb179a00045e7401b91c6015c00580050126022c06e80e70292034c0b580c900a2006c0a880ad027e209c033815f032207848a8402191c6015c00280931b1d006e035807d0255005602b805d0f1e061c2788807019e03c2008c0050116002c4b581488013002400581b9002209e40d940118012002c0dc80130016002400d80110e52038a008c009002206c400580150042055c00280a30055006e002801b00ca002400580e2803700240088005030a009400d80490057024c0aa80850c9e05e200dc5e105b5004600580090372004c00880051cfa00cc00ac009004a0612008c01100160024015401180e20014045801b00120624008805302ae002c0498185004a1a7c0208035011a097c5218d4b0122048c013801505f611fc24582a1253a07743e280bf056609cc04040498012003a020c00500a6024c07d80e1004d0096004800b05b2363200dc009001606e4009800900160084002808b0022014c0498155015e010404040118012002c0dc801100270e1c0e640118012004c007c00b004100260058009009a00940028009001e0044011800b25a6001401280090116014c04981250135004646c844b01261bc4008883f01a20b3c80f8135085a006a012c0090016009402640398126572405b86188053002c0029033051a037c38a80b4804b0094005800500520124012c059001e00240058005004a4b4c46f80530126022c0aa8085014a04940578081091e12cc23e8251048e13d4293841510a605e422b80870bda05ea012c00911be00e402c802500a6003c0028093017a09f40779041005a0fec01e84b50fbe410c09388110a123db45f98bf7021e2a1201cc00900b2000e00280530016237c0c08039038a33bc03486f301d2000a00fc0050126007a02cc0050126007c004400f801e002c196800f0012002c027c0d725a5003e004800b001e01360559396801f003c0044031800a022c00580930f12021417e805b0142191420a895f13e20ec200fc6f100a6237c0a980d08013002400f800b000a00c401dc023202d00c6004801f001600c41968005001604b406f8173115e00ea004c01f0012002c03a932480134e5c018804f003e002c1d28009009900560298123004e0c84045808f0b7a12942548081082a006c00a404f803e00c4027939680a3002c054404f80160e941968097202d013600f804980160cb2023c00b026100260058009202d011600580988063002c00f832d0016007c0028029a02e022c14687150285007e00f8029008a4e5c005803125a50116002800b0126022c096841901be053408a8113015e02d402f80451e760b7404c4045801600ee4478098805300a400592d3003e4e5c018c00511c64104049802d001619241d24029800a007c10a800b017a00a49cb83a50bce2d9403782b68053001400f82150052002c01882b70bce5a0a018c0051e26009400f800b017a00eca4b809d0062052c53c89a91d2a1c149cb847f0bc204741d24031800a0854045800b01261884318809512be55a42dc80310e3222240d48619007a037c27b81208077022c4718413051a03548208e3d0202) (q (ReplayFast.packedGroup 4 0x5c00180070012006400a800d11b20014000876b0016022c09684190e52004406f8f11029a22c408a90631349006600688d9000a024c04f825501163f440b34009800605b40064003801a002c002800301ba002200bc0170009000e0038003002b000400585eb0ef218e2001c0070006002c00680ab000a2a6c0b14003802a001c00c8003003600340058005012603f46778e811c960634b2581b50449006e0e2800c8007000c006401980a60004006876b000a024c04580fb02aa029404280e1005e0494013808103c2129c0cf92f709ea093c1034015800e00340058221002a02ac0b14007800a001c00bc0dd001a002c004cb3d25a5001e006800b000a001c73e8016800f001c005804f0019001e002800d1536002410a808b0016024c05e8109000e18ac00c82cd14e609240b2809480333aac0064007800a00340048007002222c4457836d1db6105401e813b01950046002808b0016024c06c80af01be063a003c00700090026008800d01ae030c006801101ae00043b5800b022203f417c8008802b007c00640118062003600280150002002c008800d0032008c9698015000201c40064011802a0044005800501ba009402140178032010a00ac0110002002c0028015037206243bb813901ba004a00ac01100ae000405e8015002e) (ReplayFast.packedGroup 2 0xb000606e400980010006001406e800e8003001400680030002002c1268a9b05a5000e0058003202e001c00680090016000c0194009801a26ac003c00300160cb400180070016405c002808b0051001e001800106e2003409987d88007))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2437993 : (runProg 6 (evenMask 217) (s2437993,get4 s2437993 0) p2437993).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1313 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1324 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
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
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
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
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h28 h58 h60 h64 h100 h105 h107 h125 h188
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u92 := (R u28 Z1375 28)
  have u36 := (R u100 Z1799 100)
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2437993 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z2796,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z892,Z3645,Z892,Z892⟩,⟨Z1541,Z4148,Z1541,Z1541⟩,Z2276⟩,⟨⟨(R u71 Z308 71),Z2899,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1051 u69 69),Z3880,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1701,Z2411⟩,⟨⟨(R u28 Z539 28),(R (R Z3179 u58 58) u64 64),(R u28 Z539 28),(R u28 Z539 28)⟩,⟨Z1212,Z3969,Z1212,Z1212⟩,Z1889,Z2547⟩,⟨⟨(R u71 Z720 71),Z3333,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R u60 (R u28 Z1390 28) 60),Z4048,(R u60 (R u28 Z1390 28) 60),(R u60 (R u28 Z1390 28) 60)⟩,(R u57 Z2070 57),Z2674⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2817,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z931,Z3737,Z931,Z931⟩,Z1569,Z2329⟩,⟨⟨(R u1 Z373 1),(R u57 Z2923 57),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1089 70),Z3907,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R (R Z1768 u36 36) u43 43),Z2436⟩,⟨⟨Z590,(R Z3208 u125 125),Z590,Z590⟩,⟨(R u121 Z1252 121),Z3988,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u6 Z1925 6),Z2581⟩,⟨⟨Z772,Z3390,Z772,Z772⟩,⟨Z1459,Z4069,Z1459,Z1459⟩,(R Z2143 u58 58),Z2723⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2844,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z974,Z3784,Z974,Z974⟩,Z1589,Z2358⟩,⟨⟨Z434,(R u121 Z2979 121),Z434,Z434⟩,⟨(R u7 Z1126 7),Z3929,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u100 Z1831 100),Z2471⟩,⟨⟨(R Z628 u69 69),Z3257,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1313,Z4008,Z1313,Z1313⟩,(R u7 Z1968 7),Z2618⟩,⟨⟨(R u1 Z804 1),Z3515,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1491,Z4089,Z1491,Z1491⟩,Z2169,(R Z2751 u125 125)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z2880 u64 64),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z1003 u92 92),Z3832,(R Z1003 u92 92),(R Z1003 u92 92)⟩,(R Z1639 u92 92),Z2378⟩,⟨⟨Z471,(R u121 Z3040 121),Z471,Z471⟩,⟨Z1172,Z3948,Z1172,Z1172⟩,(R u100 Z1848 100),(R u57 Z2502 57)⟩,⟨⟨(R u70 Z668 70),(R Z3311 u124 124),(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1368,Z4028,Z1368,Z1368⟩,Z2011,Z2642⟩,⟨⟨Z854,Z3581,Z854,Z854⟩,⟨Z1518,Z4121,Z1518,Z1518⟩,Z2223,Z2771⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2802,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z897,Z3670,Z897,Z897⟩,⟨Z1550,Z4153,Z1550,Z1550⟩,Z2299⟩,⟨⟨(R u71 Z312 71),Z2903,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1056 u69 69),Z3884,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u100 Z1720 100),(R u107 Z2415 107)⟩,⟨⟨Z557,(R (R Z3184 u58 58) u64 64),Z557,Z557⟩,⟨Z1216,Z3975,Z1216,Z1216⟩,(R Z1900 u69 69),(R Z2565 u58 58)⟩,⟨⟨(R u71 Z727 71),Z3359,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R u60 (R u28 Z1395 28) 60),Z4054,(R u60 (R u28 Z1395 28) 60),(R u60 (R u28 Z1395 28) 60)⟩,(R u57 Z2083 57),Z2680⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2823,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z939,Z3756,Z939,Z939⟩,Z1573,Z2334⟩,⟨⟨(R u1 Z386 1),(R u57 Z2927 57),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1097 70),Z3911,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u107 (R u100 Z1777 100) 107),Z2446⟩,⟨⟨(R Z602 u5 5),(R Z3233 u64 64),(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u121 Z1260 121),Z3994,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u70 Z1941 70),Z2585⟩,⟨⟨Z781,Z3434,Z781,Z781⟩,⟨Z1466,Z4073,Z1466,Z1466⟩,Z2157,Z2730⟩⟩,⟨⟨⟨Z188,Z2849,Z188,Z188⟩,⟨Z983,Z3792,Z983,Z983⟩,Z1617,Z2362⟩,⟨⟨Z448,(R Z2998 u124 124),Z448,Z448⟩,⟨(R u71 Z1139 71),Z3936,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u100 Z1835 100),Z2482⟩,⟨⟨Z633,(R Z3261 u125 125),Z633,Z633⟩,⟨(R Z1318 u92 92),Z4014,(R Z1318 u92 92),(R Z1318 u92 92)⟩,(R u7 Z1978 7),Z2624⟩,⟨⟨(R u65 Z821 65),Z3524,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1499,Z4095,Z1499,Z1499⟩,(R u107 Z2205 107),Z2755⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z2885 u64 64),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1022,Z3839,Z1022,Z1022⟩,(R u1 Z1653 1),Z2382⟩,⟨⟨Z501,(R (R (R u60 (R Z3073 u58 58) 60) u64 64) u188 188),Z501,Z501⟩,⟨Z1184,Z3952,Z1184,Z1184⟩,Z1852,(R u121 Z2516 121)⟩,⟨⟨(R u70 Z676 70),(R Z3316 u124 124),(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R Z1372 u92 92),Z4033,(R Z1372 u92 92),(R Z1372 u92 92)⟩,(R Z2034 u36 36),Z2646⟩,⟨⟨Z866,Z3602,Z866,Z866⟩,⟨Z1523,Z4134,Z1523,Z1523⟩,(R u60 Z2242 60),Z2782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2806,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z911,Z3696,Z911,Z911⟩,⟨Z1559,Z4158,Z1559,Z1559⟩,Z2306⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z2908,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1065 6),Z3898,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1725,(R u107 Z2420 107)⟩,⟨⟨Z568,Z3199,Z568,Z568⟩,⟨(R u57 Z1229 57),Z3979,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u6 Z1912 6),Z2570⟩,⟨⟨Z735,Z3376,Z735,Z735⟩,⟨Z1434,Z4058,Z1434,Z1434⟩,Z2119,(R u100 Z2689 100)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2835,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z948,Z3760,Z948,Z948⟩,Z1579,Z2341⟩,⟨⟨(R u65 Z405 65),(R u121 Z2932 121),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1103 70),Z3917,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1784,(R Z2460 u64 64)⟩,⟨⟨Z612,Z3237,Z612,Z612⟩,⟨(R u28 Z1271 28),Z4000,(R u28 Z1271 28),(R u28 Z1271 28)⟩,(R u70 Z1949 70),Z2589⟩,⟨⟨Z789,Z3456,Z789,Z789⟩,⟨(R Z1477 u125 125),Z4079,(R Z1477 u125 125),(R Z1477 u125 125)⟩,Z2161,Z2738⟩⟩,⟨⟨⟨(R u6 Z259 6),Z2855,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z990,Z3806,Z990,Z990⟩,Z1628,Z2367⟩,⟨⟨Z454,(R u60 (R u57 Z3003 57) 60),Z454,Z454⟩,⟨(R u71 Z1148 71),Z3940,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u100 Z1839 100),Z2486⟩,⟨⟨(R u6 Z647 6),Z3294,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1322,Z4018,Z1322,Z1322⟩,(R u71 Z1994 71),Z2629⟩,⟨⟨(R u65 Z830 65),Z3551,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1509,Z4100,Z1509,Z1509⟩,(R u107 Z2215 107),Z2761⟩⟩,⟨⟨⟨(R u7 Z286 7),Z2889,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1034,Z3868,Z1034,Z1034⟩,(R u65 Z1670 65),Z2390⟩,⟨⟨(R u107 Z507 107),(R u57 Z3112 57),(R u107 Z507 107),(R u107 Z507 107)⟩,⟨Z1194,Z3958,Z1194,Z1194⟩,(R Z1874 u5 5),(R u121 Z2525 121)⟩,⟨⟨Z686,Z3320,Z686,Z686⟩,⟨(R u28 Z1377 28),Z4039,(R u28 Z1377 28),(R u28 Z1377 28)⟩,(R u100 Z2042 100),Z2651⟩,⟨⟨Z875,Z3620,Z875,Z875⟩,⟨Z1529,Z4139,Z1529,Z1529⟩,(R u107 Z2253 107),Z2786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2812,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z925,Z3710,Z925,Z925⟩,⟨Z1564,Z4164,Z1564,Z1564⟩,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u57 Z2919 57),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1074 6),Z3903,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u100 Z1733 100),(R u107 Z2425 107)⟩,⟨⟨(R Z577 u92 92),Z3204,(R Z577 u92 92),(R Z577 u92 92)⟩,⟨Z1237,Z3983,Z1237,Z1237⟩,(R u6 Z1920 6),Z2577⟩,⟨⟨Z758,Z3384,Z758,Z758⟩,⟨Z1451,Z4063,Z1451,Z1451⟩,(R Z2138 u58 58),Z2707⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2839,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z952,Z3776,Z952,Z952⟩,Z1584,Z2348⟩,⟨⟨Z421,(R u121 Z2943 121),Z421,Z421⟩,⟨(R u7 Z1116 7),Z3925,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u100 Z1827 100),Z2464⟩,⟨⟨Z619,Z3246,Z619,Z619⟩,⟨Z1300,Z4004,Z1300,Z1300⟩,Z1958,Z2593⟩,⟨⟨(R u1 Z795 1),Z3491,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1481,Z4084,Z1481,Z1481⟩,(R Z2165 u105 105),(R Z2747 u125 125)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2859,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z999 u92 92),Z3827,(R Z999 u92 92),(R Z999 u92 92)⟩,(R Z1635 u92 92),Z2372⟩,⟨⟨Z463,(R u121 Z3036 121),Z463,Z463⟩,⟨(R u71 Z1155 71),Z3944,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u100 Z1843 100),(R u57 Z2493 57)⟩,⟨⟨Z656,Z3304,Z656,Z656⟩,⟨Z1359,Z4024,Z1359,Z1359⟩,(R u71 Z2002 71),Z2638⟩,⟨⟨(R u65 Z837 65),Z3570,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨Z1513,Z4116,Z1513,Z1513⟩,(R u107 (R Z2219 u105 105) 107),Z2766⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z2894,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1041,Z3876,Z1041,Z1041⟩,(R u65 Z1682 65),(R Z2404 u43 43)⟩,⟨⟨(R u107 Z516 107),(R u57 Z3122 57),(R u107 Z516 107),(R u107 Z516 107)⟩,⟨Z1202,Z3965,Z1202,Z1202⟩,Z1881,(R u121 Z2532 121)⟩,⟨⟨(R u7 Z701 7),Z3325,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R u60 (R u28 Z1384 28) 60),Z4043,(R u60 (R u28 Z1384 28) 60),(R u60 (R u28 Z1384 28) 60)⟩,(R u100 Z2049 100),(R u60 Z2658 60)⟩,⟨⟨Z882,Z3639,Z882,Z882⟩,⟨Z1533,Z4143,Z1533,Z1533⟩,(R u100 Z2260 100),Z2791⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2797,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z894,Z3651,Z894,Z894⟩,⟨Z1544,Z4149,Z1544,Z1544⟩,Z2278⟩,⟨⟨(R u71 Z309 71),Z2900,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1053 u69 69),Z3881,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1710,Z2412⟩,⟨⟨Z549,(R (R Z3180 u58 58) u64 64),Z549,Z549⟩,⟨Z1213,Z3970,Z1213,Z1213⟩,Z1890,Z2548⟩,⟨⟨(R u71 Z721 71),Z3335,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R u60 (R u28 Z1391 28) 60),Z4049,(R u60 (R u28 Z1391 28) 60),(R u60 (R u28 Z1391 28) 60)⟩,(R u57 Z2072 57),(R u100 Z2676 100)⟩⟩,⟨⟨⟨Z35,Z2818,Z35,Z35⟩,⟨Z933,Z3739,Z933,Z933⟩,Z1570,Z2330⟩,⟨⟨(R u1 Z376 1),(R u57 Z2924 57),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1091 70),Z3908,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u100 Z1773 100),Z2437⟩,⟨⟨Z596,(R Z3209 u125 125),Z596,Z596⟩,⟨(R u121 Z1255 121),Z3989,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R u70 Z1935 70),Z2582⟩,⟨⟨Z775,Z3412,Z775,Z775⟩,⟨Z1460,Z4070,Z1460,Z1460⟩,Z2154,Z2724⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2845,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z978,Z3786,Z978,Z978⟩,(R u28 Z1598 28),Z2359⟩,⟨⟨Z437,(R u121 Z2980 121),Z437,Z437⟩,⟨(R u7 Z1127 7),Z3930,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u100 Z1832 100),Z2473⟩,⟨⟨(R Z630 u69 69),(R Z3258 u125 125),(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1315,Z4011,Z1315,Z1315⟩,(R u7 Z1971 7),Z2619⟩,⟨⟨(R u1 Z806 1),Z3517,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1494,Z4091,Z1494,Z1494⟩,(R u107 Z2201 107),(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R Z2881 u64 64),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1004,Z3833,Z1004,Z1004⟩,Z1640,Z2379⟩,⟨⟨Z472,(R u121 (R u107 Z3041 107) 121),Z472,Z472⟩,⟨Z1176,Z3949,Z1176,Z1176⟩,(R u100 Z1849 100),(R u57 Z2503 57)⟩,⟨⟨(R u70 Z670 70),(R Z3312 u124 124),(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R Z1369 u92 92),Z4030,(R Z1369 u92 92),(R Z1369 u92 92)⟩,Z2019,Z2643⟩,⟨⟨Z858,Z3589,Z858,Z858⟩,⟨Z1519,Z4122,Z1519,Z1519⟩,(R u60 Z2235 60),Z2776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2803,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z898,Z3689,Z898,Z898⟩,⟨Z1552,Z4154,Z1552,Z1552⟩,Z2300⟩,⟨⟨(R u71 Z313 71),Z2904,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1057,Z3885,Z1057,Z1057⟩,(R u100 Z1721 100),Z2416⟩,⟨⟨Z560,Z3195,Z560,Z560⟩,⟨(R u57 Z1220 57),Z3976,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R Z1901 u69 69),(R Z2566 u58 58)⟩,⟨⟨(R u71 Z729 71),Z3372,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R u28 Z1396 28),Z4055,(R u28 Z1396 28),(R u28 Z1396 28)⟩,(R Z2086 u43 43),(R u100 Z2683 100)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2824,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z942,Z3757,Z942,Z942⟩,Z1575,Z2335⟩,⟨⟨(R u65 Z396 65),(R u57 Z2928 57),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1099 70),Z3912,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u100 Z1778 100),(R Z2456 u64 64)⟩,⟨⟨Z607,(R Z3234 u64 64),Z607,Z607⟩,⟨(R u121 Z1261 121),Z3997,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u70 Z1944 70),Z2586⟩,⟨⟨Z784,Z3441,Z784,Z784⟩,⟨Z1468,Z4075,Z1468,Z1468⟩,Z2158,Z2732⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2850,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z984,Z3801,Z984,Z984⟩,Z1622,Z2363⟩,⟨⟨Z450,Z2999,Z450,Z450⟩,⟨(R u71 Z1142 71),Z3937,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u100 Z1836 100),Z2483⟩,⟨⟨(R u6 Z635 6),(R Z3263 u125 125),(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1319 u92 92),Z4015,(R Z1319 u92 92),(R Z1319 u92 92)⟩,(R u71 Z1988 71),Z2625⟩,⟨⟨(R u65 Z824 65),Z3545,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1500,Z4096,Z1500,Z1500⟩,(R u107 Z2206 107),Z2757⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2886,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1025 u5 5),Z3854,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u1 Z1655 1),Z2384⟩,⟨⟨Z503,(R u57 Z3106 57),Z503,Z503⟩,⟨Z1190,Z3953,Z1190,Z1190⟩,Z1860,(R u121 Z2519 121)⟩,⟨⟨(R u70 Z677 70),Z3317,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R Z1373 u92 92),Z4034,(R Z1373 u92 92),(R Z1373 u92 92)⟩,(R u100 Z2038 100),Z2647⟩,⟨⟨Z868,Z3610,Z868,Z868⟩,⟨Z1525,Z4135,Z1525,Z1525⟩,(R (R Z2245 u36 36) u43 43),Z2783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2807,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z913,Z3703,Z913,Z913⟩,⟨Z1561,Z4160,Z1561,Z1561⟩,Z2311⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z2909,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1067 6),Z3899,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1727,(R u107 Z2421 107)⟩,⟨⟨(R Z574 u92 92),Z3200,(R Z574 u92 92),(R Z574 u92 92)⟩,⟨(R u57 Z1232 57),Z3980,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u6 Z1914 6),Z2571⟩,⟨⟨Z739,Z3378,Z739,Z739⟩,⟨Z1439,Z4059,Z1439,Z1439⟩,Z2122,(R u100 Z2692 100)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2836,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z949,Z3762,Z949,Z949⟩,Z1581,Z2343⟩,⟨⟨(R u65 Z408 65),(R u121 Z2934 121),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1105,Z3918,Z1105,Z1105⟩,(R u107 Z1786 107),(R Z2461 u64 64)⟩,⟨⟨Z613,Z3242,Z613,Z613⟩,⟨Z1275,Z4001,Z1275,Z1275⟩,(R u70 Z1950 70),Z2590⟩,⟨⟨Z790,Z3469,Z790,Z790⟩,⟨(R Z1478 u125 125),Z4081,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2162,Z2739⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2856,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z993,Z3817,Z993,Z993⟩,Z1629,Z2368⟩,⟨⟨Z457,(R u57 Z3010 57),Z457,Z457⟩,⟨(R u71 Z1150 71),Z3941,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u100 Z1840 100),Z2487⟩,⟨⟨(R u6 Z650 6),Z3298,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R u28 Z1324 28),Z4019,(R u28 Z1324 28),(R u28 Z1324 28)⟩,(R u71 Z1997 71),Z2632⟩,⟨⟨(R u65 Z832 65),Z3559,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1510,Z4101,Z1510,Z1510⟩,(R u107 Z2216 107),Z2762⟩⟩,⟨⟨⟨(R u7 Z287 7),Z2890,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1035,Z3873,Z1035,Z1035⟩,(R u65 Z1673 65),Z2392⟩,⟨⟨(R u107 Z510 107),(R u57 Z3116 57),(R u107 Z510 107),(R u107 Z510 107)⟩,⟨Z1196,Z3962,Z1196,Z1196⟩,(R Z1875 u5 5),(R u121 Z2528 121)⟩,⟨⟨(R u7 Z694 7),Z3321,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R u60 (R u28 Z1379 28) 60),Z4040,(R u60 (R u28 Z1379 28) 60),(R u60 (R u28 Z1379 28) 60)⟩,(R u100 Z2043 100),(R u60 Z2652 60)⟩,⟨⟨Z876,Z3632,Z876,Z876⟩,⟨Z1530,Z4140,Z1530,Z1530⟩,(R u107 (R u100 Z2254 100) 107),Z2787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2813,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z926,Z3732,Z926,Z926⟩,⟨Z1565,Z4167,Z1565,Z1565⟩,(R Z2326 u125 125)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u57 Z2920 57),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1076 6),Z3904,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1736,(R u107 Z2427 107)⟩,⟨⟨(R Z578 u92 92),(R Z3205 u125 125),(R Z578 u92 92),(R Z578 u92 92)⟩,⟨(R u121 Z1246 121),Z3984,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R u6 Z1921 6),Z2578⟩,⟨⟨Z760,Z3385,Z760,Z760⟩,⟨Z1453,Z4064,Z1453,Z1453⟩,(R Z2140 u58 58),Z2713⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2840,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u28 Z953 28),Z3778,(R u28 Z953 28),(R u28 Z953 28)⟩,Z1585,Z2351⟩,⟨⟨Z425,(R (R u121 (R Z2945 u105 105) 121) u125 125),Z425,Z425⟩,⟨(R u7 Z1118 7),Z3926,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u100 Z1828 100),Z2467⟩,⟨⟨Z622,Z3247,Z622,Z622⟩,⟨Z1301,Z4005,Z1301,Z1301⟩,(R u7 Z1962 7),Z2594⟩,⟨⟨(R u1 Z798 1),Z3495,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1485,Z4085,Z1485,Z1485⟩,(R Z2166 u105 105),(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2860,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1000,Z3828,Z1000,Z1000⟩,(R Z1636 u92 92),Z2374⟩,⟨⟨Z466,(R u121 (R u107 Z3037 107) 121),Z466,Z466⟩,⟨(R u71 Z1156 71),Z3945,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u100 Z1844 100),(R u57 Z2496 57)⟩,⟨⟨(R u70 Z661 70),Z3305,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1360,Z4025,Z1360,Z1360⟩,(R u71 Z2003 71),Z2639⟩,⟨⟨Z840,Z3574,Z840,Z840⟩,⟨Z1514,Z4117,Z1514,Z1514⟩,(R u107 (R Z2220 u105 105) 107),Z2767⟩⟩,⟨⟨⟨(R u71 Z301 71),Z2896,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1043,Z3877,Z1043,Z1043⟩,(R u65 Z1685 65),(R Z2407 u43 43)⟩,⟨⟨(R u107 Z519 107),(R u57 Z3123 57),(R u107 Z519 107),(R u107 Z519 107)⟩,⟨Z1204,Z3966,Z1204,Z1204⟩,Z1883,Z2537⟩,⟨⟨(R u7 Z706 7),Z3327,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R u60 (R u28 Z1385 28) 60),Z4044,(R u60 (R u28 Z1385 28) 60),(R u60 (R u28 Z1385 28) 60)⟩,Z2051,Z2660⟩,⟨⟨Z884,Z3641,Z884,Z884⟩,⟨Z1534,Z4145,Z1534,Z1534⟩,Z2262,Z2792⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2800,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z895,Z3661,Z895,Z895⟩,⟨Z1547,Z4151,Z1547,Z1547⟩,Z2283⟩,⟨⟨(R u71 Z310 71),Z2901,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1054 u69 69),Z3882,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R Z1715 u36 36),(R u107 Z2413 107)⟩,⟨⟨Z554,(R (R Z3181 u58 58) u64 64),Z554,Z554⟩,⟨Z1214,Z3971,Z1214,Z1214⟩,Z1892,(R Z2562 u58 58)⟩,⟨⟨(R u71 Z723 71),Z3339,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R u60 (R u28 Z1393 28) 60),Z4050,(R u60 (R u28 Z1393 28) 60),(R u60 (R u28 Z1393 28) 60)⟩,(R u57 Z2074 57),Z2677⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2820,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z935,Z3746,Z935,Z935⟩,Z1571,Z2332⟩,⟨⟨(R u1 Z377 1),(R u57 Z2925 57),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1093 70),Z3909,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u107 (R u100 Z1774 100) 107),Z2440⟩,⟨⟨Z599,Z3211,Z599,Z599⟩,⟨(R u121 Z1257 121),Z3990,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R u70 Z1938 70),Z2583⟩,⟨⟨Z777,Z3415,Z777,Z777⟩,⟨Z1462,Z4071,Z1462,Z1462⟩,Z2155,Z2726⟩⟩,⟨⟨⟨(R Z164 u36 36),Z2846,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z980,Z3787,Z980,Z980⟩,Z1615,Z2360⟩,⟨⟨Z442,(R u121 Z2981 121),Z442,Z442⟩,⟨(R u7 Z1129 7),Z3931,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u100 Z1833 100),Z2476⟩,⟨⟨(R Z631 u69 69),(R Z3259 u125 125),(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R Z1316 u92 92),Z4012,(R Z1316 u92 92),(R Z1316 u92 92)⟩,(R u7 Z1976 7),Z2620⟩,⟨⟨(R u1 Z808 1),Z3519,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1496,Z4093,Z1496,Z1496⟩,(R u107 Z2202 107),Z2753⟩⟩,⟨⟨⟨(R u70 Z276 70),(R Z2883 u64 64),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1013,Z3835,Z1013,Z1013⟩,(R u1 Z1644 1),Z2380⟩,⟨⟨Z473,(R u60 (R u28 Z3061 28) 60),Z473,Z473⟩,⟨Z1178,Z3950,Z1178,Z1178⟩,(R u100 Z1850 100),(R u57 Z2505 57)⟩,⟨⟨(R u70 Z673 70),(R Z3313 u124 124),(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R Z1370 u92 92),Z4031,(R Z1370 u92 92),(R Z1370 u92 92)⟩,Z2025,Z2644⟩,⟨⟨Z860,Z3591,Z860,Z860⟩,⟨Z1520,Z4132,Z1520,Z1520⟩,Z2236,Z2780⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2804,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z902,Z3690,Z902,Z902⟩,⟨Z1553,Z4156,Z1553,Z1553⟩,Z2301⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z2906,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1060 6),Z3896,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u100 Z1722 100),Z2418⟩,⟨⟨Z564,Z3196,Z564,Z564⟩,⟨(R u57 Z1223 57),Z3977,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R Z1902 u69 69),(R Z2567 u58 58)⟩,⟨⟨(R u71 Z730 71),Z3373,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1428,Z4056,Z1428,Z1428⟩,Z2117,(R u100 Z2685 100)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2833,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z945,Z3758,Z945,Z945⟩,Z1576,Z2336⟩,⟨⟨(R u65 Z399 65),(R (R u57 Z2929 57) u58 58),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1100 70),Z3913,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u107 (R u100 Z1780 100) 107),(R Z2458 u64 64)⟩,⟨⟨Z609,(R Z3235 u64 64),Z609,Z609⟩,⟨Z1263,Z3998,Z1263,Z1263⟩,(R u70 Z1946 70),Z2587⟩,⟨⟨Z786,Z3445,Z786,Z786⟩,⟨Z1471,Z4076,Z1471,Z1471⟩,Z2159,Z2733⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2853,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z987,Z3803,Z987,Z987⟩,Z1623,Z2365⟩,⟨⟨Z451,(R u60 (R u57 Z3000 57) 60),Z451,Z451⟩,⟨(R u71 Z1144 71),Z3938,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u100 Z1837 100),Z2484⟩,⟨⟨(R u6 Z641 6),Z3292,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1320,Z4016,Z1320,Z1320⟩,(R u71 Z1991 71),Z2626⟩,⟨⟨(R u65 Z826 65),Z3546,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1502,Z4097,Z1502,Z1502⟩,(R u107 Z2213 107),Z2758⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2887,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1027 u5 5),Z3861,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u1 Z1658 1),Z2385⟩,⟨⟨(R u107 Z504 107),(R u57 Z3110 57),(R u107 Z504 107),(R u107 Z504 107)⟩,⟨Z1191,Z3954,Z1191,Z1191⟩,Z1866,(R u121 Z2522 121)⟩,⟨⟨(R u70 Z679 70),Z3318,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1374,Z4035,Z1374,Z1374⟩,Z2039,Z2648⟩,⟨⟨Z872,Z3611,Z872,Z872⟩,⟨Z1526,Z4136,Z1526,Z1526⟩,(R u107 Z2250 107),Z2784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2808,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z916,Z3707,Z916,Z916⟩,⟨Z1562,Z4161,Z1562,Z1562⟩,Z2317⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z2910,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1069 6),Z3901,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u100 Z1730 100),Z2422⟩,⟨⟨Z575,Z3201,Z575,Z575⟩,⟨(R u57 Z1234 57),Z3981,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u6 Z1915 6),Z2573⟩,⟨⟨Z746,Z3380,Z746,Z746⟩,⟨Z1440,Z4061,Z1440,Z1440⟩,Z2124,(R Z2695 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2837,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z950,Z3763,Z950,Z950⟩,Z1582,Z2345⟩,⟨⟨(R u65 Z411 65),(R u121 Z2936 121),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1110,Z3922,Z1110,Z1110⟩,(R u107 Z1789 107),Z2462⟩,⟨⟨Z616,Z3244,Z616,Z616⟩,⟨(R u28 Z1280 28),Z4002,(R u28 Z1280 28),(R u28 Z1280 28)⟩,(R u70 Z1951 70),Z2591⟩,⟨⟨Z791,Z3472,Z791,Z791⟩,⟨(R Z1479 u125 125),Z4082,(R Z1479 u125 125),(R Z1479 u125 125)⟩,Z2163,Z2742⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2857,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z996,Z3823,Z996,Z996⟩,Z1633,Z2369⟩,⟨⟨Z459,(R u57 Z3012 57),Z459,Z459⟩,⟨(R u71 Z1152 71),Z3942,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u100 Z1841 100),Z2488⟩,⟨⟨(R u6 Z651 6),Z3299,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R u28 Z1327 28),Z4021,(R u28 Z1327 28),(R u28 Z1327 28)⟩,(R u71 Z1999 71),Z2633⟩,⟨⟨(R u65 Z834 65),Z3564,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨Z1511,Z4114,Z1511,Z1511⟩,(R u107 (R Z2217 u105 105) 107),Z2764⟩⟩,⟨⟨⟨(R u7 Z292 7),Z2892,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1037,Z3874,Z1037,Z1037⟩,(R u65 Z1676 65),Z2396⟩,⟨⟨Z512,(R u57 Z3117 57),Z512,Z512⟩,⟨Z1198,Z3963,Z1198,Z1198⟩,Z1879,(R u121 Z2529 121)⟩,⟨⟨(R u7 Z695 7),Z3323,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R u28 Z1380 28),Z4041,(R u28 Z1380 28),(R u28 Z1380 28)⟩,Z2045,Z2654⟩,⟨⟨Z878,Z3633,Z878,Z878⟩,⟨Z1531,Z4141,Z1531,Z1531⟩,(R u107 Z2256 107),Z2788⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2814,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z928,Z3733,Z928,Z928⟩,Z1566,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u57 Z2921 57),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1077 6),Z3905,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1744,Z2432⟩,⟨⟨(R Z579 u92 92),(R Z3206 u125 125),(R Z579 u92 92),(R Z579 u92 92)⟩,⟨(R u121 Z1249 121),Z3985,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u6 Z1923 6),Z2579⟩,⟨⟨Z768,Z3386,Z768,Z768⟩,⟨Z1456,Z4066,Z1456,Z1456⟩,(R Z2141 u58 58),Z2721⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2841,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u28 Z956 28),Z3780,(R u28 Z956 28),(R u28 Z956 28)⟩,Z1586,Z2356⟩,⟨⟨Z428,(R u121 Z2977 121),Z428,Z428⟩,⟨(R u7 Z1122 7),Z3927,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u100 Z1829 100),Z2469⟩,⟨⟨Z625,Z3255,Z625,Z625⟩,⟨Z1303,Z4006,Z1303,Z1303⟩,(R u7 Z1965 7),Z2615⟩,⟨⟨(R u1 Z800 1),Z3496,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨Z1488,Z4086,Z1488,Z1488⟩,(R Z2167 u105 105),Z2749⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2865,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z1001 u92 92),Z3829,(R Z1001 u92 92),(R Z1001 u92 92)⟩,Z1637,Z2376⟩,⟨⟨Z468,(R u121 Z3038 121),Z468,Z468⟩,⟨Z1158,Z3946,Z1158,Z1158⟩,(R u100 Z1846 100),(R u57 Z2497 57)⟩,⟨⟨(R u70 Z664 70),Z3306,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1362,Z4026,Z1362,Z1362⟩,(R u71 Z2004 71),Z2640⟩,⟨⟨Z845,Z3575,Z845,Z845⟩,⟨Z1516,Z4118,Z1516,Z1516⟩,(R u107 Z2221 107),Z2768⟩⟩,⟨⟨⟨(R u71 Z302 71),Z2897,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1045,Z3878,Z1045,Z1045⟩,(R Z1687 u105 105),(R u107 Z2409 107)⟩,⟨⟨Z521,(R u57 Z3124 57),Z521,Z521⟩,⟨Z1207,Z3967,Z1207,Z1207⟩,Z1884,Z2541⟩,⟨⟨(R u71 Z714 71),Z3328,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R u28 Z1387 28),Z4046,(R u28 Z1387 28),(R u28 Z1387 28)⟩,(R u100 Z2054 100),(R u60 Z2662 60)⟩,⟨⟨Z886,Z3642,Z886,Z886⟩,⟨Z1535,Z4146,Z1535,Z1535⟩,(R u100 Z2264 100),Z2793⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2801,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z896,Z3663,Z896,Z896⟩,⟨Z1549,Z4152,Z1549,Z1549⟩,Z2297⟩,⟨⟨(R u71 Z311 71),Z2902,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1055 u69 69),Z3883,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R Z1716 u36 36),(R u107 Z2414 107)⟩,⟨⟨Z555,(R Z3183 u58 58),Z555,Z555⟩,⟨Z1215,Z3972,Z1215,Z1215⟩,Z1895,(R Z2563 u58 58)⟩,⟨⟨(R u71 Z726 71),Z3341,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R u60 (R u28 Z1394 28) 60),Z4052,(R u60 (R u28 Z1394 28) 60),(R u60 (R u28 Z1394 28) 60)⟩,(R u57 Z2081 57),(R u100 Z2679 100)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2821,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z937,Z3754,Z937,Z937⟩,Z1572,Z2333⟩,⟨⟨(R u1 Z385 1),(R u57 Z2926 57),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u70 Z1095 70),Z3910,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u100 Z1775 100),Z2444⟩,⟨⟨(R Z601 u5 5),(R Z3232 u64 64),(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u121 Z1258 121),Z3993,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u70 Z1940 70),Z2584⟩,⟨⟨Z778,Z3417,Z778,Z778⟩,⟨Z1465,Z4072,Z1465,Z1465⟩,Z2156,Z2729⟩⟩,⟨⟨⟨(R u100 Z187 100),Z2847,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z981,Z3789,Z981,Z981⟩,Z1616,Z2361⟩,⟨⟨Z443,(R u121 Z2982 121),Z443,Z443⟩,⟨(R u7 Z1130 7),Z3932,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u100 Z1834 100),Z2480⟩,⟨⟨(R Z632 u69 69),(R Z3260 u125 125),(R Z632 u69 69),(R Z632 u69 69)⟩,⟨(R Z1317 u92 92),Z4013,(R Z1317 u92 92),(R Z1317 u92 92)⟩,(R u7 Z1977 7),Z2623⟩,⟨⟨(R u1 Z811 1),Z3521,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1497,Z4094,Z1497,Z1497⟩,(R u107 Z2203 107),Z2754⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z2884 u64 64),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1019,Z3837,Z1019,Z1019⟩,(R u1 Z1647 1),Z2381⟩,⟨⟨Z474,(R u60 (R u28 Z3072 28) 60),Z474,Z474⟩,⟨Z1181,Z3951,Z1181,Z1181⟩,(R u100 Z1851 100),(R u57 Z2506 57)⟩,⟨⟨(R u70 Z674 70),(R Z3315 u124 124),(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R Z1371 u92 92),Z4032,(R Z1371 u92 92),(R Z1371 u92 92)⟩,(R Z2033 u36 36),Z2645⟩,⟨⟨Z863,Z3596,Z863,Z863⟩,⟨Z1522,Z4133,Z1522,Z1522⟩,(R u60 Z2239 60),Z2781⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2805,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z907,Z3691,Z907,Z907⟩,⟨Z1555,Z4157,Z1555,Z1555⟩,Z2304⟩,⟨⟨Z315,Z2907,Z315,Z315⟩,⟨(R u6 Z1063 6),Z3897,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1724,(R u107 Z2419 107)⟩,⟨⟨Z566,Z3198,Z566,Z566⟩,⟨(R u57 Z1225 57),Z3978,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1905,Z2568⟩,⟨⟨(R u71 Z732 71),Z3375,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1433,Z4057,Z1433,Z1433⟩,Z2118,Z2686⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2834,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z947,Z3759,Z947,Z947⟩,Z1578,Z2339⟩,⟨⟨(R u65 Z402 65),(R u121 Z2930 121),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1102 70),Z3914,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u107 Z1783 107),(R Z2459 u64 64)⟩,⟨⟨Z610,(R Z3236 u64 64),Z610,Z610⟩,⟨Z1269,Z3999,Z1269,Z1269⟩,(R u70 Z1947 70),Z2588⟩,⟨⟨Z787,Z3446,Z787,Z787⟩,⟨(R Z1476 u125 125),Z4077,(R Z1476 u125 125),(R Z1476 u125 125)⟩,Z2160,Z2736⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2854,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z989,Z3805,Z989,Z989⟩,Z1627,Z2366⟩,⟨⟨Z453,(R u60 (R u57 Z3001 57) 60),Z453,Z453⟩,⟨(R u71 Z1146 71),Z3939,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u100 Z1838 100),Z2485⟩,⟨⟨(R u6 Z642 6),Z3293,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R Z1321 u92 92),Z4017,(R Z1321 u92 92),(R Z1321 u92 92)⟩,(R u71 Z1993 71),Z2627⟩,⟨⟨(R u65 Z828 65),Z3550,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1508,Z4098,Z1508,Z1508⟩,(R u107 Z2214 107),Z2759⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2888,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1032,Z3866,Z1032,Z1032⟩,(R u1 Z1659 1),Z2386⟩,⟨⟨Z506,(R u57 Z3111 57),Z506,Z506⟩,⟨Z1193,Z3957,Z1193,Z1193⟩,Z1869,(R u121 Z2523 121)⟩,⟨⟨Z682,Z3319,Z682,Z682⟩,⟨(R u28 Z1376 28),Z4037,(R u28 Z1376 28),(R u28 Z1376 28)⟩,Z2040,(R u60 Z2649 60)⟩,⟨⟨Z873,Z3613,Z873,Z873⟩,⟨Z1528,Z4138,Z1528,Z1528⟩,(R u107 (R u100 Z2251 100) 107),Z2785⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2811,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z919,Z3708,Z919,Z919⟩,⟨Z1563,Z4163,Z1563,Z1563⟩,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z2911,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1071 6),Z3902,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u100 Z1731 100),Z2424⟩,⟨⟨(R Z576 u92 92),Z3202,(R Z576 u92 92),(R Z576 u92 92)⟩,⟨(R u57 Z1235 57),Z3982,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u6 Z1918 6),Z2574⟩,⟨⟨Z752,Z3382,Z752,Z752⟩,⟨Z1450,Z4062,Z1450,Z1450⟩,Z2128,Z2700⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2838,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z951,Z3775,Z951,Z951⟩,Z1583,Z2346⟩,⟨⟨(R Z417 u105 105),(R u121 Z2938 121),(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u7 Z1113 7),Z3924,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u100 Z1826 100),Z2463⟩,⟨⟨Z618,Z3245,Z618,Z618⟩,⟨(R Z1294 u58 58),Z4003,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1952,Z2592⟩,⟨⟨Z792,Z3488,Z792,Z792⟩,⟨(R Z1480 u125 125),Z4083,(R Z1480 u125 125),(R Z1480 u125 125)⟩,(R Z2164 u105 105),Z2745⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2858,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z998 u92 92),Z3826,(R Z998 u92 92),(R Z998 u92 92)⟩,(R Z1634 u92 92),Z2371⟩,⟨⟨Z460,(R u57 Z3014 57),Z460,Z460⟩,⟨(R u71 Z1153 71),Z3943,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u100 Z1842 100),(R u57 Z2490 57)⟩,⟨⟨(R u6 Z653 6),Z3300,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1348,Z4023,Z1348,Z1348⟩,(R u71 Z2000 71),Z2636⟩,⟨⟨(R u65 Z835 65),Z3566,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1512,Z4115,Z1512,Z1512⟩,(R u107 (R Z2218 u105 105) 107),Z2765⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2893,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1039,Z3875,Z1039,Z1039⟩,(R u65 Z1679 65),Z2398⟩,⟨⟨(R u107 Z513 107),(R u57 Z3118 57),(R u107 Z513 107),(R u107 Z513 107)⟩,⟨Z1200,Z3964,Z1200,Z1200⟩,Z1880,(R u121 Z2531 121)⟩,⟨⟨(R u7 Z700 7),Z3324,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R u60 (R u28 Z1382 28) 60),Z4042,(R u60 (R u28 Z1382 28) 60),(R u60 (R u28 Z1382 28) 60)⟩,(R u100 Z2048 100),(R u60 Z2656 60)⟩,⟨⟨Z880,Z3635,Z880,Z880⟩,⟨Z1532,Z4142,Z1532,Z1532⟩,(R u107 (R u100 Z2258 100) 107),Z2790⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2815,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z929,Z3735,Z929,Z929⟩,Z1567,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u57 Z2922 57),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1086 70),Z3906,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1746,Z2435⟩,⟨⟨Z580,(R Z3207 u125 125),Z580,Z580⟩,⟨(R u121 Z1251 121),Z3986,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u6 Z1924 6),Z2580⟩,⟨⟨Z771,Z3388,Z771,Z771⟩,⟨Z1457,Z4068,Z1457,Z1457⟩,(R Z2142 u58 58),Z2722⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2843,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u28 Z962 28),Z3783,(R u28 Z962 28),(R u28 Z962 28)⟩,Z1587,Z2357⟩,⟨⟨Z431,(R u121 Z2978 121),Z431,Z431⟩,⟨(R u7 Z1124 7),Z3928,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u100 Z1830 100),Z2470⟩,⟨⟨(R Z627 u69 69),Z3256,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1312,Z4007,Z1312,Z1312⟩,(R u7 Z1967 7),Z2616⟩,⟨⟨(R u1 Z802 1),Z3501,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1490,Z4088,Z1490,Z1490⟩,(R Z2168 u105 105),(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2871,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z1002 u92 92),Z3830,(R Z1002 u92 92),(R Z1002 u92 92)⟩,(R Z1638 u92 92),Z2377⟩,⟨⟨Z469,(R u121 (R u107 Z3039 107) 121),Z469,Z469⟩,⟨Z1163,Z3947,Z1163,Z1163⟩,(R u100 Z1847 100),(R u57 Z2499 57)⟩,⟨⟨(R u70 Z667 70),Z3310,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1365,Z4027,Z1365,Z1365⟩,Z2005,Z2641⟩,⟨⟨Z849,Z3579,Z849,Z849⟩,⟨Z1517,Z4119,Z1517,Z1517⟩,(R u107 (R Z2222 u105 105) 107),Z2770⟩⟩,⟨⟨⟨(R u71 Z303 71),Z2898,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1048,Z3879,Z1048,Z1048⟩,Z1693,Z2410⟩,⟨⟨Z527,Z3158,Z527,Z527⟩,⟨Z1210,Z3968,Z1210,Z1210⟩,Z1886,Z2544⟩,⟨⟨(R u71 Z717 71),Z3331,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R u60 (R u28 Z1388 28) 60),Z4047,(R u60 (R u28 Z1388 28) 60),(R u60 (R u28 Z1388 28) 60)⟩,Z2061,(R u60 Z2665 60)⟩,⟨⟨Z889,Z3644,Z889,Z889⟩,⟨Z1538,Z4147,Z1538,Z1538⟩,(R u100 Z2267 100),Z2794⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2437993 ok2437993)
