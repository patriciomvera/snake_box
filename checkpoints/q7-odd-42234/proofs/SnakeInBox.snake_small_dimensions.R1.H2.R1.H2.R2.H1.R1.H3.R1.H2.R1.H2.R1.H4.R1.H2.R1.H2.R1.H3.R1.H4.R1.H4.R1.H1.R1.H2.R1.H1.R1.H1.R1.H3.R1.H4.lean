import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2458747 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 13503516619794991923246) (lf 155653) (lf 155653)) (node (lf 1351717) (lf 3490127) (lf 1351717) (lf 1351717)) (node (lf 11584834534455804051498) (lf 138550679928886) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 6241820693)) (node (node (lf 647215) (lf 2072701) (lf 647215) (lf 647215)) (node (lf 89464347826477860678582280) (lf 3359091) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 96114251527134608856825886) (lf 139653681234026) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 105180088500219139439820828)) (node (node (lf 47832447049751) (lf 3187075) (lf 47832447049751) (lf 47832447049751)) (node (lf 11879702699) (lf 15704342533) (lf 11879702699) (lf 11879702699)) (lf 55530505150531) (lf 1153045214564843680)) (node (node (lf 14832345237) (lf 3424553) (lf 14832345237) (lf 14832345237)) (node (lf 105015777091751) (lf 15301640209) (lf 105015777091751) (lf 105015777091751)) (lf 7315628109) (lf 1908967))) (node (node (node (lf 1597587) (lf 17248936173) (lf 1597587) (lf 1597587)) (node (lf 125906229436579) (lf 3227993) (lf 125906229436579) (lf 125906229436579)) (node (lf 68723570860061) (lf 123158187999296) (lf 68723570860061) (lf 68723570860061)) (lf 5839052823)) (node (node (lf 1187977) (lf 2089087) (lf 1187977) (lf 1187977)) (node (lf 1400875) (lf 3375485) (lf 1400875) (lf 1400875)) (lf 7084410014100092207262) (lf 8265136760400524181660)) (node (node (lf 2214797333) (lf 3227913) (lf 2214797333) (lf 2214797333)) (node (lf 106114751783085) (lf 12080021511) (lf 106114751783085) (lf 106114751783085)) (lf 8412670172895966150788) (lf 59930430971941)) (node (node (lf 10805829783) (lf 3162419) (lf 10805829783) (lf 10805829783)) (node (lf 31339772715033) (lf 105563317338136) (lf 31339772715033) (lf 31339772715033)) (lf 5302214727) (lf 61030211084387))) (node (node (node (lf 581639) (lf 1153052362330144944) (lf 581639) (lf 581639)) (node (lf 56628003266595) (lf 3514795) (lf 56628003266595) (lf 56628003266595)) (node (lf 139100906021037) (lf 14630469718) (lf 139100906021037) (lf 139100906021037)) (lf 1794139)) (node (node (lf 10403111059) (lf 2105473) (lf 10403111059) (lf 10403111059)) (node (lf 3288703019) (lf 3309953) (lf 3288703019) (lf 3288703019)) (lf 141300197744829) (lf 69825364451359)) (node (node (lf 50031738740763) (lf 3178773) (lf 50031738740763) (lf 50031738740763)) (node (lf 3691405331) (lf 15301640199) (lf 3691405331) (lf 3691405331)) (lf 14027382921) (lf 1892455)) (node (node (lf 53330676293661) (lf 3391803) (lf 53330676293661) (lf 53330676293661)) (node (lf 101717107974297) (lf 11274993704) (lf 101717107974297) (lf 101717107974297)) (lf 16040845519) (lf 1941613))) (node (node (node (lf 9887797121271134814212) (lf 140754200363192) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 6715398561535624495238) (lf 3211625) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 35738356244527) (lf 126458870415456) (lf 35738356244527) (lf 35738356244527)) (lf 999920078253801626)) (node (node (lf 117108525670547) (lf 17249067257) (lf 117108525670547) (lf 117108525670547)) (node (lf 15906250925) (lf 12482723845) (lf 15906250925) (lf 15906250925)) (lf 9445602263833815416992) (lf 6510321745)) (node (node (lf 4093878299) (lf 3211553) (lf 4093878299) (lf 4093878299)) (node (lf 11363464596172608667668) (lf 12080021521) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 12175328513094859710530) (lf 127558852591782)) (node (node (lf 8265006124671490523280) (lf 3522881) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 136902151184537) (lf 125356405981236) (lf 136902151184537) (lf 136902151184537)) (lf 5704933443) (lf 16980484325)))) (node (node (node (node (lf 548871) (lf 16040943791) (lf 548871) (lf 548871)) (node (lf 55528894275619) (lf 3227987) (lf 55528894275619) (lf 55528894275619)) (node (lf 11584834533905444192282) (lf 12482953274) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 121510330671253)) (node (node (lf 1695889) (lf 68726792364093) (lf 1695889) (lf 1695889)) (node (lf 97318121824393) (lf 3506547) (lf 97318121824393) (lf 97318121824393)) (lf 140200686117051) (lf 139103322218715)) (node (node (lf 100615582834835) (lf 3260675) (lf 100615582834835) (lf 100615582834835)) (node (lf 11745452199) (lf 16912449541) (lf 11745452199) (lf 11745452199)) (lf 11953940561512599404548) (lf 6778806339)) (node (node (lf 2214846491) (lf 3195179) (lf 2214846491) (lf 2214846491)) (node (lf 104465954168982) (lf 15704342545) (lf 104465954168982) (lf 104465954168982)) (lf 14832738507) (lf 15638257833))) (node (node (node (lf 73733) (lf 16040927441) (lf 73733) (lf 73733)) (node (lf 125906229502117) (lf 3391835) (lf 125906229502117) (lf 125906229502117)) (node (lf 68723839311917) (lf 136352327729216) (lf 68723839311917) (lf 68723839311917)) (lf 12617996332616565440534)) (node (node (lf 1204243) (lf 1720445434923434078) (lf 1204243) (lf 1204243)) (node (lf 10994520702001000833058) (lf 3473789) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 9371810785588483047582) (lf 1826911)) (node (node (lf 101715094462613) (lf 3195149) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953460911) (lf 12482723847) (lf 12953460911) (lf 12953460911)) (lf 56630687948871) (lf 13134550210374361710628)) (node (node (lf 12819095707) (lf 3424565) (lf 12819095707) (lf 12819095707)) (node (lf 35737953542169) (lf 123155503644696) (lf 35737953542169) (lf 35737953542169)) (lf 7449731143) (lf 59930565173291))) (node (node (node (lf 1630343) (lf 1153051262549885104) (lf 1630343) (lf 1630343)) (node (lf 88859811084653856798556166) (lf 3391845) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 139101174472877) (lf 15704342614) (lf 139101174472877) (lf 139101174472877)) (lf 51133398278171)) (node (node (lf 46730922074131) (lf 70927023808609) (lf 46730922074131) (lf 46730922074131)) (node (lf 4094042157) (lf 1089543) (lf 4094042157) (lf 4094042157)) (lf 106115691323553) (lf 123710025195727)) (node (node (lf 87421711769747) (lf 3293461) (lf 87421711769747) (lf 87421711769747)) (node (lf 1482805) (lf 15704342535) (lf 1482805) (lf 1482805)) (lf 114362498449544) (lf 61029808365607)) (node (node (lf 106113677910173) (lf 3522875) (lf 106113677910173) (lf 106113677910173)) (node (lf 136902151184567) (lf 126455112319016) (lf 136902151184567) (lf 136902151184567)) (lf 1513254010252525584) (lf 68726792478797))) (node (node (node (lf 1417373) (lf 140754200363192) (lf 1417373) (lf 1417373)) (node (lf 8486322024707295297670) (lf 3391851) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 35738356211743) (lf 139653010145376) (lf 35738356211743) (lf 35738356211743)) (lf 68725987057755)) (node (node (lf 117110136316053) (lf 17249067201) (lf 117110136316053) (lf 117110136316053)) (node (lf 8707709976289488486564) (lf 14227767301) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 5570601027) (lf 141302345490653)) (node (node (lf 6241394717) (lf 3424547) (lf 6241394717) (lf 6241394717)) (node (lf 103366442524836) (lf 12482723857) (lf 103366442524836) (lf 103366442524836)) (lf 129207314784459) (lf 57731273498665)) (node (node (lf 3422855203) (lf 3178821) (lf 3422855203) (lf 3422855203)) (node (lf 9150449853405433495704) (lf 138550545711156) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 5839151123) (lf 16980484269)))) (node (node (node (node (lf 9518817198302440767492) (lf 17114718415) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528894341157) (lf 3490133) (lf 55528894341157) (lf 55528894341157)) (node (lf 35738222026805) (lf 126456320278586) (lf 35738222026805) (lf 35738222026805)) (lf 14295793812)) (node (node (lf 1433759) (lf 14020102025498287898684) (lf 1433759) (lf 1433759)) (node (lf 101716705222821) (lf 3408249) (lf 101716705222821) (lf 101716705222821)) (lf 140200686117039) (lf 121510733455517)) (node (node (lf 819742003801809030) (lf 3416479) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 16040452263) (lf 139271) (lf 16040452263) (lf 16040452263)) (lf 15369543875) (lf 6913024035)) (node (node (lf 2080595991) (lf 3326251) (lf 2080595991) (lf 2080595991)) (node (lf 1515577) (lf 16912449553) (lf 1515577) (lf 1515577)) (lf 14832738501) (lf 16712016101))) (node (node (node (lf 1122437) (lf 15906709713) (lf 1122437) (lf 1122437)) (node (lf 8412526040113556504708) (lf 3539291) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 95507501207548606221221916) (lf 119860995244116) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 8120967255)) (node (node (lf 5570207763) (lf 1720444884026638398) (lf 5570207763) (lf 5570207763)) (node (lf 102815948431523) (lf 3383707) (lf 102815948431523) (lf 102815948431523)) (lf 35738221944865) (lf 53332690034719)) (node (node (lf 720660063086346376) (lf 3326221) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12953460905) (lf 14227767303) (lf 12953460905) (lf 12953460905)) (lf 13893165251) (lf 128108474179749)) (node (node (lf 14966841503) (lf 3408183) (lf 14966841503) (lf 14966841503)) (node (lf 66524279119897) (lf 136349643374616) (lf 66524279119897) (lf 66524279119897)) (lf 14027448519) (lf 61030076604459))) (node (node (node (lf 6198790635083801870468) (lf 203416228479026) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 127004935774371) (lf 3539301) (lf 127004935774371) (lf 127004935774371)) (node (lf 7084401006900703232156) (lf 123159932829786) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 50033349713947)) (node (node (lf 46732801155093) (lf 70926889590849) (lf 46732801155093) (lf 46732801155093)) (node (lf 7315365933) (lf 10200743941) (lf 7315365933) (lf 7315365933)) (lf 106115557105825) (lf 140202833862815)) (node (node (lf 120409073885339) (lf 3277079) (lf 120409073885339) (lf 120409073885339)) (node (lf 33538661834773) (lf 16912449543) (lf 33538661834773) (lf 33538661834773)) (lf 127557309071496) (lf 13208337187768711561254)) (node (node (lf 123708011454623) (lf 3309885) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115288703145) (lf 139649252048936) (lf 106115288703145) (lf 106115288703145)) (lf 1712335) (lf 13429720636300764741676))) (node (node (node (lf 253969) (lf 2072763) (lf 253969) (lf 253969)) (node (lf 57727112241189) (lf 3178861) (lf 57727112241189) (lf 57727112241189)) (node (lf 34638576148527) (lf 138553766936676) (lf 34638576148527) (lf 34638576148527)) (lf 51133398294557)) (node (node (lf 7822230220957683957892) (lf 17249050817) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4228259887) (lf 14630469637) (lf 4228259887) (lf 4228259887)) (lf 5570650179) (lf 141302345490593)) (node (node (lf 85837127663781805736280084) (lf 3227941) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 846777897163456660) (lf 14227767313) (lf 846777897163456660) (lf 846777897163456660)) (lf 1053962173398212802) (lf 1621353597059760168)) (node (node (lf 6644097059) (lf 3211591) (lf 6644097059) (lf 6644097059)) (node (lf 34638710399019) (lf 116560447045686) (lf 34638710399019) (lf 34638710399019)) (lf 1744981) (lf 1957999)))) (node (node (node (node (lf 1204359) (lf 140203773452495) (lf 1204359) (lf 1204359)) (node (lf 99517145063587) (lf 3473751) (lf 99517145063587) (lf 99517145063587)) (node (lf 33539064504365) (lf 139650460008506) (lf 33539064504365) (lf 33539064504365)) (lf 5839151175)) (node (node (lf 139273) (lf 16980484317) (lf 139273) (lf 139273)) (node (lf 8560081976655523119240) (lf 3506553) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 140200551866551) (lf 139103322218701)) (node (node (lf 1677910037) (lf 3547567) (lf 1677910037) (lf 1677910037)) (node (lf 35737416622121) (lf 10200743943) (lf 35737416622121) (lf 35737416622121)) (lf 14295867589) (lf 1876069)) (node (node (lf 6375596055) (lf 3244337) (lf 6375596055) (lf 6375596055)) (node (lf 66524279136309) (lf 92369177608216) (lf 66524279136309) (lf 66524279136309)) (lf 1695823) (lf 16712016041))) (node (node (node (lf 1105927) (lf 17248886993) (lf 1105927) (lf 1105927)) (node (lf 56627600613411) (lf 3318163) (lf 56627600613411) (lf 56627600613411)) (node (lf 106115557187741) (lf 128657088397396) (lf 106115557187741) (lf 106115557187741)) (lf 6510256153)) (node (node (lf 5570256915) (lf 17114718431) (lf 5570256915) (lf 5570256915)) (node (lf 1053944579064430763) (lf 3506559) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 96718788228421268019740704) (lf 52232909938767)) (node (node (lf 828750302635262088) (lf 3260687) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 3557187619) (lf 14630469639) (lf 3557187619) (lf 3557187619)) (lf 1035941177349128326) (lf 1062977070777794724)) (node (node (lf 53328528793625) (lf 3522871) (lf 53328528793625) (lf 53328528793625)) (node (lf 66524279021593) (lf 100066832859176) (lf 66524279021593) (lf 66524279021593)) (lf 14966972619) (lf 13355938164705535279146))) (node (node (node (lf 237573) (lf 8658034745) (lf 237573) (lf 237573)) (node (lf 100617059360931) (lf 3457383) (lf 100617059360931) (lf 100617059360931)) (node (lf 9298010295745849426076) (lf 136354072559706) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 12765561280206010400794)) (node (node (lf 86321931657363) (lf 14167680482238152835136) (lf 86321931657363) (lf 86321931657363)) (node (lf 12684992683) (lf 12080021509) (lf 12684992683) (lf 12684992683)) (lf 9445602264933595545776) (lf 1843297)) (node (node (lf 981871590655615122) (lf 3277083) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11363464596172608782372) (lf 10200743953) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 58829174300739) (lf 131407143297191)) (node (node (lf 123708011454617) (lf 3350935) (lf 123708011454617) (lf 123708011454617)) (node (lf 136901614280873) (lf 116560312827956) (lf 136901614280873) (lf 136901614280873)) (lf 15101206733) (lf 16980484331))) (node (node (node (lf 385031) (lf 1925339) (lf 385031) (lf 385031)) (node (lf 89462576903014139050622984) (lf 3285391) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 69823216705567) (lf 138553901154406) (lf 69823216705567) (lf 69823216705567)) (lf 68725987057741)) (node (node (lf 30238650343447) (lf 141303956119745) (lf 30238650343447) (lf 30238650343447)) (node (lf 7449468971) (lf 15301640197) (lf 7449468971) (lf 7449468971)) (lf 13624713411) (lf 1153045214564942032)) (node (node (lf 10805813397) (lf 3227943) (lf 10805813397) (lf 10805813397)) (node (lf 11437260579666835947542) (lf 14630469649) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 6241755211) (lf 136904835916005)) (node (node (lf 11208532131) (lf 3195211) (lf 11208532131) (lf 11208532131)) (node (lf 33539064422427) (lf 125356540198966) (lf 33539064422427) (lf 33539064422427)) (lf 51132995625029) (lf 69826438324303))))) (node (node (node (node (node (lf 548869) (lf 16040943847) (lf 548869) (lf 548869)) (node (lf 29139809902627) (lf 3178833) (lf 29139809902627) (lf 29139809902627)) (node (lf 11584834534455804051482) (lf 139650191573046) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 5704818709)) (node (node (lf 9961593105864873607174) (lf 70926889492573) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 89464347826477860678565896) (lf 3391859) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 106115691405495) (lf 138555109113976) (lf 106115691405495) (lf 106115691405495)) (lf 105181121531399715324264476)) (node (node (lf 84022336846697872777953286) (lf 3195139) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11879702695) (lf 15704563818) (lf 11879702695) (lf 11879702695)) (lf 55531042021443) (lf 1153045214430625952)) (node (node (lf 14832607389) (lf 3457321) (lf 14832607389) (lf 14832607389)) (node (lf 101717107859607) (lf 15302008932) (lf 101717107859607) (lf 101717107859607)) (lf 100344827939109294114947140) (lf 15638257833))) (node (node (node (lf 1597603) (lf 16040960209) (lf 1597603) (lf 1597603)) (node (lf 99517413531813) (lf 3277145) (lf 99517413531813) (lf 99517413531813)) (node (lf 35738221977645) (lf 125357211287616) (lf 35738221977645) (lf 35738221977645)) (lf 52232641470535)) (node (node (lf 1319057) (lf 70927023726655) (lf 1319057) (lf 1319057)) (node (lf 58827831877675) (lf 3391869) (lf 58827831877675) (lf 58827831877675)) (lf 9371810785588751548590) (lf 9298167940976811278492)) (node (node (lf 1677893641) (lf 3260681) (lf 1677893641) (lf 1677893641)) (node (lf 11879702701) (lf 12080701492) (lf 11879702701) (lf 11879702701)) (lf 1630279) (lf 59930162274341)) (node (node (lf 12819112095) (lf 3195187) (lf 12819112095) (lf 12819112095)) (node (lf 66524279136297) (lf 116558433779736) (lf 66524279136297) (lf 66524279136297)) (lf 6375989323) (lf 61030211084363))) (node (node (node (lf 1122439) (lf 1071986469257216176) (lf 1122439) (lf 1122439)) (node (lf 56628540137507) (lf 3195235) (lf 56628540137507) (lf 56628540137507)) (node (lf 106115557138605) (lf 15033172054) (lf 106115557138605) (lf 106115557138605)) (lf 52233044189259)) (node (node (lf 84672462880915) (lf 70927023841401) (lf 84672462880915) (lf 84672462880915)) (node (lf 3020251173) (lf 3342721) (lf 3020251173) (lf 3020251173)) (lf 106115691389105) (lf 69825364418639)) (node (node (lf 50031738707987) (lf 3195157) (lf 50031738707987) (lf 50031738707987)) (node (lf 3959840803) (lf 15301927012) (lf 3959840803) (lf 3959840803)) (lf 15638077637) (lf 61029942616163)) (node (node (lf 53330676293657) (lf 3440955) (lf 53330676293657) (lf 53330676293657)) (node (lf 136901614297269) (lf 119858042454056) (lf 136901614297269) (lf 136901614297269)) (lf 8781650092566125297862) (lf 68726792478821))) (node (node (node (lf 1286289) (lf 17181909176) (lf 1286289) (lf 1286289)) (node (lf 8486285992611741450374) (lf 3228009) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 35738356244511) (lf 128657893703776) (lf 35738356244511) (lf 35738356244511)) (lf 1810525)) (node (node (lf 117110136283283) (lf 141304358969569) (lf 117110136283283) (lf 117110136283283)) (node (lf 12684992677) (lf 12483338298) (lf 12684992677) (lf 12684992677)) (lf 1597507) (lf 6510321697)) (node (node (lf 6241361947) (lf 3277089) (lf 6241361947) (lf 6241361947)) (node (lf 103916265447589) (lf 12080783412) (lf 103916265447589) (lf 103916265447589)) (lf 12175328519692063703115) (lf 130857387475110)) (node (node (lf 1335331) (lf 3547567) (lf 1335331) (lf 1335331)) (node (lf 136901614182553) (lf 126455917625396) (lf 136901614182553) (lf 136901614182553)) (lf 5704933395) (lf 15906676941)))) (node (node (node (node (lf 286739) (lf 17114718439) (lf 286739) (lf 286739)) (node (lf 29140078370853) (lf 3391829) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819341499) (lf 119859250413626) (lf 12819341499) (lf 12819341499)) (lf 14765695172)) (node (node (lf 1302663) (lf 1711438235534458972) (lf 1302663) (lf 1302663)) (node (lf 128104984289447) (lf 3539315) (lf 128104984289447) (lf 128104984289447)) (lf 106115691372719) (lf 123709890977949)) (node (node (lf 100615985504407) (lf 3293443) (lf 100615985504407) (lf 100615985504407)) (node (lf 12819226795) (lf 16912523388) (lf 12819226795) (lf 12819226795)) (lf 11953940565910645915652) (lf 6778806307)) (node (node (lf 2214846487) (lf 3244331) (lf 2214846487) (lf 2214846487)) (node (lf 101167352037526) (lf 15704662122) (lf 101167352037526) (lf 101167352037526)) (lf 14027432133) (lf 16712016101))) (node (node (node (lf 172037) (lf 17248936145) (lf 172037) (lf 172037)) (node (lf 6641602578041397330052) (lf 3440987) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 68723839311901) (lf 138551351017536) (lf 68723839311901) (lf 68723839311901)) (lf 6510272597)) (node (node (lf 1543675923) (lf 1720445434923434046) (lf 1543675923) (lf 1543675923)) (node (lf 10994736874783114616866) (lf 3506557) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 9371806279240076607646) (lf 53332690034775)) (node (node (lf 101715631349911) (lf 3244301) (lf 101715631349911) (lf 101715631349911)) (node (lf 106114751766697) (lf 12483354682) (lf 106114751766697) (lf 106114751766697)) (lf 12027664488512300269574) (lf 13134568224772871192612)) (node (node (lf 14966579355) (lf 3473717) (lf 14966579355) (lf 14966579355)) (node (lf 66524816023605) (lf 125354526933016) (lf 66524816023605) (lf 66524816023605)) (lf 7449862223) (lf 59930564976683))) (node (node (node (lf 1122313) (lf 811091) (lf 1122313) (lf 1122313)) (node (lf 88859811120685952352403462) (lf 3424613) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 139101174472861) (lf 16643981398) (lf 139101174472861) (lf 139101174472861)) (lf 51133398212635)) (node (node (lf 29139004465171) (lf 70927023808577) (lf 29139004465171) (lf 29139004465171)) (node (lf 7315267629) (lf 139269) (lf 7315267629) (lf 7315267629)) (lf 141300197744817) (lf 140202833862875)) (node (node (lf 120407194837147) (lf 3162391) (lf 120407194837147) (lf 120407194837147)) (node (lf 33538930286643) (lf 15704580202) (lf 33538930286643) (lf 33538930286643)) (lf 1044949476048404616) (lf 61029808136231)) (node (node (lf 123705863954589) (lf 3178813) (lf 123705863954589) (lf 123705863954589)) (node (lf 101717107875993) (lf 128654135607336) (lf 101717107875993) (lf 101717107875993)) (lf 14027448525) (lf 68726792478765))) (node (node (node (lf 1679517) (lf 2089213) (lf 1679517) (lf 1679517)) (node (lf 1384489) (lf 3441003) (lf 1384489) (lf 1384489)) (node (lf 69823350956087) (lf 126459138850916) (lf 69823350956087) (lf 69823350956087)) (lf 53332555816989)) (node (node (lf 117110136348821) (lf 141304358772929) (lf 117110136348821) (lf 117110136348821)) (node (lf 1433647) (lf 14228168788) (lf 1433647) (lf 1433647)) (lf 5033746499) (lf 123710025212065)) (node (node (lf 4093878293) (lf 3457315) (lf 4093878293) (lf 4093878293)) (node (lf 103366442524820) (lf 12483436602) (lf 103366442524820) (lf 103366442524820)) (lf 981897982156300482) (lf 66527500754985)) (node (node (lf 6644080675) (lf 3195205) (lf 6644080675) (lf 6644080675)) (node (lf 9150449853405299277976) (lf 139650057355316) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 6107586627) (lf 139104127590605)))) (node (node (node (node (lf 1204357) (lf 17114718383) (lf 1204357) (lf 1204357)) (node (lf 88253503491431971867082756) (lf 3359063) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 35738222026797) (lf 128655343566906) (lf 35738222026797) (lf 35738222026797)) (lf 120960574849172)) (node (node (lf 1695903) (lf 1711436585126035516) (lf 1695903) (lf 1695903)) (node (lf 101716705222793) (lf 3424633) (lf 101716705222793) (lf 101716705222793)) (lf 140200686117023) (lf 123709890928845)) (node (node (lf 819742003734659206) (lf 3449251) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 16040583343) (lf 1187847) (lf 16040583343) (lf 16040583343)) (lf 117111747289283) (lf 7181459523)) (node (node (lf 4228112411) (lf 3457325) (lf 4228112411) (lf 4228112411)) (node (lf 35737953558581) (lf 16912621692) (lf 35737953558581) (lf 35737953558581)) (lf 15906480325) (lf 136904835899561))) (node (node (node (lf 1220741) (lf 17248919761) (lf 1220741) (lf 1220741)) (node (lf 8412526040113757855876) (lf 3277149) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 95509714830349899919622172) (lf 123159530176596) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 6510272537)) (node (node (lf 1812127763) (lf 17249067199) (lf 1812127763) (lf 1812127763)) (node (lf 129204227498147) (lf 3408255) (lf 129204227498147) (lf 129204227498147)) (lf 96718788228421268288241712) (lf 69825498701911)) (node (node (lf 828750302635278484) (lf 3162383) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 7084346957107568115856) (lf 14228185172) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 15503777987) (lf 130307497435301)) (node (node (lf 8191210140627843104918) (lf 3424567) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 35737953443865) (lf 138548666662936) (lf 35737953443865) (lf 35737953443865)) (lf 14966989007) (lf 58830516477995))) (node (node (node (lf 237585) (lf 2039929) (lf 237585) (lf 237585)) (node (lf 100617059377319) (lf 3359079) (lf 100617059377319) (lf 100617059377319)) (node (lf 9298023808194401697964) (lf 125358956118106) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 12765570287955625001034)) (node (node (lf 46732801187861) (lf 70926889394241) (lf 46732801187861) (lf 46732801187861)) (node (lf 90673421238059478307651620) (lf 10201636888) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 141300197728433) (lf 1008928926708908190)) (node (node (lf 102815008776339) (lf 3162395) (lf 102815008776339) (lf 102815008776339)) (node (lf 29140480991253) (lf 16912539772) (lf 29140480991253) (lf 29140480991253)) (lf 1663051) (lf 13208364209916567142438)) (node (node (lf 106113677893785) (lf 3244351) (lf 106113677893785) (lf 106113677893785)) (node (lf 106115288703129) (lf 100067638165556) (lf 106115288703129) (lf 106115288703129)) (lf 15101206735) (lf 13429788191944845393964))) (node (node (node (lf 385041) (lf 2089195) (lf 385041) (lf 385041)) (node (lf 57727649128487) (lf 3309933) (lf 57727649128487) (lf 57727649128487)) (node (lf 34638576148511) (lf 139653278580836) (lf 34638576148511) (lf 34638576148511)) (lf 68725718605901)) (node (node (lf 7822230220957885309060) (lf 141304224555201) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 7449485359) (lf 14630821978) (lf 7449485359) (lf 7449485359)) (lf 6644392003) (lf 141302345474257)) (node (node (lf 10805813403) (lf 3309861) (lf 10805813403) (lf 10805813403)) (node (lf 1499191) (lf 14228267092) (lf 1499191) (lf 1499191)) (lf 1679437) (lf 1621361843598311464)) (node (node (lf 3422904355) (lf 3227975) (lf 3422904355) (lf 3422904355)) (node (lf 34638710399003) (lf 12214517814) (lf 34638710399003) (lf 34638710399003)) (lf 6241820755) (lf 69826438324327)))) (node (node (node (node (lf 1335431) (lf 140203773452463) (lf 1335431) (lf 1335431)) (node (lf 125905424130211) (lf 3490135) (lf 125905424130211) (lf 125905424130211)) (node (lf 33539064504349) (lf 116561118134336) (lf 33539064504349) (lf 33539064504349)) (lf 5839151127)) (node (node (lf 270353) (lf 16980484285) (lf 270353) (lf 270353)) (node (lf 8560118005452542083208) (lf 3539321) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 140200551866543) (lf 139103322218653)) (node (node (lf 18143619768329) (lf 3383707) (lf 18143619768329) (lf 18143619768329)) (node (lf 35737416605737) (lf 10201653272) (lf 35737416605737) (lf 35737416605737)) (lf 15369609413) (lf 59930430972003)) (node (node (lf 6375858207) (lf 3260721) (lf 6375858207) (lf 6375858207)) (node (lf 35737953558569) (lf 98966247473176) (lf 35737953558569) (lf 35737953558569)) (lf 5436465227) (lf 1908905))) (node (node (node (lf 73735) (lf 17248886961) (lf 73735) (lf 73735)) (node (lf 30239724216359) (lf 3342687) (lf 30239724216359) (lf 30239724216359)) (node (lf 139101174472891) (lf 136353669906516) (lf 139101174472891) (lf 139101174472891)) (lf 8120868889)) (node (node (lf 82814444134824463330082835) (lf 17114587327) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1053944578930204834) (lf 3539327) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 96718788228420168508112928) (lf 69825364451415)) (node (node (lf 1269787) (lf 3293455) (lf 1269787) (lf 1269787)) (node (lf 3557187603) (lf 14630838362) (lf 3557187603) (lf 3557187603)) (lf 14027382981) (lf 127558718357668)) (node (node (lf 53330676293663) (lf 3211577) (lf 53330676293663) (lf 53330676293663)) (node (lf 94300641436780481776779288) (lf 102265856147496) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (lf 16040714443) (lf 13355929156955920744490))) (node (node (node (lf 368669) (lf 8121032761) (lf 368669) (lf 368669)) (node (lf 127005338427555) (lf 3506535) (lf 127005338427555) (lf 127005338427555)) (node (lf 9298023808193998979228) (lf 138553095848026) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 12765570287405265141786)) (node (node (lf 99516071190675) (lf 14167680481138641207360) (lf 99516071190675) (lf 99516071190675)) (node (lf 15906218155) (lf 12080685108) (lf 15906218155) (lf 15906218155)) (lf 9445602264933595545760) (lf 6510338141)) (node (node (lf 1286173) (lf 3522845) (lf 1286173) (lf 1286173)) (node (lf 11363464596172608782356) (lf 10201735192) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 58829979639883) (lf 130857454854342)) (node (node (lf 7084274890716363292816) (lf 3375425) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 136901614280857) (lf 12080300084) (lf 136901614280857) (lf 136901614280857)) (lf 1843409) (lf 15906726093))) (node (node (node (lf 647175) (lf 1925307) (lf 647175) (lf 647175)) (node (lf 89464347826477860678582308) (lf 3309935) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 69823216672815) (lf 139653412798566) (lf 69823216672815) (lf 69823216672815)) (lf 68725987057693)) (node (node (lf 47830836387863) (lf 17248821441) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228243495) (lf 15301910628) (lf 4228243495) (lf 4228243495)) (lf 13624729795) (lf 1013431976714698912)) (node (node (lf 12684894365) (lf 3309863) (lf 12684894365) (lf 12684894365)) (node (lf 11437233557518980268054) (lf 14630920282) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 7315497035) (lf 15638257893)) (node (node (lf 11476967587) (lf 3293515) (lf 11476967587) (lf 11476967587)) (node (lf 34638576115755) (lf 126456051843126) (lf 34638576115755) (lf 34638576115755)) (lf 51132995624981) (lf 69826438324271))))) (node (node (node (node (node (lf 155655) (lf 17114718443) (lf 155655) (lf 155655)) (node (lf 55528088969251) (lf 3211601) (lf 55528088969251) (lf 55528088969251)) (node (lf 11584834534455803985946) (lf 105565599039546) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 51132995510293)) (node (node (lf 1302673) (lf 70926889492541) (lf 1302673) (lf 1302673)) (node (lf 101716168335525) (lf 3424627) (lf 101716168335525) (lf 101716168335525)) (node (lf 106115691405487) (lf 139654620758136) (lf 106115691405487) (lf 106115691405487)) (lf 123709890978005)) (node (node (lf 84023517438318590189256710) (lf 3219847) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12819243183) (lf 16643981317) (lf 12819243183) (lf 12819243183)) (lf 55531042086981) (lf 6913040483)) (node (node (lf 8117414157133615939732) (lf 3522857) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 105015642742935) (lf 15435874321) (lf 105015642742935) (lf 105015642742935)) (lf 14027432139) (lf 16712016103))) (node (node (node (lf 873787397950718084) (lf 16040960177) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125905692598437) (lf 3342681) (lf 125905692598437) (lf 125905692598437)) (node (lf 35738221977629) (lf 126456722931776) (lf 35738221977629) (lf 35738221977629)) (lf 52232641470487)) (node (node (lf 1450129) (lf 70927023595583) (lf 1450129) (lf 1450129)) (node (lf 58827831894059) (lf 3416479) (lf 58827831894059) (lf 58827831894059)) (lf 9371810785588751548574) (lf 9298154428528259072156)) (node (node (lf 3825410069) (lf 3293449) (lf 3825410069) (lf 3825410069)) (node (lf 106114751783081) (lf 12214255623) (lf 106114751783081) (lf 106114751783081)) (lf 56630151012419) (lf 13134568226422340206660)) (node (node (lf 14966595743) (lf 3375413) (lf 14966595743) (lf 14966595743)) (node (lf 66524279136281) (lf 10201251864) (lf 66524279136281) (lf 66524279136281)) (lf 7449731147) (lf 61030211084331))) (node (node (node (lf 1237127) (lf 1153052362329948336) (lf 1237127) (lf 1237127)) (node (lf 56628540203047) (lf 3309923) (lf 56628540203047) (lf 56628540203047)) (node (lf 106115557138589) (lf 15301640278) (lf 106115557138589) (lf 106115557138589)) (lf 52233044189211)) (node (node (lf 1220629) (lf 70927023841377) (lf 1220629) (lf 1220629)) (node (lf 7315234859) (lf 57349) (lf 7315234859) (lf 7315234859)) (lf 106115691389089) (lf 69825364418591)) (node (node (lf 10404224882845128286226) (lf 3227925) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 3959840787) (lf 15435874311) (lf 3959840787) (lf 3959840787)) (lf 15637979273) (lf 57731273482279)) (node (node (lf 87045020344130017658339344) (lf 3473723) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 106115288719529) (lf 123156577386536) (lf 106115288719529) (lf 106115288719529)) (lf 1712209) (lf 59930565189709))) (node (node (node (lf 1417361) (lf 16712007864) (lf 1417361) (lf 1417361)) (node (lf 8486322021408760414342) (lf 3309929) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 69823350956091) (lf 136354475212896) (lf 69823350956091) (lf 69823350956091)) (lf 53332555817045)) (node (node (lf 99516339658901) (lf 141304358969537) (lf 99516339658901) (lf 99516339658901)) (node (lf 15906218149) (lf 12885426181) (lf 15906218149) (lf 15906218149)) (lf 4765294659) (lf 106390194929471084095471648)) (node (node (lf 2214830101) (lf 3359011) (lf 2214830101) (lf 2214830101)) (node (lf 103916265447573) (lf 12214255633) (lf 103916265447573) (lf 103916265447573)) (lf 120410416455883) (lf 1908841)) (node (node (lf 2617548835) (lf 3391811) (lf 2617548835) (lf 2617548835)) (node (lf 7084382990303170461848) (lf 128654940913716) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 6107619411) (lf 15906676909)))) (node (node (node (node (lf 548883) (lf 16040911055) (lf 548883) (lf 548883)) (node (lf 55528357437477) (lf 3424597) (lf 55528357437477) (lf 55528357437477)) (node (lf 855787295844155546) (lf 123157785346106) (lf 855787295844155546) (lf 855787295844155546)) (lf 120960574849172)) (node (node (lf 1433735) (lf 1711438235534458940) (lf 1433735) (lf 1433735)) (node (lf 101716168335497) (lf 3252619) (lf 101716168335497) (lf 101716168335497)) (lf 106115691372703) (lf 121510733455565)) (node (node (lf 100615985488019) (lf 3326211) (lf 100615985488019) (lf 100615985488019)) (node (lf 16040452267) (lf 17046683653) (lf 16040452267) (lf 16040452267)) (lf 13758931139) (lf 7181492323)) (node (node (lf 4228128799) (lf 3260715) (lf 4228128799) (lf 4228128799)) (node (lf 855785096552431766) (lf 16643981329) (lf 855785096552431766) (lf 855785096552431766)) (lf 14832771277) (lf 1908965))) (node (node (node (lf 303109) (lf 17248936113) (lf 303109) (lf 303109)) (node (lf 8412490009117514285188) (lf 3473755) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 68723570810925) (lf 139650862661696) (lf 68723570810925) (lf 68723570810925)) (lf 8120885333)) (node (node (lf 1812111379) (lf 1720445434923302974) (lf 1812111379) (lf 1812111379)) (node (lf 10994736881380318609451) (lf 3539325) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 1581121) (lf 53332690034767)) (node (node (lf 101715094446217) (lf 3260685) (lf 101715094446217) (lf 101715094446217)) (node (lf 11879686313) (lf 12885426183) (lf 11879686313) (lf 11879686313)) (lf 12027736546106338197510) (lf 13134568226422339960868)) (node (node (lf 12819095703) (lf 3522869) (lf 12819095703) (lf 12819095703)) (node (lf 31339638497305) (lf 126454038577176) (lf 31339638497305) (lf 31339638497305)) (lf 100949364644900102929465414) (lf 61030076801099))) (node (node (node (lf 9739988966106397196292) (lf 811059) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 96218610196643) (lf 3457381) (lf 96218610196643) (lf 96218610196643)) (node (lf 139100905971885) (lf 16912449622) (lf 139100905971885) (lf 139100905971885)) (lf 52232909905995)) (node (node (lf 46732801122323) (lf 70927023611969) (lf 46732801122323) (lf 46732801122323)) (node (lf 4094009381) (lf 1089553) (lf 4094009381) (lf 4094009381)) (lf 141300197744801) (lf 123710025195679)) (node (node (lf 102814874558611) (lf 3211543) (lf 102814874558611) (lf 102814874558611)) (node (lf 31339638579237) (lf 16643981319) (lf 31339638579237) (lf 31339638579237)) (lf 127556637982856) (lf 13208364209916567371846)) (node (node (lf 106113677910169) (lf 3195197) (lf 106113677910169) (lf 106113677910169)) (node (lf 136901614297257) (lf 136350717116456) (lf 136901614297257) (lf 136901614297257)) (lf 14027448525) (lf 68726792429645))) (node (node (node (lf 1679533) (lf 2072811) (lf 1679533) (lf 1679533)) (node (lf 26940786663461) (lf 3457387) (lf 26940786663461) (lf 26940786663461)) (node (lf 69823350956079) (lf 128658162139236) (lf 69823350956079) (lf 69823350956079)) (lf 51133398294605)) (node (node (lf 6641530511650192507012) (lf 17249050873) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3288719403) (lf 704517) (lf 3288719403) (lf 3288719403)) (lf 5570617411) (lf 141302345490641)) (node (node (lf 6241361941) (lf 3178789) (lf 6241361941) (lf 6241361941)) (node (lf 101167217803412) (lf 12885426193) (lf 101167217803412) (lf 101167217803412)) (lf 1053955576194228418) (lf 66527500738601)) (node (node (lf 2886000675) (lf 3227973) (lf 2886000675) (lf 2886000675)) (node (lf 1531963) (lf 102266795671606) (lf 1531963) (lf 1531963)) (lf 6107586579) (lf 139104127590573)))) (node (node (node (node (lf 1335429) (lf 140203773485287) (lf 1335429) (lf 1335429)) (node (lf 88255274378863047984037892) (lf 3408215) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 35738222026781) (lf 136351925076026) (lf 35738222026781) (lf 35738222026781)) (lf 120960574849172)) (node (node (lf 1695919) (lf 14020102025498287898684) (lf 1695919) (lf 1695919)) (node (lf 6789194545579406164104) (lf 3449251) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 105015911309487) (lf 139103322218709)) (node (node (lf 1253401) (lf 3482023) (lf 1253401) (lf 1253401)) (node (lf 8781505959783715651750) (lf 1105937) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 125907840311491) (lf 7181459491)) (node (node (lf 6375596059) (lf 3178801) (lf 6375596059) (lf 6375596059)) (node (lf 31339772813353) (lf 17046683665) (lf 31339772813353) (lf 31339772813353)) (lf 15906611405) (lf 15638241449))) (node (node (node (lf 1351813) (lf 17248919729) (lf 1351813) (lf 1351813)) (node (lf 1368103) (lf 3342685) (lf 1368103) (lf 1368103)) (node (lf 106115557187765) (lf 125358553464916) (lf 106115557187765) (lf 106115557187765)) (lf 8120885273)) (node (node (lf 3422740499) (lf 141304358887647) (lf 3422740499) (lf 3422740499)) (node (lf 837765199746654370) (lf 3441023) (lf 837765199746654370) (lf 837765199746654370)) (lf 96718788228421268288241696) (lf 69825498701903)) (node (node (lf 828746454143238280) (lf 3211535) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 3691421747) (lf 704519) (lf 3691421747) (lf 3691421747)) (lf 15503843527) (lf 129757943210180)) (node (node (lf 1318945) (lf 3473719) (lf 1318945) (lf 1318945)) (node (lf 66524816023593) (lf 139648178307096) (lf 66524816023593) (lf 66524816023593)) (lf 16040730831) (lf 13355938164705535475786))) (node (node (node (lf 368657) (lf 8658034793) (lf 368657) (lf 368657)) (node (lf 127005338443943) (lf 3408231) (lf 127005338443943) (lf 127005338443943)) (node (lf 9298023808194401697948) (lf 126458467762266) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 12765570287955625000986)) (node (node (lf 83417800140907063963435012) (lf 70926620958785) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11879686315) (lf 11274616837) (lf 11879686315) (lf 11879686315)) (lf 106115288670369) (lf 1144037465621381278)) (node (node (lf 120407194820755) (lf 3195163) (lf 120407194820755) (lf 120407194820755)) (node (lf 33538930286629) (lf 17046683655) (lf 33538930286629) (lf 33538930286629)) (lf 58829040083011) (lf 13208364209366475784230)) (node (node (lf 123705863938201) (lf 3277119) (lf 123705863938201) (lf 123705863938201)) (node (lf 136902151184565) (lf 102266661453876) (lf 136902151184565) (lf 136902151184565)) (lf 15101206733) (lf 13429788191944442740780))) (node (node (node (lf 647185) (lf 2089179) (lf 647185) (lf 647185)) (node (lf 57728185999399) (lf 3342701) (lf 57728185999399) (lf 57728185999399)) (node (lf 69823216705591) (lf 128658296356966) (lf 69823216705591) (lf 69823216705591)) (lf 68725718605853)) (node (node (lf 1237015) (lf 17249018081) (lf 1237015) (lf 1237015)) (node (lf 3154468903) (lf 15033171973) (lf 3154468903) (lf 3154468903)) (lf 97322144410151951708749891) (lf 123709890896033)) (node (node (lf 10537361557) (lf 3162407) (lf 10537361557) (lf 10537361557)) (node (lf 30239992635415) (lf 704529) (lf 30239992635415) (lf 30239992635415)) (lf 5436448843) (lf 1621361843598295080)) (node (node (lf 6644129827) (lf 3342663) (lf 6644129827) (lf 6644129827)) (node (lf 33539064487979) (lf 119858981978166) (lf 33539064487979) (lf 33539064487979)) (lf 5704933445) (lf 61030076833871)))) (node (node (node (node (lf 1597575) (lf 9372022478413690945710) (lf 1597575) (lf 1597575)) (node (lf 99517413499043) (lf 3539287) (lf 99517413499043) (lf 99517413499043)) (node (lf 68723570860085) (lf 12885606464) (lf 68723570860085) (lf 68723570860085)) (lf 6376054855)) (node (node (lf 401425) (lf 16980353213) (lf 401425) (lf 401425)) (node (lf 8560118009301034123400) (lf 3187075) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 140200551833775) (lf 139103053717709)) (node (node (lf 1677910025) (lf 3178761) (lf 1677910025) (lf 1677910025)) (node (lf 11215841098488869093392) (lf 11274616839) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 15369674949) (lf 57731139264549)) (node (node (lf 86441664369572614550798358) (lf 3309873) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 35737953558553) (lf 100065759117336) (lf 35737953558553) (lf 35737953558553)) (lf 6376005711) (lf 16712016041))) (node (node (node (lf 188423) (lf 15638077617) (lf 188423) (lf 188423)) (node (lf 56628003282983) (lf 3408225) (lf 56628003282983) (lf 56628003282983)) (node (lf 103916399665325) (lf 138552693194836) (lf 103916399665325) (lf 103916399665325)) (lf 8120967193)) (node (node (lf 10134659219) (lf 140203773386943) (lf 10134659219) (lf 10134659219)) (node (lf 1053944579064422562) (lf 3178881) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 106115691421873) (lf 52232909938719)) (node (node (lf 50029725442067) (lf 3326223) (lf 50029725442067) (lf 50029725442067)) (node (lf 3959873587) (lf 15033171975) (lf 3959873587) (lf 3959873587)) (lf 15637995717) (lf 129757741613220)) (node (node (lf 35736342732825) (lf 3277113) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115288719541) (lf 105564391079976) (lf 106115288719541) (lf 106115288719541)) (lf 14966972615) (lf 13355938164155175485482))) (node (node (node (lf 630813) (lf 1693423836756508728) (lf 630813) (lf 630813)) (node (lf 127005875298467) (lf 3539303) (lf 127005875298467) (lf 127005875298467)) (node (lf 1564735) (lf 139652607492186) (lf 1564735) (lf 1564735)) (lf 14967087323)) (node (node (lf 117108257235091) (lf 141304359002361) (lf 117108257235091) (lf 117108257235091)) (node (lf 11879686309) (lf 12214255621) (lf 11879686309) (lf 11879686309)) (lf 9445602264933595480224) (lf 6510338129)) (node (node (lf 2214830107) (lf 3522847) (lf 2214830107) (lf 2214830107)) (node (lf 11363446580124630417428) (lf 11274616849) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 58829979607107) (lf 130857454854310)) (node (node (lf 8264866511433774596240) (lf 3408193) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 106115288604825) (lf 119858847760436) (lf 106115288604825) (lf 106115288604825)) (lf 5839167571) (lf 15906726061))) (node (node (node (lf 385055) (lf 1794235) (lf 385055) (lf 385055)) (node (lf 89464347790445215167578120) (lf 3342703) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 69823216672799) (lf 136355146301546) (lf 69823216672799) (lf 69823216672799)) (lf 68725718556749)) (node (node (lf 47832447000599) (lf 9482770506747171569856) (lf 47832447000599) (lf 47832447000599)) (node (lf 7449468967) (lf 15435874309) (lf 7449468967) (lf 7449468967)) (lf 111063963566275) (lf 1153045214564941984)) (node (node (lf 14832378013) (lf 3375401) (lf 14832378013) (lf 14832378013)) (node (lf 11437260579666835849238) (lf 15033171985) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 6241755205) (lf 128108608659625)) (node (node (lf 11476983971) (lf 3342667) (lf 11476983971) (lf 11476983971)) (node (lf 34638576115739) (lf 128655075131446) (lf 34638576115739) (lf 34638576115739)) (lf 46734814781461) (lf 69826438291535))))) (node (node (node (node (node (lf 286727) (lf 16040943823) (lf 286727) (lf 286727)) (node (lf 29140078338083) (lf 3342673) (lf 29140078338083) (lf 29140078338083)) (node (lf 11584825526706189451290) (lf 116560715481146) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 12544200348022960848916)) (node (node (lf 1433745) (lf 70926889361469) (lf 1433745) (lf 1433745)) (node (lf 101716705222823) (lf 3473779) (lf 101716705222823) (lf 101716705222823)) (node (lf 106115691405471) (lf 139654889193596) (lf 106115691405471) (lf 106115691405471)) (lf 123709890977997)) (node (node (lf 87421443301523) (lf 3227907) (lf 87421443301523) (lf 87421443301523)) (node (lf 16040468655) (lf 16644087928) (lf 16040468655) (lf 16040468655)) (lf 11953868503918561476612) (lf 7181475939)) (node (node (lf 1302559) (lf 3162411) (lf 1302559) (lf 1302559)) (node (lf 104465954168998) (lf 15436226662) (lf 104465954168998) (lf 104465954168998)) (lf 13758980293) (lf 136904835915945))) (node (node (node (lf 1089541) (lf 17248936169) (lf 1089541) (lf 1089541)) (node (lf 125906229469349) (lf 3359067) (lf 125906229469349) (lf 125906229469349)) (node (lf 68723839311925) (lf 128655746220096) (lf 68723839311925) (lf 68723839311925)) (lf 47834326425623)) (node (node (lf 1712273) (lf 69826438225983) (lf 1712273) (lf 1712273)) (node (lf 58827831861283) (lf 3441021) (lf 58827831861283) (lf 58827831861283)) (lf 9371810785588751483038) (lf 9298167940976408625308)) (node (node (lf 88520954929301) (lf 3178765) (lf 88520954929301) (lf 88520954929301)) (node (lf 11879702697) (lf 12214919222) (lf 11879702697) (lf 11879702697)) (lf 56630687883331) (lf 13134568226422340206628)) (node (node (lf 10671579287) (lf 3391797) (lf 10671579287) (lf 10671579287)) (node (lf 35737953542185) (lf 119856968712216) (lf 35737953542185) (lf 35737953542185)) (lf 6375989319) (lf 59930565173323))) (node (node (node (lf 1368199) (lf 1153052362061512880) (lf 1368199) (lf 1368199)) (node (lf 88858040197222780681601030) (lf 3375461) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 139101174472885) (lf 15435874390) (lf 139101174472885) (lf 139101174472885)) (lf 51133398278219)) (node (node (lf 29138736029715) (lf 70927023841345) (lf 29138736029715) (lf 29138736029715)) (node (lf 3288703013) (lf 1105925) (lf 3288703013) (lf 3288703013)) (lf 141300197744825) (lf 105784551419033653416149022)) (node (node (lf 10404368998033204142098) (lf 3277077) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 92484965266054652776169490) (lf 15436144742) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 127557309087940) (lf 61029942616103)) (node (node (lf 87046200935750735069642768) (lf 3506491) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 106115288719513) (lf 125355600674856) (lf 106115288719513) (lf 106115288719513)) (lf 53331750412365) (lf 59930565189677))) (node (node (node (lf 1679505) (lf 140754200363192) (lf 1679505) (lf 1679505)) (node (lf 8486322024707362447494) (lf 3359083) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 35738356211759) (lf 138553498501216) (lf 35738356211759) (lf 35738356211759)) (lf 53332555817037)) (node (node (lf 117108525703317) (lf 17249067233) (lf 117108525703317) (lf 117108525703317)) (node (lf 15906349229) (lf 12885991488) (lf 15906349229) (lf 15906349229)) (lf 5033730115) (lf 123710025212113)) (node (node (lf 4093911069) (lf 3391779) (lf 4093911069) (lf 4093911069)) (node (lf 103915996881045) (lf 12215001142) (lf 103915996881045) (lf 103915996881045)) (lf 120410282221763) (lf 66527500755045)) (node (node (lf 2885984291) (lf 3457347) (lf 2885984291) (lf 2885984291)) (node (lf 9150449853405433594024) (lf 136351522422836) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 5839151171) (lf 16980484301)))) (node (node (node (node (lf 548899) (lf 16040911023) (lf 548899) (lf 548899)) (node (lf 55528894308389) (lf 3473749) (lf 55528894308389) (lf 55528894308389)) (node (lf 1548349) (lf 125356808634426) (lf 1548349) (lf 1548349)) (lf 14765695124)) (node (node (lf 1695879) (lf 1711438235534327868) (lf 1695879) (lf 1695879)) (node (lf 128104447402121) (lf 3375481) (lf 128104447402121) (lf 128104447402121)) (lf 140200686117047) (lf 139103053766869)) (node (node (lf 711652314142883974) (lf 3350935) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12819226791) (lf 17046741118) (lf 12819226791) (lf 12819226791)) (lf 14295802051) (lf 6913024067)) (node (node (lf 6375612447) (lf 3309867) (lf 6375612447) (lf 6375612447)) (node (lf 104465886920854) (lf 16644186232) (lf 104465886920854) (lf 104465886920854)) (lf 15906513101) (lf 15638241449))) (node (node (node (lf 565253) (lf 16040730801) (lf 565253) (lf 565253)) (node (lf 8412526037914533249156) (lf 3490139) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 68723570810909) (lf 14227783764) (lf 68723570810909) (lf 68723570810909)) (lf 5839167513)) (node (node (lf 3422724115) (lf 14093889002892771967038) (lf 3422724115) (lf 3422724115)) (node (lf 96218878664867) (lf 3359103) (lf 96218878664867) (lf 96218878664867)) (lf 35738356260913) (lf 69825498701915)) (node (node (lf 6789122479188201341064) (lf 3293453) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12953460909) (lf 12886007872) (lf 12953460909) (lf 12953460909)) (lf 12027736550504384708614) (lf 130307766132901)) (node (node (lf 14966579351) (lf 3359031) (lf 14966579351) (lf 14966579351)) (node (lf 66524279119913) (lf 128653061865496) (lf 66524279119913) (lf 66524279119913)) (lf 14027448523) (lf 61030076801067))) (node (node (node (lf 11342651529) (lf 679987) (lf 11342651529) (lf 11342651529)) (node (lf 100616656707747) (lf 3506533) (lf 100616656707747) (lf 100616656707747)) (node (lf 139100905971869) (lf 17046683734) (lf 139100905971869) (lf 139100905971869)) (lf 52232909905947)) (node (node (lf 29139004497941) (lf 70926889590881) (lf 29139004497941) (lf 29139004497941)) (node (lf 7315234853) (lf 1187973) (lf 7315234853) (lf 7315234853)) (lf 106115557171361) (lf 140202833862863)) (node (node (lf 120407060603027) (lf 3227927) (lf 120407060603027) (lf 120407060603027)) (node (lf 33538661834789) (lf 16644104312) (lf 33538661834789) (lf 33538661834789)) (lf 127557309087880) (lf 13208364209916567371814)) (node (node (lf 123705863954585) (lf 3277117) (lf 123705863954585) (lf 123705863954585)) (node (lf 136901614297241) (lf 138549740404776) (lf 136901614297241) (lf 136901614297241)) (lf 15101206735) (lf 68726792429613))) (node (node (node (lf 918828892453732484) (lf 2072795) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 31338833174565) (lf 3506539) (lf 31338833174565) (lf 31338833174565)) (node (lf 69823350956063) (lf 136354743648356) (lf 69823350956063) (lf 69823350956063)) (lf 68725718605909)) (node (node (lf 7822122132367603810436) (lf 17249050849) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3288719399) (lf 1089622) (lf 3288719399) (lf 3288719399)) (lf 6644359235) (lf 123710025113761)) (node (node (lf 6241624093) (lf 3195173) (lf 6241624093) (lf 6241624093)) (node (lf 103366241058964) (lf 12886089792) (lf 103366241058964) (lf 103366241058964)) (lf 1053962173398221003) (lf 1621361843598311524)) (node (node (lf 3422871587) (lf 3342661) (lf 3422871587) (lf 3422871587)) (node (lf 34638710399027) (lf 105565330604086) (lf 34638710399027) (lf 34638710399027)) (lf 102157552558725185994768402) (lf 9298226494919463764140)))) (node (node (node (node (lf 1597573) (lf 131407411994799) (lf 1597573) (lf 1597573)) (node (lf 95119098552483) (lf 3424599) (lf 95119098552483) (lf 95119098552483)) (node (lf 68723839311931) (lf 138550948364346) (lf 68723839311931) (lf 68723839311931)) (lf 6376054867)) (node (node (lf 927837191354318982) (lf 17249050845) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 8560118009301034123428) (lf 3473785) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 105015911309471) (lf 123709890928797)) (node (node (lf 18143619768341) (lf 3514795) (lf 18143619768341) (lf 18143619768341)) (node (lf 1450033) (lf 1187975) (lf 1450033) (lf 1450033)) (lf 125908377182403) (lf 106993846205060452603936802)) (node (node (lf 4228112407) (lf 3211569) (lf 4228112407) (lf 4228112407)) (node (lf 31339772813337) (lf 17046839422) (lf 31339772813337) (lf 31339772813337)) (lf 8707854109071898132676) (lf 2040041))) (node (node (node (lf 1613957) (lf 15906513073) (lf 1613957) (lf 1613957)) (node (lf 30239321546787) (lf 3277151) (lf 30239321546787) (lf 30239321546787)) (node (lf 106115557187757) (lf 126458065109076) (lf 106115557187757) (lf 106115557187757)) (lf 8120967253)) (node (node (lf 3422773267) (lf 141304358756543) (lf 3422773267) (lf 3422773267)) (node (lf 1053937981860438178) (lf 3473791) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 96718788228421268288176160) (lf 69825498701855)) (node (node (lf 828750302635278472) (lf 3244303) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 3959857203) (lf 1106006) (lf 3959857203) (lf 3959857203)) (lf 127007486173379) (lf 129757943210148)) (node (node (lf 35736342749209) (lf 3506487) (lf 35736342749209) (lf 35736342749209)) (node (lf 66524816023577) (lf 98967321215016) (lf 66524816023577) (lf 66524816023577)) (lf 13893198023) (lf 13355938164705535475754))) (node (node (node (lf 630801) (lf 70926621024313) (lf 630801) (lf 630801)) (node (lf 127005875314855) (lf 3424615) (lf 127005875314855) (lf 127005875314855)) (node (lf 9298023808194401632412) (lf 128657491050586) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 12765570287955624935450)) (node (node (lf 83418980732527781374738436) (lf 14167680482238421270592) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11611234469) (lf 11275378728) (lf 11611234469) (lf 11611234469)) (lf 7121298999747529801888) (lf 1144036915530023070)) (node (node (lf 837756402579759250) (lf 3244315) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 33538661720085) (lf 17046757502) (lf 33538661720085) (lf 33538661720085)) (lf 58829979623499) (lf 131407277777063)) (node (node (lf 123708011454621) (lf 3309887) (lf 123708011454621) (lf 123708011454621)) (node (lf 101716973658265) (lf 105565196386356) (lf 101716973658265) (lf 101716973658265)) (lf 1712333) (lf 15906726117))) (node (node (node (lf 253959) (lf 2089147) (lf 253959) (lf 253959)) (node (lf 57727649128485) (lf 3162479) (lf 57727649128485) (lf 57727649128485)) (node (lf 69823216705583) (lf 136354877866086) (lf 69823216705583) (lf 69823216705583)) (lf 68725987057749)) (node (node (lf 30238247673875) (lf 17249018049) (lf 30238247673875) (lf 30238247673875)) (node (lf 4228243499) (lf 15033475168) (lf 4228243499) (lf 4228243499)) (lf 13356277955) (lf 141302345474209)) (node (node (lf 14832345243) (lf 3211559) (lf 14832345243) (lf 14832345243)) (node (lf 11437260579666835947558) (lf 1187926) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 5167996997) (lf 15638257893)) (node (node (lf 87650737709102135901454371) (lf 3162443) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 33539064487963) (lf 123157516910646) (lf 33539064487963) (lf 33539064487963)) (lf 5704933397) (lf 61030076833839)))) (node (node (node (node (lf 1335443) (lf 16040960233) (lf 1335443) (lf 1335443)) (node (lf 125905692565667) (lf 3178841) (lf 125905692565667) (lf 125905692565667)) (node (lf 68723570860077) (lf 119859653066816) (lf 68723570860077) (lf 68723570860077)) (lf 6376054807)) (node (node (lf 663569) (lf 1153060608667254972) (lf 663569) (lf 663569)) (node (lf 8560118009301034107016) (lf 3219847) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 140200551833759) (lf 139103053717661)) (node (node (lf 18143619751945) (lf 3211529) (lf 18143619751945) (lf 18143619751945)) (node (lf 11215908654132681342992) (lf 11275395112) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 125908377247941) (lf 59930162520101)) (node (node (lf 10805829787) (lf 3326257) (lf 10805829787) (lf 10805829787)) (node (lf 66524816023607) (lf 102264782405656) (lf 66524816023607) (lf 66524816023607)) (lf 7449747535) (lf 1925227))) (node (node (node (lf 319495) (lf 1153052362330144976) (lf 319495) (lf 319495)) (node (lf 56628540153895) (lf 3490145) (lf 56628540153895) (lf 56628540153895)) (node (lf 103916399665309) (lf 139652204838996) (lf 103916399665309) (lf 103916399665309)) (lf 1549291054145634328)) (node (node (lf 10403094675) (lf 1153061708313116862) (lf 10403094675) (lf 10403094675)) (node (lf 1417261) (lf 3211649) (lf 1417261) (lf 1417261)) (lf 106115691421857) (lf 69825364451407)) (node (node (lf 50031738724379) (lf 3490067) (lf 50031738724379) (lf 50031738724379)) (node (lf 3691405347) (lf 15033491552) (lf 3691405347) (lf 3691405347)) (lf 13356277897) (lf 1062977070777794724)) (node (node (lf 53328528777241) (lf 3359035) (lf 53328528777241) (lf 53328528777241)) (node (lf 101717107974313) (lf 116559507521576) (lf 101717107974313) (lf 101717107974313)) (lf 16040714439) (lf 1071986469458493610))) (node (node (node (lf 630829) (lf 17181909224) (lf 630829) (lf 630829)) (node (lf 127005875364007) (lf 3178857) (lf 127005875364007) (lf 127005875364007)) (node (lf 35738356244535) (lf 125359358771296) (lf 35738356244535) (lf 35738356244535)) (lf 14967070875)) (node (node (lf 99516339626131) (lf 17249067261) (lf 99516339626131) (lf 99516339626131)) (node (lf 12685025453) (lf 12214902838) (lf 12685025453) (lf 12685025453)) (lf 9445602264933327044768) (lf 6510338081)) (node (node (lf 1946378261) (lf 3178785) (lf 1946378261) (lf 1946378261)) (node (lf 11363464594523139899412) (lf 11275477032) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 12175256455500821782594) (lf 1071984270166769830)) (node (node (lf 8265006124671624773776) (lf 3440961) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 136902151184553) (lf 123157382692916) (lf 136902151184553) (lf 136902151184553)) (lf 6107603027) (lf 130307900350637))) (node (node (node (lf 647199) (lf 1144052859522465978) (lf 647199) (lf 647199)) (node (lf 89464347826474012186542088) (lf 3482023) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 96111964126363120197550110) (lf 138554169589866) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 68725718556701)) (node (node (lf 47832446984211) (lf 3162371) (lf 47832446984211) (lf 47832446984211)) (node (lf 7449600047) (lf 15436128358) (lf 7449600047) (lf 7449600047)) (lf 1613893) (lf 9445746397716005126304)) (node (node (lf 12684861589) (lf 3408169) (lf 12684861589) (lf 12684861589)) (node (lf 11437260579116744491030) (lf 15033573472) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 7315497029) (lf 16712016103)) (node (node (lf 93469629776035) (lf 3457357) (lf 93469629776035) (lf 93469629776035)) (node (lf 34638576050203) (lf 136351656640566) (lf 34638576050203) (lf 34638576050203)) (lf 6241820741) (lf 69826438291503))))))
set_option maxRecDepth 524288 in
private def p2458747 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x39a6438886f16d62dec69fc4651a7d399e55d89e1896a246648c89e09ccb1fcc3a64e638d6622a2730c33d06f1397e4498cab9956292a72ec3c306d1396e3f9874e9cb30ef42704e578cc6184a72ac5e71201394e3e188929ca303f422f83789c9f2344726c7c31119392e11f8750998f1c1c3e285050e49240e54f8902998b070c25d4905920a140c6634991998a020a487c9910abe243c4fe4e49866a0de2723c7bd0f6e15ec2af4df78fe637da722c0cf06b5390e20884b49c830eac19b841106b1249e49380609c7f1d944244cc18d5222c2480c901198138f622e840f09b938ee0528e169c73123c26f4e37814a028c71a8b6f1116224c461840f083a2e5c26e848916d538d621388d1111d38ce068835a9c63020c400893b147229ea717c2a3054e1954329813f028615742ab8cbe93ef2a744fb445589f2161c290445388aa01a42294e2d83f20e0c1b64e2b8e0a1c1c63b880318f936862ec8da09c530f1412b829c9a67112c6994e278b1e162c39a4e25901e096c3ae4e23878a0e1a710c1d70d361bf270fc59500de1a6c3f74e1d8296198270dc5910a41386640788469c2f019403380a70fde212270ac86b10de32143578c5894cf06840d684dc8b5f16ec2d788468c9b224c550891b14ce2a043da864d10a1384e40885d1108d38461ee8e0f83b204da706c44706d5382e29a875a99e3203c6784e098f021d726e5ca9710b926b64d68dcb10b9381e19884d89c0b176c2a74e038bb61be2700c849060e20fa6ffc79b053d37f63c1875c9bf711d46c94df996021f0c57c4df788d622aa6fac2350eb937ce1ed88609be30e444314def8722219a6f6c88b1bd72abc5504de99a9e22a26f3c79710c937963598dde9bc734b41b04de19562291a6efc46b1159377654a8a1694272ac45094ddb87b6218a6ecc3db10c9375e47b88629bab294c5234dd395fa36ac57c49d5810611fc49c8a7913a9273654f89cc9ba3176c6894dcf844e1e3c3eb87368b3f105c201459d8b3a167a6e6c3d11ab134e61e88d389b97246454d4dc9886a0da26adc3d11ab5371e51d893d8106243c49e4dc5883a100a6e1cdb5115137062f286ab0ca936fe3fe88a89b7b0cd41ae4dbb878621926dcc6a9115936466c88aec9b6f1f8c0374985923226124c0ca95130136d65578a469b670f346d8c79910c936be6ce888e9b5b291c3944dab805e00b46914da98fc2369e28e87349b4b1f9c3f4817900dd368e3f388489b431f8c4244cb78fce32da6cfc48f1a79367665589a89b371c143a64d998e0a1d426cbc4830711365612b875c9b271acc4564d918c6a18cc5828af51b1f23d46be4d8d949225fa6c5c8f71afd362618780969b0f1afc3fc88b09b0b0f0c4314d83934e27722cfc59f1151272e4e584329b030f5443149a7954a269a6bfc79910c129265528a489ae735cc42e4d7d8f2e217a6bdc7f30ea935e628c860a9aef26bc55889da9aeb244c5494953953a254a6b9ca93152a277a6b8c8ad0b5622aa6b7c083028e24d44aaca9f12a935b669588ac9ad7111c1de84da9ad31e2c42f4d678a3e01ba6b2c3c30711260e20b888e922b24544c14d6390a226945588a809ac3202c42045138a26182a3f6c7ed00dd357e1ef88609abb07ec15b4d5b8662135a6acc33109bd355e4478d559522354e5528aa29aa323e442f4d4f955e26926a6c77f10bd352e1ea88609a93238442f4d47997226926a2c7991a5d350e4888a549a83232469fc6af115934f61de83889a77176c3804d219a42260a69cc33109c134de3f8875c9a6b24644d64d33889201ba698ca91154a269c1ae4a4d877e0e2a508c9171421283e5268a7f141d282e5528a0a9a5f0f644324d2d99a226aa695ca8f155f2ac45574d2994a62a3a693c669111d3496198829c9a471c143944d2194fe2a5a4bcca8d12f1347e1e488609a3b10044dfc91b137d346e19b8d19805a00ac1ae4d178792218a68ac78d1a2714742a84d1191da217a687c3d511ee21824f9ca8d13e5343638688509a171f8444f4cdb99b6269a684c5df15d1341e47a885e9a0b1fd43a6498d94f22632681c337083a0d62680c8c310b933fe19a8395047e0d743a889a514a72ac45294cfd8e0a1c9a67dc8e310c533e6071860e99ef110c0374117866a2abc55a891b122626944ed89b306b612d408b837899eb0bb41544cf38e761cdc2c987e500dd338e2df8ce29037206c2df809699e3203404b4cef84020dba676c8c3115533ae38387c30f6933a638387c319c21ed4673caa119cb2ac45334ce38626025a670c427118e223266fc7070f7933765248cdb954a2a4266ccba901a22f7a66bc9b514b329fc52c4cd584860914657ccaf0021334e100873c99a324545264ccf81fa0de2666c391199708fc1bb4cc99222269c1ad4cc792060042662c935198701844828928998323fc0084cbf8022018447f8a9d124d32f61bb8cbb951e32e655889ae996b32d44994cb78fd201ba65aca9d140532ce23a88aa9963109c4464caf8106240c54f8934995b24d40414cab92262a9a654c3cb026d329e12b8760994b03a43084ca3844e1cea650c3ab17dd327e5f78c9d876a2ee264dcc91193314743054c97992a2fbc1d58bd2992b0e641cf8bd6992731143188c5e99233224647cc8b191b30bc3188c32991718dc3168c42991330ec625862b18c9) (ReplayFast.packedGroup 6 0x317443b8c0a9e23304c20b8c269e1f00dc39d4f0d91a63b02785c39b1e130cf4783c45f06ed39c63cc8e709e0b2a0c4284f0384361cda780c8e11a9936260238d889dff0c9c40988469dfb00cc01b86108e7f1e2c39f4efb85be114277cc337066a2fb277ac20f1dea378277bc7050e0e31d2499ca9d12653bd669683589de713e42b64eed8e9a3754392406380c62e3c5bb8a171dda2dfc778c6851ddf18b45b94eed80c6385a53bca9d14ed25460418103127229e44a84ec7866e0d62507ca0f0e51126624c838e80c7285c031868f16e62ddc34489b680c7018c7638ed78f2e3b5a775c7c311153b1e4488ec69dd3029c0518700941b2ddc3158b72922f200c3ad46a7952a2832031c77f16ee285c03180670cc634445c9885f118223d447b8b7f0d4e2dbc7748ab3154a2a8c7608b63122e18cc5ad4ee991ea2dfc4708b9711ee2dbc4608d931dcf11945b5c87d16d5292e54a8a4a9dcb11ac76f4ee391ee3532770c8f71b013b1e05380a300c6019c76386a69dbf0cd476083931db13b763c588649d2b1c143b48e949db71c343f98e8c9db32a9c74283789373278c4dc4ebd88ba137250bc891014e028c0318067142e1a8475c86a4942f3af45c78a170d2a246a76bc0a701422c5c044854f0aa2143c29c4ed59a5622a2769cebf11593b4605380a50fe21fcc42287d917153b364358b969d7b35f44768a169d473a0c4544a179122029c051806300ce1a8c3808a17117723ec47a8b6f171e0eac45d4a179122029c051806300ce1a8c38088f5171e3b343b28891014e028c03180670d461c044608b7b17263af45c180a10cc63a8c3b38609170e153c4738523172e2ddc35d85e51d9e222c5538a95142e18a431a80f502622d6a767c0a7014a1f043e1884310062e2a766c891014e028c03180670d461c044608b931d7a2e0c33188f5171e21745488aa511f62a8c5b7888b13061f0c5b5887b17153b2e128875c9d93355442e4ec791ea1c02761c45d070d3af675e806700c63b0c3524ec58f22344a761c78d1a253b06213888e9d7f34ac42e48bb91762d8a75ec891014e028c03180670fc23ae43508ebb8f1a369a75cc8ef0e013ad6113877d0e753aae23288aa9d3f1e344244e7d8e0e1c9a49bc937010539ee3bb87349ceb1fc44224a3f948228fa71bc0c50c21246e48d8b7e99cf339c3db4e17971e246e3188b76922f028c05083db1d55244620e888e91770e7c1db8e7516ce2d6c08480e91cf5224675a8b7711221ba44708b7f0c622e3a448c8bb1d723ad45bb89170cc622445b789111afa2e3a488cb93014a24444028b8b1236385c689c0a70142344a48dc91b1c6d244605380a5108e21143e089111c6f1d9442e83b51c6d244654889111546222a48dca9112222a8c760888a92271e6442f48919726029c05280a31d762d9c489891b09be138445e840f108e21143e08891154624445488e7d0f2e2e3a73ec76510ba0e8c71bc79b16bd246e1ea83d31c6d244e75d8b671726029c05280a300ca018c5b18e7d117a12244228b6b08b21f0420e84e111262a9c48d8913171e292c1ef8e9f16bd39f605280a300ca018c26e887708b1246e550891b1cfa2dec365863116fd3aee05280a3091e137c1e483c71c6f3af45c748bb9d722e4c75a8b77122e198c4608eb7171e23444678b6f16fe1a145bd88bb1c6e246c73e8b67078e3af273ec5e51d7639f271bc0a7014a2a8475f8b631c6e1f044248845100a2e2c760c7c30f1a2e0a75fc3d31d7b18d45ad4e7d9502214419e8e7c9d773aec4058805170e1c345c54ebb814e029442387810f1a2e1c3828b829177029405188bb09bd3ae648b8089010a1a3c34a86d29d6f23046be4eb5922e022404286d50d0a1b5a725c7051c953ace5298aa09d63223c1078eaf955a34d41ac4ead814e02843b2876d0aa214745c14eab81d204e2754cdeb111d3a9e4458ea59bd622a2751c0a701423a863b285509d3f029c052885f0eca1dfc422878b170e1f046f08b829d3b26141414a3d9aa628f274dc33506b13a5e0628e969d330f9c07483e89d2f13fc3084de1841e33f24d7cde1135d3a5610787289d27029c05288ed0efe211a748c7c10e493a3e068835c9d1b08fc3a74e8b866a350e11f88510e9e350c5414e8986ee3a1e55a8e85952a26ca741cab51cff2a5452b4e7990a22a0448d89a5148e0d7430187289cef1f8439b4e75814602841c883b7026e2d6a48bcb7316ee39d45bb8b730142245c0518e79026e39da73cc91716ee2dcc05180a100c62b3c73c86e91cfe18bc5ad813101e2008442f80a70142022458b8067159e1e4429087850a721522740c20f06c1348e1078d229cff0f6c73b4e7996e626dc5bb491796ee2dcc48b89b78c562dfa48bcb7316ee39d45b986a90dd239e45bb8e7716c6028c0508063159e245c08483cf01e204e248bc0f516e62ddc2ee80a7014602840428b1700ce2b3c5b38113066a008405e813907220f845b78e7f136e245c50d86290a46153c3c885210a9139fe1bc846b08be2e5c73ec87716d539e605180a1010a2c5c73c8e7d171e361408883db027139f63168b769cf7028c0508085162e043c08983c1027139e65bb8085162e02f40898d851ce939de3178b5a9ceb18b45c74e738fe2210a6f2c8cd1bc939c61ec88609cdf33743934e6d84ba1d8a735c25d0ec1)) (q (ReplayFast.packedGroup 6 0x266a491ca79124517be54685ee920f2a3448349ff951a298a4fcca8d144125c65468970929f2a344a74945951a2512490ca8d12411c5e54f8716868f2a7c1a349e7953e27e24c4ca9f131125be54f896e92872a7c4a1493f953a24fa4c3ca9d130d25d654e897492972a744a54969952a25a249cca95127127965528f0492b72a944ad493b954a24ea4f1caa51451270655289c092cf2ac44b34931956224c24e4cab1144d06764f1819c82e3278c0b849a393c627222d6ca410b5902ee52080ba9343290451749939482286a2c1ca7f0b0513d653f84f485a729fc16941f794fe07da428ca8b10a125ae544885092d32a144284967950221424b2ca8710a11c5e521871692bb291438b45ef941217ba2d6ca010b59160e4ff858289eb279c27a495b93ca13d21a3c9a3068d24fe4d0834685a7264c16941f792d607da49dc96703ed24e64b481f6926325940fb419d92ba06720b8c95b02e102ee49f80ba810724ec041492d9272020a030c93100c124ae4958060921b24b40304011921a0042485c90b002124264848010920f241c0084117872e045a776c7051dd9335601f8cd49937214c64d48ff805a23fa78dc7051e353d064658df69af71c346bd4f3787c635fa793c0491e4d3c4e1f18f569c430f1c78b4de18ed2378240dc8f31c4114be024881a820b00f4082431f813a0c7a18ec09d0639071604d81c4838f026c0e340d78056035a109c02d042508560168214820700f40814249807e0922123c03f048d092e01f824a8a570104295452d808214ba285c0410a59142601785088a0f00bc283404d805e142a014c0290099172604f85c881ab00ac06a4ef387a23d2a70dc0371c3514e6024853881db00cc07640ef806603ba199c0a50665076e05181da80a3010c02841e18146078267ac2c119e9077605181dc99c70124671410f808a043a088c0450221099e023826684c3011c1304113808a044a079c03301e508ce01a823283bf028c0ef4265808e0992134c04704d1098e02382628a4300dc2904231806a08c2116c035045908be01a822e845700d41154d0d8b0e3bca678cf151e25115601b845499831e4c43248ff8e0a1c3c3888011042a23fc54e896c9367070c1d484b481e303c45998b73090a121c04b8f4113660cc46788783108e16c43ad4a9383b21c0a4d9cf4101e2120c5f88489187e2ccc5b98485090e025c22e8c3706622a4c79b839107be0f7426283d118762e8c5ec88c9066a30cc2e98cc1152a26ca660c8c3187a3e0c4648c3316e62bac55a8f47196e1a6c66086fe95072a945418d0c9f071fc43f988450fb230e279bca9306623d040788489187e2ccc5b98485090e025c5758f371866174c7b18f8f1876230c61e8cb71e8f1e6c4244f37919235fc61d4a93986e3d04078848317e2122461f845d1f0630cc7b18c3b1e6e2a4c1ee83d117462f6419a8f471f2e26ce4d9837901fa30ba549cf3716662dcc0788485090e025c2e98331091230fc22e8f8f1f223e5442e8a931f2f2a5455a88aa9f2b2dcc57587650ece3e2c6db8c349e6f03c42418bf11e6e0e945ec8ba3086a076469c4f9196e62bac3f887f3108a3dec61c4f8f8872075c2704f839f1e0f7c1ee8f8318753e3e7c78f909f27074c2704f918db232427c7cf411afd3e362e085b3108d3e2e42085b510913e26027854e9f0f0e5c6674a6d94fe29b27c2c04f02713dd61ac89a9952a26a2534c6bb186124d65528a6892533de43fc8083126a2a7c4948f750f961f240304f838c7a2e8a7c0c51b0e713dfe2f28c2e9efb176437f4f7b8fb61f7403749339266020a7bcc67b1eef10bc4474f75911a222c217842d0cf201827b9c2ff05fa0dda7b8c47d1edf1adc4564f6d819e10bc1ad4f6b82da0d6a497c061147224ba7b4c1810df53d9e3348c309ecb23dc7b1c7991abd3d86420858f108d03c607883df07ba30ec7afcf4517453d760eb84dc9e8f1fc4198879b1e7a3d1a481c90300213d1631a8c2e93db2a344f64d8b85e20bbc1bb40f19b1603c45d18c2f0f2a3d0431a8869187503c67a08d8b1e8603c26ffc0c506b527ae54f89ea81e3013c5758c9101e23d126c5cc2f1b162e8c6d886351875362e1988d8a81e3076409c80f109b5362e7a08d8b09b2137c21a8437039a37fc6d88f449bff013c5998aeb0226007c1188dfe9eb7013c0974f598a46153a7abc04f026d3d56334888a9ea7013c2a84aa3954a2a8c44640f1817a03c27a0c8f71e813d4612187110e9d3d3e2ea86fa9e9b1fcc4544cb58b9232d40414f4b844e37227a4c40f09b13d1e31e8c329e8b30ec6178c910c6a2e8c708c04f1c213d0647d8c909b170f147a08d8b18753d0e3c988609e830f141c3824f04a6365c5998b7315d6214c6178c910c6a2e8c084804f1e2e07640128139012e14c42e7854f0516135c078c435087203c279fc5e518613cf647d8f3b8bb6211a79cc51b0e6936de3f28db69e6f0eac1cc8c1b09062fc279ac7270e5a1c242834f3384ae0e1a52bca9514ae1d3a798c33d08ea100a797ccb311563cb62328bee894b09741c744a3894a02442514f2b88fa3ca636288ac9e4f125c6714f25881a21ec18682b69e47336c1ac4f218d3e1a740374f1f8d321a6c0374f1d8362129a78dc76710ba34a43a84f1986da0da40bf80ee9e2f123408583889e2b21d443e8c189e27) (ReplayFast.packedGroup 6 0x22b44548c490836106423c84770e0e1fe47f9c727195a1f146614f9d961e3ee419b8ff31ff63e7462e8af116722de45e18c59041e0ebc3b68faf15222a3c4368a49134e2abc62b872706b222b445487f90f8a1f1c20d8fff88f211dc4c84f9d866e17944b38a8f1f3a32147d78bd09f3b3e747fec63117993e7619b85e513ca2acc456846508ba22a44b38a8f07da3ebc7ce8b1518522c1c3f88ff90fe631dc1e38389070e3e64084825d0a6601227d7c3af1f5d3fee7f987070c623fe64368c7c9fe70cdc5e28c5118ca17941d78faf10da2a44631870713c916e62f88fb90b72313c6268bc115da2cd46208bdb1a9e083c19b8c1d10da31243838ff3156a26a474289690bda17ac7fc8bf308ea0e541bb83791d8e0d7411b841b1202250408c80d69ff3345c60e4ff396ae22a45f987f31f9f0f247e48c468b7317c42dc8c5d15e22ce45e18bdd18b6353c1078337183e21b462b87071f9e2ad44d48e8512d2179c2f48feb17ea11d41ca837706f23b1c1ae823701fa106c7f6c0d71212251a7f5cd17183d3f3e5ab88a917ea1fcc1e48fc918a916e62f285b918ce2fa45e78c870c660cdc6a78ff51a9a30047e78c788b7317947f58bdf0c662e6c6a68be30e0a3fc45f58bd30b720cf47e54feb8bca0cdc7f986331fd62f447f689e5156622b42dc84651fe93fae19b8feb1ff230b455289a512ce1c146a68c7a9ff33f445da4ff78f2e21a27f5c3371a9e3fd42dc8ab512d21c147f58d4d184916e61f68e691fa216e27fac86307920f3c5d04ff3866e31a44368c630e0e279455988a90fe6353463042d3841a104c18d82a305a53fc61e788629fd71c1c7e88fea9fdf050c65f4fed8e0e21b45e54feb90da2eba7e4c77f10c129ee53d880096f73f246184a0196f6007400c801b14013fa64d28aa49fcf26e41bb4fe5866e27927e9cc911fa621ac7f1cc3d18ce3f863158c4c9fbf27246728e2f0f6d3f4e7e98fdd981a301c7edc62b18113f067e0814485a71f1c1694fd39fa62f645ef862b17b53f4e7dc8fd3187e30d45df8c33185e353c60d86331fa22e8a7e9cfd318be18ac6224fd98e22142a4a8c47712a13f5e4a789369fa73f4c5e28fd58c562f027e9cfb91fa6313c6218d4f0c7230747e88ba49fa718bc3158ba918d2353c6108fd187c2218a7e7c7051f9b2d5c7e5c9e5156527d602085a10a1600444fa4fc998a218ac6204fc78e0a27927e2cbdd0d562f6a7e1c96103893efe3848fbe9a9f11945528d4f11593f064aa8cac9f7f1c2c6574fbd9f7a0ed41d58bb69f7b2ef41d78bd69f773eec1d183af17a53eee5db839917712a962088aa49f733ee47dd8c510d76310a7ddc6af0d6631027dccc69189e1aac62e4e159c2a31927dbc33d06ed3ed6632866918b13ece2d985bd0a9d3ec622f841709653ebe42e8c930eda3eb65e28fab8c622f027d4c0eb088a0daa2dcc5b917693e9e7d38bb907722e727d3c3a507462e627d2cbfd0f862fe27d1cc690cd231727d0cc730eda2f427cfcdb700de147c39e425b84b61d8a7cecbff182a2d5c6424f9b98de393463e4f998f021d6a2dccb9f16ae2e722b8c5b90ae13e5e0e186e49f2b16f429c4e5b8e1a396a7c8cc630cd2315a734cf2d1cd13e3e232847517dd3cb64568b571e593d2e7a58f8399021f0c6394f4b9902392c6394f0f9dee3c163e187249deb32046398c2d082e3932734cc051bbe2fb2725c7070e4900d601a8f0e96af11d44564b5398222fec19e847508012d3e6398bd118f6392c6014b4b835e043a5a3c5190a912c9e2878548962b2c9c58a4b43835e044a59fcb3f17720e745cc4b3f87660e6c5ce4b3b960e2e3c0374b3798be18f45d54b3398be19a46294b2f97f22b5c5e94b2b974e03f45fa4b2796362c7e621863517512a365468b1f11152c8e30881810c152c7e446841d17be19a45ee4b1b8c6218f45d24b17948a18c40124acd803e2b3258acc65189618cc5d84b0f97be2f6c3188be696070124023876295ff1c1411f89e50ea22b8e313837a953b07ec54e4adb97360f3c5e94ad7841e340a567cbf9079e2eaa566c0e3158f0db41b582e304592a36546888a95631e144324aa5866e0e9c1078358953f070c1d984ba953b0b5c1154a959aee12ca546cc0d0cd2302a545c20d19f92a263b48ef4950f23347344a85918a398a012caef00492a065758a8694ff2b9c5424a7995be2a02531cb0b14fd291657b8a7894872c1c5314a41961e291251ccb03148528be56d8a4094532b4c51c4a2795fe28ba510cafb1451286e56b8a2694132b8c5104a0195e6286a4eccacf1411025e5668a00808700c40214039959200e2013c02713b1014601880508053026401d8028803b007404b401b8036025a00cc019012d009659b8024950f2ccc0124a85965e0092540cb27004929fe5a9802494f32cfc0124a63969e0092522cb570049290e5a5802494832c8c0124a3996360092517cb47004928a65a18024944f2c7c0124a219656009250dcb3b0049282658b802494032c54012408d811a0092045c08b004901260248024808f011c01240438086009201cc039004927665638024811f023c0124045808a0092030c9d900c100464ec8010933f27644cf40839472020a485ca39121527ee51c89fa924b28e4492494994722522496ca791259243653c890c921329e4484499b94f2))) (q (q (ReplayFast.packedGroup 6 0x1ffc7e48c60a17f2df457a8337083a433c85f88aaa19f0cdc20e87ff05f23184200877f1386268c4d48aad1d8e2b5c446820118be43363e08736a18f427c5e28b7d15ea190419b841d1886177486390cb956a2acc4b48d531382244444684010cfa19fc3d481f5058a24bc4c782aaa18f2cf457a8b7d218e0e9c610839517ee10744558d71125a020c4998959131e4324488888d0cfa19fc49387cf2046317a864c337154e2a844d48969137e100c20081f50f5e0aac02d820b028e03341af50c7866e10748628d71217f2ad455989a91aa62704841902b1222100c33e90bf12a6249a862c337083a24b44998959218a2444446867d0cfe249c68ed02b058a34744d250c5866e2a9c55089a9137e42fc20150c3866e107433b8911154226fc5578403080222ac4568d930d6e427c31c8bc1154e190420e90c3072a0e9c80650c385f226a419b8ec720560d6c85f82030bee25644b4898d0f5e0aaa860c0d306bd42fe19b908306b603340a34fd58b7211d4232909f1faa2fdc68b8c20a02729644b24fd59faa42fc1d6846508ea404a85fc67712222a9c4d4846508ea0cdc20e835b01a2404e315900c8b7316e4809886f17d142f63838be4a17718e45cd50b993ce32b2482d0b712ce1ca41a18904a16f1c2c3848902a02716e4809886f18cd42be3f98c6294770e9c2088465066e26944d389bf155e27742018401115622b425a819505f216ac0ae8933127a257c51d81c70c5e1b1a809d013215e3f8285ac5e10bc6240a859c1fd0569254623c8950a16325fc13d50af90de16e2846c411211942b62ee8c4ea15718ac62750a9985a117c60150a786ba1c1c6b150a592ce291c39350a38132027414150a185e60bf413d4fd786f23dcc7eb8104a13f17c464846df8dbe12d284ec7e11889426e31c8ba0a1331e2c61150978e0e312284ac4651839424e7fa8beea12318ac60e508f8bc21c4c4b4508d81a226cc845cd8306b5422620881bb0969421e07e8b98a10b02b40a3895913360c72841c3370836034c1ad50138b72404c7fdc86f1ff542060d284dca0ff007400c8046a0fb0d6c0af8402a0f71edc2bd87bca0f325544c482ab080e02b40a350778fae41d23efc7df0e7941d63bb8736a0e7364c62650718e0e1f143db4ff38e0e1fec7f95063866e11942089062935b083c3b689ad1d8d41be107872ca0db2ad4835c9a920d30d6c810c0c50c1d404e2dc864110de321c80986b31899404e5e79069202631c48359020a0d30e541d39068a0431e2c810506b866e2ad47428c4d201630ac3c58d1f180211d41bc8fd101fa2eca805cabb12322acc4e08ab513520cdc2328411201541a61d68ff51801404e5e78d4f189a18cc7fa8c011a9a404c63c50678d6630ba832c2f91add418e1ad8403096626cc25a80ad02ba0c6406b8945126d40260569008a0c31a3c307505f9406172282ec77b0e75416e38a8903195a11dc3fd88aaa0b30ebc815c3372055415e1ae85fd909617f439450559a8e2a92829c5e10bc62402828c85f10c63fd482883e117562e743bc901317594146828901317dd414661187791849413e2f689069da711941da8ed2a09b083c3828de11b7e1ca4656857f1985412e4d3835d018a278c307903b0cc6212c32a50498fa6018453a5047855626344a35045854e24ea821cb85168a2642820c20f207540fe3318656a07b2174548903b9492269c3948e9706b940ce39b9033184107de54881f7152d40e638990378bd627920fbca59066e1c344f285ed0bd640d43a787f7126e241c153820303ed40d611e8239195d40ce1008e40a0631fcc76aced510b940be18b8846a05b390413b84b2a0571064814c20b06b1409e141828103ca092a812c5ed0bd60504657501f92d2194c32a8ffd0e1e15d42cd813f0ac2346e4fb89268b7316e468d901ea0471e2c68f5021915a2d5c2328c011a3e30aa80fcd69192140765f88c1b0fc221043ae8737065e0974115501b98d24066627862b187d405e4e18a2b1c5e100268dc5b91ad2346a80ac9191575404e5ab8475072a08fc7438fb6a0231e2c39b500f88ea332a806cff517e521a61f08868a0170d6c20189b3096a057405681892013051c06b9007928a255a802c47506f13ff638687f313ca3fe655988a89fa71fc441f4d1b8b7240045878d1b1b5332146348631189d346e7dc8d1b18962f041d78fd3156a35d46d44fd3915221b462487f31fa6311a68dcffd1f72402468d8ab51aea3fe48028c649ff318c45c78b071ff21c3463b8b150a3a1dec39d87350fd60b9459d8f2101ce1852801c7770eb5346e80389e3134e400c68d863118a1346e1d78d1b115a11dc23c88a9109618c459e8b7d10da318c38987150f5a1fe432d89370286241a804d0091ffb3ff45e25009866e401c4f285e518a218c462c500795222acc8019005875e36a642e87651b51400e4548ff90fe631dc7e9c7e11f3b1ddc6d345b99f7216e46388bc718be2f846398c45066e324c6378f9d156a2aec4d48e8512323f4c6118465074e10444d98ec7096609b41bb8acf10c53f4e7e8863317553e764568b57115211945fc8c23079221b44308c6d0fe61dfc63545b987da3f4c2dc8f9d2003319c7fdcc831f5f18c46264f9d9f723e746258c4f17822bb45ba8b3517b60ebc3b68faf041e0cdc5488a8f1492269c557886d06b2) (ReplayFast.packedGroup 6 0xaaa833d07d163a2d7419b841d0d6e1ad486a8aa7154226a44df8aaf06b6100c20088ab015a41922f7c337083a419c2f78391072a0ebc1d383ad131a22b455a8ab31352270420184011aa60cdc20e89111ef222343318679058a218c5828b8d1256251464c8c6f041e0d7c869c0ad01ad403600d8a42931b1acc80687168bdf419c3208337083a41f48368aa7154226a44df8aaf1a323b1c815835b080610046c988ab115a080c05682f90d6e051c4ab8959128a263406b82ab0f5e25a42f7800916ea3fda836c337083a244433190d520da22b283ec337083a41f2370c641066e10743708aa7154226a44df8aaf1a323b1c815835b080610046c988ab115a080c05682f90d6e051c4ab8959128a263406b82ab0f5e25a42f780091fee18f45c646e1866e1074488888d0cc619e468e90d321aa22b455a8ab31352270468c835b15ae100c48680c5015a251c06b863d0dc1435636d8910a0cf32446f88337083a43545f8906720fb3de45538aa1135226fc83e506796e22ba43208337083a419c4568ab5156626a47428d5313820de44888403032219e485550d58c82435486dcd93185d43568058d171835408e7bc8d9d1ed93fde35a86b7066e10747fb8aa7154226a44df8aaf06b6100c20088ab018e41927fbc6b50d6e0cdc20e8911111a19e468e8cc3125e32b45398ff711562ad455989a9138242ac2014ff7866e10743fd82f908021f444e189a915ad347619b8d1c8a5b11d4232852d17722ef47d58a079a2e2f32296cfd50b7214b41c88ff7140d3fd68118c34940f16e47ea852d075e11dc23c8337083a30ec5838b8f169a2e3438b8ff5154e2a8455589a9137e2abc51f88a921be198c346869121aa01bc02e90d9127a281c3ef820f06be41760b285c90dc91f7e61d8c6f0dc21474062835f04021f7c63e87f320ba31da86ac663075e30ec23b847921aa436a86fcc9918de083c86ed02106bd436e38b8b8d169a2e3c5838b050d1a1a4403782bf1986436465650d58ae6017c1d78c3b075a1c5c45489a908ca2e345a68b8f160e11dc23c845d0c820cdc348806f21b2160c1af820f21a9436645487f921af21e463e4583925a160c4a3800b01ad43561d78c29072231bc86a86e5036a0cbc26f50d5971e2c1c2e28db70f1a432e1978848a0f31fcc63b4ff59876107448886631f87326443c8f9a8e2f1acc625452d88ca11d4026852d16da345c5b2452d809a119423b847508f2190419b841d0a5a26a468c8ec720560d6c56b8203018a1c5c7b686330242031c617860f0cc624445548aa1155629b44df8aaf147e36442aa86e5115216746568cb50fe641e26c8cb2d164a2d0464dc3c91db91c5e20e833713520d6c062846508ea1c5c3088ff50a3a2cba38bcff517e114b632089c3154e2ad429689111356269436d8915193618cc6c88b351152119423a86410e2e36fc65acfc32195326e2328c9b08ea119465a88a90c821c5c6df8ff5219735345fd455588ee11e419b841d0d6a229c49b8cad120e330c83c85550f921c4c3da4fcf8f520aaa7e1cfcf18391c5e23b8479125a32b44ac8716996b2cb47e88b1899372b447e88ae48e2f244433c841d111a3de423b8479066e330c494820b058a1f3c1658407028e02e4005800d12ce1c5c3a1874904f514b655389110cf210744468f79156a270c23b8479066e3464763902b219642ac1018927080e261c1558b350f4a2a12026c04d171a032e3188b74809b107419b852d154e26a41ad80c51d8e080c1008ad7205634645558a3f15422abc4df8aa914da11dc23c86410dc218c4026805d0cf6032c0b2815f080e2cd464d86e50b3a32d264dcd751a021d9431886b5114e020c49b898f120e0aac389896909e21ed43e08c91188a257628e87388dc330ec36ecc6f0b8f1474308404d8c622cd420e8aa713523b1c1018ad7066e0d6c8158d19155628fc5508aaf137e2aa423b8479009a19e436d90ab1986249c4548407195a261c3fc82aa809b18f4232847708f201346618961195a071435a859d0dc9013631e846508ee11e419b841d009a22a42c185c70ff21b9483c8fc28b0724b4656894720f2035c05880ad12d21ebc203404d8c7a11dc23c8337083a1ad436e892d127a32b44a389ef20f2035c3e4800d016202b40268969080e1ecc2c1452d88ee11e419b841d12223de444686630cf2434c64d89a91aea3464763902b06b62b5c1018cc3125e243406289f1128e1b6c37085ad0c7a035c00680b112d200142968cac8b5b183c61d452d9a0218c43b5852d12ba24a43d388a90b5a2ae2869c41d171a2dc44d68c991701326e64d81151629432e55a89c3122219e47bc847708f20cdc20e8ec7205642ac1018cc3125e101c656898f0d6a0aac49488a89937326c86890cb0c622c12868c6311699432e55a8a850fe21acc48886790cc610744468f7908ca11dc23c8c910c623264637820f15ae1f3c4d58cc3122a247c4cb8cad00520c7c6df828304f231dc3b28df4a18f3b1c81590c3840632fa64dc9110cc6107462589ad1936311285fc5170c1542ae19b902b06b624340568959028d3f567ea909fa15631a27eac3370b7210747ea90c315ea2df484f807d1886177436290cb1159427e84f8bc50c820cdc20e90c7217e0e4462185dd21a222ac55a8ab312d2354c4e0888d08021ea443c8c62a1a3)) (q (ReplayFast.packedGroup 6 0x427c87f8c66a13f427c04f5105827e1952881c6550af2196a2dcc09f220622b423291050b7144260818628a20b44147d74ff38ff23fca883c92d12c5441688188ad220a027a12cc259070d44163189100a2071acc87f8c4c99771dac11f885d19763eda880c46501ed43fe4378fb89ed70cdc7b54ff3841e1db47f950eba1d6319284fd09f115943ae6458c32a0cb0cdc1ad8403080203340ca9064a13f11944788c209ed7106c7b5508d8b02330a80fc63717e14016101835c9c8b0cdc20d8e449fd70cdc8464e95874e167a2dccc830b3f23c461440f791e2307204fc5b9013e2fac5ef80f717ba19a4587859f203e2aca2cfcbdf17ba1abc7f540f7813e16e45f58b6116422b645ef8bb70c823a548028ab515662aec7428d53138224d480f86790cf6427c5e9833d08ea4384661892712a6261c2cf83a106f23edc07c80f7016608dc11d840308122404656888905561c4c3fc85590f69167e19e84750b3e438620f888d058a10022cfcb9b08ea19ec33c8b6115b2249c4a98863067a0e441f0837917ae02cc2cf509f92323fc45cd909f10c5431e23c84771959427e1c883c91ece2f5a80fcd531306407c3198bdaa03f2f5c7e88b9aa00b027c5f58e9517be06447f5cb57115a2f4c2328d1717ad3f663e78a8a9f7f0cf48024f6788ca263274ac09f161d28be2008405068a051a503caa71542272432a865302860ff42d28fbf12d1263620b8951838612d2296cb630032007400d8a2e83231acc5ed409f8b7214b404f8bd103222f4420e8fa31222427c61f8aa71aea26a47638ad7040231cc4a88d691909046608c837892a33fac42e409f813e0e444a88fad21c1254604f852d0b720e541d783ad12a2281c7fa898d18b1254604f83ad075e0e544a88a0797ee31947f88ba892a3027c1c8886312a126365fa8ff1174d254604f83a7072a0ebc1d685b90a5a263423b8479066e31647da8b05169a2e344888aa7154237744e48aaf1152312c2f289690ca619542d284f3028632b449b8951120627cc7ec86288c8b19dc7b3409f8a5a16e404f8bc517863fd423a846517722ef47d68a06838b177c06689690ca607ac74a409f8a5a0cdc2dc841d013e31440e2901f134a34d44df8aaf155a100c45686451221407e0e2901f083a3b1c8158ad70402080c62f90c7151b31445be8af5167a0cdc20e83ed151a24443e085810cea24ac7dc8c43115a179455a8ab312d22704201873702861de4483870f18c1407e6288337083a3244863891121e626944df901ea18f2a845578fb9115941465488a8f1382407e55784030c8a22b20e2c47508ca2fdc6108d17083a0fb463289ad18be32440e28d35155a2a6c5468d010f821d946d341c5883a31944d68c5f19223b1c10081c5154e35d46808feb8eca32d628e873a838b1074763820304020cdc1ad902b18ca26b462f8c5116fa2bd459e83ed151a24443e085810cea24bc4c78a73196a071486390390fa132d65488d010eca1cda0e2c9c121d5027e29685b9013e32d40e24d91915a2acc6a9906c996b3fd48368aa1155e364c620409f88ea119487f809f1a6a2ab448886691fd5027e87f846508ee11d423c8337083a3464763902b06b62b5c10191010cd21abc4888aa715422aac4e48aaf147e4144063863302423644372809f0b3a32b465a89030bd6407a828cad720a1440623284751fd73fac5fa50ff838a0cdc20e90f90cd2244455389a906b62b5c06290fb0db943f60be8138a1f718c42e38c44a1f3316487bc6311881071619b841d038a3fd45788b3916f230c433b8911154226fc5578401115622b46b882f90d6e43127fac6690d5e24442aacdeb1159071623a8465192207146188bf1183619a44888aa713522b5c7fa41c588ca11dc23c8337083a19dc4888aa715422aac4d489c9155e28fc68c8ec7210640ac1ad8ad70406033406885550d5e177c454865312d216943d684f3038a43d62b089fd00c22c4400841c580ae15d4372862b038a257c59a89328aab0344066867712222a844df8aa914da119459c8b790aaa414274ac5a509e632ba296c52d17a23a540c8c395075e0eb46018c851fe22ed2059c1910166051a879c41d066e0d6c06289111fab198c3074e959faa14b45e883370b72107474a8aa713520d6c56b8c73018a439e2e38c3e9d2b30fc5e89067190a107448890e7135633443318c3f0c1613fc64c8d4d18e63a5463d50ed8e0a1da439450e78cc643b2833cc3f066e10744d68c7321ce10744d68c7320ce30fa876c33720d143ae05680b1080e279417b8fce8a5b3f5432085b90a5a2f148758d6f075e0e9c1d68c6521da30826b7cb7d15ea2cf419b841d21c6319468e8aa7154226a44df8aaf06b6100c45588ad1ae2057c05690cf032a35ba878c955028d347619b841d122222342c08d1d21d2058c0b6840306b643be4d489c2a1d7119461090eb075e0eb463290ed9fa22ea2875c465184211d45fb90e31a2e3192874c681121a28ca871cc33066e10744d68c5f21c6439e55389a921cb0d6c06285c6a1c730cc20e89ad18be419e48885ef8cc63262296cfd50c8216e429685ef20ce0e447d590e190c62f3286ac01b1435419e56a8b5d066e107483e9067115a2ad455989a91aa62704763835b1222100c20082c303ce02b433c892b125e24344b8898f12b208540a38e4d00fa) (ReplayFast.packedGroup 6 0x428c1078b80a19f2e8c864c1d9078e136a774c1790e0522464488ee8a18b00cc01b8aeb0d2a1852448c0a3014e224438140bb8bbe0cdc06681430175430634a860ea1572474014509f80524266141827f05de0c7a84ac65b0ca6050c09f866d197d422619b841b218141f619b86951932408c836c20f20420d72811c86d18d93f3e1d783a718512a364368c3883231a1464c409f813e2a345f58bdf20463f3c0c888f717ae11945ef906d11591b8e37184b4a0e70ecc7b3506d91ee2f5c5598d53130619a45ee867717b2198c20b8c9917c2393443c8be4a0cf19ec831c421111d417617982fd0501411e167888ca067107c4465023951a027c5f488ed1f9d40661d981c30971402e11f8fb6a0131c4411c874e9f9f2a34587495188ca2542546c09f009a2f445468fcf190a40241d3900a947b28f4372500997a23f3c642900918e62b5c69a88f7155a244477a88791f45402663490091a6a2ab448886630cee326461f500998d2402480c500b91ee30b2804cbd11f9e32146818ffb840232d27fbca3f0dc932d63c88cb49f9f31a41d7863720cd2a36026809f190e23b45464fc38386035a68ec713120d2a360268da894770314309410581560412040c2f10501013619b809f009a020459e8af516fa2f144768c67083a23dc6108465074e2a346198d1d115a35c445590cf1f8628ec5538aa1155a26a44df89192106100c25a81951adf441c0e34a3b96fa0e9c20e8b3d1222223433787c114762a946818c5f0402404268ec3a7083a0cdc55a8ab3157626a46a989c11232420c4888403096a19bc33e818921552a361d384650be22a346b786411f712a362f883a708ca2df457a88ad1a9e2ad45598c5f1352354c681902b1a3a0804101864115193f0e20e8337075a3eac4d28d35137e2ab42018911032a19bc8624a0783ea3f3a2dcc9a906b50206026809f0102281c7fb8bbf0cee24445508aaf1f8616e27fbca070102013404f8ff71fea16e447b8bbd178617c420e8ab32016354c1c888650f162f1c726887917953fde0268a07013e3f0e23288f71779281e040841d009a0cdc04f8a071f863fd447b8ffb0cee244455089bf155e100c4568d931ae222ac0ca8b3516ea3fda7fdcff518360e9c80590da9fef0cdc55089bf08020be42018aa713522cec041892d195a263c4ac90c90bc642d40a3820321813fae6ce89109f87119447b909118353eae1d68e329b2336741ad4a078102107402683370be2281c6c886af0d6e1acc84a8fab1f8641f48368aa7154226a44df835b2012100a7e1c3a718393eae1d6906d066e0eb481186af083a2a9c55689a912322cec4c68b6d165a3fda6c8c5f1083a0cdc6c88fab1fea22b455a8ab3213e26a46a989110cc641b43078391018a0d7c107909910c93eae2328f8f17423a561e78de69b230eb46c88465191318cc60e4b3b805600b41af47df9bba18a2370c6691221142e1d48fea8103020404f804d11da2f3a040c04d013e02044768fe1187913be277850a81030cdc2f880810dc22d445848c5b0d5e281c615846508220e9c4568ab515662aec4d489c112323b1c1ad902b0802100c4a484b3040604fc0a183190fbd281e02688f7013d280e1d68e452056330a3efc0d71282261c4809039055503de23288ac810301342f8809f0c8202043709073213e03da370c04d11da027a040c09f009a119404040f791ee30aa040c8f711da30aa026c0f7191203dc0408b8d169a2c1463283370e2e013462c8fb51fea244423c8477154227245578c4b115217944b38653140e1eb46378c7d0dbb14743c6859f8fae1cd2026c0f701022f340268ab31aa62444331841d156a26a419b90de8b07251406b404d8c8203dc5e68081009a31941d687170be22e345a6841d066e22b4454847908ee167c4888aa715422aac4d489bf147e437c346869116760afc3ef820f06be436449985831406017482e459f81ee2f34040841d066e198c7e18aa71352437a026cc8918ca2f3420e8337009a3ed44888aa713520d6c56b80c50db903de04080f7178a43ac2f883af21c503de07b83af1f5503de040841d0c6e03dc55a8ab3135235d46a98d031a02223410087210eca1f042cf8bbf12ba2f1a2cfcc91010203dc5598d53122219a42cf40f781ee3eb22dccd93178103de648808101ee1abc2cfd0f7009b17c4026907d0be2013437040f78be210744d68337115a013487c866912222a9c4d4835b018a43ea040c09f0b722ad44d48d750102319c5e28c65075e21743b2876d18be1f844789032810332442dc809f0be2020435780f7179a43fc64140818b72027c7fd80f7179a320c62c859f220231dc74a8b8d169a320c2f88abb12322acc4e08ab51cfe26a419b902b11e230a423284112112418c201840109663b1c1ad8081027e050c101827704da035c72d9046a2032f3455a89a9013e23c46148411074e353c7638c6f040239de3bb8e76a05b19ac8824faf98fa1c1c637459f9576246404f859f1293119420889b281ef3ebc2dc8ffb0c7a17c404f80f717862aec48c8ab313822ad44d4833711e22ef47de846508223904201840109660d6c163813f02860bb418e80d71292267207bc5b9156a35d455d89191352027c1d7885d0c620ebc07b9101082240b287fd09f0b3d348e3058c9909fe348c637509f874e402a2dcc5b918ce)))) (q (q (q (ReplayFast.packedGroup 6 0x7641e38138920b0cdc1d7846512ee23bc448890510ba1d9401a8d330bb2368453ec4d10e05241647787e11122103c5488a8f134e2abc1ac82010e7a00dc69985d90df21c0c35484d11cea22a22fec3af08ca11d422e85fd135a18ec81188ef120a28966118bf921922eaa482c46508ba24144bbc62d18392416477889110371e3453e45fd88ca11d422e85fd0c76408a3f6c8fb103636da2fec47508ee119420c85fd0fd9206e0eb8a248bfb0ebc19b8719041e1db442e8a91152e2a3c52489a7122a34641ae90db019a17f448289e512ee265c385870522311fb6477889110361fb4437889b98a61aec62247ed875e119422e87ed15222174316876514fa30723f6c8ef0fc2227c331886d07e6106420d846508ba0cdc4d389e31a3218ec44d85df0d7e19644f287ed16da2cb48028c268fdb1aec35f83371a32106420d847708f2117453e87770fda155c386904294fb23bc3f0889f006a3c7c19784dd0dea212244dc68911de307c5798ba71e3e076419784dc90370ebc40d885d0c5a1d94622846508ba1f8401a901d1839206e47783f30832106c232845d066e2a4454789a713c62abc68c88a91036198c344893118a61f8444d49318bbe195244dcc1f15e6407240dc89f10de21b43f08c5318da2d045c085df0ff2440c7ff41f788ca11d422e809f03ee2c1c5c78c8318762ffc61488ef0d2a183c40d8d330896176438184cf03b20e2405e80ec903723bc44f8a7d196d07de232809f075e226c3548931187a2dcc5758c1b11de206c65b8ff3135a30d40fb889d1a66176437c4ff3987a0ebc207841b08320fc40fb8c350eda2174548893515d22cc45b888a710de21b46188c390d7e41c47ff41f791de119460d8aeb16e62ba45988b71075e11e422e886d10de30e4618889f0d7e3c7c19784dd0dea21243b2877710ba07dc61b49318d520ebc49889ad151a446c564c6bb18992a3647786951c0524c635483af08ca11d422e8337081e106c20c8a8d159224c4107876d10ba2a4454b8a49134e24541ae90a3018a4304615902311f6031c70191130d7e431c7ff90b71b4b1c9c2bf87289263103c3548931172631c47f99022926323bc34a90c52182224437e8da5113d226e1d78337013e24c45c88b7111de1a544378b79207e26b45c0889b1a1540fe1d78337081e0fcc44f87e11702083c3b6904b16272a4442e4931875e119423a845d013e24c44d68b13187a2dcc5758bf1183630d447787e110da40742248d331e3e176438186f9099e13441c38da1108a1d5c18885c110394076477889f1e3e0cbc26e86f5108a21243f887651da92c4e1d7846508ea117419b809f07da2c4c44d8c01185623ec80e8bb303b20f1c26f82df08b21a5c07387030dfa43ac09985d302161b5a80ec3af135a31c45c98ff3822a3fca44dc8ef0d2a4314448889b20d6183c55a80c502fe22a41ad87f11a6a2a6c42e8765108220fc16f85d900dd2c4e1d789ad08ca11d422e8b1320461a5480e5023980230ac5d988fb21912c4e1d789ad0c6a2c4a7f9c0511615345619788449617176c68a4931875e119423a845d066e103c5468ac9126235d442e876b0eda2c2c7a28ff2961741f43208b130c6a408c34a8697142e2c2c63c8c711b6e3e72811d117203b23bc8628891113e1f8465b860f01ce2eaa802c5571ffd2c4e62688ef0d2a427444f4ac9875e2c245748d1911de1a5469a889f15361f8442e876d15f12a365648b1316a22cc459688ef0d2a227c65b860f14fb05e4512c4dd106e1c0a498cab5115228ac1f984190836103c1d7846508ee11d423c845d0db224c47f98a7d10ba1db483e903f1ffe24f48818a250bca18fa53ec45d08ea119420789311fe62ad44548a2b07e6106420d83af066e2a444d38a7d151a431c7ff8943220617b42f580d7200a240a546c3af0ff2169432d86570bca198c8368c4d11de227c3f0902294fb117423a8465081e24c47f98ab5151a29f27f9cc3d17462fc460d88ef219129f620c847708f2106c5488a49156a22a4207911314fa3fcc88e4a7d927a29f45488a4911522004871876b209a446a546c8a90ff20cdc5468a91134e0ebc8899123041e44541ae4931956a22a43f88a6b14560fc41f984190836103c1d7846508ee11d423c893110ba18d43b2876b0eda447c80e903f1ffe24f48818a7d1096448281fc7f90b4a40fc891501d987a30dc61a88ef2039448e88b8c992045447e617907da2264472498cab5115229ac51583f107e6106420d847708f20cdc5488a8f134e447c83e90c71ffe24f453e9103109617b42f58903040624c481a91219002155c3dd85810cad41f655a88a914560fcc3fc85a50cae198c83e80c50c1e2a3283ec3af066e0d74107907d151b2a3461e507da22e0ebc83e511f8c6a30bc88f9115818a445288fcc2f22262a444d3840f075e0cdc1ae820f223b446c477889f10de1f84629511b98b60644638511984960c7c13d5117993231c288ac60f22271a543428c5aa22318041ad4cdb99b60d6a887c1e705860aaa886c1eb0429442e0b190e8a203270c55a9100a20f1c3c4b4510591f2345a880c4010f4a22aa87fcaa11392194a87dc9a3155943de0ec86fc9c670ea471950eb8d0a183a6e3cdc70d8d438e436886f18ad437e6688964a1b700ec01f8b41041e09fa3f6c86d18911fae3f587eca1b3) (ReplayFast.packedGroup 6 0xe4c55a8abb22ab26a4742891906b20ddc13691528aab231c33786bb0aaa3b028a9c427118e12ca861c20b2185390e1c9845f1c8545464ca831ca29f1e1c4324af7915a35c46e3403195ee1e5c018514d87c2375a8a5cd911119452640783090eb9451e2078663111d45163fc8932a28721c453151418b4a196a0ccc47d06f20664456513f8f9a41bc89ec57d111503e60568144806f11f407c8378806300dc0189120a27710cc48689ce9c0f23c47034efd802a004c00b8efca273139c2af51378652137289ac90d139e10c2577c62b15dd44ce223836ea26311e47b7512f8972059c259512d84aa0c9418a512b84a6122c1c651298422108c1ac512788f63dcc455512588d60dda891c80d0eb944862ed85509cdf1db41078e6f10b9290e521862d00493bf677e8a80a23f1d6c88ec761101e098288dc7090e16240256fc20f15bd360647c8d80a23304e409a81a103bd445e2828503197d44564b38aa0912b1f3c21488949cfb084473e5111847e1c3c1bd80ff120d440e1ed90f381d20daa871c7970aa1433e2938529195d113e226844f00dd43264dc8850a18b18bc5da50a789ee14e284ec7f11081332666489b0a0fb0bd40f682a8a0db089c39b506b884e0e9c107905a9db311ac19a8ed919c12c2e1bc8b0b08d224ca82dca4b13524136393903f909a0d62811c1a503b540761e183c1162940162bb85069fa7437c3924a4596fe006c00c8a449f3710b43e7888c9e8b1c2c19c89e49ceb0f0c1c34d678082330c67bc5a7033632b2585c37905f60dea583c0c706760d6a573c60f0c22060c6b349779f5233da482c04f0a991cbe39787310b2d18563b6885c838b1aa437c4035803600740224033813e0fb40198881006a114c47d841d08ea11740e28905135a18545ff4905838a027c1f68033110200d422988fb083a11d422e8bf90c2b1854482901c8c2b07141f68033110200d42298977160d071604f83ed0066220401a845311f611d422e81c50c2a2ffc4828bb08c2b071401980350c2a027c1f6888108a623ec2ed878d1cea2a84557862d174a0764381870103061aa422c88a90fca3f4a30ac3af038a00cc01a847508ba027c1f6888108a623ec448841d066e176c73a8aa71352340c1ad8201018a18545f88ba3078e076426f870305be28960c184588c2b1e34585851d0062185439c86971b6d071604f83ed0066220401a845311f6224420e8337022a01445128fab1a6a2ab40e24a25813e00cc01a8a2515cd2cee35f8dbe95cf0fb4440845311f6224408a8051161630ea512c3ed0066220401a8453013e23ec448811500a22c2c7a241c5883a401404f403595ce00cc20e846508ea117404f803512ee28944d681c4944b308c47d8a2492ef107419b863b1f5634d455689111f3619bc3f6c87918b100d6573846508ea117404f9023006a071661488fb207d00d62328977075e00cc20e847708ea11e422e8337013e39d45538aa1135227245578b3b1a060d6c888820111f622443c685db0e6e00d43f68db702fa1a2c26d87010d5222a482683c7164a2d940e28bf4a09b2c645ac81c5174d39d604f88fb1122176c20e8911111a198c3e0870303b2014473a502395ce00cc20e8465066e027c08a863b1f562e3c6148d3500a22ab4802c911111a198c802501d97622eac4d6c3af13592bae401875c95cf00cc20e8465013e2bac7e78ae716de30a460d89ad18461e3428e8c990cc61a5c4888db7154e1ce44d48de98402340a575c09f11f600cc20e846508ea11745758b07144a408c4d6903e960f027c019841d075a40745838de90cc62a9c488501d987626b461a4de9875a26a456b8c6f1a4718d46224b078bb60eb447d841d0df21aa458389ab134a34d46688aaf155a2a6c454888d0fe21f0441f87650f0234046918c76960f0eb480e4aeb813e23ec23a845d15d62c1c6f4504b9aa6269c879503f97fe43245d8502387220ebc26d81d91761407619b841d20d137a68678bf0960f1e342ed88fb11222c2c01880511bd207644248703065e1a5c349806e95d7027c47d8891022a01445838b0b15d52c1e04f88fb112204540288033160e34d455689110cc6107444690058f8239d27f9c5d30df139d647d88910bb61e342a78703109220fc39b85bf03a20ca4197801b04552c1e04f88fb1122045402883ad0066107419b8d0316760d6c1008203018e2c1a6f4c8fb112236dc34b87ec960f23ec448847908ba176c3c68b0b16e22cc439b87c10fae36dc3f68b07111a30e434581d70cc62a9c5508c310e0225a44e48aaf0d521c4c32988a90b4a416a583cb3116e223ec448845d0f821f5c6db87ed111a30e434581d7154230c43808aaf0bd61aa448188a90ff2431a019c09f1b1e00ca57dc4ff0c152b7e1ae8d2d21d9206e28f8e7a8bfb1afc45441f789fe28ea019c46508ea117419b809f03ee00cc5838b8f190630a447785fd081e34cc34c85d90fce1be438186a909a207644228bb10fe237a47d545fd97fe23bc8648bb101a20eb4437886d18b231f42ef85fd18de083c85345fd971e206a019c46508ea11741f685fd0c7600cc6008c2b176623ec482c1d9078e137c16f84590306176c3814033875e103c31d89ad08ca11d448288ef1122308c57d8bab089200cc0ec8f1f15a717643814905913a2412019cd33006200cc56f8ad315e7)) (q (ReplayFast.packedGroup 6 0x2a1e1e18ab094af1f0c3838e4d0e4e103c050c20106d102261c3808783f208b2033c3b50c2901960318b7f119a2d9c0508b5f0736019c0428b8700ca2e3c30a8a8f155e2d8a042c46b0e0a1da411f8ecf0e9d01968af806480cf01945b380a116be0e6c0318b7f119a1fc40338ab51aea18545c780851d262e1a042c8ed1da1019e0318b7f150e01965b380a116be11ac0318b7f119a12b445080a7014a2e4c03280670f862e2c52b8843108a1e5c47e406780ca2e4c5b3846b010e0214256806316fe233404491fb1402019c5c591fd11562acc6a9888d082e2daa8fec8a100c6029c05287f10fe6210c4228b870efe23f2033c085010e02240318b7f23fe2d9a032cb930e32019403391fd0fdd480648d8b8ea3fb2d9c04280870112018c5bf87c123f9295e3f8880311562e1c55a87050ed208fc52b40a196ce1c640318b7f014e0294043808500ca022403380a10fe2246c5c78799108e210c47687c10fde47fe5c991fda3f621e450051fb919a19a46f68e16a3f30a7c14e81f90461385e46686af1bbd246e031891a8143018c5bf80a11c2d2d8e5b3846b00c62dfc46688af0d662dda050cb6708d6018c5bf88cd11561e645b3846b156a02846978b6281433a145bb80a501420e4c19a919f199e08d45ad83e3053926de03189b6a3ef05a425a51f5884e0cd41ad48918856028e33f888e80c7028c5cb889100c62e3a8f9c3cf10c947c61cf837ca3df1e044058f3ca3db1de443051eb878a3cca8f4c22106dd479e3ff8cec912323d444851e5882e22328f1c429096547862358ccea3bf1df465351dd86da02f478c51db859612ca8ecc7c30e4d018e0318b76a3af28142e45061a2ce12d2767ce8311553ab61ca8a889a270cdc1d68a8896871e6c2a849d993ca26c466748bb8bca3f2c8b740a391ce2242031c0a70146021404488a123ae22ec5c3862d0c6a18c45b98b5b16fe22446898b8300c6276437d876510b63ab436b8b5f235223bc5b78b931d9e41848ec8b43017a43aa8ecc0a50142095c1e5829ca0c3028c0508087010a022409b813107ae0f2c062852d16ce0cd4213914a9a271dec6894ee7827204dc05e8112942f1f0442148bb9142029c0518085011218b43188b7316fe22ec5c181910dae285c37d48bb917622424ecd1d71dce18b431a8b7316b623ec4ec8b631de303a430749d996de228404480850146029c37d86d71522269c52491d7014a02841d591d91726418430580c501ba13fc28789d91dde08041078b5f0f12094414c4eef8e5221341ae4ee7814a028c0508087010a022442e83910c5a18d45b98b5b027204dc07480dd0a5a044c1d583af16de2d7c3c48e2891773b9c45d8eee9dcf3b9c7788a169dcf2a3c55791d711f622845b780a70146021404486fb0d521b5c77388aca14f153c8538550a3b32a446a98b6f1142029c05180850112109c7608e4d0cc62e2c37d88790dad22ee8eb876710ba18c45bf88bb1121475e46088c911222dfa6aec483077a01a48ea817502f2103426b887b060235741b451d5877a0daa8e9c33110812b8e4278ae2a3a32fb460c8edb1825473e48c84b2a39b0e2c8b58388a397008407751c386da0da40bf91c2a3930da48e3c43d087e01ba8e2c36d06d21cdc39d817f0b26470e173806ea3830f641ed8050a37f268455c51bd8b2a060c037504f8bd6413a8ddc66110fa067c0b981569f83196c329819302c63f028dcc89f0c261ccc1b751b7949626a481f8728a36b1e0c12a875c94f32d9c00d8019003a29e28d9c8f123630cc442446df8dbe1b6c44746df955a246436f51af915635c48b682f3195946b68d58c2b1196321a8d5c8c311a230b2783cc2b182e3c1c60051a98bb623ec38151a7805e00b439651a595a22d6449751a380c229d43e851a18e3e40fa514cb5b0036007400c8a28a33f0cd41c98376a33b402c1bb8379047e03f45d6500b988e402c6044977881e12ea009c01312ed113e009844e806b004c01a47eb80261faa573c01315cd41fe009907e9f3f004c7cf408d80260232045c013011501160098044811f004c04740478026011a024c01300912c0e0098b029e43004c7904db7802636da78fc0131e3d3dee0098f7a9e33004c78c4e1f8026387a65bc013196d34ce0098d3299e7004c679406f802601ba8cdc6bb115146662c3856aa32f0b5c15a519190d646428cac447098a05e41b5519382f213728c8c87109553c8e0be81dc9dfb0e6419a8f2310b9290e67e8a8b148535fe11e90a10e9d2bbe1068a43840a32fa24cc013008e011419a833714f21264504403184120ce41ae4017878a0e3200ac3cd1afd004e00b801500263bf45218efd15de00c28c7c7991a0d3fae7f58d029da71aec769518d90461bfa8c5c7831b294626211821106c106760a084630339461e2ed8548a30b0cdc5445183885619d444751818d8222b28bfc42f019e0d828bec6c31b7d45ee0e884dea2f31fcc4555177862e210a8bac5231e3545ce2e9883ea2e311bc4c8516f8d7622b28b6c18d031e22b28b5c30f04c545a644691679aa62772177c2fb05dd07be0f781e506b10bbe17784b2a2cb0d042f189e4a2c702ac65f51618cde223a8afc8ed1a99457647a8d4ca053108c81442c788460d6416384b2a2b7169c3a64fe790a208fc7f348e391c635f28acc6630df9455e213846b066a) (ReplayFast.packedGroup 6 0x349a97ccaa50e0a358a97bc5db03a21c0297acd7510b920e637d88390df94bce21c843700dd4bc63bd8e0aa5df155c4c84e9986d23a641b74ce78e0e39343e18ce6a5db2f043b68c44a5d7120c1c352e997820ed460e4e31915635c471851db85a2476a973c39b067e08dc89252e587220db47dd52e381ba183a970d2e1178e1dac63552e18ece1db45e451bd98e21db45e7406380c646f28e0c0632381470e03191c2a393018c8e451c580c64712227c063089d1fae03187ea95cf018c5734f9f80c63e7a00dc063003500660318018803b018c00e4f2180c63c826dbc0631b6d3c9e0318f269e3f018c78f4f7b80c63dea70fc0631c3d32de0318cb69a67018c699452f80c614ba679c06319e50146031805099c7018c671406f80c601ba96fc2d1226932f63b5823f197a217296ec78122454b6e29a875ea5b3316c8b78c86a5af202c5c9875b0a6a2e3a96ac7050ece1c92969c0630d221a3403752d182f643ca967c06307ae4134074861103aa0db43078591044601ba009c3c101d2004a966c86b10de31728ecc70723b14b2e1718230a5930ea458352c785ca0dba806c063003a4032962c5bd0b8239b2961c90319860ce481452c180c6089c836873b0b26470a95fcbf7047e31828e3c063238d004e03190f306da004c95ec2e30306115a95dc2e705ca0dc295cd16723c94ade07283d306d54ad64a18960a56719dc775518d904246325adc8c516b54356031801d21a949ce031844f0fc23ce2915c06307161d84915875c9aff089c1b649cba4e62632164c395047e1da4382820f0e52291c5288a531972261469a8b5f0ea20ddc1bd8d7f04f60d641ae85a9032e0b24257816b1266272a958c0630d261a5c03752af915e4ab67418b5e9413018c00d8019003a2822955cc27119631f2954d1ad19054a9e60288cb18294a96031851d19321cd439d8b230b2a0b9403744fb8b6e13ec2b552a38f0e1d72950c021021d03060d380c0a53f1bf441986faa53b05e40ed529b8cde222a94cd16f17b54a5e3168bd8a51f4a3c5cd5295860a210a949c32d05394a463cd854ea51f18d45ed528d8fe62f92913c79b244d4a2e1d28bd2a51323ec8e95287862e44ba942c97512d94a0e11f824304254a060ec8700a4ff261c49340f98cb2194c0ca80f8a4fb49e45ec43238646211293dc32f09c149e63168bdaa4ef018c420883f065e176478f8d33113d49d60e787008527018c1498050a4e7459c4c15271956632ca937c475067a0dfa936c107011549ae0e886fca4d3222c6f58ddea4cf0b54199526580c61bbc0eb8f7b1089498e1298e22a4c302dc0a2525f9d5637ac8f2525d84a20a6a92dc25f0eb9496623a925793ca495655988b09d4b3a9477552538b7a2e3a923d2470c0d494636288ad032e18a2927d1e5249b37ac07b524b8fe60212924caaf139222b4454865305fe169471852478c5e0352922c62f17353c163838f04a487018c3cb85db1bae1be41f083df00a2438c2a784f71c3549065ea833d17a548fe2ee923da22a222a91dcc0f041e2eea597cb2f177148e60d684a0818303040ab523797ae2f4c5cd8bd5246b0e7422f898c806b018c00c80348c8b1914619866f18a148ce129838699933324667523180c6006c00e801914c548be29c922d8a9a153c2c58520a45706b46715229809e0a7a913c04f053948961888b82a44718e45d24b8380c62e0a57fc76915fd00ce1a480329feb23147fa404d869201328f0c39d23c13c3e3cf8f0e9cfb1f1c73e50958bbe4252019c26b00652bbe0168aee9da7232c76950cf8082433a026c8a1009940d601f90349db30e4c76c4e6f875e39ba839c8cd20e5254646689509ecf234c7b3498d91a62632821cafd208540a61d3902890371f8c40d4949919a2522545c769151527d627589f49ccb1c347324fd98ed23f628dac80f236933de0208cf6a443231c760512b878a44aa802c4e72009281e1628a06a1670c24859519783f6465a2d8c54d0b621542513c0630036006400e8a26a43f018c00d8019003a29fa705ce0b20fd487629a8f98a0ff018c00c801d00362c0a762c1af071d36265e6825718ed2e3e0318d889707006c83f4b7f879e3b72506c33d06f5246e1de848f070d019623a8fb680c701945c1806316fe246c5c78ec51419486e00f82211e3148662138e9b87263a6a90bc78f20d9485600f80eca4273c648ee801f23994846462888aa29710748a5520f81a20e5c1ad411788d6045c6ef520d8d6a36fa905c0e907ae0db2904c41d1119481e235919ea4031ddc3ae4ecd846a34da5cbc77910c9239647b8868814b23947e8406580ca2e5c90088e124023b343cb80a49d9b0194766520583f608b2901c0e906dd41ae213906b23ff2a9c4464dcb99a2372a730c45f1cc141361eb80e91f0938ee52489a72099029e25a84bb05e20c72052c065172e1c6405380a5108e201471d51fd803e07e478c4f878a1e182a76bc33506f53b462478e229d271e0c14e4b93901638225b9c43b16e52e2e3ff8ced05f62d7a032c06524012e1e524872496e723c444f4b6f866a3e1a4dbc02101d901964db8b731dae01947718b6e96ef3aa44554b5b8cee222a032c06516b648025b5c10f23992d6e0318b7f16ee18cc3158b5b16e60f3c5588ed696cf0b2c16884ba96c70b2418e49b7936e2dda5afc7050e9d))) (q (q (ReplayFast.packedGroup 6 0x2849ee415782ae030405f8a4d045a0dba9f8c53d0ec621bc43a845509fe148401085430f36211447e8ef523761bea77ac76510ea21bc95493a919ba1aa477a88ad156a2acc6ba8d5310ba0e449f693d127d24fbe3168c3ca7db4c4461a53e994ae4f443168c3888af01ac0368456857321f415c53e594961c92942cc23084e2f8215cc2b927c2006c1858b8f250a1cc40ff53e1836206a433088791a194a1643c8797250a0244187830b03fe007c15c8d0d27d2150c2a293e510ea13fc9f053eb8c7a2ed29f0c30506261d949f0860f10de08043549395012211749d486d527d622b455a8a4b1cfe1ca46078c6b18da311473286350c322eac4b480e9066e2f829f5c09108ba31cc62787290c6a4f4c77a8bb50722122c0ec8ee6a7d319849e5860ea7cf405483953e5862614f412d528590fa4a129f1d30710b933766438c7319ba4ee29eccbc718d631b45fc917927af3a0c76d53d5a5524ea49ca93d70e52291c6688aaf14a62a5c9dc88ad27a24f5430e8c391cca30da9e8cbc100ce30729dccbd100ce30b2942c78d0572150c29e802309fe148422a93b900d64a14036801f02ae198443c93d127b14f864608844a7b3006c182831327b2128c9ef86d4a7bb4e549d493dd27ad4f7e47d8844a7bb1aa43948a47155e22b49edd37d187d4f66189825b060a117424593d90f3608ca9d4d3a919094f66437820104321e5c9ec4ef590de291c6688aaf155222b478a8ef5190d4f669ca86a90eca211446093d70e52291c6688aaf152e22b45e88c2d00ce32129ebcc35188a31cc9eac62d27514f4e5238cd1155e2a5c456885d19094f4600f81570cc2006c1828313116e2112942d285277306c40d48660a50b006c5c7830b03fd0ae627f887d277221d42a2853d0a3a146443c8093012a12ac253845d057139b60268c171776303c9d58c1285730254049801f0eca183c9e58e6d258a4a1436482b90f2e4f32942c60f258a1e5c9e842b9803e093c1e2838b0572085c942810ea7a31d943cd93cd279f23ec70153cd90de36a49cf93a9013e30243188c0ca58b4f04075821d00dd39b673692c50b7619829e5c17502ad0ae60ff82b905294eee9cf8c852776321a9e4cbdf118a2faa9e3cc8718fe3a8c63c4dc5866e37129e2c70d0e9d4f0e61c870d186d4afe95f8bc4a7834c3c9dfc3bd06d14ef660485dd180d4ee63c693b8a777233c63453b98f2e4ee29c6d38d18694ee643e8093003e008c290806b02ae11549d08660a76f4e549dac7291e1e2f941078bcaa7673eec42e53b198fa31bc7828c828987131c2618844a73f4ec49cf8c82a763230c4648c66a75f0f4c87953ad990a2f446408c8718e62fac9d5c7c31cdd4aa69b792a8a75331f46378c77190645e46da8f0e99bb33747a55079a0f231f29d3cc6d0fe631aa9d2c13116294e8e626863118cd4e863648c90a73f2314632539d98fa3c3c637539b91fa2112164c33505914e666438c4d0d66319a9c7d38f18894e5e63086b3188d4e5677b8c6d0e1a31aa9c9cc4b0d663192649cc9318dd4e464568db50e494e3e3598c5ea71b19dc62f5223a4464e2c5d1863318654e2e31593898c5e2ea2911cc43244630ba9c3c33519794e1622e88aaa53b1a1470185db11f643ac94e86faa70733541bb538198f219bc62a537f80d601b422c528191f64a02694c76716be34a442e537d8c5a313a9bdc47108e632b29bcc23d26ef1fdc3a74a4180362902569c8fb15a54dd624584de9d270cc4749537389b213741e381dca6e3103c987888f26df46ac61488c719094db6286854b0b0a13f29b5c06f261e4c5292ec21924b94da65ce863517e54d9e3c792c0a6cb0d144b353638eb61d8c3be826086e3088c1b853618efa1d727f7c13f1fdd4d7e1878260a6bb1dec952535b883a48249acd0fb080503b63088b2301d94d4e1e59352a6af35548f25355864a0a5296dc81925b54d4e24f935182160e326fec80b1bf94d3e21384b4a69b48943b051eb84ae0f143c191eaa69734cc44f51eba45647aa9a4c3051089290600c801d14810ae619582b8a68f12345c783bd091600d41c55345908e20fc1708332a68725c449553419b6e210a992c80b2649473e8e78aaca67f0efc7994025803a006400d8024a67b307446a8c42a677234463c533991ce22fa99bc81124494cd622281dca5f7105c4c692fb13b948ce1df9232a66701bc998c51f0c153c6678c80ef00d208b2997cd531ea94cb63ae825f1c154cae2479324a6534ac430753279aaa260a992c8e9117d4c8e12f849d070d4c861b6836b158e1cbc987531f90124c761938842a2c7079417a82c322c54c6e1ee81d9026545163fd9144a6330f1c6cb53179192013298ac0e506d54c4e12b838aa62318b4622530f888a110c037528581ce01ba136c42705de12cc1ac82c704da458e124928504294236463846b0e921c3c8b142cb884e231c4ef8aa7156a454c25a8ce11d820b2c8d781692119360e2598d8306b14c361e783cd00a14c2e1e68864a6130efc8e15307a60e2e841cf8b9ca60f0edc1d28beea60b2ebc1db8c26a0471c0c81186f8a6071e5c6a446e191a61b828b1c42707260cd44558ab515662aec4d48e851aa624641bb83791d8232c4163835b03de05b42c09162a603073c24f810b03654bfe1ea8cfa9d471fcc7518e5aa5fb1a5c7bd52fb9aa6) (ReplayFast.packedGroup 6 0x4b963b284ff25524ff42a187810f361bec37c939528a64b9494e93dd1f7a514442e8a9114924fdc3948f0f28b60ae29fbcc0f08ca308a94ec60f01c63bc48dd944525394b963cd87810eca13fc9fe852108aa01ac33080c1033e0e3c1c481db046a0e441e0885d27ee2a5ca288a591cb62f24608803317c5004e43a92a909fe1d949fe80130f021e6c9ca944f197639b4587945f28c2198c9728e1aa8c33bc4648545f9f4e4f8c54b8a8f14b22abc65c91d11cd23e3c9cb900b1b2645e463140138f3621d43b284ff25524ff43c0939528a639b458794590b22386c0098b14a8bb305ca2dc4651855516664894579de22c52a2ac7f31d55514e9548c15185211949d4545198261194613544f982a2ffc23a93a8a89b083c5f4544b8d1e386aa24c3291089511e3428e1aa5cb18249724cbb982e320c5e78c0118560e8c22f8cbaa5cb50ec9ca8f11154e292c6ba8c931e1e1ca463e8bcb04024b9430a5445812634329dbd3b70f86334454b8aa910ba482460a544388be308a788c4cd111e3bac7885237a46e2f7a185c30b060a0ba2a20cbf907322f82a1fc689192137566ea8edaa12f425c622538798ea2f2c9c38bfca87b4ebc58a543ba876319c64188d51855028643e80a0a87750ec61488d318c950ee46788d1184150e60d68034a86f2a146045435982a24445f35433874632f2a18cbd117d63eac5da542f813e3062a16c68b00dd50ae61c8c3f22f230da9ffc18103060dba5b5c09316d54f561df836c898f302407e8b9e81431e3405044c5898a131c38053cd8c7618b45d253a59876312c9cdc62f17614dc61e0836c814321e40505349883a105c5eb4cbb982e300463c8c8319762f3a266cc0f1306308a261c313269102863cb80a082af055c63388cd1855055e46388c5184102860ab85430a8a21d405085910eca13fc34786851b524eec266860908ba1e043cd9395275239b49b88b0f261e4e6c2558093103a130c1b5539b8b22117427f93cd261e47529b8c4a7035a068c9d244cd8142055c342854310ea4b4c34785450f2e0c4c04893710946345426184cd1dce2c529b8c3050626122c9cd4b6b812a12aa0abc86f02ad197e19793fe82af028470d854310ea055c0d88b6b0cbe00725b5c305062602540d886d50dd221120abc4ff0142115429e85431c36055c3cb88750cc61d8c011802108ba1d943c0879b27aa1fc440e88270126129c255937127761c0494084c516d54dc69d493711f0622ac55a8d751a0232441c8928116d54f5601185c3003a068c9ea88c10e024eea9eac1ad08ba4ea49b88f8327aa12349ec87c3285330e4a13c62d18914f567c1845d094647341c88d0115222a3c6a98aaf111e33b478887c3274d055e3cb8156a6e34e544458aa71542292c55793f10e4a4e9c455415782ae1d8e61e8c4d0c5a320a0abc0a10b220c4c29e830f0ec60c1418584ff0a8621d422e87650f3621140ab88c12752198c9fe93d511fa4f74100868b00de0ba49b88aa71542292c6ba8aaf1a024f2c67683b5274e3c3c5e540a190f20282a12d1c706dd508e62794218c6a2ed2a0fc39f10b950767419178a83707bc1365419a2f2304419b841d22024822a0bcc7f180231e476d8bcea6b70cdc9ad51d1982247445dd5415804a18b454054139a2a01ba805cbf320162f02a08d30f06dd503e7de885ca81b30545f383370805502e06f80c2a8133024a03c635173d02863c680a0a80b0cdc2088402a8071c347e59178a7cf30fc9f0cc4f0c5a32129e5cc2722f23092050c87d014148ee3f988b0814321bc05042b9a4762f52050d3e110ea4f2c05088fb057212ac18983050a862112946d28d17c54e46601839917d50ae605093e110ea4f2c15c845d09fe1d94245910527ce1aa43648a41003a00649188a21201a28e446187070f864e429f3d3e1279e028205fc3bd158d028643a93cb014212ac05f93cb0956025436a40a1a7c221d4050845d09fe1e0468b93950eca4eec6d493a9162a1e6c7788e6d161d4f863cb80a1279621d425380bf08ba128c354830f05724aa427f876522d60e44307838b017a143c04653d3a7ce03da9e5c09327c102fe04a8d0d0cc2028404880bf0c1d4e76461939ca76331fc9d0c7f318f14c861eb836a814321f40504ca1845e0ba264acc9517fe0e4c6144c95992a32828b5d3d327e222b455a8d7510ba4ec232fc7972741028605085430a7a115415c84ff27961e5c32f81a9017e21d425384ab08ba1e043cd916b2806170c41386f9279a0ef49905403806a2074261838aa797028443a84550cc206c425384ab2796345e47b8d16a79721d40d884a70956150c22e84ff27422e3c01a934707164f2c9e6c8750eca1e049e653ff91e221129e5c4c727fd02fe05f93caa803268c42853ff898a1c0a9fec86f10ea3c546438c2d1f064fc465591e481431e5c05053fb980e30349fcc639173d028629e830f06261d8c182854308ba211405093f727be21d427f8765279b1e6c9e653f78eca13fc43a886f11821e6c9ee53f5987a4fce3168c4ca7e33d2c64353dda7524e547de93ad10ba2a445478a49134e2abc45593a7276e3bd660b8be918562a945e740a190ea02842518157860a0c4c2a193df1921028629e830f06261d8c4378875060a024422a82b908ba13fc3b2848b25524fc4035806d08ae055c3308ef5077e)) (q (ReplayFast.packedGroup 6 0x2f2a22ac157190e31a44698c2c81431e5c050426591521fcca6340a1a91e5344a47802109f202848dd8838814321bc43e86a9291e008405084ff0eca099443a887927764aa436486cd003a0ca428885450a86143c3c0879b23524f7c0ec922516960e3c8b5845520250996a4794d1291e21f443a88790a221aa401080a109fe1d9436486cd003a15142a1850f0f021e6c2e193fd294a514c7829475297e09941c88ab515660e1c5258d751aa608d49f493c68b871b3436486a911f60ca48d4884503b24894087838f0b864f9aa21d443181d51d6a3a88a8a9b3535c6428c29119a3192a6bd4d71196232461054d798d2235461654d597b2083c5df54d390ba2a3c5578ed5115a1fcca5954d18a1e3242a67cbff08d630a2a66cc231bbe2fe2a65c20f1799327e64f94c9873e0e8c5de45b38b66170442254c7984e377c5fe54c58c5a30faa47c87d291d530e624862f175d53060ec93a4a97f503c5488a49272a52dca52928d0e52083ca5ecbc90fe62f2aa5dccb91dad512640988e9289152e65fe846b184d52de7de8ed485630ac40ff544da89a2f3aa5ac8fb0df152ce612846b17f552c649a87b6a7b32fe4611846b27b152be21a93aea95b308c3e18c26a95719dc61c54a984021cb2a53cf0f19563932a4ccc83179e31e461587f3293152966378bc718464e9ca4c54a398fa309c0338bcaa943311c5e08c1d1892492c5f9549f986e2efc60d8c3924962fc2a4ecc37293718b46235499876a3b52a4bc25f070d4ff643c93fca92b3a1c1bf549398d62f246128aa517c55246612845f17f5523e3cb8012a91b1e2c009548b986e4fc69f88c78a49b49344c15489930637ac7555483911e4d2460c8bd524423012993d3272905521e60394858c5a3022a41c85d076a51f2785c23f1e1552064479349181a2f547868c04a8b74d24a2d8bd4a8ff042c01a547d978218b45df40138f1a004aa3dc0fd1f7d32f66098bcb197a2ff2809cc1518fa2f3463b8c3b17fe312c19e8edb0e1a17748095479982631fc6318c27179641cc5d74129870e04a41c7547782d212eaa3ac8ad28a21fcca365473983a18b460d50a9a1523062a38c8fb24d551be60b8c0d0cee301aa36cc1108ca3092a35c46b18094e4e9c98c84a15b42b461f54378dde137265dccbb1d56305ca1b8c0ca8d3039c9944cbd867a0e8c65e546797d60eac6165465a43e282407b8a40a8c70efc1b454618326051a9d2d3a51ebf4f347af545f880e100c17b82aaa8b7109c6025457900a22faa27cc0917e6307422f900aa32705fc8c954479d0a270aa1ed343042541fea1e8bf096070cf45ff425ba0fe096c5814cdb99b62172a22c0bd008950f622f8c1aa7e319dc63053eb87320ec45ce53dd842e0a529dbc21703fd4eb60aa808aa74332ac904539d84460da2782cf0528a54bd69048bdea48316ec686401390f2004a77ccc0508d62fb2731c1d1235137569dd809e9b8710742034cbd88ea32f265dcc2d183a398c610453d9df2490215dcc4918c651446c9401390de004a044c47517e1004e43a80a109fe1d9400986a90576511c36685450a861e043cd808922d611546378c7d179a320c5ff8c771baa3c3a22ad16b04ca2304954870303b2370a132d16b0a7a09942e183911dce07647348cbb156a292c22a93eca2d74e546398c19190a313c64393f11f0631ec5e88c03067a291c11f83a31fa633765298cb915c61d42044d3950d921b34a2386a909fe337404488c125521c0c0ec8dc3160a2d345c68c1518de31f45e68c8318ee312c9ce87c30fe6291c7768aaf14a633942938529116240243db90c707f6240c2f48fd29b87230c566cc4d09ab18d45d9408989fe511c36686c919ba1aa40448c6f18fa320c63b8f0f0fe6370a044c4ff288e1b343648cdd0d52022428c84d511f646a40eb806f22d6345226ac4ff1e0a0e447de8acd1de2043c1c4408989fe511c36686c919ba1aa4290806d01121354972c1d92351135603684571e0a0e447de8387010e0da2044c08911f646a426a884522d71fc491288a9070e2ad41c892f489ab13541948f49806a0e22044cf0507223ef404492129e0b45ac42e945127ee2a445478a49155e3c3c9d088a899bb4e546428c4f1482337446092a90e0639b60ec942099bb4fc46688aa9190e32046428c73275a337472683bd11f60ca47a44db59d0622c229ec53d182a31bc63e8c8317fe1f0c5ab8db51c9514f61328fa71de23eea132d16b10ba14f45488a4904c90aee43a80130f021e6c15d445588aa3c3c1d18bca90774fac63445c3a89e170c7d3885c85774e5432e8b151b52518415d45c395222a3c5248aaf0b860994456453d982e11d4600426588aa11d429e4013802621d413285911c36511c3cd87811b524e5415d930f28790aee9dd82ba84cb004c43a80a104ca23ec413c5430df1099627f87652776324413287810f364e546d4944f1cda515c58745c3982e31e463f8c010fe632ca29ec53d181d115622a8bf88a7b3c14609445597fa3e94725426599224eec6d487810f361464307939504ca0aee587809f1cda3052132cd3d258a038c022401390ea02840099447255213fc3b293fd25ca14f42a187810f361bec37c8cbb28a6209c41d8265253a4f747de8f8f28a24fdc9db8bd484cb148422a806d0cc246ec2e1819f003e006413282bb0629) (ReplayFast.packedGroup 6 0x4e543b2864113ae2a442768d1b90de31e24ebc85d07722eb4a4e91d1272d13b63e186a915fa2d145c28a491aa624d48ec8f0f1dd6393416682050cc615f40b7892f00c2249c4c789fd07de33ac3dd87fb228a0aa435b841718c24f3c61243ef8b4644e2137c12b0f1a1d9432087f327d209bc56a8b5d07de22a455a8e7f1cca11fc4378bce88ff22a455989351aa62ad45258ea523b23c3c7268ceb0afa0b340b785a11a3644e21f7c86f16ba2b545e783ef10ba0e4452b8a551cca18745e043ef95222a5c5478a491aa6296455791d91e1e3bac7268e65171645e4166857d02de359a137d39507de21bc1c8939504de11fc5c88a5714aa399430e8b7484df0ee43f988a91d462ad41378a4b23b21ca45d984ff194a4fd223fc3a3076a1fcc9ca864109da29545598e6522f241c45238cd119ca11fa276c3b90c8229246a98dab09da2ecc9fa91d1273113b67878fd91dd639342be86db0bfe05bc874447f8b4e187423f82f719be41ec275852b0abe279c4f8447f8b4e01040cd8083126e275c4f9847f09da14ac4b284eb07f61ef2838ce5b1cca09bc30e91d91899295e5248d5314ad0fbe43783ee8c4721c45b443ef90ba2a3c5579179152e29647328a91149236ac6a987f31a5208e411f823d1daa0d241f784ad0c462d945c883bd14ad188e0cd85a7126a08fc11e803f010624dc4eb89f308fe13b4a6a89e487df1904a5b819b0b4e24d46a9803f19ee24dc4c489f309da27941f7834700be0aa483844ed8b4e188c276852aa9eb0ef41c354d5868a0fec81a84eb19bd52de5b68eab10fa2da21f7c3ed07de3934a2e434793ce26241a353e98f1a2f1c3f9812b0eca4fb49f483b50772308c5d59499a75e3294a1fd30f0b26004a9f4ced50d524e3c2ed86850df64a7694e860aa76b076469d412b90de04aa9d5c8ef113d3b0e0cf817303b5243e4778e02868f0d1c006855f0f6a1ef43e3907c87eb41f43de412b8f1a1d9409584ad07ea2d445c88c7918e231fc5e793b117d20ebc42e8ed51a522a5c547823d047e29645578ec31cc90fd609584ad0f1a1d941fa890f18da2f945e583af1a022a444d38ad710fa304a9c3c9ef0a0d3e3e47d8cbd8d0a380a487d395197a243c1b985f1272a19043f98f8f0f864e1c52a8ab31cca22a430e8bc11cde2f6a9c3ca491aa624d49da91d91b563bac7268ceb0afa0b340b7900513d227bc4fb806100ea44e27c7c7f317022d045e38be1075e340476a8a97151e29645578e6526f23b0e8bc85a7033600cc4ea43f5a8524e541fa8cbd97922f8c9d58c6a87eb243c9ca87f310fa32f45248d53126a0fd49f64cbd94aa2a445598e5b10ba45e411a83911d850fd63e193b523b23bac72687b729aa0ae41fa85f9150528ee2ed9280921f21f465e4605841e4762095c78d272a1d94320943f281e2a4454b8a49126a29640958b9118f231c463f945d18562f3ca4c93b117d2396c732944d07da11b473e8e6f0b4e33dc39487c51312279c272907d0abe337a095c7650f1a503c54889a71aa629247de93950c0a04ac6368c2717ca2f2c9f493b5084e083c33184ff14760d82095c6410eca1e34487940f151e2abc54b8a591522354ca1f845d1f1e1fcc72d94b7046a1aa443e8f111976198c09546058eca1e34a078a8f155e2a444d38d5314923ef43028f8f0fe64e1c755934918462ef44d68bd6a70f1e343b2940f1522354c7de8a49134e1814a1f887d27ee0ae48ec4605a72a31b46138be5179630e49f493b5084e083c30283609f1f2f8c6128c6b084e393a487d40f151e2abc54b8a59152224d46a98a49287e4e549ec93871f1e52e4a599417276a2e2c8ec88a70f86396c7328eeb1c9a13942be82cd03ca33ac3db85a7121e0aa2a31d3470711115e984845728c553ce1da83b7173153c660887f3182553be6038eab183553b65368ab691ff23fc4f254eb821201126e3cb75166a371aa74c70f0e99334e4d38d532412340c3e08cd2a9cb2f641cc8bf0a833107419b8400a2231c4488853b3875e0ee45cd4081847a0202707cc15179a31f463b8bff067a3b6c11f847514ba26e41bb837f07220e8407a8e0f176147463428ef0997b4ecc5488a97151e35d46a98a59155e474465e8be517c62f4c76d8bb6997b32f45e494e518e932f665e87f3283232cc0198bb8a9cf177462554e580665062a71c9350f69533ea678c84a9c3204442245cd8b9a2112a69c497092a006a9c3cfbd29a652e49c354df847e3b6c19a8cd722494e1e9c38be49bdb37b445554dda85a1bf2a6dc3d326d5403600c900ca85b1a1ca1654d1890a44daa46c933132a0c7aa29c6850c1550fe7de940f151e35d4557943e82570e1c1c783eb025620e2a1fd3cb11564a349fe9179170a2d1457e82cb18f14ff65c48b4916020b2c63f445b85c6116a993cc771cca31f2782d1571bc902863c080138f2e004c050943f0f2e004c648876509fe523400980a10cc63c143cd93270a865342993c87510fa21e495493fd264e514aa68d281274952fe614842717cd52ae7c790a89e9338847a4548d90fa1444a465327a64e1d8aa52c8290e014c9ea43932728e5523e37a84dca7d332045f29221184d4f9e3168c36a78f530426e40138f2e004a8ddc7c31845004e43e850f002545ae7528be49e0b19740504b4ba956318a2e1c5c31c962f922e1ce4b20de))))) (q (q (q (q (ReplayFast.packedGroup 6 0x55365918db6aa97137c26d832f08b155268058bc107462fcaaa3c875025555162c9860a9d5b0cf420e8eacaa873c2c5ff5541875e2b5aa9fc01b003a2882a9ec7c715150dd63a8837512cd2d2e5a58c7eaa77024c04a8811094222fa959cf1128de4e345a587c323ca306c9598c20aa73075c37f553787ba137aa9ad349111954ce3489508aa63260c604552f81ce183aa96c18b038d399e7339178aa4b2f541d88b9eaa1f3f947fc429585c60b7c14a54dd984a0eac5f1535587ae03940ea8f84a5774aec969424d849a4d52a60c3991c914f1e1d58b9aa4cb05e40bd836a825721bc0954e6d8162035a095c79b025632149e38e6d24c94f1e095887d1832321c3c68bd118e631ec3828c85185a4aa49dc8417152226b45248beb00264f1c63493db0c7a32945da53c7a8a64f6a736cc4f27b61a1473691a8a737395c71a536591e2227c27081d3196d49960958da8a103414c9b289009fcf21e46404d1380160d0c0f38401080e118c0a345698a4e256a095c86f0255141622e9256886f06c4840412b8f1a5494637812b11824eec9548c830a0a3f9c36686c9201a312c2078c770e0a1e6c2ed8bcd0ad231f43e18437182a49948d481d917624e949cd8d1317cd4e6e987851928a5499620786630d0a1a1c4498c3b261e2a842ee8be720270cdc4b344378fe60ca43828765086e4bcc21a950f285a2f9c6f08a4714a6339472d87b50f6e08d42a982a1062a207c05085968ad3176c36686c9201a15a4404917129ba1a2c8d44fe782564aa49dd88c1197a383ea608d3a8a0b04ac95493bb0f1a549463788c11fce404c36686c9201a0ca43428c8318ee1d943cd85db179a1c0c0ec8051176245c463e87c310fa30542828e0f077a122c26c517186522024932501382564eec7f388c119793f9ea928c8302564aa49dd878d18de31dc46087651fce31f43e191710d921b34806879b06522f349e38c152026122c26c8391077a4e6a9e3c6c92a1e4f1a8b8d52502564aa49dd88c122e14e6e5f3841d230945c661d8c4b1a7607649cd4fe7aa4a30ec09592a927761e346378c770e0a23042b491710d921b34625900d0bba0ca440492650f36138426e9521179a0e4422e848b182a2ffc19e8fe6a5ef26c41bb517182564eeca9292a9118215a48b8880710124bdc806552590de549409588c311824eec95486850bb61c0c62681d909a954964379524aa5732dc0eb8702aa53232ca3955278fd2112444f4a45803a2912a92c12b2a47230c9fa5521a5e6121426e50579492269c82b89e4a9cf539c4b4551988ba119423a8c292a322ffaa8fc411075612caa8ecc09066e2f6aa8dcc0d066e2f7aa8ccd33078a381aa8bc169014d54565ea80f717ad53e6104945ea87f3a0ca7c53a986620f4447d930f09b115a62ec856882571e6c09553a19cfa32ac7cd53278cf21f34445503396be0bec4554f8f887a4e72741c7cf2065290e7cd8926940b23ec69c483987ba076427045c9830201ba282cbe7083a344a23fca050b9104ae437812a868f180c1ae412b82561e3463787650c82320c43c847f0d520d1c282887d182a20e47c78dd490731aa441c93928a0b31f43e18c770fe630a492f887d182911fe63b8c7d0fe62e34582847f11523a0c993434798761e346378c8318fa1f0c5e68c770eca0d1c614887d182a14145f393a11bc114165828b4d171a31dc63e8a4317fe1f0c3f987050c820ef452b8a5515664c9c9bc900922f233dc85a819b13ce312c86783451fa625a428283ef14d633aa521c7c30e0a3b6c52a8a491aa6459478784ed1dd6140c33f8a42868f1e346378c8318fa1f0c63b87f324be30541a38de1195633821a3c78d0eca19041f68c4b18ee31bc63e87f3010a320ca858705171a2d3458286c30d8a17741a3846d195a26249d482a9201207cc5418a54a7531f0c3db8ce714d610ac525943e868f31dc63e87f318de1c145c68b4d275245e42828ab5156639fc4b489351cb64de480483471959544e55382cb139f11b44e755118ffa14a43a6550f890a121c806550d892e125480645c9995a17240dd86e4aa173f6465586b6aa1303ac30755078c7a2e62a82c16d06c1540e31e8b9eaa03026c04e84b8a1ab006486a54ff813e3032a7ec5d70b2d53ee1028282a9f3419c7ff54f78c6e3082a6ecf7b282553565b894b78c5a2dd2a4cd0a119da0bc417d827aa28f451c37f45698fb602842b4543f89da330a9f4c62d17811ade3e7842911191ad635a86b7195a330c94ec67b0856223a095c8790255481611e87ff16bd478e2c08724a2e3176c47d91710fba34528b8c06f03ae53722b4c7db0ad21a1c2cb513d953624645488d53085647dc44751399aa629243e6913d25a941c6020803f0ea13a4631d8ba09b570c6c8f1426f8c5a30d2051c42f014504ae3c69395025609bc63694291b562f2c3b294a310ba0e441dc8baf194a50fc8794dab952229240098ca5175e514c31e8c6280271d9427f8e910025275e16b9204939f22448b848398d0a4a7441c44ed8a0a1f34392426f82561e343b2826f179231ac27689d7139e346a4ebc7651522019c42e8c2507722eb4a4c949c939f2bf45a28b85069229246a991d91e1e3bac726820d09fe15f40b789cf156a35d442e85ff077230dc6528bac939f24344e78927115222b43fc91451ffe11bc21844ed98d6) (ReplayFast.packedGroup 6 0x332619582252451243e48795cb1992344a707ca6d12c9344e47d8e0e921f572c6898689121d344e6648c771a261c3486b55cd8a3601ba7c4c5db1f113d66493892b120225c4066835b06be0e9c10a4d13999230546418c290822572c19b8c4b1876177463b8b8d160a5604320896710a2259455089a5134629647198bb12b9a22344c188910b0218041ad835f07220e9c10082cf179a2434495804f12b225c414d8d13046a085439087510bb63d62ae6c8752551118e2319404ab9733246484da38bae368a4e7c8c7139d24a63fd89289977055c65d5139918644e298bc6d9262d49ce3c69272a56f111495b46b7918e1ada6aec43f1ab94e0e1bc810101fe4e0a832c5ab20c9544e4639512a87f2314a1f46b5919a1ad2494c8c5125132ee4508cbaa11b00fc84652fb91a64beaa85c76d20d51b7e46786dea35f02748d74f35a34e3cd254ac39315294f4e46293d280672284019548d813a5232a6fc3a729bd5226463950aa4d3231ca44524d918e4932927c8c7249d45c6463926897171d9c5c546f18de245c2902c76924094de63869378a4ef23ec93b52d78f024b5a8a5c33722955726348952e8cbf1fa432f4dc3866e370a980c6d1260152ae1f694aaab7b12b4ade552791e2549aaa7c8e92a9d498e245926287df15dc1f74c95869232528ccc3bd1c1913e627c919880c70b9c031522987ba48a2ae3c09b013a12eaae2c46d0ffe22baae1c7f7048a4f12ad6c6b31e99567e18e84b6ab3702b4a2f4cc990de3322aa8cbdb17be522e3198b9aa7f756b4603538986b6404c4d251679866231461f4f679306459c7b352459a8e089c14f829b064a09a2862cbf71e162f12805c8f910cd39562f48e549a8f08848e24cc9a916566ca458d471936522cac093892b623324aa84089811230fa664d5812b6214f46a48879199230bc6048bf317b6313c5d28475083a03441cb835b134a32e47b2900a99935604ad88cc92b56301a664d5812b623524862853d011249145f18bfb175a107423a8cc8a48b5604ad88d49218a022429e92452b0256c49fd862f17394fee20e85dd2b0256c447c847519922ebc54189b110ce3d941c8919d1731332606883971991022629e8c3715d22dc45988bd917e2022461c9579174610745b7839713623a144d389c115062ad45838d032832179c45881e7054a1b0c3628caea7133f8ca45958110ea23947b293fb013e4e24acf8c42a7134314ae188c52711570e6198bd917e202245d188c51bf63a1c5b750c5a18a30faae0c22707b24712ad2c29f05360c9c134509d88ca231c20b89df154e2ad425991e511560c5c3e0909ca9175694a4555bf8c5e2e82acec4652b3956f6abf839d173556ee16e8848a9175604a458dd92445522ea458fdcab733f6c606548ba9161154ac0809f2b52488aadbcc33185e306c61f8bd9174611944a490151b2556d61ed8edca0ff0f8c76e498da0fe2fc460d8ba3073a30cc6178c1b17e22e8c4c695b39aee3942921c8f9248556c647c8868ab3b105c19b959c9ca30cf41ce8e50ab5f18bc5d655ad981256ae3178b9e9a8f351cad2c8f52b02217aad1c8f510cd26d638289b1136a3a144f28a59156a179c2f495111b323cac66a557f87260e5c5d0510ba1c2442c2014d479a8e522eac08d489fc30cf48648f0a9ca730146118c272692394a6a3d5a50722351ca458fe118ce2bd459e8b7d18be30cc6068c691842310c38284650bba55fc5ef951b2b4325a4165557f87860f6c5fb957f17513f8622a8fe1182e30f46388c87189a4e6461587050bba03dc55a8ab312d23f9419e8be9078630027f0c4552b423f8433b95a2ab430f6c911559d875203442dcc5b905955006a008f30aaff0cf44f289b123c1522ea4595a0a57f177407b8fe515653f8643c957e9a8f566cace839107be0f241f08fe118ce317c6068c6917be2f145fb92bf15ae11d46a38fb6ab3b23dcace559b91ee566aad4c3e310c9569e3b491d8ab4b560443255a3ab46569404f8fdaab47568c60355a587c6488aad1cc3d187e30bc60d86b32499492e62f8c69178a3084631924b17ed568622a8c1118f231ec9cb924d18494fe62ca93f8ab3b560443353f98b1a21227f0d59d1fc24fe404f959f918a563aacecc3d180e562461f559bab02352a84dcc1b21363082285cc23181e2f846398c3518be2eac232850aab3323340265597872a0eb45ce4a95952a467aacacaa11125564e1878268ab23305c61e8c8718ce2ecc6158be928ba142aaa8d5511765563e61f90c5189d5636a228ac6ab170b7416f836eaa7f0064a9f5589918a027aac3cd9d06c15616743837cab0707e402355818f2e551aabfcc3d1836301c61c8c35187e55e43e1925f918e497a756cc0718722fc461a8bbf17b21f0c75640898112301aabed28d17d555ee9d38c72aaf330e43f98c3eaaef0b7417184dcaaeb31344678c42aae730044678bf6aae318b4603556f982e233c606556d98c2233c63c556b872a2f9aab4c0fd07420deaab3c9c3080555962488493201948fe33b923ea6b30cf420b91e508be4d62ab1c2290e7955865f28e41184d557e2dd856ca7ab089c9ea555d8a5a487c7208a08aab718e45ce51e38afa478aaacc30b0941555e0ea86fa9d673acc5af5555834606b409b55538656135aaa8cc3d0c5e3132aa1d54318ed553e4098491117d)) (q (ReplayFast.packedGroup 6 0x101ab21c84f080559061e08388a6774cec6124cd588d23352b1fc32d04460a7ab1ec21f0e6d58ee196829f05ca210ab1cc3d7258158de6388be91cde2f3ab1ac32b09ae0a141744ef5934e354c7888ef518e14bd697a8c0cac6731f463787c3190558c62138cdaac5f09549b0562d8a66151ab15c2550ebd58a64708fc899430af46505627874e2e62b12c17d0c1d4aee77880e907b64aec1ed8ca501422192ad9cc4317ee30345d48e511547105c55189b0a46b56cc91a561d8a7a2a9c55689a91232587491b562386f235dc9a7562198c2234c612561fa9263042b0ec42706b1586e9158f329e333c64563561987b62ac240cc8190a6e1d6ab0bc8f71a3d585612f875eac273a147244e259c4a006a754cea9115158463e09074ac1f30ac2358c00ac1b16f42e0875aac170c1c181875cac13313c5f58c0316de2ed2b03d5b111f2153c7b18050ac0b1d644215603abfa2e3c671875ca9db1ed4a7688aaac03011c0248760abff483c5d4534d97c20cd45fc425ba69a096aafec761244a1d6aafdc5bb0b6e1d6aae7d5bd2b9d57e697984daabef23d479b45e391f23d8cad885e2abeb363c84655f38e1a1eda7e5c3351f950c561508314abe33d746db55ef915a37ac44651bb9f4a52e423591baabdb14b486a921f003a289c53c94df1471548607e8ba09dcb231c772432186425482af5c9a51d35483e19a920eabd345b425a5579aaf230daaf3cb0116922e244c855e595f22d045c08990abc70c9caf0c2530539577e7438e68a18b30348628c20abbb212441f83070665576e3e18be49697223c4468b4b0f864e32aecccab0e55575e13295cba96622b2a35c3791f7e51aa079c18101e53d0e1e68f42ab8330947518c26a83b50747324e4987263922adfc2250e6d125624a849717060e2aad7c045008e0e2a744ce89115536466c8888e8bc323dc2f055ab87c23b72ad0d0050e5539c64708e70a9d30d0448354c388aa22a2a32c0db020e030a9dec7e31e714afe034822919e51e4e3c995c0a217471c8e4836b04520394037509d8e7a028439b508d90fa572a7eecb7f18053f3629394e899830f346604f138f16167a6b1c3350726358c68d4ead866a25a2719cb7f2445380648c84b88f3b1e74ad44d1b866a11ac1c995a09a2737ac7264a09866a48f2487c79711ea176c43391c1214d1b2e19e8fcc8bc31e2c4334291a46a2e92095c3c31bcd02264878089187631dc60a82910d9a1b24365900d0256178450487050e1a31bc63e8ccd91f60ca43eb880910812826365812b066e312c63b94e714d62a9c43786cb190a1b34364900d0d52320c20e85dd1fca0cdc4b389a5156629541758b4d171a2c1447d83290bb63cf442487f110121f044588c7d11261edc23a867d0cfe0a8c153892f1ffe25ec29495110c021d541af8271048d1786044890f05221b2c60a8c3b1896177463b86a90bc21c14387871110de3214614846508220cdc5a68b8d160a320c954924f249a03dc2c0867f156a2acc4d48d53138243847ac45e1990a30a47f28ab301ee21bc9544291992202264878f130d9a1b242f0808918222824382870d181e333460940898d961b2436682911a2621bc1a4870d0112453443c94c2852321bc42686cb0d921b3436c86a90c823f741488afd170a289c63d8c2518f20baca36924d249e231c456867d0cfe2acc6a989c121c25064497898f140d0a4632086a90db21b2c7ee86c90d9a1c34382834911ea1e5c4338d1b1c660a443e087d718fe493c613429191ea1e5c43385db1c02212439b801b05ba0a441154e3387221c144268c7118462e045a08af92b3a42745678e851ac742348924d1b948231cc6408ccd8fae38022f0c90f1e261b2c35485e1186e311c6088c7b0bba3f945598ccd1a2730dc623914d2b5d333661280f7118e346a2f0c90f1e261b2c36486cd0bc230249de8a09199a3064603886f180a305c1a488f51c021e5c3e0886719c22a9c4b4853d079e56aa2f0c86f121e3c4c36686c90d961aa42f08ccda29a1e5c2ed8f650bc701448534089a57e30f461785e3186a326c3c588792b6202222f1c719065223e43cb8f3d10ce3d9440483c91d59178619b86d90c823f746668b75189e2bb459a8c1d189a49342328411118e19f433f80f7156a2acc4d489691aa627042f185e10bf64384200835f1256079c4834ccd8bba344c6b18ccd1856321c2328fe5156622c443c93b0999b23042ee8337083a259c42889a5137238cc88588c718461e2c79b8b7f10ce2ef4a558ccd17dd442e6b48c729c67519446395be9ac723042ee83371ac638cc6158967134a2a9479b8bce9c6723042ee8337083a442c4b389a51c66231c3cb8e011e6e219c3e08bbd07222a22719cc2d154a3cdc5e84d638bba0cdcaeb8c2b176610446b18e32abaf23042ee8337083a259c4d29465118e2e840688df106b551966168e331769442e52088c7243d344e2ee83370692344c4b389e515422acca9a94650f82380647a87970bb638027eec33718362dc45748c3f187a1044463924d08ca493c07b85811566354c4e0910a9e27243cae98fdd10ea21bc1a48455013e3c4c91155d5956603daae9d14d244557463158024a57f006400e92be9e27013c3ce8fb30daa06bc0d28f12ab9f0ea45ce52bf80362a027f6c3931d360d6c1048fec9a2730ac62692bf190d) (ReplayFast.packedGroup 6 0x19bc60d48eda9563eda088c77f0222217a410d60b1c3115ae88e9002856f56d4911411191ea238447688c10efe58043c992bf1a1e0444048856b00d60524a05946501ea06b40d7810d04c21d743f888031042557c15b8da72c0a263443f95e1156238741c886632c6a272c65d8ab51d0a3efc7ed456b8efe4afc79c41118efe580495f856b1e2a044479ccdb71e7201ba78ac75d2246203c00c456ba0062034b3a41118efe580406f806b11c223b43c98759172e0f0c1ed8261022202548a480c3029a053c2b5887f0fae1efa4e5cc87185a3c546348bb52152272ab1acbf717de300c6008b9d1ece2fb2b02c43f0819502e0a4940aabc3217c47a886507b62084ad987350a3a488aad9c85f11ea457c6338dbb17ee21941ed8ba9188603f46a48c6907aa30842358d2f178a2df459e8af50722230462f95b30fe2200caf088ab18c62ad455987c30e0e3a146a98ded29da4b9c66786b71c9a05bc2be84e7068232faad9c85f11ea457c43283d5184236ec6a483db072223045fb8ba9188603f4634846b0eba08d41be8e85156a377c7dc8c5f18ce21e443e8c630f8656caaf0c7f1100622ac6318ab50f861c1c5258e851c965696395827106f9390e19a84111c853b461298ed0ab1f222c447857b02c24b7aac1cddf08d6584c55a508b97ee1abc5fa4e43a116390a4a4c94917ed4d8e29e93629e5f3cbc77c88aaa6c74914a35894997a62e745f7894917d949165ef8c2117ee11ac724522fa73a01ba895c22900dd3d6e3f08eba9d270454ac74e2991ee35f2332c64518b6319c3328c3c9ab7446c38987d09a4b3d1419c87d119c71c544f24b83a09e24da2dcc4270b711b566018c1926b230b2369cbf318124d6460e456dabf615b229cc1af0a190dc62468ce2853b013c1ee96d506623a4c9148b83039a0a7417282d705c65554b1a429d809e011c19883dd1d2648a4128829d039a38a4b6a806f04620dc4ac185330a22152c29c969309c206b40bf812e8a7320ac9b1437187ba03647ad429d80d601b42eb82310a3636dcb02854a849b0cc4913410987ba5a12023c3dd009e0dc4023824d053a093402381092c9a073402783dd026a03a43c496ad2daa0074916429d8f36429c2a6858b2c7e01ba126c79b0212593402783dd026a036c1b88047039a09340248533003a44ac85395a50446175c03740478212013c1ee813501b61e6c1ee804f0662174414e92290a9e07e42988046849b0864126801a8a1b1b4c43a86d486e30f74072832583a63e12084c79b021109a62988548824f177c2ee8c4082135b5c1ee804f0212024c08581cd248a41340938023245d049e1ee8109039a3e14b6b810b009e06b4ad283671ab50426b6b83dd009e049c1b88325006a14c4b68801f021209a4692432586e25b5c1ee804f064a48a414e821904a614e2093d6d707ba013c06d80e5024e5b3ca22850d0a9a14c401a8113064a5782286d4450a1a4c3c037832b2da55b5e1ee804f0f125b54b6b80350a6a0dc42a780db0b6a365408956d78f120f74027925d020e06b40e6808b1f0a14cc072854f0a9a162c987955300dd5b5612a832505395b4eb69829d09ae0e1413456d3812a0244192829d171e135a1b8c3dd009e3e142a7854d03a6162c987837100dd14e61348095012214e2b68c0452d9f044cb66c219049e0a6a29cc5390042044a7adc107039a3d6a9b6c53326d9406679982572455118618c846120315b2e52491d9041239f46a987071dd639348f1834f085e2794b64c92b209e43a2b63c5b50b821c02b62c51d16455b0eb058842ad8303ac1ed92d102715afe2ef8c5cad7b5aec43388f520355aee1f1958ead7339a46f59482a2ab109c23592210596455455656b791a6109c25683491a4e520c43a8c0aad6b0ea423591e12d673a1416556b1981648245ee5537982a452c5f3418d88ba0764a9b418b831a062c1bc56af85521eeab56c77d2c715aae1ce8bb0ad530b8417384dcad4f08a439b4f538b9e3d4ab52d06d16c15a8e0a3945ead431df483652f795064bda6b7c18902ba35bab4fc7c90f9624aa51cc01d0032006c51c569d977a0ee45d0569b8f521002b4cc2210e6d5a5e6fa8376ad2b1c1c6115693839a54dab48d57518955a3e4d48e9aa00f401c06a568d8fca210ab45c2511bf943168628c60ad13051c0f38406a8af23a4a2b41fd83fa0982b43c23f05015a16913922903f209a2b41c147080d59b6613870d2cd95a0616b82b68a5f477c12b967f26a614bab3fc25726c159060859640acfb304c22f8bfcacf718b459a5443a8862fe2b3ccc3718362fc461a8767283d59de679822500dd32761cf8c9c8827104c66156758ef257f2b39c4d909be4bcc98782e72ce305ec22c566f8cee5202b36cc0520262f5a4c6cc07131a30f2b35c411135956cead98c6699ab17a4427839f19aa4e0a18ac317062958ae3c4962aacd30c5c25d4cdd9fa63374523566798be233c63856659e461372b31d2e110b959860278130a5b7095c96d565f84aa59760278298acb736dc75d56598796013caf1565796c243645ae5655809e429a662cc0d173e331460252c780c64b1ab29cc711b3631e2b28cc95192e2f9a945d3eb25162e6ab27c225052d59361ee8f56ac97088439e564998fe1c1c63844fd8a6613f2b23c789052d0c061809196ac8b39544f25461a8c2))) (q (q (ReplayFast.packedGroup 6 0x177c91e46a3a59e1a8a8afd2d31de144ee5f794c9192e4c1c1c8887510d621dc4398c1f18563014613833d228644ec3b288572da658e461187c310165a2c60e875b0bca14cc91e8a7f0cc64b8c4c6513ba60e325c5f794c910e6309c8a18877180a0cf4435913b1855450e3868707184a5ab461146a3a1e603a477886110b22060c351513b90e6309c43a8c1f183a17944b38a472276482ca39513b8402089c8ec8c2299af3b6c66b8096a23b51cc61450d5985a21d460f50ab893a127c96d80189e0b30ac60d898d0bbe43fc94d4d598f2a58e26a7cc05185a213473494ab17de447455a4a81807a00fc76b8b2485ff22a417f88ac94f30f746ac4a638f2a369a520cc0323362fca514c3d520151bce3c88edd0a3a35a48e085510de63262513cc7d10e63212510c49f0031023e60f8bc3154a314a046c3c306d5022e047808d011600624ebc9d706d114b63b6860489331f2c216888c859319f43e4888a84b70d741ac816b05a244ea04bc3a3047e0192040cdbf0ffa169c3a94049951e32e411f83a3152e29643b5874f109a0dec1bb81970e1e1d4c804891501fa03fc867890121560202021c6590af6222a01cc3ab059500d616a8298804f176c948402586621e6c79e401d866e4be200dc3352d69006600e801b003212648a18a29004a0f3cad740258932009c01293031481009e8a18a29229a1262012c0190036007424c8a81004a29e48a18a290092010c90f803507b60f8c29690d5004e291435988cd0f2e153427f851d1442353c7828499003a006c00c80970072298c164915f144d009e53c8499006a450c51483db0a5a0cd41f190d50722487c23580190036007412d8097004e00e447a8d4d144e57b411f83771d0a0b2c4368a62806b487c53c914314521264540825b003a006c00c8043006a2ac409b813501d254fc0bc8a6303be57dc43695eca287006400d801d0932009402480430c66450aa9fca81003a006c00c80970086009c01c8035026a03a4062852d282b11ac1c983350b712a0624c801b003a00640248043150200943159143948a40363cb8e04962f039c0ea8130943717545a34499a01a006c00e8019282a4034b6d8a1b201a007400d80192a8e2c5c00d801d003201240219187093228a431a80248933289c24c8cef89fe096c00d801d0032010c01a86630d2a18243cd9231026204d486a81d90722487c3c688d1144221746ab8a91081e109c524852d19de43b224cc4ff003a006c00c8ef10a5a1e342a1879b144243541d7820f21da29446688d35152e5b7446088270e061b5c0ec8499243e55741ac84272285286e806801b003a006402480430a9e176c58b425b8036007400c804900861d9412d8a27143654fc8064a1b8036007400c804900861d94ae8825b144e28843b48a1b0a9e176c52280250f3a18cc51455d18036007400c80490eca010c2a785db148a153428e95d11501096e3b2801b003a0064024825aadbb21743b2801b003a006402480432a7f1d9ca9f854d0a9e14742ed8a810c6e2912b6dc01b003a00640248043162e176c3c0854eadb3179c38989e4adaf0f6455856d58da6319a67cc1af19f2043a2c5c58b0b221bfa7a7c6931e9d041e06e810702615b4e3b28c250ece4b046114f079e0e305c19e8c00a5734ae47d856d1909e0ec41ad5695ac023022ae1cab511612c2e85380931f661be4380817d03b5119e4938b0b08ce0cd419f837d047650f2682d5c302024e0c8678d048feb156c3fa87b49aaf355c42e55e187a23e3aaafcb7910ea2e528ffc6b30d56300c43a8bf49ecf416c8ff4c89a2ba1dfc6448f671a9231a27b3cc891ece3c046274f6799122ac41ed877f0c6635245da4c8995620f6c2b681110efe343caaf8f67191257827b3c3db07221abc3598c1d18822e947b3968590fa3022644d55f15620f0c1ed8c89173a59d63198bf29913228455883c32abe0f6c1c8856d0efe343c6448eeb2d0a2ad4742967510061d7411a96951df23cfab4acab107b65a52b67c0690d455a5643d9674ad0b39a443d94c699132a845578ddf19122e82b3acc490c662ebab1ac6af249954261528400882710542094fa3a5ba00d278ccc2117ee2ea47288c0c8adb1dfc6dd856c9a5f3e8c64346d5988631343348c40817b2b1c05e8f188adb1dfc697877f1a92457c55883db2abe15b4369cbb30c6631322b6d55f15620f6c33495b30cc6448caaf8ab107b61dfc687915d22be0444305850f0a3221e42b6887d1df25784369813b0cc21aa4a84863308aa2ed45d086d5173d542622a8c4f183a302436ac4172a111b4eaf08ef908aa1b5436996352c9b18cc5d046d398921f0c36956358db6542444484170da658063198b9eabc32eac3198c44ab6731043198ba6aabf1dfc08895b28dab3ce436a5509915a57bc55d87c3123251e2a5cc46b2bdd519627b911ea8171c1c61353ff90f6318a891d15d2c32488a88ece852d2d42b685690a990ea049a4e5d4b908d65a52093c9cb024e30ba77cd0a929563be27edcc0f1832305c6098e4d1f4b30144638c169f073e946004f3f9f6e131c1be4f399f06321a78acc5318b61f0c62b4eb59656310270cc5d92bb915ae5fa846b183d04466a688f5022208843bf8d4707b633cc9ff9509244504463bf8dbb02221dfc2b549cb824e3cfa2b5c5110a663ad42b5498d9856) (ReplayFast.packedGroup 6 0x6841c756dfa1fe222ab6ecb2b183e3b645fa49af872a26ba280c9030a02330a4d7c3351bc226bc66556db883a2a22b69c33d21923edab5acc51118a3172b56c5e518993f2e7e58ddead1706c400c44a781260254253566d918a1abc75340e181c2022aaf6cc7b185a300c5e88f0b183157461e191cd012206b41318e74ab8749940ee55af8ffe11dc455555d8cd243fc7aa553f97ee2d5c606553991f654e2a6bc87909f61efa81bc70f206d4ede2498491003100d610b8035276d5326299850f0a8d52ae6418c85185249a460a5447a6ba4e92999d2b12665502e0d086faa6cb1cdc39a82290a3e01ba9a4c0eb0d2e183a97cc2e504594bdeb0695fca5c71df496052db8d5e30ca96cd1a715f13b9e0d78ee6a45f09440ff4e0d890e0062077c0ef088e0f4419888f1196e34e40be936481df0f4470688f11ca6111c1e8836b01de499469c4e0d9c1a037c65b51ad976a0e9460150dfa68e4cfa729cd770b2616543054d7787a23ea4987922e95472a445478d53155e222c96c8c4c825f04bc6d44585900601b43ed88430b0a394a097c7831006437c642812f1aee2a8c3ed85d910852a8e64290df025e353c60188fb185a23bc643839f0f062bac11a91ad0f822a8c948c87b18312a8e55188eca35b23bc47d887915d608d4401875b190e30b460184fb10f61efc60c8ef905420cf420b88ed288e100288ec62d0c6a30fca348bb49aef23ec6bb4f3b8c6a313a729c87b1ca61efa6bbc8030f061d7418b8d4f180630b41cf82351aed04be3c18803190a3cec1968327051201bc09780190ba6313c31a911d03aa2ed2097c8030f0604bc3ae511d8c5a30fc958870285131f6c2ec883e825f3cec1968783050e0a246428803025e3d7e2ed883e825f3dec41b81cb0e021c0c0d792b1030204bc7af4d77985a300c436887b190e30647d88d7711d93cee3c188031e75437e43692a92776200c0124f05a5e6121c26e4e53a1662baa6a7c2570f062baa407cc3b0cde3162279c80f101a00620fac9c314562a9c20184010ca6224c0fa84f30af60b147f74d0599063aa46424a7f98120cf45f949cba87621aca6c48b98c16183c28c874581d601ba083c10718391a8e5418ab28c3730943b58bbc820f22e43518bef0e8a307c43a887d185a301419e81070c36185caef946a820f2fbc3a28c1f10fa301419e88751df221e46138c2d020e22e4a0189cb13c91d160838bef0bca1d14616887710e63014613833d13ca2a0c4e5c707184a308c9ae94728e8b179408389e311722fbc5b68b2d15ca1aec3a283ed10f621c46138a7f156a45bc795919b2bae0bfc3fc89371a0a27944e587a10f5a4d747824d05867e0d04483855d1f8129fe45c86a317de35d431a862d10ba2e8460d87650c6230849528c230c2a1c1c5de89e5259e0cd45eb47458d7622842f288b90d462fbc6028e690d962ad47428d7511da18b442e874518361d946128d4f26ba200ca058c22820f22e43518a910c5a306c559885d0eca18d43188ba118424a9461186150ece2ef461291b51f12013c29985350032073c0838a7f2d160944616875d0fe23cbc8cd887d183d22e63518bef11722f5c19a8d05185a46b4438886d10de301477c8c27183e394c6118707183a179435d89e513622acc47688b1046a1fc43f98e091849394e68291ad10e23be460288b917ae23043518c1d0fc221bc60f886d184e30b45f7833516da2cb457285e50d76394c4d389e320722a0c4f28c250e2a41d41008359081e106444f86630ca619542ab8fee9ca730b45f789b1156623b445882350fe21fcc9008c249a0b22e45eb8bef066a2304351885310ea21ac43b8873183e30aca1d8c05184e4d2460e85e51a0a1b4436790df184a59b44d28d0306b608040628e531846447472b5239809e009a88ec8530a3a447272bc78d0e75394e5eb966d1542309c38683350e321f0c3b38fd31ca613fc72b9472a1bf00645eb91b5177a48e4611870721be14b291cc0190eee176c4104d0590ea307c5f786a3118222e45eb914310d6214ca1d887710e6309c60e85e52a764b6c45f845d1a0a309491c870718461ddc9489602a47321dc602886b18560cd480989e5134a26c47db82351bfa48045de8ad7184534164608bef11722f5c19a914310a621aca1d8873184e2b945b686a310ea307c6158877180a4d2460e953b25b622fc22e92390bca1c34541966d25ee21444d88a55134a08d40f789a32982340c1ad8dc5080202ac10080c502760a840ff80c314fe138c42a8d04a473214c43588c110ee54ec8a1943b24724b6e40980192523073c69d523981ea21d460f8bef118222e45eb887710e6309c60e85e5066a22fc22e923929820c3c4d88a8313ca309438392011845457e3c692a4917322e48a1cba10c6a3072677c7e1242d09860fc8260992f08d490048b9992e2304429886b287651cc2ed80e91de24ca430892c72b1621244228781117220444098c251a76073c6774c97a9ae46b489d94728d471a8c64b930728e62fbca64920b0446457a89dc0e921811a8e60f913b185a2fbca648c97260e0e4402786a3185621b44388c27180a3be48a1833d25222304a6b879b259e4d542ed963f183632dc78f85df107e1be44b487f10d52570a948c871180a0cf44368c27228622ec60e46a397de4c1c64b94c911020e443519472a43f)) (q (ReplayFast.packedGroup 6 0x415aba1cc05254e352460c52a7895a3e9468892a6ae8325ec12450b7a16e1c9c39282090a015cfe0ca819b28195cf690490fba1f6506227ec51109f95cee4758a92aa130cf44838903126e4deca845631808a0524b8b55918c1e42fc06e557f805655fa832d08320c93abe1c995909ab70d247574cd58bce3352001c0031ab5588e19a9622a9872284a615111909a4442a8cc5f12445390e1c98e42a8cb214c01948ed86e623b269fc02328c9335e4689630921f3444a8c47f58ed6335a0acc70d0fe9054e4668d3e81c74574487408b81c6022a0a6c14d011505260a4808a821f054c04540d981b2022a06ec0dd0115036e06d808a815302a404540218042056200fc01f021d044e00f8112ae73127c5c7573797462e9c8b08bb2ae6b263460f5733836a1beab98c0e70d2e5bd628e860c9953013c654560fac1e321a32ec65d17a55af660f85df18354bee22f92fa967f2cfc5d08bbd07422fba9c0d381186d5ace22e84da829f053c0454d479a8e037c1b5562d8a2258b22fcc84b111617e4392566d8b2a136c26c817d05c201bab0ec0e926e11f7e3ef8ab4abd719a4b365041866a1c141ca8769208102063b4823f12fe26c452a8ab304f606649028081291956de0a089909d630e6c7585591ad66467a951c39b066a4a8aabfc6550ca6057c2738cbeaa6b2acc45653638c3e57ba97ac61f1159200603e807f10014a8e1078f74a4830cd410789672bd548de19a820f21493ac621383351d6136be6d783589eeb0b2c2138f74a3ff06c4b01514f81d24462857cc61215e31a270ec79901860aec68893b10fe62bf45c28b451c3a318487588f51eca031400a8867184a2fec1ec94152519387606187f3188e030c3f9879d197718cc5d6494997520e5c5fb482b89e61d7a3b0d57f173a2f4c1d48bee8cbb2f5c2358bea83c32fdc8ff8bf282ab30b45f58f39196103b65da8c4f0c6631a2061c9490f0e217c8a7882b01860a343ac854e81871e1c15d894910be344443a914f07be4a8c41594c9105a13cc1e696f72daa1fc446083912dae1d8432e887d01da022c0f081550a7e32ec14c86630c120804a4180c3154e2ab4b0e80f51d0a24649b18c2c81db007c07692410a3214fc01a92d31c3a01ba32ec7870576252442f8d11229e0f7c41683cd2dee5b543f888c107225b5c32e8cbb90ea182c307853f018a21f414c853d040248dc65d8c2d17d63ce475752378a7a2ad455d89a912320d7491b52a38f0e341a4a4c2bb229e0f341ef83912dae1e1cb7b92a32b2200643ae875b046a09441438533011605544a486850d9a5bd24a4c87510be230468896d503c214ec42187c110fa252497a95352d29252677c8aa7155a3a1448c89492c110786045815510ea182c3088b23288a078443e865d094606caac8c5350ebe0a34959c5d10a9d0aeeafa96f705754a8e12a92a285773d94afa82bb247f23046a642bb9a225cc4b5e95f510ea21f48ae82ba8a171d7414388468577142cac892b3154e2a8455782bb0e0e1f0c91f97332b6e301ab99d7330c72310ab99c5dd12d218e4a8d523f97462e7c5d48b9b174a0cdc91f56bdabea1e1cae7c8752d793abe65884272b9e3abab98d6d72be93c8e27084d903463c8a1b3c17f05c60d9c228572f881e1032b13c33522ab0e9c8aa4ff588ea3fd2aded5bd1742589c5cd55bdab7a0eb41d48bbcab7b2f5c1d98bb6aaff56f4abf8bd6acdf30ac60d8c2108aa59ba977c55b25dd5cb619b896aae5721ac63d572990d62ed2b93c6991a653c5e78b8018a08b08e482252dba5b630c2b92cc550bbe30da688c7971a215c8e5f985e517e95c8662785e518b95c7e9ca89e49fd3404c7f4571d8126024440e5599a17a1c1c6138c132b32318ab8dcc1f08ca302ab8cc9a51d8d5c5e061808aa17b42f45f0410d89261372022c10d00895afeb5f8c3ea4772ff46138c631c2e315a8e7c47524753cfe1ec836a92933cfc4a449fb86220c0c42043ef8b460aa44c789fb01061b041f744cd9846303c9fb84cd082e473a9dec1d911f61382909c78d277947762ca82e51ef636dc3f74cf9891e0e1c67c96fb117e4c94408922504c607440fc84df2782484c41786930dfd33e62478d9f0652553c9ba825909b21bbc0bd86eb289233e46db92f923b95c563f0970aa4f70ca424884de9f5b49ec7d657139aa6278c4478655081e04ec20644d39086134c41f571197961f0c5e3527b976e0ec47de8fbb072223ec5cc81d926ea4b94a3e92b1065e138426f8063091a00642e985b30e01112678f844924f54dd61949374a56f076447883d3088e138495b832f196e3c7cb8553ab8d2a4eaab87c4092df21962b86c9a114dd5c2e223970991e6227a7e2cbdb1f8a1acc43a8beaa1fb039487e51bfa37e194a28ac51500dd5c1e16e8332ae070394b81570591de3c7caee889f0bb2113ab81c3c106d51f5653a87d481bf037c04556fb8d9e5beab80c6bb11615bfe8958368adfb1f5c80856fb8da20062b7cc9a1138d5bde1f18ab0adeb182c6868660ade716f4b78c1af00315bbeb0d83cd190a0f2ca1156ed8bca313ab0dc2570f06586ab75c2570f065ba61df922b267d4c2e3c1930aa6a30f2c9a856e7926613e64ca80a6860320fc42085d309f20c043df56e58e06069437c4809900e202400c56e3a3120d7401883610676109488b56e18346) (ReplayFast.packedGroup 6 0x4dd40ec93a28917122c24680188a7314e46c297512eba58cc8de8c4d0ba23ce41c8975d2c661f04bb388452eca08d41c384bd21e64fbabb3c5c1276a4e8abb2c5d12c6631fc3e09695107e551c63c8f150d762164751453987223614ba8975d2c661f042478d9f1c420e1c29c809510225adc9d14539a44a48c445f927b28921bbc29c575d91ee3fc2ba8c3912eba2f3cba88c2aaebb0e44b88975d2ea2308abaed71107221f0c6139751876a5d3e6f396329b0b3614b889743076652b4ba78f831b0a5d0cb8883b91a2e58caaedd5db17c13616ba78f83179e2ecc1d683b307722fa4615963311ee3612ba7d74f179e0e845d9574fae220e84ba1cbaf0f862eaab5cc8fb261e136c26c81d7065e01bab5bd6fb117d5a563c085d1107d38e64758e38ac0f1b9c29d860a821b07440865601a5025766a2496faab730cb47a3515b8fca3aea6dfcdbf0ffa456aaccd22b070d55fe1cc8335033152062358038a54f34ac8b7523f8d8211bc456456d8ada301a805c663235133160ec88fb14f1186621391608adb302415c974e87bf0f2480542b98ada0f7c5708b6916521dfc6888c172b32301415c8111136a2f546a4861918322e7cbb4907f2c4e2eea15cd5991a22305c1ef877f2e860ae46448bd4857356641ef877f198a2e7cbb49743181e30146888c170572301c2b68eb1177657dcadc4cc587be457430ccc0d057218e460342b98c3248fc1ef80510572353428e8f9d1066438a30ccd1107be0ae43bc9599180a48fc5cf957f17aa15b460b945b254e303430c96b7155a24644d9930b1a923be215cc3df22ba5664abf8d11182e516c15c8bd5247e2e7c602856d181a1864b5b8aad123226cc6d993031df10ae6b008cc5181621d4abf82b9247e2e7c5ea9599180a0ea469a8d11182e516c1b080c521d6184427f887929013316abf82b9247e2eec5ea8b9f2b3230141d483df2c0234d448c8d11182e5764a2d917f15420d644278d4d139248fc5cf957f17aa566460283a90ada0f7c3a08ae116d22ca446088f511c233146068c1906320c6c4d986af08de194c9779248ac032ab468895d9ab323014abf8bd50ada0f7c60b92211e023062acccee307bd48fe1ef923f2b0b0f3c5584ffb9ff636ba91fc3df247e45341ef96f7177655fc5ea8bed0ada2b845b48b29180a344460b8eb12c4e303c60c87791a9155fe1ef915d2afd11a623481b7097155feabf83d5180a0f7c60686191a22322460b557f95620f7aa37c1ad003d15b61ef915d2afe2fb46068d11182e19a46058875183251bc60383df0ada2f543bf866315c22da4594885f0c1e23dc0629415180955fe1ef877f1812303443283cf2c0152066098c1728b6306460795991fb60ae43e195d8a8df17c4a4086d91a2251ba74ece9d14a152069538c0ca7f723e46a652a7a2ba0f7a263cccb109a3a321efc4c70f220f7cafa8c0b180e3444bae8c170cde4a9c5bf9303229a3064ba195b52d714a9e5cf83df2ecd369e3c88da6936b1e2c68343df936a0f7c2638b7f1f4b35a428e879100a215444198da6936b131c3c58d49136a2f547d288f5181a131c76e83db2d293e966b484c6936b344460b84c718220f7c5dd8bed047e26d4514c8f71ad126d660c8bed15c22da45948c051df23aba1efcc09136a28a41ec8bd507c60f7c5f68b9f180a2b845b48b291a22305c00d9303183128a676e84c6936b330426349918cc62bea30cc8d32ec9131e9818eb713222fb46048d11182e30645708b6916523e9460688f5098e1e647b295f710ce30145cf83d900362f52263cc0f177626446048619156a3e9460688f5254e26446048c19181e30442638ef91cd245bcba844c791ea1e5c43383910bb62fb411f876918122b845b4914d2c0e28a4263852317aa14f44da8ed68c3330445f6823f0ed21c1473f8d990c3a188430c93fb12d2375c1ea853c9f4b26445f68c09181e304460c86b31f4a2eec3b4823f290239fc6cc86330c422e7c8a693faa90330644c88c090d662ad47148e689f4b30243ce9600932338a4abf8c09183230446be88f5181a1acc6888fa5180a305c607876929122644605812b2901264660892a7183230246be88f5181a34447d28c17132256046dd4991980a303ca44876904d62b845b48b2917aa0ae4a2d906b074e1f344c889a9236e3a5e74b836093231acc5538ab51ef245f479482ff132155fe6d98bbaa90309ac60b8c0d0cd230146078b6916522f5415c945b290241ac1d38daf154e2a843e6884f06760ce44d491b7139255fc1b053fb98222fb411f8c19180a3be4734839b2b094a9e95393faaecf5d9c60352a798124a9cbb4ce9517d94a9e6088c0f180e57d4605930318321aec8a68c05254e177c3828fcb17aa0f6c31587972b463032bb3c62f18115d966888c16ae8b0824ba28f44aec707641e384deaec31e6c77f575f84ae0e3a2d5c5ab05e624cabaec7971812352435d8c18a66b0cc4474848f1b3e5d6c6e681a126695d6e24783c509b11f6619885db0f36009442487d90fc21fa465b8e1f2eb354e40eb85c12eaf10dc26e831300315d566d087e11a6641d444f82251e3d5d4e31d8b9e859322441648927139e4514455575198161aa465e44f982d213e2ba7c62d18295d363ff9748ae9744e45c589909e5311bc794574988da22aaba3c33b019a0d72ba2c84b109e)))) (q (q (q (ReplayFast.packedGroup 6 0x52b446882d5237622047c1839f00f22aec48c9501156a35d4a0f87651566278c74290b927de1f042ed8843062e11a425c8fb10966063c6b7818b1fb6222442786552c2b21f478a55899bf24a54a5688d105aa46ec4408f83073e01e455d89192a0220ac8ed8cc3132e25844938ab51aea2acc4f18e8521724fbc9a3807b2eba18b431a86c324625d0c0e384b9096a4d3c18e88892bb6185497391d118da395478a92ef0ca5538618e84b880f34a5416a91bb295a23444158d7100f201c4039934680f34a5416a91bb295a23446b8882b00f24d1c794975c80f34a5416a91bb19da52b44408f8311a242e49f78df900f20bf475795db2eba18b431a916f24625d0c8e88f14a52b46ac3c097712ed148b60e888fb105e1764782521d8da25db28d5d3ef217318c4bae44f180a619d46ab81610cae195427885a50f4615845a490b89fb7304c3e18c0e9deb1dfcb0b482b8f9a1f2463644cd8f06095c3af42d585aa0e06406921c85ab58acbae94e10f02220416a85330eb657f44058381150e13349f795890572125c1c483cf0c665d0a266d00d2f0e01421c0c8812eba58cc31893ef0f025d742ed94c92ecd0b563c082d5070213ccb0a8018870353841c080512e865d7444084cd2bb620acbbe900d05722a549f7482b8f0258acbae8881092e0e2443e88770eb63c5479c87f10d7618d4b19900d07924fbc22a94ad0cd2109c75444cd91022a1cb198381092b3fb4ba143818f0239aca70838101b60f045634381ac560e043c08e6b2eba2204a7085392e221f0424a8389071e0f1c1e7825f295a114cb19801911a25dec2ed81cf0a8e153c096882b152218b430a92310a325c5c0d581490e021bec03788e70cc6328479c8317099920ae4408ef50cc61bec0d59716892b5d74a708781110211742459295295a516c9f788d3092a127c79c8d93013e2acc6a98fda892b13cc5c7875e87030e0424a838887031e047358381071e097c00c810f2e2e04b406e922c87030e0424b882a85ab58acbae888129c214e4b8887810f8259f4bc185db2f0e58cc8d583c1078e576c94a84a5071e02a412f8759003220fc42188e7062e0ccc79c82d505be5e24087840caf1352b446884272f121f0c4d68c12af1352b42138c6d16822be45c08c0f27ee13343e482cb066e454c4d48d8313ba3dacb6c90c2a52b2204bc396330bb653843c087c1252a125cbc4529589e64a5400c578988ba52b446895db084e220429c9711039e06c424f86fb1e72198ca418d5716ee2a843b689bf18da303c3d29418a3572204bc197872c66176cb1594e10a725c443c087c107120e2c245875904ba2e3cb9c91ab108647fc0e784971e720c5c37d81330cc6036c266945b0eda355abc3c8f5079e3f22bc1d75d2b0a4fbc44086312c6559f6bae97432f0659f2bc2d15d2c655e0eba1975d11024574bbec6352c6558aebae88810f0258ac29a85332efa5d0c31a963322ba5dfabc0ce1b0df15dfeb3e975caefb042c71294eaaef718c49f7562ba9c258ac08580512e865d743c08e052cfb18cc9f7562b8f0213cc3ad54e1aeba22043e08541079a58cc1e586352e853fb631a975c8a83095c96e87811e664c4c0d6801909e60c14af1962b0a82210a6c2c8e929c1357e4208f8b10392a563cb8d4915292b3e63587c318e92a564408a9506921b64ac44a9591022a5479c8acf2eb92a563cc88e1152a234c6af94ac952b2a547b294ac952b23843cc841d066e0fb4bae888110ea3c546938aa113922a9c33487c10bca1aac4b48653272a1e9c4058dfd1082462c11a83171f0659f454a4acf8f32107419b86d9110223146c2977b0cd219dc33d8f1501864e546d98f8308ea1b2c5ab85e90bce2ad44d48e8516de5d0c56788e50f8652b45a48b011fd95dee3cc841d0f823aa492687f1295a23dc8e95589a7de562479c45e3a7f65d3c7b2805111ee1f043cb85db201a178c2df883ea3631d948d892e0ae9f214c74a879d2e222204b198c6b1f065d3c11f83e107b6576cbbb9779a6063ce2bbbcc2311023e0c5c08af9168246ec75757758bca3112bb9c7a30ca55d3e440974ea71b027c15c4acf910221d479c8b8115f22d04ba187c10cc64e34305860f1de2028406295db11ca308ca0a8acf10c95dc63e0917303a223ec2ed88490e065dae19792b0a2e723ec27991732ed55db62499324aed713cc00c83291081338e19f8ce2aea313cc42153efaeda317a9a3cdf118da1f3caf34df18f961f0caf24d858d665dca29cc3911b0a5d4429c971127de58cc1d18f832ed638842798df1292e487400c4df1aed6361429c971127de58cc1d18f832ea237c471084f30f824d1cbb89694aee75db49c745cda61e12f42e65771aea24fbc6f88d85072223ec26090f319215dae29c976b2eb95dbeb3388cf2edb1f0c631576b87223614ba885391be24fbcb19971107463e0c42c862d0c6248c4b0e90f301d2103c221930f010e14641c3860d08ba123c33192b11e7242bc5bb5769aeba5d9e3169230aecb1f0c3e78b892e9631d2baecc490f8631129f7cdf12ea2361447b8dda9be314e4ba897112bb60ebcb1988f71be148c661c87c3186914e6ba88391179e14e45f483af1bae58ca29ccbcf2ea2361429c8f8307464534b194539aea23614bae96330a7223ec9d1453987223614ba8975d2c6614e4a31810b2462) (ReplayFast.packedGroup 6 0x52b4468818b151e2abcba68a9714b22a4449a8079272a37e441580390ece31b45c093a70f9645e47a68eab08de13e449393471ace261c2d183f51af513e623494ad159e00e43b38c6d11a2062c5478aaf1522354c8bc93f7110210ac44786752c2900e61358acf08d252b4468818b151e2abcba68a9b12322a5c52c8079272a20ac8388dbf09f211bc01c93472e86016c029842b037a5b9a27ccacf08d252b4468818b151e2abcba68a9b123237e44159501227a476c6619347132e45b4a704039a36209ac01c95db03162a3c5578469295a234454b8a5900f24e545678dbf2e9a20ac8dd846f092a4d1c9f7842b0cf6355a01cc18b151e2abc23494ad11a22a5c52c8079272a2b3c6df90712e9a2a6c48c8a911aa635d46fc882b084e3b04ae3803908de4d1c499805b09f146c60c58a8f155e35d423494ad159e22041e583d71f0646ecaed8f4127f9418629c96628317062cbb4504d88d252b44408391073e0eac7c195db092b013cb6685db1f12154427b80db29d604d20c5d04d159e1d9c4298c9310b62b3c3b3807925c21d9424a85db0db231b42f88469295a234402785510a1e1464830928503160f2c8d880e701ba01bc127832d244d062e23492852bb631b43e58079274e2e045a094ad11a22b3c9ca8df9105622047c191bb2eee346c5bb818b04865b228d8cf89009e176c4508469295a2b3c03c8f85036a0754733806f237658ecb2c91478b7e2072830c0e907ae58fc994504d88d252b44408d01072214e41db83ab0f365d0caed904d009e03a4968963f22324ac477842fd8ea20bf43a64e4988de57a25a3c3c121e5178e830888e88d322042788e292c65063e8a6951881032204278963300f21aa45a38f39010257d478a86af24864fba040c881168e3ce42789633031e12b45678e4927de178c88287c30f9e3e0c7b28b492e2214e42348335041e41040404e4991022d1c79c86b32eb92d1e44084f10e9f4c0cb1945b581ba04d2278d1ab0f821d3c2ed95d90f8201e447d85db2362063c44092950a7221745478aaf0b6a01443a786a910a63ce445487f127be20fc68a83292a8e3c54278923125621c0c73181d7003201bc2de8b468e9f22043a785b52e8623ec0c780790f82176c8d892950a7221745488d53228e0cbc7245147aa9e23ec54a801903a2451c086529591f60cc47a3474f91f6214c0c784ad159e01e49ca87c111023ce471c97110a724b8442e8a91152e2a3c6a98a59155e41c46df85db266e0cbc68a88490fe2551c76a88ab0e9e3a3478a9295047a4744029867520c6275299bc5b52e8623ec724d12f1c914a5642987c103361b044558f150fe2551c41f52878f963d348bc8d671cc9474603c9395159e41c46fc882b268e5d949bc8c6ca25f4ac47014f478bb63d1a71cc5db1c713dde33a8f76959f01e45674e39866223ec3e08f468b6b23ec9da87c10b6a22f66f996fa8b6b1f0403c88fb03b216d43548e392462063c4408f39117a14e476a87f10bb61c0c68a92b0917b220479c87c100f223ec0ec85b50d52063c1988a790b6620e422e848b036222b47c18019156a130c6ba85d91a024c3c1cc95da8b6b1d9497091b114f2474c2da8313117a2072278c5df0cde063c4158881155e272445488ad05fe24c432987f10326169401293470a7213c271cc62d2eb9063e440818f2c66230c79c976f1c720ca4b7d832f1182176c9da97430df24ac4724c63b246138e6440818f2c66230c79c976f11821f0454a8df32df600640e887011102063cb1985db2edd37ce2ed94489b0b006454ac5d31b0927861e88331091e498c71c96b7070e074499b43198c421d420c7c88500f24e54440818f220a178c7c18f650f865c4429c8c7526063ce418c84699dc2576a18cc769066a083c1ac89ab134a296465c82d59d1a228c665418fa7de2204462977880f3220403c963305aa3e0c0c78f3908d2230447b88f5295a4fbc4f08f150cd2385c5598d531e1a0c624f0c88100f258cc3bf846911ee0b544f088651182030c64483e493c3220403c963308d223d49f7818f1e720b5447b94ad1f061dfcb7b88652e220f6caed91571bca5d72234c88100f23534b1943199912576a0c7c88100f258cc3bf887511c23c540c793ef10ee0ae454a95db2c5237ccba18391110201e4b19877f05aa3e0c54a95db1a1e4beca56418f91025e1403cc88105aa3e0c94a94ad00f23ce443b8fdb08be4a54a5690b9110201e479c880b10ee3f6c16a8f83067a23441cf818f13be3a146ba941f0eca5a5a0c7c7c1295a4fbc473888110ea3c540c788771fb623441cf8df9105654048ed8cc312c20c643b2885d15222a3c6a98cb91e22222473084b52a5a03f4bae431991ce1f0442083171f6221dc7ed418f91a20e7c89e842b0cea507c4478765155a210448c928680f342e49f79295295a234444082d51f060e7c3e091bb00f244f4a0f87650bb63fb4ba1975d0c5a48c40c587f110860c5c89789df13b63a145578ddf22de187c78a8e4923a2576a0c5c42b11a233b45bb8abb02d2278203cd29505aa46eca5688d111023e0c03c8ab5157635d448c941f0eca062c7f6807d21724fbc2ed8df9252a52b4468888105aa3e0c1cf95011056476c66189610f825d0c0e384b9269e0c5c18c95db10865c441eb8f890eb2489a0c5d589030e13cc03f8077252a)) (q (ReplayFast.packedGroup 6 0x525ca3f83889ff703743084fdd8f924a1a767c2e302fe01ba749c46b22dd376690287ff08da3b3a6d3c7cd21aa13b2534cdeb253521a633786bb249920ce62b866f18711cfe2ea851b0aa117be5348c2e8baf027c460886923a105560aa87910bde2fac419851d1dba5b148e08db70aa21cfc2eb912a9067363c80d45ef8bde38a461645ef9a22321c0aa8d8f0bde3a4c5da8fdd066a3fea2f7cd11190e31a4469883318060cd42f748339dba14746b48791261a15444198da682ab363c80d929d17d64b446168d11190e109c6c7845517a20e9c639820f260a320479c81550e0e3762982cd8f25a2344422a929d10f650ba97fc45519114a76585929ca5a3453494ecd8f01d9499e7f69243866601b4a6b5231843e01ba8e8cd1108a92b9e0748ae6a16308fc1ca820f208242c28d5c5d9235546ee3e08892a3631fc43ad51ab8d26408a8c1d6c71039453e04a80910dad3fee4da914d0f2235246168d1108aa3fecada8bea9ff71e446a4901b0bdf17bc21383931ff545262918628833b42ac99f40fb81f6067287dcc1f0cd230aa871c3db2d82453a86accab111542e620e920ea0c327046a988d1082e260c3248406a08f10b4823903e852b122c00c955304a60a52826d23f126645142fe500d8c6a2e82573c36d04522b9c1b54f3f8d561acc86a4ca581ae002cacd46b98d721af449b40e381c604ac5f740e386e6038c55a8ca51839038e6888875185a57d482688c102ae32f436480e2994b57d479f945318423294b264f3f94960dcc6128875185a57d427f900d0cc61824342868f184230ac22a86b30a3a308c8268ab31aa6223c2078f3f06de2ef410090eca01b57d477895331d0a0dcc43a8c2d174203f428c850f00de183c045887d043a3014806947b24de0da48e18b3f046a0b7c0508296a09b21e4aeb500d87220f6ca3d8ba09fdb452493388429fb73c842268f2104520dbc79082290d3e1fac304873c992f1fc464b4f8384a200d27b7c67512553bb640996fa9d2f0c4ca1c4df98bca27626ebc1d10031359eacb8b9b07422f4a67dd25b2d6d2b6e87d8910925323145538ab51ee224a24d9c6690bca55744c8c7ad24790bc668b80c38e9e11a45fc8bfd01860bc48ae8bfb1eca01445dc87691322300c3f985db201a438c29184ff1dd926467b28bb922ba2fec97f8877132233ea178c8f71a9a23dc5fd82f10ed23d8c5dc42f185e23d945dc42f197f60bc45fb4991857214f45e983912db50bc69818dd718060f544628bd315b6292430240c397f22ff4383874f08d22fbc0618de705e20f944d98bf711a632245fd930318062b6c5248d530e4a26444454adb9566359a4d9cbb900a22fbc4d988c72606300a4d9cbef0f2e45745fd8707164a2d946a48c030fe6522492f89b314aa29645248935156e476439287b52be63d348bc820505ee0fba4d9ce650a464032178cde70722030c5f7874f173a2c9456e8b6517fa2fe4234826b0f320f645e982f11a0e2fda178c4270e0e234c0e193a119622a9c5548aad149626a482d8a6d12321c9496482091366029c25d8995132e0bc44c38901216e139c72296ae8187030c3b2886481871d3c5fc8adb07b22f4c5f784692606300c4638ce115422abc0618d4d17e6575c35486bb03c232f4b6e40c388d20f645e98bef19c22ab448c8aa1155e231c2138b9d17fa23d45fb89b30186359ead68bf2818711b4237826b164a2d945fe8bf910a62fec3b980c314be2fd48a289330ab633a256dc76507ca2ee43b48bfb10be2304644474f88d2045474a8bf917fa1c1c981914d18062fbc3a78d6707220f8c1ed8bb915b6109c670820f1bb32a9c52589a91d2e1caa6b3cab117f61e743b48bb88e9f45345f793031806231c3a78de6959f2accad6474f822a0f8c1ed8bb920d62b6a234c88109f258cc567974308d23a547c14469910213e4b19874f1e7201e456797432e9e1f0c5c48b4908d252b46fc846b1ace576c951879d2e21359e44084f92c662b3cba18b0b8f2e37623a7c88109f21d3a567c88109f258cc56788f52efd2b3e44084f92c66045423480790f825dfc3cb85db1092219c149c293161513e67f697432ed2220403c8469295a234427c9061153624645488d530a7200e479c87c121724fbc2ed88e7159e576c2138ec10cc61be438196fb036a204c415c82b09752b3e56786631de12b3e074888100723ce485c93ef11ce176c03c8469295a234427c9061152e296448a92e10a725c4456793950f82355c207836f168e08047c18e8d047e1fc413d882b862e211227cd1ab0f36220401c8f390f82176c4738eff2b7220fcb7d8811225e0064918888100723ce447385db0c761c040e7974283170f5c8a7403988d252b44688853159e01e49ca888103162a4454b8a8f1aa6296455780390eca551c3cd8dbf1e2a5c4491f918323a100e627c93ef0bb6062c54d8919151e2abc54b8a59152211a4a5688d1159e01e49ca87c1110200e4b88853925c220ac6df91d108de45b467684b90fe245da415c88103162a446a98469295a2344215888f0cea3c54415846510fa3f6a01cc4f927de11a4a568039076e4134ba1482b89f24fbc0c58a8f155e11a4a5688d1159e22048bc913d260a413429c44f9959e11a4a5688d103162a3c557974d1522354c415920d07ea4a749a343f588de3dba01ccacf08d2) (ReplayFast.packedGroup 6 0x28468f4b4b9aa6231490484690f3e107444785811ef2349c1f0830307be3e6c5a58af1183e24bc48688f7131e251c721820f1eca2f0a721c5f11382269c20e83371d8e0d7c6528397075a2fd400a8bc29697354c4628a35a41223e643c84688dc301f40a343e1934e354c20e86e12bea23e451a8e4316960f84488c677118a24421f0c8f718be326c8f68bf707c257fa5a5c8f911ee1b84afa8d530efe1c6451a88f9169623147338f439eca2f12733c9a71bde2b5a5a5c41d11022d2a721ca3511f21b844508d53083a22048b38e430e322d2e43c8b4a9c87354c20e92090f8257d44d38c350ef21cdc1008ec7072223dc8f64a3591f21b849fd95f491f31b8418188a11aa622041a483ed2cde4574afa46e18606354c20e88810dc25af4b9a8c1f1836224c721830315ca2cb46ff46e1860622846a9841d110223e433286e1112624444629167167a2bd42ef8dff1c8523e69fd83031142269c6a9841d066e28d47338c3118a6307c37088f921122e9c85c8fab17ea3d0c5e150898f1656c2370c8810cca1b82733ca350606269c19b8e67183630d461b878b19362fc47fa8c332b622e8c09383971506340c61c82012df9399e1818e43883a354c8b088c10cde390c61189a71cce345c5fc4e67a41e45345d54e439aa6107444987c1134e1e2c39b82011bde3b1a51acd53083a220451a8afd186e2d1462a93812e4a224c6ffc7c30f9a1f3c1ef89c1134e107419b8fe51e8a1c2438f8fef28be422493f4a35866e1c1409389e48dc35ad448843039aa63384370871908d221e4181485990ca183c2c2c3911bfd0c0e6a9922119c21f044e0846528320a84370871908d20c0c6e284ad0b0a1c644d3833706920fb404794392c3d16163cc8d070f32354c91088a111023ee436a8db3118e03dc55a8e850dc2354c91089c108ca37140b18ce10b02506419b90e107be269c20e88650722346468191a11502249c0f39644860712b43bf880315d6245ca6b806d0b0a0c0c199828715611b866a99221138211946e2816319c216043e08337118e43841ef89a7083a22043708d191a060d6c497820114e61f443cf846920ea21642f885fb2bea500c9c048599aa6338419b89c108ca231c87092210b020f7c6e28163134e1b8468c892f14e61f4468194190f5225cc0f3821504d6018451a88159aa648844e084651b8a058c6708581118e0cdc02689e50db2192434046e187220e9c3708edd178d1b861c88db087bf354c40a8b8d10b22db41ef8b952abe238c3708b7c87bf21645b683df16e220545c6809d0136269c6a9841d118e338423287c1096e276c5578e6716ba525c0628e431b662d92a4bcb751b2645bc5be90eb16f1399e23288c700ea01cc03880570136014c02a841d154a0e9c5c08d0304025bf483a95e71cce410a42cc815171a269c47b88591a063d945ae820f1ad22e025cbcb9511c62df242cc859172a2e5c5be88c51eca01325cbc8f7220a2d947e8839716b121660528f6516b20eb45ae4815934e107419b8815018a0d6c1d58b6d172e230446188cf172a21645be4b97934e107419b8815018a015c029807300ea01540388b972bca0d7c1048b11159627046a99209111e393427c871f13ca21e45bc8649209e262ca2f547f81962df2a1cc7050c92279240ac05700a601cc03a805500e22e5caf28d53066e20543e0920911862e54aaf8b750bca27943838873171120564d3805700a601cc03a805500e22e5caf2954116ba0cdca1c8b79102a0e645b28b750bca27943828707170a353c5c448159aa650e45bc89a700ae014c039807500aa01c45cb95e52a822d7419b8d03102a43944f248158e0a1c7c3838b8524122e2446088c311a22e545b6881528a71e0c8e9543987be2dc46a9841d0c82557c4618fd5111d4276062835f040242728d2c8cf1a4d43962f28b74972f0f7c5b889a71aa6107419b8b972412230446188d1119e2e545b68b7d10b243925cbc7c107be3aec5b84859875e0e641d88b5d16ca2d64198848f2ec50f7e6a9841d066e0f7c4498911172e2e34461955f0bbe279442c8b81234a1e345c04859934e21648d051a5972e2e346a983df1222107444987c1134e1cdc10088591d8d2e5e6a983df12222e5c5be863911a62d648a68b6c972f2e5c5bc85df1aa60f7c20e889300ea01cc038805700a6015419b88e3172a48845b6945320862a0c4f2870517021f443c58a732b6250e48d254539aa60f7c4718b9524422db43bf95b116b250e63178b74972f354c1ef89110be2269c32095f52abe48844628b6d16fa2e5c3bf80d12b622d621efc5f1134e19dc3378b7d16f252dc5c695f5172e03445ac83df136a2e021efc9a72bee2d7456b8aa5072a2db45b2878507bd2e5e2f895f500ea01cc038805700a6015420e833706b60d7c1c88b972bca083c8c78b5ca21b1c7c886542f8afe15f444953fd8cea355a9d0c32911f607649de84df00c6130a9a3c06d00d21a9299bd2b1187e05549f0530d9d92222a91ac87502aa1e64ae78875261a1a140aa8c4f18d234446438c030c823d94616933707c62ed491a8cf0a66f21d46d88154a61b21d46d98154a60b105c6ab52d182aa2f441d78c84a53b1ddcaa352878f06551a8dcc41b28bd169e44f91b901d61faa295c52b0b42169c32951c18e1643561a189669a5f34bc4478c86a037))) (q (q (ReplayFast.packedGroup 6 0x64b7d8a950ba614be26487008143005447380a12a9e515c45f881114720c0e39b88e703a25292050c8bd002b14bc00a887318c5005651489a7083a0cdc009852f18ca215c5e283af1a06080c81580a1110250ec00a8c5f10c22bd459e887506060f7c6a98a4511261f2404789e50bca5a42522caf5167a0f7c4e083370ce619d44959075014a2a0c6304a298a5e215c5e289a7002631941d78d03040640ac00a8c5f15ea2cf443a80a106062204a1d83df13c627046a9841d066e1f043eb8db711263e440ad8673207224ac7f780a50806370c54189e508ba55b43d993250d52196a42bc0130a5e319400a8c5f15ea2cf443a80a106062204a1d88c107be27044d38d53083a0cdc3c7833110ae1174249848f092250646e29573148a05040a183990b323e2c68187c10fae079c4498f912072542242bc88100260284a1d80150a5e317c4d38c6510c221d44608d53083a0cdc1a48a2906b6031442b87c11126198cb7a866490af0cc43c791d31f16215c4098a4518665a4c66c4a2986621e3c46083910762137c5d481d319e52186460841d11020d241f682011d8e0ebc1cc83b11f5a55cc5d48331044a123cbad967114f114be00980a1119e14bc43049498f1e474a297ca290a5e0e446a9841d002621d405083030cd2224c4678881287623041a483ed0f921f2c4a4956519a6137c26c817b05c61162669c39106920cc41978bcd04560e540fc838717fd252600a801318de21d4050830311820cdc2cc88111696117445f85bd1896400c4a44b4b80262c145a683df138250646e282a5027e56da514cd53083a004c43a80a1060619a444987c1002a233c637833710e631f483a8912929334bc63b491398ee34bc625452f80260284467852f10c321cc63e452f9aa61074009887501420c0c3348893134e340c16782010f8200544678c6f160a2d341ef89e313821f2429785df0bd617b461d8857179a080c7f789031b861eac32b82a50d621ab465648578f1e257236ac3c7091e553c45f88111e9114be4d38d030402107419b8d53002621d405083030cd2224c3e08015119e31bc83a83e1950631da181cc59119e3142050c01510ea004c4d38d53083a220419b9209111e1f04331866516663ed4050830318a241a443a8349075e0e641d583b11f5a2fd487d8ba70f1e0cc424791d31f165a4c4098a00860721d40098d53083a223c7da80151666220433283370692349c1f083af07320ec47d68bf7175214bc63086d50bca2a0c18143e18a3a334a047c9c120721ea404740a58c92413c0f38dc2814321d40098d53083a223c7da8015166648242c087c107be269c19b80a11a4e19d459e8af5014a340c10082cf1256468c83a88e918c230845419061054e413a052c41d1aa60284693888f10ea004c7da83ab11d23082050c88110ea354c20e888f00263ed462880a1075623a487d40a190ea354c20e888f134e0cdc1ad80c511023f54332401590ea1c646a98013002a316462888cf1225005638c8d53083a005433483e0802b004c00a8875134e354c524841d18ca028444980a504223b1c42b8e7d060721cc7c840a59aa6107405088930ce619d457a8b3d10ea0f7c49a8337125621cc7c8870713ca191c82782a70f75028638c8302811f3fbc20340158e3228a2009c0150142354c20e83e10142004c00a88e31666347c42c89a7011e0bc40528f6506e625246818ad7169619a45e1408f910200544718013066e10744d38b2f11821b5468f8f911ace03141ad83912c5221843cc808e9acf3f5442c408f802602844d383370692023ca498d2f8bca2a0a68fc87300292cbe00a80a11453354c489c3032411226e16793432219005600980151aa6107444081551136463c697489b82aa23044894859802600546a9841d10b2055462e8c3f22c223043cc96bb10cd216600980a11aa6107444088e30cca0f86449830390e611a2009c01510ea055400987872b9e005443a815500261e1c91a89a7083a0cdc42c40138142005443a8c73246a269c524841d066e31ecafa87050c16004c42c42f5ac1a47fa050c9a71aa61e2c42f886511820e449048d030f82347a00ac0a106060bd400a89b51845005605083e122ba0c0c17a8c2511ea269c20e83370e0a279400a8bbd15ae0eb41ca9092802b23d41a495f7002a1d8460e835b0bca03148758c1e85eb02841f0915d11ea0f7c4e089a7083a0cdc1a491051eca3f444a48d0306b6080406290eb14522b5c4da8c5311362d045978f3108ea0bd4a0c489ba06e40e463596fd18e90bd64d391051eca23d47e8894906b602b40af8203018a080468c8d532186241c339898b11261f043e4910f05ea0be41bb8e85156a22c480890eb113528a64d3841d066e25241ad8d031a320f7c4e08d5317722e6458e8bc917863cc423a80c7206e506416181e71fde2404339896d11261f3410a49498692359c5dc83971731028618189a7083a028461088f71452317c5a58ec71c862f143cc801511ca2522721c3ad072a2ea47f88bf69697083c7a14a29860602845148c208143354c46292090f8202843c58b4b1a3f080439b4b4b9aa61074462888f0cc60f844d3833721b902866a9841d118a223c33192090b021f047bc8d2707c20c0c1ef89c1134e0cdc234879f1696308c6298af911ee468c16790e106be11d40628bf90c26) (ReplayFast.packedGroup 6 0x2792181cd5304ce48243e081eb01421e7c234841d111e198c00a88750026269c19b883311ce0e441818bff072e2ec40ec90f724f65bea181c8e7091e161443a891283d7354c13392090f8221d40098337093e07ac439846918fa1f2c1818a270b1e202c4894a279aa6099c43a801303d64824439846918fa1f044d383371067340c10090751225163e43a8fcf179a462c489430380260f7c4e089a7083a0cdc5ff8e9b08be0804a0c8dc520ea0a9c19141eb893e0c0c6a9841d04ce223c9048581002a239c1ef89c1134e0cdc1d58e4113ca34641ad8f6b208e46840f5892b23461e7c54187130f5211a4200840708ba117c0568907168a2c942c2c80b0eee33ea24fc3031aa61074133888f2412160443a83df066e2b945968c1f13ca023c4398c26811f1c543e5808e860721d41818d67183d0c0e6a9841d04ce223c9048581002a1b6443a801307be27044d383370606203c1d58e411a320d6c7b582cf0bf643a44958b3101490c0e13385f1002a1b6443a80131066354c20e888f241216041ef89c1134e0cdc1d58e411a323dac16790e91256179459a80a484cf21d4009830304ce334c2f28a391be5114e2298b4c84cf127c6a9841d04ce1f044498663002a239c440833706920fb42c296fb09220ca437883910b1d20ce62c88318bca312a378c4d926fe59ca2c7c9a720d116166a9841d04ce1f044498663002a239caa786f10617553c185449fa1520c0a185c8111bae4632181c33704ce16144f288d1002a354c20e87c111260c0c331887511020c2cb9a88312702127c43988330e0e163c3bb8db7144e5bec1948f3c944f239c45f95390ba6580a418c70d0e0a20cc3eb858f986a19bc629430b866e099c2c289e511a2004c00a8d53083a1f0444983030cc6239c1858a270b1e553c378c8bf092620c22c7c8e72df6163c378870290c31c1462246f18de2075c6db93948b1f5bec248858f106e1bbc4304a27984a1c3438288570fae308a430c8e72d5201bc8c9860e86170cdc133858511a200546a9841d0f82224c18188e7093e218436796fb0f020c2c4104861802a0cdc1338d53083a1f0444983030b0a234424f866311ce22fc4398861020e553c4184861938211746e2816310ea004c2478cd315ca215c3398a2890633fcc00c449f91ce024490e96b7093e041a2c2c337002600546a9841d0f82224c18188e710ea0f7c4e08b4d160a316440786730cea20a42c280912d6e117443994191b8a31f415382a3028640e465f482998ee244c63e89e50fae1c14637458590ea004c62c801511ce27042c280950b325adc439845d18fa50641518b4a8b0b00544738013003246d45e685851042580c3ad9607117d1616450801314921d943bb8c6f0c0a289a185c8312c0e57f2181c66311ce201440588111026208cb7d80190dfe072c6db971e84cf21d4009833710c2099c405891304ce204440980191016218443a8013066e23441818493184a37cc54143038616099c40888130032202c430879f002a239c4d3841d11020cdc1a48a832e3e4cec0e8830304023b1c1c883af09be0cc47d6430390265bec408830300310c2e468826710c221d40098df3002a2044409801903a2239cb7d88751142269c6a9841d066e0c2cb9183991bd21612185c8a1215a005440996fb11ce21d44149295225e456c18548298f3e17944144585a15a1e7c1cc835b018a1612414c0151022204c00c81d1114242b4b7d88e7134e354c20e86d5174a0ec4b688d03018a08042c2c7010c1e20a4331873708d2224a133c861002a239c43a88a10026269c20e833704ce291466c96b71a3e244c6978a83215a16146f9ccd31acf179460e4d2f910237cc99d49139226316268fc4ad11a2244c6694cd990ea004c1ef89c1066e1174247849d093e50646e28019054a0a9c2cc8cd30282050c4409039195e234499d8d2f183932be5a68b05195d334e62c88d1183d2916133801511ce1e0441f875d19f6174cb9c4a2987be270422e848f093a127ca0c8dc500320a9415181410b32330c5a58cad08a723445964323926a27045a68b0518b22ffc63b90390282050c7f795090f920562133c8610f3e004c4d3833704ce2a0c191971f145231da191c86100260cdc13389e50e0e1e7c00a88e710ea269c6a9841d06923d7c3bb846918de314ca20889306b6198c33780c50c1e30d2133c01511ce21d41338f5f0026269c3bb8783061617946258bc12a823112185c013134e31645e1954118a5099e45090ad002a269c20e83370b0a228485688610f3e005447380131382269c6a9841d11020cdc1a483ed08a63254681835b0402031419188bf08ba50646e282a10276183c33192b111265564174830b08d206b4196873d0a2e099c0ff97168647228485688e72df6183c3738323256128e64688c4a8b0b239c51c96fb28921b9c377860f0b0a49ea51cc8e7117e4edc54a85d3065e132495886fe94532fec1cc8d03040222f63c6873690c3004c050887310af31f44688c268143005443a801307be27044d38d53083a0cdc050887318fa11a462b8b49160231b442b95411126340c5e586730cea084449580a52e3e1e0c90e91728143005400989a7083a02841008ec710e6215e4738c7d10ae0ec40ec8bae90af0d2463e83af07320ec47d68bfd175e123c53c40a1802a239c05084930922)) (q (ReplayFast.packedGroup 6 0xfb45d881eb187603447d590b906b62f345ff839106620a5c42482570f82224c044880e83d7004c5d885d3012623ec058820107be27044d38d53083a0cdc0f58bff1e6211d41cb813b2832079c16186f10a8231bc56b8bcd066216bc42488470f82201c279889318fa198c33083228de323ec2de8f8d0662014470241eb8ba623ec10081eb179a083c63785410d92170462c883f18961794b0688288a83174c47d8a291f161ce4197851f256254e403741eb8ba623ec19883c51f1a0a5c4238257100e32f44898c7c8163005400989a7083a220419b834907da3b1c1af8391016223049b793bb03d615043788bb1072e03441d68bff18762f34198878f10623e2c7c685d314531f946db92b12a711bc62a0801500260cdc20e89a71d8e0d7c06280b103d622049dd936f11820e440ec86f1179a04cc1ca8bff26ea042c00c878d1aa6289e2e993b51526170433191bb107d1bc64408015002602c49dd936f03b2150419b841d134e3b1c1af80c503d62d34460839107be27046a983310f1e29e42c7845d283237140af80ad0de200645c78313199a593c4208c7d0f820a8c153889313764ca461d49bb805619f42fd8a2712551bc60ec89bb14f1150600a8013066e10744d38ec706be031405881eb11024eec9b788c107220fb42a08bff072a0e5c5e68bb10662076426f8b6b0de226ee0d6931a8de32ec40ec833109be2e3c9138bb08a830cdc0098015083a269c763835f018a02c40f58c6f169a22049dd936f118200ac1c88d53149215045e683ad176207649ba8133021600642e989bb15261d9433191d9112631f43e088091a2a50b495886f09377004c00a89a7066e10741af888101624eec9b78ec703d631bc2a08bcd075a2ec45a688c100560e446a985d30b1e0cbc5498663285a4ac444986f198b230ec0938dfe8b1f076409293bc8a8300540098337083a269c763835f016207ac44093bb0db24dbc460802b07220f7c4e08d5314920d241f683310a822ec406880cf0b1e20c42e98f8b108e1f0437888071c56224c395845d18fa2794a1794191b8a0a8c419c64921d120c6198848b0de24a522c7d2870f06316463b8705106227922a0c013002a02c49b78331083a269c7638881277623041c883e18fda07649de848b0f3604920f5c88127764dbc460839106920ebc1d888c31f5a4e445da83310fda07649de848b024a4a1c3c787832e4231cc7e38c7a824b174c7c588471f1a018c8c640b1934e0cdc20e835f00563b1c1ef89c11aa64824447858102da049438c80b103d624348d18959128e0f841d889e50f5210042038193015a163c0a343e187be354c20e888f241216044d3833706be00ac092871902da07ac8d180b1002a004c4e08c8507c22ffc4f2847510650f8619b801301620f7c6a9841d111e48242c089a706be00ac092871902da07ac8d183e10f8215044dd8bb101a23e7461d4541802a004c64283df1aa6107444792090b02269c19b835f0056049438c816d03d6468c05887c11d8e0e4423283a728062f342a08c76937704541b98015002632146a9841d111e48242c089a7066e0d7c015816d07be07ac66189bb024a1c648d180b11d8e0eec503cd532412004c4e0833713ca00cc419c7a9283107ae4d38337083a0d7c6a9888f0c0207aa10dc349075e3eb41cc883283d7269c19b841d06be27046a99209058a101c056813b21c2064c22e87cb024a223c0b687c1018a3b1c440834903d60ebc720839907623eb406b894112a6051c3208d27043620ce5fb8bef198a4faa10dc21b1746306c33287ed8662127e47d976284371e3c1f687370e6a086c28b971729d601145d48baf1742202447d830083d7004c61d8d5324121f0475d81248163269c19b841d06be354c447816d0cc648240628ec700260f7c4e085fb0162127c16290e1080e064c324814712ae25140f5449f816217ec0b686630b020314015890d128e07ae06b83b10b5904964d38337083a0d7c6a9888f02da00ac76381eb0bf602c424f812501ad1b8632487ec893f354c20e888f2412160400a83df13820cdc4a0894712a624347cd82c521c231cc20384790c92051a0f5c9a7066e10741af8d53111e05b4904858100563b1c00983df13ca07ac1d880c7169a31bc88d8a4283d70cdc4f28d53241211a43cf89a7083a0d7c447816d0b0200ac763801500260f7c4e0834903d631bc5a08c7323460ebca2082c521c23eb46a7840718d602b4388870f1212242c4ac8947131e127c2c7d16101ad07ae6a9841d111e05b4904858100560f7c4e083371f363d14486892f12b2251c4c78ca528be19bc0f545858db243a20f5cd5301461074447920913820cdc2fd80cd13ca051c0c981ea893f11dc23c8a072d0507aea0c8dc50dc2281a052cd53083a223c33a92090b020f7c4e08337014a07aa181d10f283107ae44d89e481430f7c6a9841d2412223c33a849f2d3d005600a887507be269c6a9841d066e099c904888f0f8216040f580a10f3e1f2c23483030b0a3464681835b1ed65a7c0308a750b1e20cc5148b3922c22cc2514c337093e30c42fd80cd144f34744f248338f9616040038d25093e17ec618458f802a354c13392090f8207ac050879f08d20c0c825858591ce0d241c883af1f5a0cc43c78a951082204c00c849322f5127e2c083df1382107419b808f014a) (q (ReplayFast.packedGroup 6 0x224a187c7cd11490a3e0ec8bcd14f20c3c1ee8331171e12ac2c78385051e04da2fdc013179a09361ee824c877710746a989e307be004c058802d011201dc05288c1110200549dd820f0416269c19b83bb07220d6c06289c1078e2ffc798815f08ea506463781d9169a176c9da878d2352171c354866311261f04424832f285a316409386531c5e15ec8d143bb80260054058808900ee220405293bb041e31bc0ec88c1134e354c20e833707762ffc1ca835b018a04cc2ed93b50f1a289c8d493a12de10eee00980b100ee083c637878d083a354c0448013014a2304440801527760d241f681d91102289c8d4848b093e136c1978a24814b004c03b8b4d011202c401683df1382354c20e9209111e0b3c2c086e1077650640f380a504d6083c8d187a90b0b02c40168d53241210744478581059e0f7c49380150026220419b8349014227946ea90530b0902966a99209083a223c2c080b1059e00b41ef892b00262d3419b889b014a0c0c4f243bb816200b46a99209083a223c2c082cf07be022403b86e1121a26f44a38013022a12b44d3833708ea00cc44d83bb06b627942fd8e6c8dc3004c4e089a7083a220419b834907da056c33d81631ed63194201839111f6076422e954a80ef022425680b10402004c4e089a71aa6107419b83491186223c03b867b0cea058c7b5854108063eb422e83310436127c6289287245101de6a988c324121074447858101620b3c01683df13820cdc486892b125e25644b8898f0dc20134135889b13ca01dc2d783030016079c200840708f2051a181c0b11aa64824167841d111e16041ef802d125e263c4958971121a25644e08337042a3934a2f80b9028e01f40c9830280ef001403b8007167a08548d28e4d2d451b86058802d1aa6230c904841d111e160416783df121a2564493808913820cdc1a486d911f607642a0889b0de227947d68a7908ba50646e281e701721924874814700ee414a2d6d09d21d50c8e167802d1382354c726871f28be27944c785e90bce242a044c0131aa610744408089273e0c8c026826b0b5a1b846938b3d0b5d1b865d3863d18a116b6044801311024e7c0268d5324121f040588201250e1cdc6a98013110202249cf8a348647354c009888101124e7c904841d111e160405882cf0f8200b4100801507be270419b8fb518ca201c4888f79187624bc4c78323113627944ae8c6f2c66082472686e128bd0c8e1a4826b1ba90226009832310522ec40448013083a354c0588201041e31bc4d383371f560eb41ad80c5160e3db41ef88310b5a316433990cd112516b661d86850b5920c61078c6f04162d3436c802d0402354c861883121d2224c62596d9234520c681b903918ee41dc63e4089802620a45d8808911020d241f68bcd10622ffc1cb88fe906323ec1e2883091ff20a40098bb1134e107419b835b01a22c1c7b68b4d0db202c401683df1382354c5ff8f3108ea50640f382c311fe224c489892b21d225c44838649042a1c244f249139aa6107419b801301620c8c41489a717623db458389c117fe3cc423a941903ce0b0c47f8893179a0cc41a483ed0ce6244c4ab81472e7e00dc7428ab511621fc479e4913969a00b44b88907042a1c244f285e7189523fe71c8bcc914b00b4486892b1136256448389e50bd6051a414c0890db2269c6a9841d11020fb4461888f0a8220a4419cf6b0de120a647d834907224fac4188fac8de30cdc1ef80b1005a354c20e888f2412160444d89e5059e1b644d3835b0bf643a42d7904b166115060588d5311864824167841d111e160401683df1382269c19b954128ca0ebc6e2835b1ed6468c50385fb10650c8e36c80b1005a0f7c4d38d53083a0cdc3b28323118648244478581059e1504aa09465075e3dac68091a31aea44022a0c8c30026150458c8b990b5e4a1c5d345af8162354c90482cf083a223c2c0802d07be02947b745418162354c4619209059e10744478581005a0f7c4d38337076218ec7b685af21d224ac03d80a48647004c191879b17990c8e00980b1041e2292044c6d90162004c6a9841d0b3202242a0832311261bc462c8807a53a4a1ca658c6e8de3004c5a680b1005a0f7c4e0841d066e19d433986f10806370c1618ffe8de319cc33a8013169a02c41ef83370c92050c3788bcd0f1e1e0c6378c77042223fa378cb4d005a083c8618c6f0eee40dc63b432391f6174c04486d90a82201c0098b4d0b32024c441832318b220a409f86f10f9a22963c68c6e905302c401683df13c6270420e83370806370c452847908ee079c5c186548de302c416787c100262d3401683df0de1201e0098b4d0b32024c058802d07be354c20e9209111e1f042c082cf0646316433a86f19ffe2d2c63e91a31012083c4228331179915063b28599016200b400983df1aa610744619209111e160416783230a8217c42d78b19174e028433a91a31256083c05245af8162354c4619209059e107444785810eca00b400983df134e0cdc1d88f6d1a0243a454b905114b211e40198fff08ee226c8388b1d0f06410a2a0c0b11aa6230c90482cf083a223c2c0802d07be269c44083372e6e0ec431d8f6d1a022cc46188fff20a10c8e94e88f88113174c47d8d53083a02244619209111e1f0433181eb907e170437c40898ba623ec05882010026269c6a9841d066e) (ReplayFast.packedGroup 6 0x5352419c8211c1520c61198b610b5e2e341d7805500ea015c039805300e208bc73b95e5041e1db4851882992fe21c402a807500ae01cc02980712bce1c1c524872909fe269c5b4833720ae0d7471b8b708b5f16bc40acd11172116be119877f045e2d8402a807500ae01cc02980712bce16bc4038b6d22ba2df45ba88e50c662d62403c427074e1b843bcc8d3118e2e5a370d1692b8d16be03a807300e2015c02987c11be21de439b423384662e342d78d110efe45746878b9116fa234c5b645af84662e3468886e0899f23442d78b90846708cc1c8854106d908ce2a08233099e2e441b7844716da16be465858590d62e52267c85311a2233c5b68b7d06da0dbca0883d30886133c56992b1274908ce429809d04661d943b68b81288e471439b921307a60f043e087e1284a2db45b28b9125722da2119c22f04662e441b7840f088e2db46b995c68467015403a805700e6014c03895e710ba2a446a9836f081e39344469611170108be4368b910f0208bc119858519122e34a3f8b8d0b5e2dd41f0863516b21cce1e990f30e3f4c3c349870f8a3218322d7d4d5171916162c28b8d0b5e2e043eb86f19d7653522fdc5fb10b916be04e8b6d0b0a2e341da80990eda1e04436822f046616bc03346e199122e422c2c86d172208bc3c08c8904672e441198b6d11a2234c5c6915d16f908ce4608d4b171a230c2c2422f845e08cc83b8b808b0f21dc5ca43df875e230c30a423396c221b45c88233046a161c4bf83df10f62da22c3c20f013a026413c83a7075e0eb45b68b8d229a2d62119c78115d508be3c0826b153a161c117823303f201b4172880329ae1d7a340c7d709f6167a2c3c26b153a1e042cf87810e6613ee40188790f7e161c27d89168bf7348485145af952e245414085ad846a2baa2c2c873172915065ba83e18c6a18b45b880e916b10eee59c919b16690e1664393b12ca50c8e00183af16250c3e045860e8607074437a880927bd0b0e1e993bc82ab0f446e440ed81da19d4339892e81db223c445842b0f9a24ba058c06f256235e2052cc3f011e4f82050c3d92b45023e047918f02a9023e076879d02a902266db87e528d1000e20e8337134e004c00a8077190a02245e892d12a820d6c63980c50006420c87340038142269c20e8337002a01dc04492d106b603140098c8517a2550463980b1040641641a488811baa2d5401683df13c6354c00180a51256413c4f2808f112619bc873408f811e468a052c64111f64b441ad80c5069219cc449857b0b8e30fcb5f94310ca61aa49da4003934e107419b801500ee0224968835b018a004c1a488811baa354c62e8003014a224c33e82c2814b1f247f34003802a01dc4d38013190a02245e88c5d083a0cdc968835b018a02c482c8349110237545aa83df1aa602944498003058743ac61f4003805a24bc53989270406414c06689e50006430a052c0b1005a269c00a801300ee32140448bd120b20f7c4868959125e263c493954118e6317494e80a1069222046ea86d9083a0cdc968835b04062d544e090e920a603344f290c313761c3c640945f18f61f5c0a3818722e5028600983491102005403b8c850112375436c89a7083a0cdc968835b01622f4410190592a822d5401683df1aa64dbc6169209111e16040b6890d234628cc05085850d021c4c7ac4089802a004c03b8c85069209ac04480a505864dbca3386f0814b02241358015002601dc64280b1005a0f7c4e08d53083a220419b8c6927764694904888f059e1604486889b12b2279405283030016079ca3042c3802a01dc1988013190a0d2447d82c307220ec49c883e117690b0e19b8013002a02c403b89a7083a0d6c5248d53040232140628331252a1e6c01287c12452224c5da866301a230fc2e38c730c1a398c27f84f325aa31ea147c4ff0c19063694a80632351022600a8077002627044d3841d11020cdc04488c126de4eec198828f06b639140af8bb5031a100a147c01500ee004c044936f066222049dd88c1190a27041a4839107624e445da87ed08ba122c6e2858f027e4a1c62e4089802a01dc0098c851382269c6a9841d066e0d24447906702c63dac63484030762519c9c8845d0fda2ed203bc0150026354c03b936f011209ac16180a3051d02260448d53083a004c00a807726de223c4d38349262e3ef4026854110650b0e0448d53083a004c00a807726de223c90487c1016227044d3833707da09ac147867b02c63dac33a84031b860eac60f81e718362cb46108c1d064616b49fb428f9aa6004c00a807726de482420e888f0b0202c4167802d07be270419b890d113625644f280a508f2119459685af0606002cb4440a59aa6107444780b1138250646e281e70c920c0a044cd530026005403b936f24121074447858101620b3c01683df13820cdc5a68c2908ca50646e281e702c624bc486892714e628cc04489e50c92414c181826b10290226167871f0f521f4203bc0b1040200540098881011201dc05288c127760eec5e68331051e31bc3c79228851f270400981d9179a29e422e8dc51aa61074440871905860a3c0b1813f1126316443c96328587270422e8dc500260cdc05c814313ca316438390d6851f02c44e0801303b22f3453c845d28320b0c0f38dc5002a2d341ef8d53083a0cdc1f685fb051e061c0d8830f22b2))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x5cc43ca8cc9266517ee0658b7d0bf600845ae87ed0e3d17ee02a805700e201cc03a80532bca032c5be858516c204e40108b5d0906123c2458b69172a1de482187670e0a174c4038a911a022e442fd85c10049201e2e980031fca2e442fd86c916ea17945bc45fb91f64a0437c85fb16b11de601091eb16b916162c2871f900e2d622c2c02116ba2dd4318862d16fa4b3c5b84139827251fa1f0c80d21bd020647d833115222a3c6a98aaf115622a422e8dcd2d7213640e8840f1012223404082958f1e368213ecf1f03ae32dcb85422f91d6123c76896b6804f148c013413980422d7409c8b6d076e0eac5ac8b6116ea18b41f08b712416088c994413996ea0e440108b5d0c6a18b45ac8b71008e013c0ec8e1116c204e41cc80e716ca042c117827d25ca4ac414a85cf04d109f61179445049e09f40378f4f0baa286c2a887891f2909f619593dc845f1464287806f288a0266195824f27b900860108b8d01320ebc1d183b507722d845b28b6d16b22dd4316863107c22dc45be81758e3e2d1a04cc0990b0a2d6204ccb7502ea00845c6827d1722230c038807300aa01d40298057045e410c3b58d01151e2abc04c88ad0d52026c04e8a9b123212e45b686b314762df204cc07100e6015403a805300ae08bc821809d013200845c6876b02ea09f45c88d01152e245414088150e9608fc5b28235153624645478a1311861174453877916da2dd41e3862d071a2dc407a86290bca18c45bc8b7d0bb61a1447d8a92902b01c4039805500ea014c02b822f2086027404c8021171a1dac0ba827d1722340454b8915050208fc5b28235153624645478aaf118633b476a86a916ea18c45be858516b21de451d8b6c8ef3117413c8b6107820e1a2c2c021102909f60ba8021171a01c4039805500ea014c02b822f208621c44368b692bce1fcc13e8b6d11963aac695858484fb05d402a807500ae01cc029807104fa2d8443695e700422e34117904310e22da43fa8b650fe621bc5bc876b077a0c6410090a312fa2abc5298e5b046a0e1c22e88b10d762dd22c2c07100e6015403a805300ae08bc8218021171a12063b5885c8633111c9df427d80422e341a4807100e6015403a805300ae08bc821876b04d621bc436887116f2579c5b4833704fa428cb2b82010fc222f213ec07100e6015403a805300ae08bc821897f21ca2a0a133c86b172105d60ba8585172105d6010881516b200845c6882916c20ebc13e88d116da2e54038807300aa01d40298057045e410c3b58b1115961de41e38b65047e0cd40ba897f12fa099c5298cb91dae0ddc24089d316ea444418c482980422e3413e88d116da20545ac83d30ef120565c688078c6a2dd23bcc021171a2e5413e88c111a22db44678b7d0b5f076493d96fb276915061de8cf90a821b5213ec021171a2e54038807300aa01d40298057045e410c3b5827d10ba0e441d183b507722d945b68b5911d2032c36a8b7d0a835bec0ec937484fb2e54038807300aa01d40298057045e410c0108b8d0ed6027404c8a97122a16bc5b0854107460ed41dc8b6516da2d6448d823516ea09f431682012c3a2dc22a0c5af16c22a6c48c8a97122a2e54038807300aa01d40298057045e410c0108b8d0ed6027404c8281046a08fc5b2891b16da571c20b85408b5f2e54038807300aa01d40298057045e410c0108b8d0ed60c8c2a0c87716d10086010881484f3109cae34021804238a45b6417580e201cc02a807500a6015c1179043013a02641ca9686804300841c88de6804315045b08779045e09ac13c95c72a02103c20b845d16d200845b2846b0b0d008672e808d1cea35940fc82632ba25114184840d10fa05d401042798a822d843bc807100e6015403a805300ae08bc821809d0132277c4ed8981155e16bc3b28769170235245ca88071b7608045b2823f04f1201e038807300aa01d40298057045e410cb7e95e71b7637dc5b245af93022d84038807300aa01d40298057045e410c04e8099050208fc0958b648a831de4038807300aa01d40298057045e410c1358349074e109cae389df13021504af287692cad150621383a70ef2571c4ee8d53110208bc76086631b1e3264afa8664846723dc7e4422f90622e4402a805700e201cc03a80530b5e57944038b8d0eda08cc100822f0a822d841d7882921b117ee31e863b16fa1a545b8454190622e4402a805700e201cc03a80530b5e57944038b8d0eda08bcaf38707046608042a088c1099e2db422385fb214625fc52487270f82032c44f8b7d256e1a549d245fb899e2db41dc8b59256e2df443588c91729150602a805700e201cc03a80532bca1db42fd83a3076a2d945b68541233120c602a805700e201cc03a80530b5e57944038b8d0eda08cc100822f2bce027404c91d914a2261413e823525ba20c2403c22f00aa015c038807300ea014c2d795e71a222e446f88d4d1a222e4446088f719122db44038b609137230446588c911862db45be8b910d2a1f849a5422baaee08aa418c09d0132428c13e839107460ed411a8b6516da122c1c345af96ea16bc5c68d8f16fa4d743158b708b5f53545ba8f9d1b6e18d43188b592e622df2119c05500ea015c039805300e208bcaf3823316c216bc5c688311722229444d8b80914b0ebc107876d0a5a3634851489b8b5e2e343bb873b0a3a) (ReplayFast.packedGroup 6 0x1fc447a830116821da458e85db2bee3d8c4338293108d0c0647a87d71e265bf443d83008777010401f81911672179401e86bb0c52377455a8a1d13721bc4370884d0e0a1d0c5a083bb1182231c5968c9b164a37bc1bd46f183222ce42f286e1007e00f456280410de22d344888b51122618a450a8a191aa6278c52c8d990ea21d4c5a0870d0fe22d243eb887316aa260459e88f51ebd260601088c50cd23d5444786530caa0b442bd81612345244e35d86ab011e238c59e49118de234445a646f18de21c7a469c86d16a11bc63788911167a232446788d316a9244637881911672179401f803d008224445aa86bb118618a45a88a1910da29646bd8b489223234c37888c110a6114c45e88ff8c6a2c6245ec1d9276a176c8d496fb2c024ac4402c4912d511bc60c88b390bca1b8401e80412cf62cc43188635167a2c643788a5514b629645248993152e18a435d8b55117a2d04382880525aa13fc47f8b511aa621741c8888d13ca103c1a590f3164123fe34a860a900b2014469c86b16a120163e084f9100a176c473883e917b1b8495246f18dc200fc0208d99254a2d020c8c6f1169a0644414c631167906460c8881590de2d420c8c6f1169a064438fc62d1661064643a8b5503221fcc43c8b4883231a143788b4d10ea2d54461803f008206442ed8b410ece366c78d8a59156e22a431a86a916324a047788b2d07562c82378c6e11a0e21d45aa86e1167a1bc46ee8ab50e3e18cc58c471fa3e62c944728de516591bc643a8b55167a1acc370803d008218a44278633163247cc592914d16aa00fc01e8b2d23a2377c23594948dc31b843cb8b4c8dc31d943a0803f007a0104429954716721794370862d0c6218d45988b3d16321e345a08d9914b629644c98a970c521aa42ed8a8d0f364a045a88453281d1b863a088532a8e2ce42f28765007e00f4020862d0c6218d45988b3d16321e345a08d9914b629644c98a970c521aa49678b1d0bb62a349408b51165a114c03345fb966a18b4318863516622cf458c80891f39158619f94e8899f139c4f589e70a121f0c2b042678f02208209cc01511a22774548885d2a3e1d9481740cb97e218b45f9409d84ae5ba204dcfc517bd01d64b38dac80e71e6c8e940719a22316202bcc510c663102029d67517ed008602b8b75004218cc5be402180a62e346838053171a00843cc8b5c80af2d640298b8d00421e745ae40558726588a029d47f00aa015c038807300ea014c37095e5099e1d9c5c2876504ce00845ae809b16da00943ac8f890e3d026e3788b91099e176c3b280cb16ca04e404e88d10bf6026c5ca88e710ee20fc5b487c12571026e3788b9111a2099c11a80cb16ca04e404d846b13be276c7428aaf06fa377c30f8b748de321c4477802116ba16145b68267046a032c5b2813916d221ac7848b951d0a232c4ef809a8bf7015402b807100e601d402986e12bca133c3b38b850fe2202c5ca88cb1029133e37884cf0de217ec5ca88c100422d744358b91119e1fb45be45fb8bf61bc602a805700e201cc03a80530dc2579409c885d15222a3c5248d5319721bc4af38707105221f44388b79172213e477587252536198c27f860b16e1226e47d84dd108e07443bc482980aa015c038807300ea014c37095e52bce1c1c133823501962d9409c8b69067a01944f290e52abd1bc609c885d151e32e4133823501962d9443d887316d201945ca46e181962d9409c802116ba0274a5b8b7110522db426786f10f821f843f18db717221b8495c842716d22d8411380eb284920a60108b5d28fe23ec41487ed172920a6a3f94b716e200845ae878f11f60cc46d0889b10521f946db92b1114f075c8d448a595222a3c6a98aaf111a38f4676483190461c0a414c8fb00422d741988267046a032c5b2813923a63e2c42487f1244a48b45b4833d08ea3a22403c5d31f1a1be23bcc5d30031161e3498ad28137032c5b28139013a026c23584b884cf51fc0108b5d04ce2e143c4858709e61d722c3c02116ba099c5c2878917262e542c3877911f62db469b88148ef300845ae8267170a2e4c5ca8587100e1fc440a877916d920560658b65027211aca8090151155201e0108b5d04ce2e142ed878915d64804423883f05c22dd470f863516b21f660e787028b0f099c5c285fb17262e52133c5870fb22df42fd8b95118200845ae87ed16da234413347ed8f36176c77f96fb004a4a5419888110032074408680630dfd1f662fd8b95119e099a2c3c7d928fe00845ae879b16da032c5b281390bb6161c5c887ed172a11aca8089db155e3d044368b888fdb2db40108b5d0f36176c1338587827200845ae858713be27744ed8e851aea354c557885d0fda2e544738eff10ee5bec5b486f90cc6260a3f6c7671702032c5b2802116ba11ac7a08ced17121d1c3eb919f2d49161e0658b650272027404d84b91f6211ac2c38b688fb300845ae8779849a1c7a311c22706d117ee460802116ba232446588c316fa2db45c88585a52a1f643f38d3284f31fc401240cb84f2032c267c4cf16d909e60658b6d0b0a2d8409c85fb15362464ae382790822188c5c845fb80422d745ba863516b20f2c09c885d0eca17ec80c8b848bf71d940108b5d16ea18d45ac804f0c5a2dc4a3f87671ba22e02065cb750bf600845ae80cb0c6a18b45be8b5916e2)) (q (ReplayFast.packedGroup 6 0x2f347f08bfe8e672c0c60a471f8f36151a2fdcc85182a31dc6378bff0e0a1b2a2d7d1cb288913c6474927a89a706ac2064301ad6622b201dd31500dd002601d800907a60104647403f90a61854649403b8076214c0048c90807723ec95b85af0baa2a4c2ca86930cc60764380806d09e200ec1e98301007e103c43f921309a61d949fa93db1186355a269c6a9256e011c26987f110064b8499b95231da90c061e98301256e16bc2ea81d90e021aa454985950d2600ec21a84db090e00642e09695107e1d9443d871f0c5a30f461f8c370bf630e238fcc4f189a311c62485fb918640c22d7d30f275e13c40ec91a9268e536a278ca3b07a61b243668019060307642ed93a123510a4e0ec900a82eb407c5fb403b80760e8c0ba8bf70c622fca0bac03b0746032c02ac0e90e65010647585ae807f076447d91a925024e8426d96fb16d600f60d886d68077011ca3e800981d24ebc98785190c21001601d839100122cb40208b4d000a2d1459a86310c6a2cf458c81d9007a2c841d78399163a2c943c48f8504ae48ac094403d80822d3459a8635163218c459e803b00122cb418080e9008e2c741d18175164900ee59a803b0f0a2cf201dc2930eaa2c742fd8a97122a01045a6803f00762d043b68281062e13c402a803d16a200245968041169a00145a288c323de2d52278c03d16a200245968041169a00145a284f10f02200c79e40558bf62a5c48a8755163a01545908a911aa600f45a883010ea62c647788663111517ee2fd8b1d0e3e2cf43aac009165a00145a2833111f606362ed802509e607440c68437886e1c022fdc5fb00822d343b68293168117ee0208b4d007a2d440048b2d000a2d14680885d16aa23044678b3d0f02176c405921d106516160708149030900f61808005168a00f47ce87e100790a4e180800526ba2d1201ec03d163a0024596871f167a04e64798584807b0024596871f167a0c0434a887116522d044368b490e0e01045a6803f00761db409c8b1907720a4c590970b088e21ac3e08b55007a09fc100913308a703ac65b403d80122cb401f803d12fe25f45248cb90e4e49bc10093bf16490a4e0208b4d07722d043b68293060104e65a08041169a1db41808871165221b45a4870702722c841d78293866e083c02a903b12fd01565a08041169a1db486d400980aa12b40208b4d000a2d140048b5108a61d544dc8a9b00ce17ec5a0400980822d341498b25007e00f4004830100aa01045a689b9153621ac5aa88cb00ce3d6c5a04009a3e211ac004405580aa2c723aac041169a0a4c592839f007e00f48f88e6108d62ca443b8b5480ab01540208b4d0eaa2c6202ac30100aa2c8438f92cf16791c7e3c28b34827301045a6830122762cf43188b3480ab04e45aa8293164a11ac0208b4d11960e7c5408e85156a32e459a863122de015440a8b38827301045a68293164a0e7c0028b4510161c7c12a8b350c622cf4435887711ce5adc2ed8b511652117409c471f800a37f45a242938e3e2d540028b45060201045a68753163220a41c883b507562c7459082572c3a29349a9932304320064a758293103120a63a98b190e3e2d542568005168a0c04020886b16a2114c9ae8829163a095c1e5878921560e1a38fcb3500822d3438f8b1d076a232c0028b45060218d458c935d10530c040208b4d007e00ec5a086150eda2a5c48a90db04fe2c84100961c8f0b010486847558c6a2cd238fc005168a095c3c4871f0a6a1d4c58c83cb2456406a3a9cb35008218d45a6471f800a2d143c48ca68de30cc43c197548dc30cbc78f46239c420f56279932c8777484c95f94da86032cc4020967b16990a4e0028783168905a64758540808305a45098b35007a01041498b5510ea2ce42f289130c510a4e0028b4515620e446c78b3d02d2284c65c8785166a00fc01e80410d6618a4319884f16320dec8f98b2482d305a47148b2c82d32a8459a8005168a00fc01e8293164a363c59e863316325864590833507260dec7428ab51a9a05a46f28b5482d321d446e8b3916a219a478640558042231c2358b35134a276c550803d158a560c9108ce1066a0e4c21380550d7605a48ed858106b618048744293800a2d143c28b3523e62c646c78633167908ce1ea823283230f44311878f044e1114679407b8fc63e02002cb35000a2d5403d88e100f61b8442f407b800a2d5437881911672179401e8041169a1d9c5a0830105261f9403d86290c6218b43548b3d225e2cc203dc6f1169a1d9c5a0800516aa1dac58e807b16a20a4c3f18a1507762c84001887716510eee5a6822723860f5c47f430191ce20a2149c6f10ece2d043b58b1d0dc218b4598895d0a3a08943188b3d16464cca03dc005001321ac5aa400792ba089479040058de2064459c85e5007e00f402086bb0c52286452c8d7b169200145a6876716821f5c75d871e800b010401f81911672179401e86bb0c52286452c8d7b142a278c6a9807b0012001c0028ac505262cf46888b51118a19a4329865506023d5444787cf0f9a058487a430183222ce42f2803d00821aec3148a1914b20a4c59e8d1116a200fc6bd8a1513c6354c56289808527010401f81911672179401e86bb0c52286452c8d7b16920a4c3aa83bb11a50a4e020803f03222ce42f2803d0d7618a450c8a591af62d2437886e10e82) (ReplayFast.packedGroup 6 0x15364298c91162a15340c18b0f22be2f046218e3d1c71390e4388c089c7b21ac4388c4f262e302271ccc450eda0ebc6269575064621746048a911492181471bc87b189132a62138361207e031439484ff2735060e778901d15ce03a48799371158e18440c1821d0a3201ba2a6c79b0a9902661e5813522320264a75454d9952214c6488b150a9a094a654c853162a324407396251ad1094e02783cb0b620064129929300de14642a8858d0c1515364298b15009e0f2c648955502165d7c9a88137026a311c9528235049e07340748c4501ba307499e8b0f0a1e0eac8ba854c8b6b042c65445b1809e0f2c71b806f0b62143c949824f29d616d271bc5190b9615426f2c767188935a61e58f84998318b46204c978bb6013c3cd8f892cb21544b7984f72f012dee62c8c1f19a6232c62d886b18b912563cd84948f171e0440582672689006e981801b1b1e314200dce29003501c646293268037023c429807118b62dec5ee8c97183e006c629878b17862bc45fa856b16e1325e6f383cf2b652dee6f383db2b651e2e3c5879d174d23de49089368f173104319918f18a104465578de480af4ab4455401b9ad2006c47b8c1e803735a400d88e1011d006e2568d6911822bc471b8c5b00362f0c02b878b1c722dec0888bdd192e47cc5fa4c97a2ae2db464b88aa96f731545bd878b00ae006c5e18e3718b61fac8f98cc117b92dee6b488f516f538e68f9856a80af35a447a8057174d33062568af117ea15ac11f8b6c8037330483f8e3718b6006c3c98bdc80372e9c5fa8af10036310271bc85300e138c604a80910a1938be49b8979048d38ae0e7926d026138463bb86809c0b16ac4934dff9a665c226fbd3d7239d37ce15282a316f937c69a490229bdf1e449524de983420e226e8c06113dd37360d892528fd70f6c57340078f2a5b143f580069b9308fc6b14dc59266417a6ddc06d2d9d36b61df939c87cb0f944324d7f854e2bba6b9d48b17b535be5d48c4317ee03f49224d678d3a1f9c28c94fc9acb32dc44f8f21065e3c8a077c44701de227c34e8d768e7303a41eb8d7e8b37147c39c45758fe259fa23fcf970aea166c4c0847e9ac7385c743912487070e0cb8b4d4d80d25a3416e8cf29a9744ac9e04a21893a2882697c3bf26cd34965a584b49a4703acab1806e9a431e344ae4d1faa2a2faa68ec0e7030901ee11383bf00f6472239cc7e30e71346e5868afd0fe62c0268ccbad0c6a311a687cd23175533ee2be8cf699f30b3467bc16f13d5336663e8be507322ff21f3c46911150a360998131051a0f9a66acc831c9a31ba661c73312cd32fe3e587c9124d32f66328c4b27261aac43a8c589473196c32b8a4d0cd624aa1d1cfbb179a55ac5ff4049909a2a3c65c83a3009228e47b98936995f18cc62f4cad920e24da430c861188d2d465158aa7156a19543298b5716a1329e1c982cb1d0a2cb2652c901124d323e4998926898f0e6c2634b97836a12e2050c79901412e565768c4d16aa2f6a2b0d2f309b103b607e83a106f900160028560804300840764b91804232ba5c6c02123452e26002802129011ae600280210d712e160108fdc95ef00140108af697070014010904c92530014010892897030014010950896fb008400292ee96f3008400290b68b57008400285aa93ab001401089d496eb0084002974a96e3008400292a296db00140108eae96d300840028f7496cb001401096268593001401082c887df001401083ee882700842094501804200142804b618042001486141f5800a00840fa4b5d80420014b714049800a00840244467800a00842334b59800a008488b4b55800a0084a0a45b9800a00842dc4b518042563a5a6c021000a5b2a12dc02104b5006e010800500352d2e00280211add2d26010943c968b008466a4b4180425a7a59ec02127052ce60028e54966b00848244b318042001468d4b2d800a00846b14b29800a0084ace4b25800a4202590c021000a50fa58ec02122692c66002948c96270014010951288ff0014010847e939f001401089ce8d6b008400286b4962300840028e3096070084002937a95df00140108fee8597008400282ca9597001488d4ac5800a00848a24ab180424b7a54ac00500424922540c021000a4b0a539c00500423f0252dc00500423f7a526c005209d291600291ae948700140108aee947300148884a35804233da514c00500424252513c021219d289600290b4940700845014a1d804200148324a19800a00848634a07804200147ff49eb804243a24e9c00500423f5a485c005121500460028010921300144844903800a240a4dec021000a405a4ddc00500424092483c005120d24060028900932700140108cac926f00140108936926700840028932927b0014010893c925b0014010892c810700140108082921b0084486492f804224ba030c02100c124ae010892a9303008466149278042249a4bec0212069244e00280211c5d038e47f80e292231fc445748ff98423cfc60e48dd8f16234e6db9364919f170436b48b9804200145768bdb17823074626962717e5219e010800517c22fe49a68af918462f1c8aa8c708ea731bc61d8c770e0a177c3a948338f7e1624a6b4829979a31bc63b95a718f9206664e9304902b2344a394785871651bc1c34745a5621d143074755a56222e23a9cc151852))) (q (q (ReplayFast.packedGroup 6 0x60c587820f19221c1c57d87288133214c58a8c9101ce031401a8183161e065c318809917ee0cd447b965b18bd23de1d7820f1a62185204cc85303062c3c01a83af032e18c458a826b11ee31843b5885d15220314482887518a217944fd951b181a2a0c66d841d0132318a4fdc877120b214c0c18b0f006a0ebc0cb8631162a09ac47b8c610ed621745478aaf152e29646d4809f181a241422e8129046a396c9ff4905a2f24ffa47bc25d02524b745c994d329fd237e436862190e64eea2c6c87727750d5e429860f19210cae4b385e518a10c961ee832485af0804394409990da4e8a01ac1970c62214c6488bc5013200d430542b38fe2366a0efd52f00dd00d64298b15192200d428c806f01ce065c3188bc50132183a09ac6211b3100d64298c91032e18c45e2809919322c540278183161e04d49d1860f0c1613fc28780dd042e00d443c887b10e60acc6068da927763ee40ff8003049e2acca9f403598be2f1463184f90e0e0b5c0ef803485af08d4128824f18c22fdc3b392d5066a0e6466e41df8f362f1209ac86f10a602646488135032e18c464c8c5f030631440ef8c2110da21ac4388c631b52546c60687070437119445d41df8132549a09ad527139502664298b1501320f744e581970c62214c6488b1501320f741e58bf7026a077c3478c510bca001c62f8183161e0cd461088f712ce2a3ca0f87650ece318419687e911be36a47dc8fca83bf065c3188c210cc6214c0c18b0f274636eca1d88751c6a36a4550846b1dca2abc97a413590a6060c58781970c622c5404c83cb17ee0cd41ee8c210722198c64892d31e4231449d1943b0bca109c71a8d571b5e2a9c3b289690e3a4a9462f409990a62c540278c9106ae026403785190b1a2d0a04cc1df10a62c54027879b0132391414e4099832e18c40ef8853162a1e6c6648c5f009e38dc1728201049a07e411a832b095a32441ab8183161e3184382876705ae4e8c6dd890509fe143c3048729013204d45238bf72b26086c07a94ba920b318462f89050a46366452a8a4919fa21e49f742d790d621b447889fb1abd077e4298c91162a0d5c331804f03062c3c0cb863118420eac88c80c50c12332c67f813703be068c71c879b1c6e2414100822505ae085c1718cd718be10347fd93a32a363034299886b08223184a6c876719b533fe4298b15009e32441ab91190c12332c06281970c6230843318cff1c6f1e6c196829e99ff03d44298183161e0eac0cb8631162a080466b93a319fe35861ae88712a3533fe4378c510bca2694509879b10d624147dc914899af0eac21395871c69332e4298183161e065c3188c210756198c6488f2100de4e8ca1d858d084e3a846ab435781ce05f47c24183832e18c44298b151922060c5e2818b809e0f5c023818b1de1060e4298c91162a09ac0c1885319222c547788853162a324407486110cc6065c3188853162a0024610826b193e324407484ff0a3a146462f876d06ae4e8c227836f040223dc3948cd1152e272c42e48f78e0e15364368c6286af317c3b6826b11a24c3440c93ef04ab21ec606419790a62c54648854d19fe065c5878ef1001203a43088663183a13fc28e8519188a095462685a917824f441ab8a910402354ca1295308b53013c1eb818ba1fa062a1abcc4517e630741cf876d007e2a445248d530e52260c84b827f90f6302212acc4501d2184427f844f06de4c841008bc127a21db45488a4904fe1ca20cbccff17e60cd41cc915f188a065c5e0876d041e0954626903d04ff21b484b425597e633fc1cc915f032e2f04622803f152229243b683230a5a38dc604419f925e26720cbc27f032e031447b41978f3613fc5f9839922be311467f8115033e311c430876710ba2a445248729040223dc30783570cc6065c11a965d065a3c846ab8c4c832f0e643b3885d151e32e454b8a59066a1d4469483771dae3dcc2d48197020a253c49b419f99fe183c331850f0a322fcc0cf806f1e4205f46268f852cc20f7407a8c1d1dca313c12a8dfc833f1e24027850f17e6457c1a48ccb25260f7460e832d0532080417282d7042e4b2c66b87f1101613cc627926d08d604c445581a3033e2ad420689a91c82302266bc8430a761d7a665c50f04ab09541288789009e391400c926d0262067cb8b48f797e6332c623833507321e6c027850f0a3233fc47b806f19ae183c7c180dc99af14645f98335073233fc47b806f065a332c6238c4322be1e6c2878cd70fd2512c6208e3d183a390c1ad89a5155e385c62788df91be3582721c4111c85391629a92b29c7b0a742e891b299af198c19a8c4d1b76364420e968491ef039c30786630d3e05f46268f851b22109c47b4ccb866a0e648af879b0a3231143b38cff199601bc073860f0d3e05f46268f8519ae23de1ee8c1c84ff2fcc19a839922be311430880c511ee013c3058b2304fe24142a8858d00de33fc6658767188e14cc7c18ffa99970cb40278399066a217466d8a91151e269c65c835d040248a414c8c1d046a109c9038ccb189933fe62188532d222324665c86b189d23de621885317821db4107835d134e2a4442e8e3d2d2109fe30880c517e60cd41cc915f188a04543b2879b0f022f046238861047e083c82090b119fe25fc4d88a551b1609fc6658ed71d1a00a40cb85a911ed38e60cf81a7026d) (ReplayFast.packedGroup 6 0x44402c86391d2a2e6a02cc0590222191433b808f13f60aec00d86af249a0ae446292210c722a8443d8aaf0f2e47cc5d68f4d175d016608886450cee023c4fd82bb00361abc92682b90bbe23143a0877f0aea2c8c59782ff247e2cf49108aa110f6272454a84690ca619543d6855d0ab648f44c9833b06722554481805902892cf608886450c7256145cd4b2f8cee2acc6a991f31e1a42ea591c08f0d5e231433b8ea9084e47cc85d4575822217c471942bb8222191404788c50cee17c4afa887d22460ae404f92690aea0aea4fdc5f102223a5484d4923955e272445688a905fe194c32a81930b4a27520c7c0ad02be05120a3c14712aa264a088c645011e19dc2f889232bea006c357818f022249348484111831e04443228923011e17c4afa801b0d5e177c4628677057227ec5538aa115562abc4e48a3f115222b417f94cd0ca61954a5985a503261c144c9896912aa02dc0a2805d02ba2bee2ce86e493f70444322808f118a19dc42cc87b07cd04467148645022217c4911808f110219dcada885893372f4c7868bee9247063c0888645011e22042f886772246216631588b882233d9442c879d022121663ce86451a8a42ea088c08f0c8a19dc8488f0d0c72556c550811117491916322930318d119162f888592bea19143cb8af52a3245348f98de70f3a30845fb83db178a2d945ef485998861e5c42c801b271658648a68bdf18423524047855508d656145fb48598be20d5c440887510fa023c89182b917be216455995d3120b308422a80f691ff34442a648df868a0fec48188b10d82264a42ac55d0aae0a8c65246d3a47e0bfc4c942bbabea353c15d46ab8d56071a2a6c54d1b1e319a2a6c54d0da51e6656289268b3b16746e2479195961ca2355c92d12c515363ce8e950a991886958860c8a9b1e5c626886507b64c0c6438c010a9a217c472839111ea175c60b8bcf1856583c4608be9066a319c310887d18b518866e488bb1ac631e42d696488a9b26d47f1935d0f22341c2a68b7f2da9153663c9303190e30042a6879d2b6a56ac76e8bcf17d230ac1c8823f1b1e0cd46338d6318b64234ae4965a8a9b26d4b6a41fd861207f2131c1f904c51516037930f03020daa1abce2901350a464c4899284ab1514306409b813635f44708fb883c303340698ca4813721d42a687990c42078443e82b9011e23fc12a95a906ae026c59789b113ba35bc195829086af153443e82b911fe1e4c43c8875011e0d5c2348e1d24bd153643e82b90c42078419e887511fe023c232888104aa15341cd86ab191257d49cb92bb047e3c2c7448e8513be21e43f994788d671f74b5346ab84aa027a310c62110f20d5a310c8ff10ea023c43e82b908ca105c12a8621272e45e45598d530006393404d938f07863b72310cdb310ea023c43e82b904aa2a1c026809a8b1b31841958c468a9b2f141958bc089f3242cba0435798c63124195c6b30d56023c43a801a864b43141f18f1884ab3adc0088cbc832f124cb49418395222a3c81b8cb916790266073832480eb01d49d5801080eb004447780110d2a176c7748cb6807f198c0fb401190a6060c5878035075e065c3188c9100ea143c1ab8ebb18be083c01f8611018a00445288d351ac1004601a885303062c3c0cb863119220d5c75d8c5f041e1db403a84e315ea322c04c884d1b4a004204cc1970c62214c0c18b0f006a01d464883571d76317c287803f0c220314305820f075e0d744d2832b0a990046426833906761ca40089386807f00d44298183161e065c3188c91162a0d5c75d8c5f041e1db41d78af5022a322c9d180990c4200fc5488a971492354c4d3891519523e6c89f8255085e54144474255925e260412a409998be2bd408a885318c613e404c435790a6324403a850f16461f0401a885303062c3c0cb863115ea2c5408a8c8b1b6e3dec65b8c5f18c64e8c04cc7071cde21542c6951a80eb00d44298183161e065c3188af5162a04546458c91013201d446f93a306ae24146db8f7b18be2154631490591be16543e08663075e01a40738905181a10744498aa713520d6456b820118be147472b49058b8e21ec3f7435790a6324404c807511be198c0c181970c62546c1ab851d2a99237e34f8cb680eb026433188530306065c3188c9100ea546c75d887106af00d44298183161e065c3188c5f041e1db41d78af5162a04549d1858d1aae4c3401f842f085a109c3e68a97125e260448a8255933a247c84f4075813200d44298183161e065c3188af5162a04546458c9106ae095463180752746215475d8c5e90ab1c1c2968a4714a2259c69a85e910a901d63478c510bca184427f851d18be1db4107870700e90956436803510a6060c58781970c62324412a93a290ab083c3b683af06ba0d640b5842d084e035c4a089471596266c491890d00521f3484c8d8d0e4d09561d78ebb18be215456b825490ab214c4d38a9111be18521abc09910a6060c5878035075e065c3188b1519220314073965b18be083c47b835d1356269466889fb065700d43b6885303062c3c0cb86311922181438393a30d1e0caa04cc8530306065c3188b1519220d5c06e809910aa546c438858c90ab00d44298183161e065c3188c91162a0d5c07380dd2cb6317c107809910aa03141d7835d1356334448289fb91be318a482c03510a6)) (q (ReplayFast.packedGroup 6 0x310250ed2bf2bb922ce00d8c590c5a3aec61848178b82095c40b96f1071d1b1e00d801118b10bb6208833707da006c62c83ab095a314462e971b03123aac07b8d71028e12d4259916d0b560bcc4a0892d146e0bb45488ca3134e2704363835b143a50140e081c321a50bb600d8c5918a231741f684ad2e3606247558411075603dc6b8814709660bcc25a916d10ba22cc1768af7135a1dac3168c5318aa4d74618414788220cdc4ef89dd135227041ad8401280a0be40ca80ad02be051a176c01b18b2314462e83ed095a5c6c0c48d7101ee3aac20883ab22da22cc17689dd096616ac179895f132a2bdc18e863500b6071a176c411066e269c4e0835b0802501409082f916950626208833707562ad45598abb135235d44e089191c820d6c42e8401280a12d416384b304ee05941768189210931461f6801b18b20eac6be88b318a2239cb7d8c41194621743b28d8d0bb60c9c1338bc30ed631526becd7d036a22cc62888e71a7535f6208801b18b20eac6be885d0eca21ac62d800313ba12ec18b8c411b1b006c62c863118a218d44738ba70bb6384c42388132df649d400c4d858c5a30c2651cca31b0a006c62c83ab18160cdc2088a91134e0d6c54d8919151e2abc4e084ad18ba5c6c36284b3096a50140b28a45015a43c26c2cc0b1afb2a440018d6f90d6316a651cc0b1522000c62d8a8f155e03dc96649099212258a459c01b21f11cee38889068a171d9c629428d8036316431d8009174d0a1e00d8c5910ba0eac1db8bdd174e4b3c142ccc1186106b6405877b0eb606b465182270a764714459850a835b58bc9788493034606b43bd875b0a664d84128935d1ade41fc02782850a3614ec146955501b20a1cb46806e850b4d843bd962f25e206b40d1935d1ade013c39d8285026d35be91188e3274934c65538aa11d0a2abc456960890cb13cc97843e387a24b021edc80310850bf60d7940a81c3182c307851901c201ba14cc04f0532597c128801901ba38aa08bc7051b320bf471740438ce6010a029cd8f022e014c5ce41178f2e219442f88c1022e23d443a83e307b621f404f8bec93373b046ce8d30822f3444600879d17722fd456e88e510ca217c6a48bef07220f6c46088f518062f4c5fb908b0cd2266c5538aa113522abc4e48d31022e083c5fc4117840608046888c0117de2b74b7e8bfd2bae41d467987c102b6109c9278ea90ff2045a6b0c6550ca602b42ae855716c134c62138daf1fd60d8442783390caa194c754815f0b4a045a68dcdb71a29345e4b489bc9a134154aa14d078fe2495c35d8c4a99ff1f8473b877704525c1266ed13b1395336e61d85df1505203e446889326de21d44074111a9e65a72000c00d00020442021ca2b154e010a66bcd0914991a0634088031fd9332e2159476999307641e08435090623ec26d46e39576246437148f9999231dc66d88f8999309ac1a484ad25c233244d38a91281e232cb95933a999309ac9708cc918d60d24256961f19ae332c4388c7899970e9c30a8a91134e2924107866315fa109c3e78359207e0d8419c833b0e5203140b68b5909fe183461b48f99b1e34446308c790cd2006c66589a9154e23e46584ccb98d6344463c8d8f27e230dc213820f074e198c8108360999333241358349095a336c63b8cd71996587a66dc4ad1b1e3444b108c7899af12b4438933a999731ac33189ab19a241bc27f85ff0c1630da664cc6b041e0e9c1358349095a332482d8aa719ae269c548888d281e332a66bc20f074e40fc737906b199731dc6888c789993109c2088c7910e23042431cc6b00b230dc4318f370e9e0f6c5e48eb117c527864738329104a5ada2a0c9e10a8126de1978f048ae3176c47786950e062a3443695270c1e075c4db806f0ae2359a645c5db28925bec8978701065e07446c24b938f1a14742ed8b7f0aa208940284b7fa56232625b2c0e519e519b62ab866d0ca52d0e1ee8f9295ff0ef42ec85d309165ae24bbc5db2352250e32f8f1e90730cc441c41df83b21a542c3952703bd20d626b883509b511fe2ed88ef0e0606d40ea8cb7108a227c18b897688ab23ec3c783312be2474a1e7cbc91e9a2f2a061c265011e363c440845511520d24061809f057256f400d887b215e023c9108aab147e22a4456846f05fe016468d83cf040e01740e08afa840f1b4c4a1895524422aac51f8aa113922a9c4d488ad08de0bfc213811700160ce40a2835b06b2195c06b820708fd0f3e90687f918e9045e9108aa1139222b423782ff084e1b4c49b8955149a19540c78d9106760512061c08f1b1e220422a8265084e01646d980c32bea2e8c5f892db022d030e4408d8f1b66023c22a8265084e0d5c00982b91bde21ec23494b9018509961328c1c865719e43e4921084cb363c6f38c2104ca0f3cb2642659b1e4c0c612808f18420cac00982b91102379c1c8845517de0cd45a18bbd15fe21ec1324aff80b2306c981808f184a2ad45598e851cfe354c57f8c2319323aec33187c124212d0e3ce964c8027023c440845506920fb404f80131b662acc7344b3d88d62db2597d23f167624ca591c46b17e127ee303835111252316534916e815702ac1bc464580da386231cc1cf021604da2bacb290c5e2bb202ccd8f00b10aee017802b0c0d016698180588223374428440598222345c088812b0c8a) (ReplayFast.packedGroup 6 0x316498682850e065b1c38080632ead0a1603a8015003631640eb81d11b6e13cc6be40758036316494a8bc300ea1db44598c5280eb1224331828518b6176c47d801b18b201d45ee84931522354c0018c0b0992121464592b118ba0cbc461888b10921e34265c87b08d113261428c5b0036316403a8bdd252a2f0c1d785db002a1fc451d96010d5231744618ed489270a1462d801b18b201d45ee929517860ebc2ed88fb1a0231746459601186218ec5d344898bb623ec5498015090a322c8d48e0303a2233a242cba70036121462c42858036316403a85db11f60a145498ba70ae2121631d8c30850b006c62c8695050911560d884aa87c32b4c6ff430591f63df46ff429586620a5217dc335224d07e60cd82fb1b8d00560fc88fb002a07362ed878d107d02063b593790e1a230c6df8edb22f23d340cd89d4802b00540e681f908aa2f0c00d8c59010202f632f82848103006c62c808118b6005447d81cd03f236dc0eb84dd13c2317446188370f8236a405e930c83f3314c182808118b601d45ee8025178607e45488a490006181418ccc0b10f6315a0fcc1cd0102316c47d801500ea2f7400d8c5907be3174b5b8c41065218d40fc84dc860b006c62c876d004a2f0a0e6c5db039a018c47d828d8036316462086350e0607e60ec8ba6839b103c0408c5b1b5223ec00a801b18b220fc422876509a20ca4b5b8c5d1186355c05ec6630e05020600a808111f607340fc80bd0dde20dc26e41f9839a23ec4a1952b113d073647d8d330d3217643f38a7d1089020647d80811a661a642ec87e70dfe1344422408191f6020405e8cb7106e3d7205ec5d911f649dc6ff883d291d020647d8943113e54e465b401580ea07342ed88fb0036316400a8c5d017a316c461808108ba01d45ee86d927be211c3e08765261a34043318a91151e354c5578cb92d6233b445684830d522fd437f8335033253047b981d916562bda05ec08111e6176c9ef89432a55021e2428e0c802b1174247848909261244b7d8c0b003221ac5fa801b18b201d45ee8c5b002a26c4a6085d325023ad2040c5db099212f418284cb08ba01d45ee801b18b20cc45e180810d525bec62e80870906302c05e8c5303f2316c46180032a6907e64a18d0a817b006c62c8075017a2f72043c081060a5bec0d886d718823174354833117861324265845d00ea2f7400d8c5916d6021c62980bd817a316c4a18702817b230c6b683de810f317400d8c5910e2316c46188ad1a562b9a040c4c909961c0203ac8fb0036316403a808111863174043881310225bec00c81d10e021764417930f0219021e47d801b18b201d404088c318ba021c2498491017a5bec297801b18b201d404088c318ba1244b7d8493017a23ec2a0888127be0a3437c84c518621a5c03191dd06d1021e47d801b18b201d404088c318ba5adc620886507a60764278408191f601d46d4801b18b2020462e854117ea021c5e181f918aa1dac11f885d15222a5c5478d5314b232e41f0850b2df63104409832906320b0c432c635174d142e45f94570fe24f1462b43e188ba12247db8c0a83f323ec0408c5d1016487405e81f906525bec29796b683f3020462e921d017a202c47d8781108d02f647d85d30bb20064987954f09220ca4a1b408791f602043f68c5c810323ec03a8da90036316405e8bf515fe021c6808a91151e354c55781f9066202049ef884706321e0c1b88a0518aa11740eb91791ef6315a0fcc0bd03f22fd2043caff077a23ec00d8c590eca021c5e1876b0eda315462992131042219424696b8810f006c62c8331010e0f8462a81910a1535f6629876718a9197e00d8c590ed61db462a935d18a50dc619883d109b102061e880808633103c987888d0bb21f049ef427d8f9a260205ec01b18b20dcc0048dc9174d021e3b28f3c80eb316c043801b18b2111c95b913300ea4e92043cc5b063223cc2238087113e444c78f82dd0446087495b837117ea0ef457f80bd0cbe21241c587572399021e1728319256e09f41b892f9010e2fd41de878486e308044368c570632314c38384470036316495b8871259a2e9c60583a504fa2f0c1b88cb928f631021b8c76d148e1c9c3e093ab274909f62238a05044609f218cc86d18ae4b3418c82291e3e5c5218cc8711816111c00d8c5906320da45fa83d117861fd473b8c5483f335f40fc86c683430ef424584d72b860684a3141f9877a3ea46e290f323aa0da402881f9258a352c037808b25f20b742878aff27be461c1b896b883f31a4c1de851303f21e126e2cdc5174e006c62c8dc98c6a31026e2c44325624c3c6ddc0e90e1d36a60e686c7194630c46d28c1f0722006c62c8055174e0e941dc8bf5178612fe6bb869315fe015447d8ad30df207446d484bf0a26093c00f838c8a27144c1874da99aee0cc426c848b2a8a16ca6d2c01b18b20ed41db8bc3259e2e9a040c7f10101366e3828dbf16e916a62d48ef0839b006c62c8bdd07560ebc1cc83b117862e9c6be8bf5183e026604c81cd0b6b1e6c12941cd839a16d21aac72706aa22326c6c45d198935f66188ca38036330462c4c5186624ef2573c01b18b22f0c31a8ba718a20e441d78bdd15ce3612628c01b18b218b442e8c310ed64d7462a4a3780363164620862d146e456c6184a3780363164620862d00222dfc61848b39166)))) (q (q (q (ReplayFast.packedGroup 6 0x28ba143c3c1089e5c0cb7f411b88ca235437186db01ed038619d8906817b11ec8f34079958a32ca00dd12716210056363801b18b2330400a403d88d2479201ccf8701c1005601c8c551862005400d85db16f601e4629878d0a3a154401e865f1786326402792b117261f944ae403d8f1a14742cf8c570e1a176c2a38523007a36a400d8c5910ba2a5c52c874d1cca1fc462e88e7051a0734170912e80f300f46188a8d18b636a400d8c59002a2dec01c8c55183e1b6457887670e0a21745488d5300f202f44468d570f9e1f3433189eb1c0644f44738c5d10f65c6a05ec6d9002a006c5bd803d18622a3462d8c59007231543b3870500f2307c20b80bc80f3006c62c8da910ba2a446a98a490e322bc462b83e723b239348f18cf88073006c62c8c4100f200e431a8ba70796586a01cc03d18622a3462d8da90f02176c00a801b00f22dec9ae8c53183e1b6462c8bc305da197c30a8c5d152229246a986b70072200c48b925b02361f0493388428237006c62c8da90c2a2a446a991e5017b21ec6054039803631646298af118ae00e41f38e4d19f6392a03cc781017a30c401e85db151a316c08d807918ba239c405883f225e0b84423411b802a00f46188a8d18b64d7462982ed0946132c18a40bd8036316400a8c1f17ea0e7c618935d18a631043a086d915e202f45e1865f050e316c669861515222a5c5478a9b0bb6354c48a8aaf197224641768c5d0ad63cac45586b7227a35c43f883150f821f343e18843121a2c4418b89632142417425c81c70236119a18ac01b18b22f0c00a8c1f17ea0e7c62d8cd30c2a35d45788c5d17122f745488d530d6e15ac5248c310cbe1b64551888d19ee103c2be94a91d310bb62ed88e70f150a1e01e8a8c817b176c01e80bd151a316a05ec07918ba239c4058eff2d6d01e600a8bf50ad601e400d801518b2307c6208af10c6a187c5d392cf17ba584c5c44079802a307c9ae8c530036334c4408c59073e31045788ddf050e2acc6a98635174e4b3c5ee833516d21c84670403d802a307c00d8c590d5200f462080bd18ba453c4658315063231543c0847f18a601e4316863500ce30c45d38bc3259e3e245ee96f305da109cbaf8c0b0ad621ec01c95ee80f3005460f86a900f202f462e831918aa1e042ed801b18b2232c8a7803d151e2abc6ef8bf5194630c4a648f990b7a5bcc00c84a5071e0e24baf81ab0706122606e808b07d511fe00d8c5918824d746c24319862a005460f801b18b202f462e88cb0d5211fc5478aaf01ee3d3418c44859f0e0c3a23fcda9003631642428d00862b316c00a8c1f0036316405e8c5d1196310403c86a90c5a18d46188ba710e2444c60580f705da2aec5ee89191b4a11fa05ec01b18b2005460f831517ea0e7c47396fb007a01e44358c5b19a6122405e8a3710ba314c3b38c550bb6099a244c8a119e102f654d8919151e32e454889c108be02f218ad6fb188200f400a8c1f00363164435887716f6316c60582ed17ba48cc5e18d85002a307c1768bdd082e36a400d8c591882197c6ab86631de22192185c8410dda210a05ec33d082e3c247d88401046a0c5201ec0bd08ba005460f801b18b200f445b849d09362fd4605833d0bb65d841338bc318aa50cc4688d6e851b176c3c68846807b02f404a803c850f006c62c8c5b1ada340205ec1b108ba01e43548015183e006c62c96fb1402317425485bd119628dc62980bd050e2f0c1da8d6d0c290a1e00a8c1f0036316462e88cb0d5235b414340bd803631643b687671786133462a40798b820a3418580791786005460f801b18b20ed446587f10d5202f476a4079802a307c00d8c59119601e43f886a90912302c454971b157624642498c5b1b52105c92f84b30f82132618b8f468927006c62c8015183e232c2448c0b05da2f7467787f1003631643548015183e232c24488a9156a35d473f8e8518160bb45ee807918a6124c5fa933f077e31543b38b5f1daa08d41db8da5071a325c5d34493803631646298015183e232c1768bdd06e60e7c7df941f01ea1d9c62a84f31d6a06941eb8f568913005460f801b18b2232c3f886a909262fd42b588af156a35d426884c90912200c62a44c980f2124c5fa86a90fe2005460f801b18b2232c2b588af156a35d426887651576246455989351aa626a42e08c57099221c462d852f18a63c5472787070f6e13cc20782a109a514be00d8c590e820e7c4658af10e32142c5ee9639288d142e2138b6d066a506a268c01b18b2005460f88cb283d132600d8c59002a307c46588a118aa2074183830d283e005460f801b18b2232c3f8876718a621c47a38c5b0f8236dc6f68ce10cc62f7441881732c09124e00a8c1f0036316446588a10fe21aa46d48ed509261324b8e88ce8993095c76284f28927122440b8c548913006c62c84858ece28dc6294079916a317446087f10d52005460f86d90036316457888a9156a2acc6ba8d53126a23bc62d8da91a0228dc62987670d6e3154401807918ae0f9c4468c4119d615e43168cf6851b0c4cb45410d8bd2279203ac3c72035005600a88fb00ea208c1428c5b021a198c146430b9dda3172142c823104a23ec3f38cb71a661a6cbac410d802a01d441288fb0036316414288c318ba204c40896fb00320c2c031810c850b36a400a8075104620943e088fb0036) (ReplayFast.packedGroup 6 0x15340468d8f1886026c15c83cd07b2030c192408d811a1e1c6a4408d9b1e310c009811501360ae40478d110a9a0d5c4828ab515663a140018f19150e2f7a009cd111b1e2ea4046801318c2586404d82b90efe35242eb408d9b1e1e745d440139b1e2ea42a6805918661d0404d82b901c608cc4d890c5011a2f7c1ab88e1002502368f98d8f0136438c074961d011a4af412a42339b1e2ea404d82b900062c2c5ef40e39b1e026c15c8ff11bb6038a093c1410809014e04d82b900a60cf48ce8fbf210e513a071d0c501872f7c00189b081432ad44948a84813738a405081270136099447f40a18186038c093823301422f5a061c1270466038c47f805918362f5c04d8c25183a3adc471808f018621ec0298bbd047e21f400a86bb2b821da43798c2284673adc07188e3011e026c43d80c300a636045ed8be517c635447b28765176e08fc75186bb0405038e07182a91dc2038c688854d26064f22071ce29024e026c5eb80e3002a34442a68059024e306c610809b184a21ec61393030f2e023c3f984cd254a11a20fdc1fb2d01049e09384ad04660aa698191d08467238c47f88c7011d049e2588d1110f608cc38c854d08d20aa404d8c39056e21f477b8127011e55e42f78ea5231e1992093c54d10fa049c061805311c639c43328a0917b10ade98182a910f6026c11984ad0186023c258949e85530aa442982b70f3a34442a68d8f06ae21ec119871908d2030c029846b2bde35142139550855334442a68d8f10f608cc38c8469072a12b406180532606023c92591fb04050a4614882a8872b363c43d809b18ea08cc688854d0f86311c06180530b1a31841ca808f08d647ecaf78633002a109c5d692bb17c50e56688854d0136311c119871910f621d400a88e1197619a4431423390a608cc15bd30308fd08ce47f80c300a611ac2568395156a3a1411982b710f611a41f2c7c11d750ade43d846900b2030c029809b10fa2ba461b8127165a2f646c782b6846712b4061805308d60e545598d53156a39fc02c809b10f608cc1f284c710fa30c45748c39186e30bc9e1888b111a22ec7a894ed0cea10a41a08466898f21ec25680c300a611ac1ca8ab31aa632c4119809b098e4f646a28be0898f26d425680c300a611ac1ca8ab31aa632c41f28233156a134c73f8e850186014c235809b17c62f7c2638d7320fe2eda269c7eb0f263e921f2c8a1013621ecabd89b5215e0f269978202872b228404d80c310f622acaeb957b136a0d5a119cab31aa60164061805308d6228404d887b111622340b78429046621f4abc8c3115d230e461793c329da19cc2ae88bb000a24aa119cab31aa62234445840f0cc632c41ca87650466217a1cac66319322f82119d103046642fc18791e901d62372119cc45175623d4657409b87924d7404d887b08d223fa04dc3c926ba457443b809b1dc6474204dc09b040721f400a409b9dc6030c10182330efe026c1f2423390f6080c688854d0466222c5508aaf0c821dfc8ae809b0186014c4728d49011e48ec433839518422f5c35795eb066a26cc45c439588d6385c57a8bdf16e22f12119c6411a2215343bf915d0406026c0618053166619a457a8bdf178a0cd41078395046623946a48c21011e11ac5b442338c824574688854d1666080c3348bdf01362f1410780c300a60cd46ad8ee31841080e8ae823304051336357932f1ff1080e438854d10ee4bfa04dd6d71eca1e1c42f915d10fa230426696f71a22153443d801508d2116c101823515422abc04d878710a61d743f894c310ee11fa101c87b0a9a0054234845b013621dc10144d18412119a101caa71d0a030c3b08053011e34c410183350cb913369ae83c9896223fc43b88810792306c43e80150186014c04784cd1866199470b8ab31aa6448c7868bd8899b030c02983c91836023c23588c710f621f489189b517b211a421385ef2bdd0f266c795d285e3253408241fd83fa4d7c2064203a24a0deca908c1c82af2e5460e413d8b2a16243df40c390fa21dc47f80c307921784061820306e621ec17840c3899a363c09e820306e621ec3a784691102023c0ab801501862acc6a9812b08b5030e04d8881011e055c45490af02560054334808f1152030cabe44cd9bde080a09ec20326ba3bd443d8015011e363c2658a871102055c22d8aa113922abc55389a91496080c3bf91f3261656f42f8837307da026c266813d17be2bd462f8bc518422ea46218c63084e083c58385e522de1fe438387fb13361cac8bf86d314e619cc2738a80827b272455795bd0cd204f460e85e5124504f66b98669084e12744cd84d1178e311463685e5027913461078b990c662f02266c8812985116e7aa888d17be109c6104207953a116c206420390f621dc1f6887d1b6634446c7854d00b2023c2f7812718722efc57480150cca30cc8b38203027a04ac5ec420380b20dcc4918c1b1542326c1f3413da442109c1d38aa11d522abc4e487f9040e1954329899b0da604f42ae8203120512c602c88fe89530cdc0a089692acd128e0dd846f09691276015802d06c1126e06b835e89270ae460a447f811e3212233c55d0aae32921c5c3ab22510c6619682e8862b0e2c8fe91cc858326048eb410d944e0cec08642478afe2cd20f6c24703da003c72340ab815e02aa146c465148a12c44aa89810582)) (q (ReplayFast.packedGroup 6 0x2f62402c8052df52f9e1a483b114fa000c5d94bdd8bbe44548b0439b993a1b6c1cd874e96bf199c36d8493119e1794b694299866e4e22118c25d2b31044e60e86ed150e004431a935d0bb62e8491c804f0dae154428c8217256201bc0ea8b1701ce35a437d81af2de6044c193823116bd085e91c8535009e176ca64832d05320b9410b884301ba38ac2794639802223d47de863917ae0ec45d083910f36013c91c85db214e16fc2988f952c762a1c2d892b12aad2ec60ea868b0df520662d886852aad07d642681f48b1b213c2c646818eee1a023bdc8d1103106de0348bb081f706dc07d43bb8ef60eea36bd2cf0315190632086d690ff190443f46a58c821a92350c6410d4115be320856e802b4eb400a414f829e0052346c68d00291a4634880148297052c00a415182a20052347c68f0029159e2b380148d9b1b3400a46c98d920052345c68b00291a2634480148d0f1a1c00a46858d0a00522b2c565002921be437801490f321e400a4bcd805635825e1c46b194d229646188a486eb294c1ba42fb87320bea340c7d70d012de68d38b7896bb00bc5ae4bb1a23a11fa590c07116411af63349634873b0e7497d44bf87a212fa07dc6bd01f5163e47d858e8c471e0431145cd80d646aa260c4c10b992e9e1e38f16972359e43324b87ac6e1b1a5bdd5490ccd1e1e3c394c6969f26d45a745918b221bba466c78f2ced128e46684a28cdb177c33641e18056078203dc78d00f5133e2bf84ce87eb23341fa4b6d91965d3224ac3c109292d862a093348a0300bc2804789805a2d82224c8f308910a763c4829c96b300bc5ac4b5f8f12597a5a4c02d16912cfeab086e2966f4f443334b33a77211fa57ac8d12a1506b657a81ac80eb122c03a4b2b8f0239120cec78903391b5647486d487270e4c8fa47ed91d21fb22a0c8e70a812c561de9462961f2034b4a4b0b80c659b2582c77b2c592bd63c490aa864301b419045718ae21752578c80b24012b9e68785d6954b34642f040cb81961b6a551c2cf221904be439812e950f51cc3764a85acce175a540d33b0bc129f6a928492947355bc2494a37aada1782517d4410bad2826a72866494034e4423f49cba37a1b1a4dacfa108fd258e59b85d6820f041c376485b9f5a1d3a31cc39111ea3ef40088bd707622e840b9c04f0c7205ca330c4f3231505ce12b804f02e5094e330801482e71e2498995e31f45009e0138bdf0c622f6a013c17317ae0edc5cd8fbd11ea009c0be957c804f2f6c5eb895d29ba3ef447a8015076e2e6c468802717d605f63cd965911ce05f2013cbe523362ad473f804f004e216c732417397ae0edc5cd8fbd11ea0e443b18bdb2b02013c7c485db214e18e436485b70b7e58eca1686610df605cc129929692bb2fa436383ab185501de5ab80771565004e0098d06901f004c407494d802641e2494c01319b9248e00989ca920b004c68444898026122247fc01319b523f60098cd891eb004cb2843a380260e8a472c0131979238e0098cd491c3004c66148dd80265162399c0130e6523560098b908bf7004c2fd48578026215a414c0131051233e0098fae917f004ca55412f802604ba45bc0131a0922d600994469167004ca9b487d802658ca43ac0132a19219e009954290cb004ca73486380265592430c013299d217e00994be90a7004ca6c483d8026324a41bc013192920c600993ba905f004ca06482580263752411c0132749205e00994a28fd7004ca1a479d80263a623cbc013273d1e4e0098d888f17004c954478780264aaa3bfc0131f9d00ce00980328e2f004c38b476380262c3a3b0c01316291d4e0098e1487d3004c1f443eb80260faa3a7c01317991bce0098c648ddf004c58246ed802630a2371c01318f91b6e0098bfe8da7004c47e46c78026320a333c013189519960098c3a8cbf004c5f345ef80262ec22f0c01318ed175e0098c6e8bab004c64845a787ea0bfc499459195d218b4576458d8ca619640ca92608af32fa43348bde8ae3004c0c58b148ad74b84a07454d8026320c60b8c712cd62f3a297c0130ea514762f2923c89a747947aa8c0c899b234498244c78f365952258c13f124d116e009930717fe5aac614418395221d0419a818310c227921ecc01310ea005462585e5197a320c7da8652879b004c80043c388d2116a1cac013190631f463794bf294d0d5e9ca9663152224d43db8bcb18da39bc5f243258026320c63e8ce718dd0ae62ea854a856f13fc5c342a980261d8a132c813003105f6027879b079621d42ed96fb0c721c0437c855102fa16442da86a484ab202c8c5412b80262c1460a8c7d028604fc23340c3867a4324730409b888e3f6c2d3408f9e46227a009ce290025014e57780e2802734442a68d8f2606023c8e8812b0f3a36cc02980131b1e026c15c83571ae6030c796423380065752095cd8f26064744029809b2719014e585805280b321d400a40538256351402c8d110a9a4c0c6c7835723a2023c04d8ef9167e577c02940599a220162071ca390cce195a046c7b71be61ed202cc54d1b1e3c048e88c888027363c688854d06ae004c55a93031b1e026c07182b8802734446c7854d00b230cc0098c21011a2f141d989a901360ae46f3811518863a1478c83c317be340c1008aa5196a317a071c905011d02360468db08187000c559408d9a22) (ReplayFast.packedGroup 6 0x21143ab89048d972dfc029469fa4264afc9b5466b8eee34fc39a46578db61d3c1c883a1074617bc909910a848308fcab441ed8e1a396c7a89511048207b2148c2f70521194628b87348a0b1df4adf4477939e45e2203c87709250f9603087d480a7175402983e50bad054e3b2877702a50ffe1de8fa92662352a1f9c9c92ee5054e76d85e080a7054c02941f7875a17ba0f7c5dd0ccd054e379862b0ccd014e60f871910fa1b8c3e0866502a623c4438849303de227c790832f00a61ccc19b865f275e0ef404740538e32054c332887d11e21f043718c1f0a0a07bc44f8f21065e198c438849310de1d4c23f87c70f8a1c1c37986ef03ee197c9d7808f077a1b6c23a83f311622ad455989c113c624d402989690f5619421f9c32f11e21f043f88781108107de38c887d02a623c43e086e3183e07bc44f86630cca21c4249886f0ea611fc3e387c50dde07dc20d892707e61fe43d28c41158a281c5188141134610221f9c8f1113e1a74438849310de1d4c371847f0e0e0fcc48788ae87e71bbc4388493083624ac1a488f1113e3c84197866310de1d4c371847f0e0e0ffc1f989c5138229b455987bd0ab6281c45843ff90de0a9c1f88a4d24ad0fce24986e307fe156c66f8a6f14da268455b865707e622c21ffc6ef1256249c24986e30e32281c2048143028224cc1758ca103c629342338cdf2e1a194a0fbc8f10f82227c790832f0d3a198c438849310de1d4c23f87c70f8a1c1c37986ef07fe101c3a7820f08ee0d644d589a514da26fc4e480530ab61eac0fb44778722136422e8542880f11fc377890f0a850ffe3fc87a518825be40fb41ef8cca21c4249886f0ea623c423f87c70f8a1bcc37787c1081e2274223865f066e0ffc3f887f90f4a07dc4e389a103de01cc3a741f7880e100409f8a0683df083c3d187a50ff61fe419b87c70f8a1c1c620866b1302249c5038993024e05044e180e3135207dc49c827503dd0ffe25b847f0f8e1f1437783fe83ef292c4d4872903ee0d7a1ffc3370e0e150cb96896908ee11e41ff45058e3221f4332815310e2124c43787530dc6307c23f87c70f8a1c1c37986ef0f822534282840f088e197c19b854308ee11e425b972d12d20ffe4d08a6b205a2df43de83ff0cb5150e4589257156617ac4e084031afe1002282c47f129a178443884930ea623c438c86e3113e1a7c790832f0a0a024c048971d14ce357c68a87650a861e6c308874f1bee1b6c5d38b15242a3282282c8f1113e3c84197869f0bc221c4249886f0ea61c1c36580951f161d9444b850503ba137472c845d0cbe0cdc457c4b724ad14169d783c70cbe199c26c83370bca141244bc87109261d4c36d91911bee137426c874f07ba0772365c8f1113e3c84197869f10e2124c43787530e0e199c2f286cb0db620de39992588d97122c9b941538e3221f40a9886e837707040dd8c8e82a71c6443e866502a6192e4388492896f179433343f98cbe20dc3bf918b0e9d054e3798c1f08fe1bb41fc815288c31004204841318650fe660f847f0dda119437986e30f8e1f1437783f913c6270435787f90ff61e943d18c410cd626044c981410cb6213c20443f988c21c6443e8897126a278c60f847f0dda11941f686f30d5e248c37187c70f8a1c1c37788af1576246425b87bd00a60a94153866b01c624bc1fc899d18523bc42f7895103860eccacf44b793c6270460f847f0dda119437986af0dc61f1c38386ef0f56194481684b70c9610241a2834308cd12de379847f0d5e1bb423289c10ca2278c1f68655182a495a230c9230dda1b8c60f847f0e3221f43e387c50e0e1bcc37787c110e21d4c437849308ca12dc44f86631e4230c44e089e3126a31044578abb1232014c3d586510d96195481686db028230545be84010822197c6d68b470e9e11842f74651909e194420440538f7a194c15385eb00a531063fc87fb0f46195c61dc141027e323a25bc47f0dda21c4249886f0ea6248c379840f113a30a422784b702a530ce0a08992896f11943e387c50dde27046198927024e12dc45741278f4a049c56244b7957624643e386ef0f8a1194619892f133a24d43838ef11ace17bc2a9895103861ef41d984b7054a0c72619c9e3138240b409f9642985311fc376849308ca1f1c3e287070de61bbc32f8337185230c44e08401280a1e943249256986311fc376849302a61bca614c4651852054e559815298530cdc4e089e30802501448982a70bd62bba60fc71910d621f260ac493068604aa5cdc9e3173615743294b9b93c62794498834315dd2e4e47396b6917b14dc8014027917a2f5c32f802711a22e6a013c02717262f7c43b8bd511ce202c45e8bd705da1e042ed886b04aa20fc4238be911ea2f4c3e0831725712e6e4358be897271b643b1402790e62e4c5f088bd10d621dc5f2865f17c61d9c5eb8be9004e2344a2d8ec91c992e4e5f188bd0cbe21cc43b876310d6009c5cd8b7f17b10c6638682ef26ed0af63c7832d2c7a210415e822506310af618682bc96ff2dfcb98965a96ff2e4c5bf87e51a412e6e45e8be928b6197c5eb88d117aa21cc5f2870d00b219bc5ee84cd0a7a1dac5db863b02fa2e6a605c9e319c62a0c1a084670b1922f645e876297ff18d45cd4bf5878a0cc49318dd709bd23ae9458cc5074522f632f88eb17b618d43168b9b117a))) (q (q (ReplayFast.packedGroup 6 0x1bb423f866f0f96177c36d86ef0f82142c5bb88ab0bc210ac55a8ab31cf632fc3538e8513c6338c27f89530c0e02ac23380f8858b0b1433345738f1e23ec19881d11b423c12285c47f0f96220436d86ef0dda21843c58b77115610ac5598cbf12a6302a162c469019211fc0d286650dc61b6c02987c10d760b1428585e10e1a15cc90b865e8ae71aec2ef86ef066a2f0c31792570dda36342f7450b88fe1aec332866f0bbe1b6c3e096a10cbe0cd431785ef0952194c3d3925708ba331443044a98cca19bc3e487cb0bbe1f0451586a7211e25a438a81e1115d0b16064847f034a199433784690bbe1b8c36d87c1129a1e843d196a10ca6197c7568a2a819321dc00940798c5e17ba009c1a500a61f0400980790bb65124b7d82f080f31b8c06486c70f921f2c3998493034a199436d86ef08fe11d403c866f0a162ad406f8885084232cc5ab8d71197e1fec360893280f311fc06486c710fa004c3998493034a1b6c02986e30f820b142b9877722e612a438987150f421ea43e0877722e61b340e8818708ea1f243e588fb0cca1bbc3d580791966270c44186a7115e03140f0865f257e1cd42c5930f00de1a2c0a58184915f199430384ff1cf51eae33286ef0f822ad455986a713821024200816111121cd465f84ff120219ae05686068953061c23a86ef10a225a44d18ab500f21e94254407988ea10242008161110a01e465f4573858a124c36d847f08ea1b8c0098733034a014c2f0894d0e1a12a692b86a905e323ec9da8822858b06940f7866482330e5c2f740c98026014c3998493034a199436d86e30192175c467886f058a177c08c42c588ea0af208cc969156a21444d187c70f8a220425686d90dde0464204840102c205044938981157e236c435807908fd046644084ad0db2046415ec86b08fd04663d282c4819322040098053095a1ccc24981a50cca1b6c36c86e30dde1f0438c886b10de11fc2ef8475115e03242f781d902320f942b985810afe37fc224839107a6197c15e87a9058b25a492b8ab50d821afc33542bd88ea177c37782bd0812050c0a082c5156a2acc3538e85211e278c671860706f2240c336861f05e10b163778cb30f56236c53584a915790af64e189c513821a9c5368ab30c0e03343d541198f820afc16882c51e3e100418289c10d524952064c4930db6004c029886b08fe11d43e0888110de1c6439981a50cca1b8c37780c907ca0afc16882c51e3e1004b8589c30cbe26a490740c98f82014c00988af09261b6c435847f08ea069433288fb110221bc2ef84ad0e661b6437185730b0215fc6ff8d331e3e0af43a783a101922ad43538e850232181a064c3a108ea177c37788b119661b0435f88db157a2b04499823b1f6e5b4c4d887130e2a282c48580c90c0d22be435847f0fe225343bb92768f571bbc659907b11b61c4c38a8901157919ae3d282a5196624cc55e88da87cb177c1f28671027e142c4e18a2b08121eac32c45258e2a0782285c5df211e25a438a87a90f4e2bbcb8744a9a11e23344b440df93862ad43354013802623d432f86db09261bb422f81a50cca1b8c06f887d0d8e1c6400189dd15660b3c02c85df000626c43e5871908221b6c22f86ef233e08d457885e110ce1c3412190130532269406988af24310b3e36386ed0db61bbc23f878b059645e44d4850a81bf21bc24986ed0026197c20888f50db6117c39981a50cca1b8c37787c10bbe037c47685e10e1a23fc47084a9053225a4b698a55134a034c4e1824504863a6c2008201059e1e9449c87c50e420784493874d0a4a24ca49cc5d70f1e1cda476c0df04d6069433285df09261bb4009865f082223d436d845f0e661b8c377874110d611fc4768fe5202625a4b698ab3134a270c74d8401059e458c3e2866a91db124c37680130cbe104436d845f0e661b8c46787a91cee1004100968f1385037e0d286650bbe124c37680130cbe104436d845f0e661b8c3a780df0a5e178473b82011d3626944df969b202514be3868fe081bf1d3c33285df09261bb420886db0bae233c92040138db6124c376845f0e66069433280530dc61bbc3e080df10fa175c46788ef10d621bc3e287c708fe177c4b489e513862ad44d8866b081e227c78f8939073614bc47682350bbe004c7044939865a3d1a335c4030802050409f87a5054a249c45886bf1265037e24981a50cca1b8c3e080df20ea19ac90b874e81bf089c3a78493034a199437180df0cd71b6c376845f0bc2219c3868fe11d0a177c55a805910de11fc3c5917881bf1bb4113839b044208a436d849308be069433280530db21b8c3778cff0d8e1f2c3e484170cd60bb4909847f0f1601bc0ad80df1302258433385dd127203d407e952d2e2e178c337814e8cd71f0433549399cc2030c74287a1156a32ca482c62f0ccd233638a8900915f08544b88b4082ff1bb44358695275621c423f860b2182147c1b3817f089e233473b8cf30cbe1d3c2f0876529bd225e47d832f06524ac403796fb03ae1bf23eac5b30df11df635d86668ea737e433341db90de4eac438869511de183c06281db01d21b2e2e6844e83b7124c207865f11ea12dc14c41a580a61f04365887d0bae2a344778695275621c42ed860b0e06183c0bf84930a32143c0d280b11bfe113c76781db2b720b6416f86ed0cbe03743a781ff1092) (ReplayFast.packedGroup 6 0x1b8c37785d7119e1f143e380de864f014c3e0825f0cca21bc00b80d511de227c43886670bca21ac23f86ed09261194371840f0dde430407480e706ce197c2288e77066e0afc2eb88cf0f8a037e4b480de84bf07bc06a87c100a623bc44f801704be1104171844d05be124c73b865f0bae233c1938f470e9d0c9e7f486ec84bf014c2ed87c101aa014c477801304be211442484f30eae5b8437f81b11d89097e3e08053002e23bc06a889f04be101419396e5003110163e08053002e23bc3c095dc84bf02542e9880d108a20fc16f87830665035602987c101aa10144778b0f00a6101434486950cca3c7c371825f08fe198c00b86ed0bc225343be870d057e1bbc32584778bbe11944588ab313c619b45cd440580a603542e9801700261f0443e8405012a20343bb967f1086353419944058dc61784386825f08fe253436387c90f96005c3c5887d00a603542e985990cc61bb400986ef0f822dfc33288bf0612080c33188bf0cca1e342cc809500da177c4b4840500f60ccc42185bf0a9e151c028851b082b0f0488544058d8e11fc37692690f16197c42f922106760ce445b8b7715521b042368a6d052223542ae87bc86132a9c55a847684bf014c06a87c111ce21ac40881cd10f90356029850b01a9049e3bb95bb20e9035606a801300a61014093886b2df6202c43e825f2401049e37180530026005c37680d50d520c2433286670bba198c23f86410362104c09388cf0dc221c424983370cbe590441144138dc6199400b86ed002602dc36343098cc60c22202c05301aa1b9c37486a90cc6005c376840506130164344830908fd101637185e10e1a199433385dd0d52005c37686ef0f820f9423f8641129a5c7441f878d10fa175c3e287c710e2124c2328b9b24a90f9602987c110d65bec43e88130399035606a92130da20354093805307ca11fc009805900da288499c8813003201bc0bb930110450fce86a8b2480db01b403486a487cb1b4406a81270d8e199c3328663002e1bb400980530dc6231c05b85bb07ca260c14343e58026005c37686e30d8e02dc45085dd1542080c24988bf0f4225348098777257e197a184c6c7249a0a1e1018492816f231c2ee86ef0d764934249887507ca197c143840f085632fc4a983f31566278cb8986550ca61e9c4f280b7028a061c31780190bde0c241e0812906d50fce17f8b82850f1aec4638657050e223a1f2c6bb084e488432b828787e62a82093c7190cca199c2ee8663002e1bb400980530dc61bbc440886b0d123c7c34c887108fe0afc24986bb08ca049c32f8411066e0f94370866d0f5228c44d18400824f0a1c41140d58da2199433385dd0cc6005c37680530dc61bbc43e85d7119e21ac34487c50f8e11fc35d86e110e2124c2328b9b066e0d141a18ab311621e943fd87f9188228ac51886a7134603542028127096103562ee8415082624ac5ac8993128a181c07d80d48dc325a451586530f46495c232864a84c7098c39e46d18a16014a32bc6bb118e3aa2254c8fb10923e2c37a84a88b771a1c345806e8b17153c2df90a687c3209c2dd8596802f0f843328053002e142e34a850a802f014c00b93ce8a4b0744279450b80a62dfc43e43e18be2005c1788052802f014c00987c1002e21f446783e08953122c26e43e190d60f842f78871092621bc2eb88fb0cce1794254848b17ea19043a781d1035e35ac1c4865f07220cdc809820f134a0d64747840f27561992254c5ef10e2124c47d85d30b66170419889430e9e5c2c44f865f081e404c10783ad2e310f860ec83c708920f82115c8fb0bb61e3490988490dc237fa00bc78d00261f0402988fb052a005c11580190652176c42442958ba6170441f422b91f61b44b8e81cc802f23ec8b982f503a206bc69e84a5002e08ac39b401784ae005a064c8fb0529004e00980c904050b1647d82818d9a49aa11dc5d30d921bfa0d2c65f11f61b6c1d183970f1e0cc42f78f8b010e33120a9c7130a49032600980c910e21b1a064c1a50cca177c00983ed0db6014c37186ef0f8211a43e5866f019211fc162874f0a1623ec39a8cbf12a6054c11d81d703a245cc2f0823f181629546bd85230bb621242a3832f2b9908ee37186db034a004c1f686650bbe11a43e5866f019211fc162874f0e6a1bbc65f895302a6142c02987c10b1645cc0c3823b13c6199c35d86550ca605143d39164847725fc28580530dc61b6c0d2801307da19942ef84690f9619bc064847f058a1d3c39a86ef197e254c0a987c10b1645cc0c38741168227fc49088fb0f86176c32b876f10920c5c44185ef00520eec51d82810cbe1aa411d833516fa12a43294883920a19922c5c6e30db60fb42ef866f08fe1d3c0a988fb0b164bcca6891830399054e377877702a617846058a548e6b03242858053058a11a43e0815b0e6a220c03788af0f1a162e2ec88fb109220fc194971d003217042df858b0a8d22be2ec88fb03a20764028878d0a36073442482b9065216fc00c488391f60cbc3d5c5db1d3d1cd60ad80530a1623ec23480130f821ddc8b981d10e6a26dc0374735a42611a2285c2c5019211fc0d286650cde1b8c23488810bbe004c1f686ef0f821bb4430878b0736142c4a687a31cf613fc39a8cbf112210ac55385e30d4e059430347358ff62b145c186c1237d142e440878b10c2)) (q (ReplayFast.packedGroup 6 0x2accaf78aa7032a0a8c15382a5115635c44d4893313261ebc4a0896d12d2085451280b9093509d60e983310f82135c662840f04cb2394af742258fc223d40a8886307460e4419887e311d259ca034c06928d107ee02787950b9e3e147d98f6883d7112c5a141518f8203541d188f507220cc43c787e11b6e1f8c3eb81eb02a207ec32f86f3072e163c2f741fb874623d419880d507224a2c1cc858f17bd054650088fd074623d419880d50db21e5c0fd928b07322fa447a81d31402025404980d507222f6c1128ab31aa6222c4468b5b0cc6103c5048d1d09ae12ac9978150844b364c6fd845d17aa4bcc26b41fb8db21e5c1c8865f0d8e0cd41cb85ef03a607ec112825f88ba11d426b92f30925089636c88e50cce22b4af78ab3081e10746a9862b0926222c33281510cc634720fdc6af2bd626cc33341eb91d2384a0e5c8e90662474c7c58264829723ec699844b087632dcb9385d916d6130cb458304826f04dc77386fc81ab03540a541a9849a1e6c19883110212203414e414b80221b6a081c79b066202542e897510211035636d80b5a5160e8c47a88eb147648e46e6824c80a71a1464c401586920ebc42d401390ee305a006c3b3075a1bb4b85865e8017014c05b81a90f82014c00b80d5002a02dc0a5800b08fe1e2c006400b8016014c47383e4801b199c3e080530026005c06a8015016e052c36385f100161aa437187c90f961c642f086ed0dde25341938f4d1566354c4488b41001a27fc3a787751cca148c91c8822801b199c2f0878d0bb61c6437683730dde07ec05a85230c5e003205ac49304d63d3455a86ed1566354c44889a90bba3ff43e487cb0e320dcc37785470a9e146c0288115001a149c20a865f10be1dfc19c81e106761e241b0400d9e9a2acc6a98891197e252c55a8ddd0bba3ff43148225016a11bc081400b802a1b8c3e080530026005c06a80b702961bb41b981eb1182239c23f894d03962dfc33286c708fe1d3c0fd84930cce1f243e587190bc21c3437787c10bb61e3400685230a4e14a42a3830909fe1444353886504be45e45598d5311222d044a2800b120e0cec05496990cbd002e2ee800b0672080c337924684bf11fc36386ef08da11bc4998275197d003637785e10d8e1f2c3e4866708fe0c9c2ee870d1af608f411c825f06122194112846f001a0a2a12fc47f0dde1b1c3e587c9064e35ec11c85dd0d86097c7fe80b505160892193ca591cfe2adc8be8308851711fc237846d0bba1b1c38686ef04ea32fc49f89331202109c8be86c30ab22acc75485ff12b509d623f84930d8e19fc2158657040500362ee87c90f96003405a80af04be0c2449986a713d232fc284867f0c0d097e8be86c30fbd08963e487cb22f2507455a8ab315761a9c73f8d53123235ec448827304ea08e465f9153096624fc44480af0003000430341fb8cce178438686ef082e11947558ab515662aec73f8d5312322dfc332886511220d141a18cbf12023f342938d7b04e609d425941cb88fe1b1c37687c116fe19940e581fb0925072e33386ed00f6217c0e541fb8f1e3aac559800320da197a0f5c05301aa380a0e5c2030cde195a0d4cb7f0cc9069e90b85db0f1a28720a5c6e30bc21c34376886b11de227c438847f09262534437846516fe19942ef86670d76495c19b92730cbd02de3e080530026005c06a801510fa02dc0a5865f0ba621ac23f894d11de227c20786e30bae1f1c3e285e10e1a1bb4377887110de124c2328337038a150a0a5c5d3012a23bc44f886b10e2113c22684a70296191419985b307c221120a5c5d3077e0e1c3ea85d3051607aa05bc0150f82014c00b887d11de035444f80b710d6207406fc5db108a20fc16f879b066502de029887d01aa23bc2ed809110d61be4320886e802b005c06f887d06ce052c112877705ba1f04029801307d602440fd825f01aa00543bb8e7b0bb60bb40d38842802b037c43e83670296087c1128777257e01a43e080530026005c1f580930d8e0354801880b08fe39ec68680150cca02dc19386cc816f1f040298013002e035406f887d0eee0d9c1f5814b00d24afc112821f2006202c37686c7012639ec686801508fe1d3c32f877f04021b8c05b849310fe11946818253134a04ec4df9404802b024c328804503520054b8b8253091221fc43a8388802b0054087887e83531b340d582f5040e21fa0a5c3670f82014c009801701be21f43bb83eb012207ec12f80d5080a202c73d814b103601bc0d381cb1cd6104a0a5c7c100a6004c00b80df10fa1ddc1b383eb01261bb4363825f012207ec202880b1cf6343423f80d50dc6069c73580b710fe1b34129814b0a2a005205bc6650126080c33780b70ccd069e0498d0d0eb2030424b81a70819030643f86cd04a6052c06081a9071d104e3288584880b1ddc1f5809123160ccc2ed884287d713cc8c5925b0032174cb83884286cf037cb08887c834f069c1c74327864e199a12fc0df10fa1f0483a87c100a6004c00b80df10fa035412f43278cde104a12fce7b04be024c68684fd05c639ec12f87770bb6484c767806f02f658c41108e6b1e0608c429f83eb05fa04c212fc77707a9037e06a801700a61f04477889f04be199419386cb00a61f0412f866510de005c06a88ef113e21c433385e510d611fc376849308ca103c5bf865f066e) (q (ReplayFast.packedGroup 6 0x37491281fe826303d40e78130872f197494c43878d2a23bc0bcc5db20461c0c0bc860e82ff05fc1c38695118224a42ed8df082ff05fc227869d1b760e5a1cccba522de2ed21cbc76102fe0e5c22743899b961cb20bfc38901d24304008817e87130d9c3b041db909e19620bfc1db0d2a05fc790844d168e1d820edc1db2276076c47786cb06cf4eac3f487e70e89076e0bf876101d20e245a3417f90da0af40bf88cf06ce4d2465b81da86cf1b6c376846b02fe233c46e868f0cce22ec438873282ff21b437186db0dda0d9c43587e108fe05fc43886f30e6621bc6778d630e9e08fc9ae85e086cf0d9c0088695072223bc1cc844f06d6114c44f43998d2a3bc41cbc8ef0b990e1e435885286cf1bb41b383870e9e0ecc2f7961d01d22d1c171844f1e421c3a1c3c39106ce0e1c7908ef1072e03ac0588760872f0dac1c4c6130a32113a1c3c44d1b590dfe289806e86cf116c1aa913b0ae10d561cd8c9f0dd90c9e0ec858686234b94bb59762861b3ce46588c86861309743c243058d5e3b52181c86b19010bae3588992854b213c1fe8654853f1e7c00586ef0f6a21543db42978cca177c3cf800b0dde25944b4925714da28ac23c87b7011a19c4489428b8db620dc24942758d52380a10fc465116211dc55982a3126a57ca0efc2750bc21e042ed879f043e233c43884931e3e1fa415f86950cca1a2433188ef109220fc19787f10dda1bbc0ef421f843e21c424982750bc21a2434a86650bbe3c7c3f486630dde39dc3bb8505040208a416e82e30e9e197c25483370dda1dfc333846508221aec1ac89a91379087e13a85e11e3e1fa4477828b1cee1ddc2828e7b043e049c29d911e851721c424986db08ea1ccc13a85e10d121a5433285df1e3e1fa4477879f119e25a455a87810bb620fc33387f12e0109d678f86950cca1a2433187410e1a1fcc00688710dda0afc377849303bf1df423b400d8bc2077c2f7879f001609d40068cb7050a075c4bb400d82721d3c477970b113e2dcc115800d0cbe103c24991850bad09d62f081df027201443a785db11de1fcc450879f00161c3437786890d2a3c7cb9389430cca0cbc3f485df109208ac3b285d705162074175830d05d2080467e8a47155e294c67289671cca40243da95f302b213ac13a428b8bae19942ef87f30f3e002c38686ef0b3216fc2a484ff1c36392c7e984e3148e2abc5298ce5240a4024af9827591be192a0efc8ef0fe61c3413a8d3310721d3c97285db1e3e077c19787e91c7d077e0ef866503b21a2422485df078e0f4c36d8e8b0cbd09d60ec869915a5097ea8e8403181109264868a32848b1a1c2dd930f065e1f7418184e083971eec3db87f90abd04663cd829681ab270481c86730bda19244958907054e1022059c66f243d02869328db6806b23d41d180d5023202cc01a865f0142016450081cb11ca09140d488f10d8e01dc143424590de1e5a112c8790dc5072e05983a3252a23d2050c3a311ea00d4059811901421b1c47881a881430e8c47a8035016604641228493014202d42f0870d034b21ec37140a1806a23d41d181190166028405a85e0814300d4122849311ea02cc05081a50213457c2ea40a18e8200d432f80d5066a199c2f28969156a2a9c12288f50746046405981cb1402220419886ef072228bc027879b252a042414f91f90de620c41758201057e02847bc8071241a0892122c0350cce23d41d181190166035432f81cb14021aec0018ab308ea3fd445882790de5072e19888e9032e1e6c0e5405788f61ffc1228056844b24bc4958981131e264c1568f71156a2acc4b48a4d048624ea0a5c14b19890856001927083a72934883890682073de433d8a3c816b0a740498102806b02d41d1826b006906a60d48072816723d41d18119072202cc0e9406980d201ba0f7c51d0ccd07ae1988cb711e207aa0e9c331032b013c3cd91f905ca0a7a08cc0d52516046432f40ff820203fc46a415193e613bc31440b99492354c1aa40b38fae02e41d180d501660e640138beb2516054447a829d251902e605c915f141102e606a80b307320e8c94588f5072202e405980d50732009c5f5839111ea4a2c22e847517aa36dc0e98439106902e60138beb0f820cc43f08be9118633b46f68ab30cee354c5ef888d081e4ef2059c1510e3203541d188f50722197c19a83970bde089450083310fc236dc3f187d70d8e074c12f88fd017223043cb883900c606543e087e10d8e0894500839111ea0e8c38c81510cbe035419a83971b6e1f8c3eb83310bde074c12f88fd01721e5c4608839081e08544498a79010e124c0018ab31362056c3c786ef04d622c48e787f1129a1fe43fd81ef011228240599419138625a484787150eba29e411a8b8f06fe061c46a80ff0ccd02ce3fd82a3054e1ebca00866f0cfa249c4a98975016609241bf41ef844a28043f0839111ea0e8c38c81510cbe035419a83971b6e1f8c3eb86c7066217bc0e9825f11fa02e40f78796842b1f84363865f02a223d41d180d5072e17bc6db81d307221c6419a822514021f8c3eb833104be23f405c88c114f2021c249800315661e5c5538aa1137e506410a88b10f5e25a40f7c08903de282210ac65f11ea03541cb85ef0746230441c8063032b1aa494f40b982b617bc37787c104d609d4043849300061074904935b2e7a) (ReplayFast.packedGroup 6 0x1e3c43687e112921bc426b407380ce0cc43cd88f11b4634cc0398d5f113e5c741899664897312e45f244d780ce0cc447882851abe46cc18985d91a66523c6ff400d80ce003437144c983a2123426f4087810e13720a7c517029d12e61d88bae89632e8c1d88bd8895717a448144198f5a1ebc5148419080112a62ef8f7e8137026c03344a79c1e1eda156c243055a24ea240c20906b111de81b873b13c911462ed84c685d71ab4175421f9d3a1c9a033c86b00cd05d60ba839f043d0dde60d8c3717e20ddc3fa8d59177d037e38387c7041a1c9a033c0df00ce1752017cf4117f100b6017802b005a3bbc56c429f90c222aa10fd4f71835019e43680df00ce199423f86ed053e17844a6886f10e2124c3be821e853f019c23f86e303be037c12fc8ef1046176c3c08703039e07542798cb7107d087e2ef86e30e1a119400586ef043e495c458867106860d145598935053d019e4368066826f232ca368c1117c62c4445582f32a3d049e2818b59120e2bbc33886b91261019e03380df27b5019e06f8a8700ce21bc0938871119604dc12f85df0c5a1144a8e8c470d46312212fc0670fc223bc0d341379196019c09388710fc223bc06f8c07186e55e423294ef156a2aec6ba8919011a2efc6778bd90992547a046c3b50901019e12f887110de04dc06f88cb00ce02349ca85df1196114455a896908c718b4a8e408d986a30dc5ec95790ece0e6c75f94ee80cf21c44378137011a037c03388cb08a22ad46ba862d0912118624a882288a351d435d8c49181251546234067919630d461b95790ece53bc55a8d7500ce21745df83b7092a2e8a1f0cc452af6466a1d1cbdb2afa466a1bbc8cb180e2f64abc8465031253ba0f0c6c9103904de04680df06ee2a1c43788710db204dc1d18fbd08a24fdc23281e117a90e8e36c83a307c211421d1c39102e60e8a228c5df119618b45ed90972a3a30242088fe50c7625a44ee8ab31386547c25a8eab1ae250141798b4a826f037c6038465026d0dde04680df150e5bac437887101be0a8c988886f01be21c4b7582a306ee0f86232948486ef037c438886f2dd60a8c31685df11962bb4624909717823024244876d15222a5c5478a4913c627941698aaf2382331c1a28eab247e35c43fd8ac5126e249c483813f0ce215740ed42a3986a301c6178bbf0eda3b4a12fc0df150d0786a1388cb0e0e4fa43b6820f0c2a39bc54887c70f8a29244d397450e52140c0f08b5c83070e441d18fbd2626042c3304137919630d4617916f156a35d40338451177d023643681370db6218406f866508fe1bb4377800b0dc60ddc3f0887104be124c399886f0bbe060c2f0894d0e1a14bc14588e112d21d3c36089a514d6485c04690830cbd060e06f866511de1f840ef886f0bbe227c207887109261bb43778e770306080432f8ec7134a26fc4e4901307c23cc420087150e26050c15187b317021afc5144377826e233c23f86e310c2037c33286ed10e2199c39985dd10a225ac4d189a110de177439984930dde1aec145866d0ff21fec23082a30f62244c32d867102821e621bac8cb155e32e400d8f2f1ae248fc5b6946b06ee24dc121874b0e921d1c66b83748037232c5578cb9247e006a183c7f103990716383871d167e304a09bc86d01be4f6c09b88cb020d04de09b825f01be07149ed425f806a33bc1aa41c5838a04dc4388ef90fc223bc06f85db0f1a073442487f12e3a0c5c1838f2f00322aec2e08919150e2e5c75c41c5826e049e06f8126830733bc67f41278fc223bc41185db039a049c2798f1f0fb104de09b80df27b6037ca94413781be4f6c2ed88ef01be04dc01a947304be118c5478183155e1a2443881c528e9060e01a8a8f155e575c1cb86bb0d7e2bb46178bf3188e177c235818288c7118c5c8425f81be04dc4388ef90a7a11dc437825f091218b445d849b98721c1c61a4489966e311223bc0df08a31e042ed88ef10461144027923909e61544299883f0fce148212fca91151e2704557825f1cd111463c085db1046013c91c81cf0aa214cc70d8702826f21bc4388ef9026e1144970835527b2217495394a088a321c477c8137020e037c22888ab156a35d45c88463073e032a231c85d08a718b46f2949a88a31e6c2ed88ef0fe220fc65b844fa6aa208a09bc3810bb623bc3c088210032037c09b8823039e1c0c78f889d1132212416e958b06d204b42a88d3f1c3504de1c085db11de1e0441080191046013c1eb81cf2c7e3c7c09b425f955e097c1cb444d8aba2352220c6bf0b42194a21dc4b916c612d2209d52d09710b5e27f82d6880b0e7c78444038d9a00621fec6d915ed05fe002893681bf21ac0bf80df10a505fe7ad817e87d71194208833706b2360c4d28317155e244442140e1867203821f2d5cb18f50f860a0846282ff21ac0bf42d9866e2934577898b237224aa159c5230565086e17784f882ff05fc16c887110de21b410d43af94e61fe43da42d985b200421c3c08314f5037e1c3886f11de1a5454685db0e0607540e78cb70c824eac04a85c101bd086e376847f0cbe199c24988cf066e086a12fc6bb183a302484b841108ca404c327825e87572f6c35d8d1e874718e41db93c687370eac31c42d98d2a05fc1c388ef10e22a342ed870303aa073c65b93ab0c16114477d82d905c6143c86085b3108a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c1489c8dbf162618b45438bc111f6076401296c7098d07d600382a8839323ec94a8331004a1f047bd87f11012072445240f3827203ca0b9c0070db611fc36386ef050903ce00380f308fe199432f85d70d8e208c33385dd02e600d436d8297100607d40128a8710c2155443c41f5800e1b6c33286670bba11fc36386ef0e9e07d4543886116e107d6003874f041e200c36d83350bb61e0433286c70dde23ec9728a3b10f220fc33186a90f82077c0fa829d90f6124a0fac41d15ae11d44d481f483bf259c52389a503bd0a5e00383350bae1b1c377800b119e2cc44b386ed148e2a844d288fb25ca198c449840f10721d3c10781df868e1caa0b9c00701e6199433387810bba11fc36388230e8205cc3cf880310f2496c33786bb1c16061c710878b10be458454a8aa082e7001c079865f0bae208c071874f041e1994363800b119e05cc0d4849303be217c4078aa7149626a439586031d010a164308b710dd905ce00383910d8e05cc3a7877f25ca077c3318493083a097e80995948457001c12b800d0cc2462c3c593510fe24e120efc8fb25ca0f1c03a848316162c3a0d4d013134a2b5a079c0f30273239c40588730f02176c1338847107e5bec1708e1f0df103ce00380f317b230f461f8c3515d2208c3c08139100606a46a7802517e22a1c6fa8b3c8353001c61e88c317b22efc3b6832310f6301a09cc007185e30f44618c3515d2126c2348e6f177e038c0278bf116560a74543842708d62cc430b95ee81e7001c316927901e604e440182a9188a313c57688c301462f046a7802501962a1c0ab8335084e2e2430085f71b5e25a438e8d568147230c3b6820f07be2a445248d53134e5d147cd80a3227e5d1c4938b590f21052e60e8b8917e504e64119279000e18b436c94290552311462790970f86230c7378bc1009e2cac14e8a8719622a9c5508e85155e038c06583352afe0bec23580b315ed03ce1cd8035001a0052071c3cb02e5021e006874e80e710e40434067800e308c63884691961003647d8331078a1324330400780e6019c00387e10455001e0398007029601cc0038067256e208a003c00700ce01cc34a800d114e32da006c0670d2a549c479889f089602c2003c86d000e1b8c039886b08fe00340ef825e800f01cc003868900ce026e9728822800f001c9f6947d0136038c0799429066a001c00a81a9027103ce00380e3002a04e40798302827321ac61f40f38c765ca443880f281c7009c5f5409b80ce01cc47980071142026c5df85db0c762e640ec92e501c65c9c34d8f1f128632dc19796c7103a130c26e409ba7da026c1b9803502720fb493e84a928520cd4107876d00ce12b4440870703522ba491b89670f8a269412d413980e6019c04d882303b20dcc29e81391872304c2ef8475147625dc07186a90fe24e5492b413986e614f40398823006a49f40d48c070fea30dc071c06703b223cc97285db0f0225dc78f82852195026e039800700ce208c0ec80e301362ee2071c07300ce208c0ec80e301362fe2071c87100e6019c41181d901c6026c5fe40e380e6208c00380f3002a038a079c07300ce076407180f301362fc2079c4630351038e03381d917a6026e1e3844925c901ce43680e30baa019c03988f1013501ce435886f01e6233c23f806701c6111c2ea80730db621c43998493275e04e41c885ef08ea1d4a079c5d500ce038c2238073000e21ac4388139275e0e44079883a83d711cc2388b03163253ec48140f381e607aca8386af1192540c5ab8ab512c635d430a41eb8c7a2e72079cc5f17ee318c6068ba90e0e0cf423a8df91885038e43580f310da004432f847f0de601cc01a86e3119e002c2eb86db066a001c3a786ef10de1abc438849308ea26bc2f080e30eca199c5af85e5046a34dc92b40e388ea1abc10783350e4e48dc5238a51155e32e44e48d351b0e22c4032902b06b21fec11b841b01c503be07786e28353177c107876d0e0e39e2039c06700e60ef42ea813980ce111c47893af1f523592039c07301e73d6c2ea40ef8bc225343868296811f023c5f540e38bd617b448189bb08ce0bac071408f97aa232404f4073802221b432f85d7119e192c43786670bca019c43680070e9e005c8098a471bc217843118760800f03bc003886b09ad001e09c806701de1f843c78f0311e221b41988f8b129221bc0478da3035234cc2b7886b113e01cc00386a101e613cc27e817714ce5c5a09cc06701de1f843c791b311e20cc47c583c5091613647138d3281df019c09c801101dd06a603388f103d606a2077c0ef0579023e03388f1088e0f4469c8371232a32dc033833111e21e6c6d181a91a66023a077c067027203ba0a5c067088e0d9a077c0111142019c478866701de199427185d50c5e17bc0ec814b1071138e077866500ce21b446784e323d61782271c067078a199c2ee886d0dc60cc447887410fe60034472879b1b4634cc70384e108ba120c245925709263e2c19b8cb7232a197a077c06710da233c33388f110e221bc24985e50d7613bc36d873308ea138c2f0878301de00d41458ecd16bd138e3a084e289df019c438849310da233c1e291eb001a13bc32f833709c513be033833111e2111c9d78d770fce023a271c06710da2534333886f0d7617944388493066223c492b890f0f36368a26bc06711e2) (ReplayFast.packedGroup 6 0x55fc11b88891326293435f8a9484971f041b88010801f083ca4c831f04f6092c007870b0a0e1ca21b8c8fb0f020a6c2ed90cb25610d7e564865284931e04890416d82da05bc1b041e784921a0a047c08f00961d8c5ed8bff00d3176c3c1804f042e154428c806883bf11747ae40058f6e1ed483e855d000a44920e5d1a90a4a0092039c5d303ae01ca047c007011e2edc0e581df104a080c5ea41df800e2fa45f086151522354c446876d261a292456c804b0be21b6418088792179072e0038be902cf21e4234408f97c22edc30a8a8f155e023c5f58397000e2f845db876d17d2059c0e5930c82cf001c2568be1176e185454c8a3f151e2abc3b6808f17a62fac56c8be908d21f340ef8d5703ce20945ef8ab10d5e3dc40b3835d85fe2bea0f3c8030f8223ec0ca41df800e072e331829b0af1023e5f0808f0eda2edc3b180e3251d023e003808f17ae2fac5f08ad917d221745488a8f1492354c49a86b703be09ac6a78be5217a11a41f391d91c9e478c0b78927169227dc00781e903ce259c0e586470f75077e003885d152e24545488d53151e023c5f58be117d2077c986888d28b6080c003816f17d22edc5eb86b715b219cc010898112f6247c55783730e822f6c8b7846d095e409c1a9c6350051077e0038be9011e2174547846903be21e21a5c5db0f023fb20efcaaf17d621ec1d5408f97c247ac5db876d000e21745488d5317d2077c5ef808f06960d367aa82028697001c2658be883bf001c5f481df261a198c14d430182de1c9c8f182cd13d50a6e3c092e51cc601442798b2b1e7a0a16194801883bf001c47d8be90f8211a440181958bb61e0441f413b919e0d9c4b340f38bbe11da05ad1eb032a02d2051c00727e5012e2ea8007009600d405185d701e6178438286650cbe1b1c37785db03be0a14376885f0efe0ea43a785ef0f3605f4027923910ca131c23f878b0aa2270c55385991f6614c42db8bdd11c63e6c9108e1b04a61b8c33e813b10f6273c417428583be012c1c880a30cca197c2eb80f306a61d3c1d68285008217ba142c00708fe23ec1c885e10e0a1b1c1078769075a17bc51d81d90d52199c43285dd156a259c52389a50e521c9c301835f081e221418041df8bb6012c05185d701e61784382865f069a0d2c0ef86ed0efe0ea43a785ef0f36013c2a884ff0536001c363872b1956203a0efc0a30cbe012c0798353000e0cdc24988fb06960d342ed86c70e9e0eb42f78a930cc621ec0058e5f1051012e07980a30bc2199432f85d70096077c3a780070cbe21cc1b3800b0d8e199402c85df0bc21c143f6885f222a203a0efc87306ce002c02c85df0e0a083c0ef404b81e6028c2eb85e10e0a1994025828506ba001c32f86c70f161bb442f837106b636444d285f312cd0dc630085f7222a3b021aec0a301e617842eb87690e9e0d4e1a8882285670d6c6ce8892850b001c02585db014611fc07985d70bc21c14332865f0d8e0a1427f85f50c0617fc4f2896714aa2a844d2922106ba1bb4107874f004a0acc38f4285800e012c07980a30bae178438286650cbe1b1c41182850e9e0d443c5885f17ba21e41ca4351832a4a52142c705041e43b456f8a470bee259a025c007014603cc2f085d700961da43a787650cbe0cd436d85db0d8e0a6c411804f24720f2c26385510b163ecc29880252c76386c3c586ed10be203c8fc86fb050a2ab21a3c8fb09064a540128331078a388c58584c9100e489214dc3370926034e43d800a8097001c32f833b0672176c23f85e10e0a199436386ef009613fc2818901123a034c411811500520a6c3c586ed20d61d3c3cd834685370cd436d8337092623ec2418cc52ec61d3c18b820f043d034e003833906761bbc33285031202247407089990bfe180c36387c10f9e1c8c5ac842f06c226ac4d48915154e488437692950e9e426401481151045012e003865f109e11fc2f087050cca1b1c02580d30e4a293c6688a111552181c670866301361bb2069c0070cbe19942f0870500960cd436d884f0d8e1f043e787cd1046034c376885f0536378c394429b800e176c23f85e10e0a1b1c3778201041e1d3c3cd804f24720f2c14d84c70a4608d42cc87511cfe2c4a069d2e5252a198c3a78607041e283a025c007066a1b6c23f86c70dde031406980d10c020d4c1a885ef0e5246dc5288aa7130a224c44792210f821f3c3e6878b13024a5457989970e9e012c84c4367866e101a1a3cf53098d065619883dd03290c0e33e8da685d710bc33f80d31b210aa621682111ecd09363ff90328147001c0518bd901e6093461a8c3705d630fc61e887308d2239c2ed876710460aa433192e50df2306cb7d88d120d65d845df42eb800e1d9c61e8d011522000c60388c30db22ba45a6887b18710a5e7a28b8b1186354c7cd91390006278c35d8f7722de249c5ba8a73120213ac928424d97b2093425840a3800e0a5c63880a300b221cc23480f3272a0af405988d1184619bc3f692e105510af6013833710ee303a14bc0f3052e028c0fa80590cde0aa6003887308d2176c01380591046093498688d1150e5cecb00806d1c3d028e98892791046093407981f501460a5e3b3949a850b06d448c9668849b0e6c00a8a3b247209346e68cc481474df42ed88c31a022a4454b8a8f1aea29246a98a59155e374c7cd80a32936)) (q (ReplayFast.packedGroup 6 0x303c9fb951f04ee3902096c00702ce31c206ec02d025e004436c808f009617c40968167038a1db45de8bc101ba109c5dc846b26c63b620e2c85d261a2a445248d53234e33847cd888d177a44fc67b40dd8d0a037443c84ff0406516c4468aa71542292c4d48d75155e170c1ef8b37038a2ef45dd90130c2e03da096c0071856023c101854c81bb1e042ed94c904921834028812d04620372097c12f005a00440e5c04b0d0a072a105c203181d04be097801083cf082438e834f16722792097c02d00961a1414d402d811e00b40978c7303ce00440038c71250a308c62285e50d76082c42e8ae7000e31c457c826b0e821dc453080e312de2fe49a6846b166257bc5518b6884172a445478d53155e019c6a794cc83cf00b40978c45016a052e31a8baa825f001c016808f029604bcb778c8118061c1c19a801103ce30b41868aa72dda25a20f3c08f2dde300c19a812f19021c1c6278007190e04bc23485e50396198c91e414b80221b64147814b10ba1d94105802d04d6023c02585f10bb6044c213831f19622a9c5508a4b13522abc13d81e70646353c155432398921aec31a878701c62eba0f3ccb115422abc91f8427154e26a424e8aad123227245548a6d0e0e076c4af899503ce029c02e8557038e33ac3dd81210ff61fe48a58031063a0a448a9431f8416023c0a5885d0eca0a3c0168113084e012c2f887c108d21f0c3e787cd0e42353c1ed831705562a844ed89a51eee12ec24e835906c224ac19d81210b050aae3a08aaf197248fc155916f16220bec5f942ab90f63be2147c20b005a004410b828f15422abc47d8331004a4a540e587f109e6018c67681d11d79052e105802d011e2a445478d750556269c6a98783063e11a46a7814b00562b941c98adc82971e0c557814b063f32c4089414b88d2353c18f86bb02950c7e43d8e688557082c01680111522354c10b828f9116092e33181ca842f1e0c3e0846910064a22105c007005a023c025820b18560f340038783189a1aec31a8bb301c6013c10b8c010492560c28c80f5162e01ba105c007005a02d4566415d800e00943f8919b189900b6003808f009600b46388c73178e092c14792850022001c6388c2319c22a9c6ba8aa1155e48fc5568919139226a43a085f10db231142f286bb0c6a035c0ae86732dbe155c54a40d780b6082c18d902906c212ec19d81c7256a035a0aec00710ba308c6388af90bca1aec8b793f7055619d44cd865504ee057425d42ab800e31c457c892703b621ec636428f851e1d94008800718e20a6c33192b111160cbc5508f3d155e1fc48cd8c44851f001c638930d0cc619a414d8c5e8497001c6388af90e82012c3e084690f3e092c3b28c450bca1aec00883710bb6308c94282ab051e16042bd90ff1c690aae6118bc704160fac0c7428f8d7617945c687d11eee19d45388aa10cae29dc4008a948497001c6388469178e0c8c0c7c87b181d00b6047802d136a063a0e0cca91859063e0038c8717a218545488a490c0a3204191929082cb18c4634402d811e012c2f8802d02ca063c3b2876d15aa004436c81c1177a109c6708aa715422ab452589a91aea2abc4e48919247e092c4af899504f6029c0f3805d038e18d4244427b857e08448c492b1207e0314147872a84972ef40ed881717821aec927887b1775079e4ca8a1f124e029c33a81bd02ba18fc2f286bb0ca9076e91f8b83158a11b467641c18536198c958888b065e2a8479e8aaf0fe2466c5e0418f8e8217c442e930d1522198c3348d531962003c5e2829b1779003e986867510ba2a4452491a70ce6354c7cd892b13da24bc4ce897b124e26046588a8f19722abc54b891513c6269c1078e6f001e52644258acb2afe36f44c980ad0d7e450476a4165800e00b4047804b0be22c244e58bcf289a2e1c42e838910962134383870b0e122a4427f88f71492269c4f18e3b02d607040b28c2b071624ac4f68f3482cb001c06289cb10ba2a3c5578a9113822f3c256818f02c90706003857d0aee0d7a0c7c04b057e18840b6c00707990596003816b161224bc493898f13a2240421980ad28ca102445582f9055500b6047804b0be21f04125816508d200b43b2876d0e36200c5de8ad5178217945988bb90eba245c12e85330c6a00445cc834b01ba13ec419860c805b1f343e7874110ba2a445478a9b1aea29246a989a713c6000c55789191eee00b44978981124e26744b0895302da109c1658ec1247e11b433489930d7e3b542d2818f014e071c58381450cb617945e0418f841e3a041ac818f109e196a0b6c7cf0f9a21745488d531eee24ac4f6892f133a25ec5478cb9155e2a5c48a8a49177a003c17d823682cb001c125808f009617c458489cb179e5134615885d0a9a2a445478a9907da29244d389e3155e28fc91f81db02ca09ec05781c102da1abc1ae41db80ba15fc2c0857b0e523bbc425870b0e1203e432c8957015a241a0b2c0070f8e21ec63f40af800e21745478aaf247e2a6c48c8a9113c6269c5248b0903ce09ec21291a11d020d6439480af02be0594427833903b612d432a84e708da1afc656427b800e48fc5848b35124e2b14ba48b8283cf001c584816d03cd092e125804a846f1f3c42e8a911aa63ddc3e6892f133a0c7c49589ed12f626043e18a8f19722abc54b89151492083c007827b1dfa) (ReplayFast.packedGroup 6 0x17c40868767261a21745488a97151e29246a98a59155e284c6e98cfd23c622341668cf702ba2fac5a68c8082bb1d9c6df83a3046e2d34624410d801e00b41a88aa480b7001c02d878b001e02be62680070c6a0d445d9405b800e00b463c87050ece321c5f4800f04d6012c42e8a97151e2964557824d00b602bc0038c2b0f3e1d9c42e8a91134e29245f48b0902ba3134382876710ba2a3c5578a9714b236fc1268f290219057600387050ece2c2419c820900620e2c1ac8cfd0e5205ac123410d8ece21745478cb9152e29645488705021a3c6c08b8335168a2792057c00704d631e43b3870510ba2a3c5578c87152e2964126805b000e31e43b3885d151e2abc0ae8685012f0094731880880b7001c63c8c8710ba2a3c5578a9714b22a4458493b118fe0e1476a88ab033628d44f38c4d1b7e24dc4bc8935233607b4086400f800e00b402592e100b602bc04b800f11821e2c4618c7b17a21c140e08a55189e18d45da85db14764b9495887dd1a2a1fc44048e8d03620c4460141c19186000c948400f812e016c01692e10096598c5488a491aa6269c0078bd1041e0704b318a9114922f4497080031832374c54b8915095a080c6278a49041e354c89f8f9b1eee260448f899706a64262007c05b012e02bc01696631522354c9708a491ba62a6c48c8a8f155e2a5c52c804b001e094c3828dbf049a096c6a98f9b17822ef4794922116ea24cc8a88cca84b7000c4d38d531492083c654887b1809094e6128bc911f2488211cc8fb101220fc42085d30509003eb318a9125c22a5c48a8a8f155e29246e9800f0e0a29646df800304fe2a4452492e11ba62a3c5098aaf152e296443c82378e0a17944f2833b052d003e25680030be22f24608820f2932080c11b800e812f02bc04b8238847b34045478aaf11862cbc493842b27f908e643d8bd4812f0fb402d802d17c62edc9708beb1a022a445248fd9153624645478aaf2272354c4618ad90db2012c2f88bdb012e2f5ca41945b075611948fb89ea812f340454788c3176e32e404b8bd3155e2ffc47d8a3b06221aa422e88ac831317942f385e90d0a240c7018a191b7102be003805b005a4b8436c804b0be24e5423480af020e23043c588c319022f442968a511a6a550460c8189189d06364938467130e5aba0c4c635176a076497283270d0a4ac497985e5065e138491b83c71805041e234939525c2598c7378a9115aa2d345e540af88d200b49708beb17c62f945db928d118634046948ed506ae2a44547823d047229246a98935155e4b54545888d19d622ac1f883ee80b7001c01692e100962fa4a268c8700b61e2c0578007118231e43828bcf189a041c4d88a550312300419a82d4820f001c6268c791182041c4658bcf161229244d38de121da15fc12d833503123002083c0070f3e2f3c08389b1012e30046268189800e18d45d9811f94764b9418892b109161f7419785b2820f001c5848a49134e378487690591d8e15fc20d8b34815f001c643805b11961e2c460944d005a2fa402580af000e305c63f8c87179e31e49708c4d023e29540839416823f001c60b8b091492269c6f087c504b60cd460081078906041a057c007179e4b840038c7f190e31e43fa8c0127622c2462680af14aa2acc1c286350c3a2ecc458845d062102be19b87051492269cb6c8fe51bc254f476385e90f8a106c4959045120d016e003802d18f21c14643944d179e2fa497086d9009617c4b318b8715222a5c5478a9b1492269c48a8a59155e246405780070f3e31e45e7944d21da15fc3828dbf049a2fa436c85f100b630ac08f8f291899047e49e8a750fa6108c18d8b672312035c08f828280b7001c5f48bcf18f25134876857f0f3e016c60b8b09095a096c19a8c010906001c6268335180223ec083c31109a9016e0038b0900b6416459a40af800e31e452490ed0afe1c146438dbf049a2c249d8838518fe3b544558e8d201254f40cd946513aa04340578dc6805b001c025802d1182041c6388a85118623446398c23025f0a3406e4107800e00b4083812f10e620c2097c007020e00b4439878b100600940038107005a21cc097878a820f00440c4802d11820634468825304aa041c146c783101648741988847236a1de2129c02d031a23440c480271182012c43b80dd184e30141298bbc84af2f046048c4904a72b5c696852c831b001c0c49649031a001c02c887704aa017c29e85e513ca26c43f68f07038b08d46fe418d831200b402588c101ba0bb20c4c007005a230402588310f16051e06e8331031904be460812d809603763c085db05360dc495882e705c2211c27981d1086d00b600881390059023e00393a280d3202c474945280bf001c626405b883626b2016c0110096016c627802d00d25082016c007009600b4342805b18e6321c0478bd1053630b40b38af480b70374097802d00b60044101804b28b61e0c03485db00be3be406086a90d9a1b24af780190f824c7c23440c18d0a1bec761825310f257ec686860a80bf1a14003825725ba353c8c5860b09e63434060405b811e00b409780dd04d6080c0038c2b1612305ca2e83370822062475580f71ae2051ca8f8e49096a0bcc2d58995063a016c02f82c721de0a3206ec007025e00b404780dd18e22f1c611812d19622a9c55689a91aea246442e82031846))) (q (q (ReplayFast.packedGroup 6 0x1bbc2f885e10e0a0f6400586e3129a56b47528ab5156619e433d8a4b1aa624d41c58f9b19d6249c03081e713de56821ecc29d0ed21d3c156847f04fa01fc36d80990ec100b6007866711ca0ab423f86f30cbe175c13e86ef009600b4155849310f61b8c467834d154e2a845258aaf23b2181417f88a904121d3c3fc91eb0db60cd479589671326179c255434d84fa0b06069834c85570ab423f865f04fa01dc15591eb0db500b613e85f10bc200b4069887b01072534af58202805b197c13e8493005a1f0c3f9808283732b14499847b115501fe00189b1042a1d1c032406d80fe06e416086e4800f001c03642cf800e0b3a0bec00702f90f36003887e8757001c5f343a3800e25721cbc0072da90e5600383d88727001c1ca4325800e0c920abc00702ad081e00382068717001c4714385800e2e521afc00711710d76003853886af001c95e4353800e583a1a7c007117d0c8e003898c863f001cb39431b800e5922186c00715010b9e0038a3885ab001c51b42cd800e115a163c00727310af600393b0855b001c41842ab800e209214dc00728b90a5e003937e851f001c3cb428d800e1e2a142c00718fd0a0e00386d284ff001c600427d800e1b1a12dc0071855095e0038be8846f001c5d9420b800e30f20f6c00718f107260038c668383001c643419f800e11620c7c0070fdd057e0038c7082bb001c5e74121800e305a07acf4d1d462acc83e94b081071c1419b8003083a08545448a5515663d9c6df8e5b049a44c41048e2e805b001c382865f0d8e1bbc24983370006107452a8ab31b7e093489889370106264c4a2898f005a03d444688b31ece2a9c550910f12d226fc6e1815f1cd903d620e83370f9e01247bc867b154236446d789bf02be53e2016c0070d8e197c249841d0dde00b4024888d11663d9c55380c70422292c5bc40498f9e09f2016c41d066e19ec0678d90801f001c016800f17c231c4024805910e60af49ca846901ea308c4688cb1154e5dd44b440f5801e0124439802d272a0af4025800700b231c44398469188a17944b48aa700ce23a45738c8b03b20c9c51d88050fdd019e0038c7118be2a147aa4049800e00b40078be118e231cc4618049184603d4abd846900ce497c5508c0f155e0f8410140f5800e003c6228049002231c463988c3005a012c0908a1515222acc2b58ae70bb648e402784c70a46024c43c86bb0bca533431485b501ea2c5a090c007001e31c45f08003031d016e2dc8121269d0126003800f18e231cc4618be115f200b402d80492af64e5463683e1020e2aca024c0070022003c639802d18e2012c0ae8d0100922a420aed2e1021b4a5497e80968093001c0078c7100b631142f28c730d760044461802d18d62be40258d011daa2a3c3fe8aaf22de07245e3810d17f24d34795804913c9043622e88fb06222b9a083c4691aa624d47bb83e709321ed4339892b0aba191c07089e4815f230c6808ed5261a2a4432194e280b70044007802d17c2311402d92e106a2052a02dc00718e231cc6808a910006082a020c2751da9007619a8705125624bc526898f04120ab2009cae31e35003e008804b005a003c013805b0db217c44398041002611a400e802700b221dc382876728b602bc548885d11a2307460285e50c6a176c3cd83371fa62e8426384ff1ea502be6a98003111a2344602401d90e6041c4688857177a14b45288d352a8221dc60240138082003c025802d004e016c009800711ce313431a8bb30bb61e6c02797610b16211cb7d832d225d004e00380592d5a001c5e78c2b004e00740094041801e012c0168027015e1fb4439846900b621cc020887704ad010643b863500b217943828767021a2eec5cf923700820f1c5f6410d8e0a0cdc20e896915122a9c5cc8293112502be00380af000e003c256804b005a009c02d876711421b645e7944d021a25fc548966311ae2b045618925133e313400384ad0c6a00a45d9909925ca0afc958410d800e2f3c473805b149237843e08c8a80b7001c63c86d90be221cc473846900b630945408cb1020e2a9c6ba885d0eca176cbb096fb225e1c041968e130032073c552405b8fda001c4398c7518f22f242968a511a6a550443b8c10801f001c02d800f005a04343c5815d0ece21745488a491aa6374c0cf8beb185a000c948830c833f1d9c42e8a9104d607040cf8bd70006080c602419f8ece21745478aaf152e29641268a9122721c145248d5304a62a6c48c81ed22da11bc89e819f087507b63b387051b7e09346cd808308562674a8b8d5683831d9c42e8a8f155e2a5c52c87051b7e093454891391492354c1298a13047a2f5c11b8c1c82bb001c086878b00b6003c016804b17c631ec0ae89dd152221743b281c10d0a176c6128aa5098e1b2440c86fb296606d49a741c1800e00b4086878b00b60574548885d0eca2acc007804b000e176c63d878b188e2a9435d804f098e0f942d88fb30d2e555a0aec02d17c630942138d5300063934608887b18e904360e0810d02ba003c02d876703d9094e3e7888d059a1c9a123c7671a022a3c5578a9714b22a44461824708424ff2123cd5311863a0c3b387051b7e44e45ba8a07230107b646181c910b9066e47d819a82bb016c0ae88c30383003c627863506a22ed20cdc839064e4bca0aec05b08d200b49ca86d90096) (ReplayFast.packedGroup 6 0x9f442f86ed005a1b6432f85d70dde012c2f8800b0dc625341c982a91ece2d3467483250412277452a8ab3063206e2018c337000611944ee8ab3115a454c4558b691c9216ac179820f0422454200ec00f08fe00b432f804b003a230401b80310cce040c04386db01ba0cd424985e50bae09f410b807303361b8c46785ef1bf242944b288a308fa08441048a6d0f6e0a442ad8cea810f007446080870061045e24181d9064e0f1cafc4103801e199c016804b010e1b6c06e80b5801e09f432f8003136251ec05a85ee810f00b4025800d01b900c6007847f003a00dc46084ad005a197c2eb827d0dde012c2f08705010e002c371894d00621d3c1078605148e29445578a5319ca272469a8edb26f240240ac95f30f6a340c36d855d0926120c33386bb0bca22c485289d501c20c440c9898b0bde195467a8887043e048c1b04031801e11fc043894d0dc6002c2eb85e1003a00dc460802d0cbe199c35d85e50062124c08186db0f360d1a018c00f0cce179435d894d0dc6002c2eb85e10e0a197c377833700625cb425386631342244a081c3350e0a429492b84a712ca0844104847d052229b40ac4087801e175c2f0870508fe007401b827d0cbe021c3a786670bca06a414e40578bb646a473192e51c06075c02886410b7a3dec5938056810f00b4025808725621f7494a4087812e00b201bc00f0cbe175c13e88790dc600dc053874f041e021c30240a7839600b201bc00f10f2002c32f85d704fa178401b874f041e3784043ca511a6a340c143403790f2003c016804b0d0a230414380318662003c2f086670dc600b432f827d000626c452a8e5b046a4b943cd88070bde007ca3d86da803f0cc41e2848b2ec604641c684d90992007c965401d801e11fc333801d009617c4007865f0dde00b436c85d704fa1b8c5a68ab31362002c15488cf00621aec2f2916f23360bfc3f8894d0ff200dc24980a70e9e083c3028f67214a291c2178339067627242338a72806300b447d804b0be2003c32f86ef0db2175c13e86e3169a2acc00586850062021c14340a7805a23ec007865f0096066c198878323d6514c2f78f610db6063c5b792f305b61174896889a810f23ec13a803680631b8c2f082751e990076007847f001e199c016865f003a21e435d8031006e0a72039c80311f60cc43c19453108e01cc7bd40378cbe09f420e80772bde1b6c01980868063175c13e86ef042e1d3c018829c803b00b447d800f0cce197c2eb827d0096178438280370206124c10186bb0bca0074339888b2dbe2a9c2bb93e4803b003c333804b005a175c32f88fb0bc200dc08184930406179413e82a90e0a12b4377801d0e9e083c6f092371ece291c2178aaf14a6284c4b3892b22de45f412680e113aa149c928401d801e199c025802d0bae197c3cf88fb0bc200dc0818493040609f415486ef03360cc405385ef1ef6056c0eb8439003a13841e286da820709f438286ef066e000c20e920914aa2acc7b38aa72a2208240c48968806f003c2eb85e10f3e199c13e87cf0f9a21e443d8036814f4a54016405791f6380c2ed91a91cc64b947ca81d71012014450d9412806f179435d87050cbe09f43778493014e0cdca87867511761ff45034031841e000c7f5803312fe2acc33a88ad115635c402486c12142264a00ec92700ae0cd43828037003a26c452a8030814f197c13e86ef09261fac19b8feb154e2a841048969137e17ac16c403790a225944f289b914b200c655980371b7e24ca016c00f0cbe00b4018887300161bcc13e80590cd2199c2f2813b1542224c20e887705cd00c600786f304fa00b402c86690cbe21cc00588cf06ce07ba016c02d001e09f442f82ad0cbe0694025800f0bae11fc156802d020600c413e885f0dda1bcc32f86ef0be20fd447286671bbe03dc17f88a90db6124c3f880d319622a9c5548aad149626a46ee8a6d123221ec37188cf0ff22b144c9893713d226244a780710e9e083c3958359200a213c19c833b01c21eec67a84e5153e4422038c7651b2900c613e885f0dda1bcc32f86ef0be217843b48117156a2acc55d89a91aa624647cd80711ef22234018890d0e42265c4a3835906c2029c19d8fc2822f1bb447280f71152124c43d894c820700b4141800f04fa217c37682ad08fe1bcc32f85d70dde23943338103022e06965598d5300060e2c0d28492822f178433388e50dda0ab423f86f304fa364c07b845d10c2124c069906b0e9e3ccc1e5876082071c140818ab515662aec73f8d531232544401884a3132611b43ff82ef255d040e382920d07ea377c17f81030b4e24dc8358cb11ece26545538aad0422082418e8e7f1232045c25d8527144e06ec07085e90cf248f20f3c71701ed06e61f78f4c82071f343e787c107ea4834ae288a90b4e06ec4c987f1124e00c40818aad0b8a246441540319f3601c47bc8980805b00b400788e5055a1bcc32f827d0096079c155849301a600c41e48ab28063003c025827d0de611fc15688e50cce197c01681e70556124c43d88cf0dc6175c37785f1115a0bfc45487f905822a9c55089a913920dcc36d83351e5625a40dc89370bce17a44a08907041200c41ac842f0c6639b21b9c4930cce12b413e837313aa064c10186691b810b0615688e504fa1bcc15582c10925079e33388e5055a11fc37985d704fa)) (q (ReplayFast.packedGroup 6 0x20e2044c0d1003a003c0978c4f0c6a18b45da8089187d039e31a82368113206c34280890c1e41d4ac880e724610716a43800313ba2acc543942908ca547c25a8eab0ff635c418b8b4b0fe2285c9ad41bb8bb623ec51d92e50d9a1a2c2dd84f31a3506e69ae800e83531ddc70887d7199a465c83a40d1840603420d2c3350481066e680862d0ed62f020c9c8fb1476076497286c90d9a16ec190801880e7082c5df8c390ed601cc68040d182060294081801d0db2003c097865f0bc2199424980d102e5062647d878f06621324063417384fa000c55989dd083a0cdc377828d0dda0bac59484651d56392425a8d710ffe1aaa068c27d083a0cdc2f081230cce1b8c00b85dd0e1a219414c8aa701a2224c14985ee825f040c00e800f0bb61e34097828d02e6028e051820a82e749f4a2d800f290e000c4ee8ab310462a1c23280f71d5612cc35487f1062e2ec49a0412f825e07d2091c8fb0f1a176c3eb80c70f560744366832f024504be00788c3025e49f409dc003290d04be47d85db1566208c51d92e50d521a2c2dd88a91b6e1fc468a41238b761bfa083cc05182202345dd4103803a034e5bf800e819f311c72d8c48818f1f5c11c401d8baa003c9ae801c816b0becabf8ac50bfa24ca055ccbf124e19cc44540a79c222a7483b409781022e62041c20b0006301a00ec01d0ba901fe31b820a803b0ab4007801104fa197c23f86f30bc2007437686670dba025a00ec011055a003c32f801d013e124c379847f04fa1b7400b8082803b1784379847f04fa0ab400e86ed00fe124c333887b012f1b8c00580972b5901fe13e80031566079a00ec26b0bc21bcc23f86ef04fa0ab438c807f07da199c472887b0dc6005c4a695ad0e1a2acc6a98f790656126400e8981130e29843ba80f4803b3de4195801c80ff1784379827d0926000c55986672b5a1b8c3eb8a6280e72a5c5478a59155e020201fc2ad03da0b1c7a68284805b1a44346806e803b1264493400f801e197c13e802d003a01cc01f88770926000c4d882ed10ee124c37682550db60714784403f801e09f4039885f003a21cc05b88cf0dc6197c1b3802d11ce01642eb86ef0096178401f874f00fe1d942ed97612df61be4380912f0cc60afc19688471c261fc400c80c7039e17ba03fc00f003a101c007827d00e6217c00e8873016e233c32f836700b2175c02586670bca04ec7e98299154213fc062860d0cc6224a039c00f003a00b4473804b00e604bc2f04073801e007443980b7119e197c01685d7007e01c63f6874e807f0d9c02c820f0ed212dc8524037896e25a2018c8e7091e2fd4408822e803b0074007847f005a197c2eb827d009600dc3a08031051a01fc13591eb01561b6c249833500e6066c37188cf014e199c2f785e51bf22594451847d08f629b467587730ab624cc52f4031806e00743b2800f08fe197c2eb827d0dde012c05a86ed10be00c424980cf00e2199c3a7820f04061aec43d800b119e32c45538aa1149626a455789c90e563a0401f899a819f1bbc13e847f0dda1b6c430833502060b2c00588cf12d23b64af786250ccd01c600786ef04fa175c32f80b50dda217c01884931a9e080c005866719621aec5508aaf11521fc403840b5805a003c32f827d009601fc10b91eb0db60cd4055849300e6233c053824b03dd02ae00791eb0db602d4333407f91f6037201bc01d0eca003c23f802d0cbe175c13e86ef0096178438287690e9e00dc460828d004a4a541a887f10f8217bc03f86db066a02ac249810d0dc6080cb8e80d30cc64ac415f80c7085e199c35d85e51bf225a423e847b14562df432940c791260acc5538aa9018e033c4d48a6d06b2134467540d38662176c37c88070c8102ae32f833504fa000c23a89b1199e199a03fc02d252a1f0401287f10662003c2eb87050cbe09f402583c5068e13242498809066e000c20e86e3156601fc33186851616193422e88b080ff00b401283c506621324403801fa44a007a01bc00f0bc2007423f865f0bae09f437780370db60cd403f86ed10c22cf45b487470e4222ac04bcdeb196101fe007827d0cbe11fc00e85e1006e1b6c03f8493066a00b42eb87690e9e1c1437780250fe2025c3718203020e2acc8cd8666812f4a543e0827d0406025c33181ee806f00b4025800f003a175c2f087690e9e1d9423f865f04fa00dc24983470dda217c055800b0dc625341928cb119d22a9c5508aad149626a4557891904f6392445491790b460a4419c84808157197c23f874f053a00de2ed827d0dde000c20e8ab300621bb447d8025252a0f143f888a911561aa422e8b0b0df1007600e828d001e09f442f86ed08fe00b436c865f0bae1bbc02585f1006e1d0406986db10c205cc19a8b3d16aa0b2c3a78b6914963a143c182090156040c00586e3119e1c945a68b3113ba13a410d41038dde09f42d68b3c81a7003c377827d0bae197c23f801d0dda217c14680310926040c3a780d320d5040e007804b005a0074377827d0bae197c23f86ed10be0a340188493006e199c36c85f11a9e002c37188cf19623d9c5a68aa715522a8410489dd156626a453689c91c9208ac2f792c904061aec2f2916f23360bfc3fc844d075d021e2ed879b009e131c2d88fb32aad00de00785d7003a0a3432f827d0dda1bbc23f885f0062124c43d800f0bc2) (ReplayFast.packedGroup 6 0x2f3484c40018cde0cd45058d5313c6338c4f288930cda194c217842d02a6000423340b38cde5b7c05987ad1d4d02d60fa88c303b223ec25480cb285246a451d86630d5203643168aed17b60cd406682eb13622acc45480b5197e5b7c3d680b281b312a45ec8c2f066a0334559919b0fe206543e089912dbd03366a989e313ca222c3d3865280ef035c08180651046045406c828d1df2029403b827d0cbe1bb433285550ccd01de051853d00ee1aec36086bf150e032c5768c0917b630bc0ab82cb042a033474289d281b3003c00e802b0352035c0328103014a14f42548a3b25ca1aa433180d904fa1bbc32f84930cca1b6c00b86e3083a000c23a8893137a2acc68b8aa1211e22c438a89bf1392106206cc1f500ef230c06580d90c5a302403b8bda81b32f6403b8c0681af040c41180e101ae00ac007801d0eee04dc2ed8381160a0f540858497094a0e3c80d810f070603641038cf2826f36548ef83cb1e4e3cca070c10301c2208a082c29b01e345bc02f40e180ca035c00e802b01c6003c2ed86810799020e0418bd881af0074007802b0126040c411409391f607641e3937501ae024c03a40d78eee13cc00c875d2006174c12e8537107e53ac6db80d9026500ce520919b19663022015c065005600cc13e865f08fe035c14686ed10be21ec2f086ef04fa1b8c005894d0e1a32c45548aa114da2abcaf981590f6a48fc7a6917905ee1574321893701c2193206bc0330056019400e800f0206034e411878d0bb6199c2f288fb0bc211fc32f92e51476034c24381ab10f61b8c005894d2e3a1c3441f806301ad034e51d92e50f1a176c33385e508fe1aec47d85e1018e1904371800b129a0a542de870d1b6e018c2a3817709fe034c55988b108ba035e585840d078e0a8436d8335094d034e13e86650cde282c6a989fb11fd034653488a881031c345488a8f1aa624d4557888b0f6a190c7a640338066019400e800f16fe49f45bf828d27b62dfc0fa8b7f293a2dfc54386d901a2020430c8d55033502066178635010103465bf84a901a2186455388230c5a3a1404d8aed165a2fca068cb7f09522ba45e18bf11046026e3c685db08a248e402783cb0b7e1cfcb1d806f03aa07ea044c23d132615fc2bd895501f2181a040cc1b15d22efc213876b011a355c5488a8f153619cc4d38aaf12322db491f80d70479016e60d8ae917122fc2019c01d001e040400e800f16fe07d400e800f16fe00ac0328033293a00740078573118623ec1f6805b03362a446a9929b0f82073443d971c80b72dfc47d84ad185e01cc5df86bb0fae1dac0e687f11da900ce5bf949d0f1a031c4618b7f11f612b41f680330cde016c0cd8a91152e2a3c6a98a59155e4a6c3e08307233631240408bc080b723ec06492950662009497987c11b6e1fc40ef8dec806712b41f680f100e500ae032802b04fa197c23f849300062acc068802b08fe00cc032801d03a223ec249827d0cbe000c4d883370bc2024c0078b7f0cca199c31785ef25ca28ec2288007035e06c43a7900f0db60f1c09984db0302067a015c01d001e0404015801d001e2dfc051402b8112034c1468065003a516c0158bd708ca003c2ed878d16fe2f64337916124d22ab43f8928d12321f5c8bb84b280570224069828d0066061c032801d00062acca2d86d9001e2dfc02d809b00561aec07b8a868137000c55989dd066e516c61b8c2528da04dc3378bdd1d561ebc56d402b80062acc19b95af167624b4511863f0cde45846c88aa7155600ac04d408981120072069c01d001e034c080cb7f27b5034e00e810101a649f2080c033003a003c0448b7f03ea230c20e833703a223ec2ed8e630e02198c41186a9035e364403b80c501960f1c099408981a6521a019c0330112124a068c28d0dda11948b786668113003c00e80650cbe09f420e83370bc211fc36c878d16fe19943378173018e1b8c005894d01de1c343264033803a003c5bf81f5003a003c5bf927d003a003c5bf93db003a003c5bf878d0bb6022433180650db2230c019948700b60342019c8c316fe1e3447d80c7104628ec354864128520a542e087c1004a222c5508aaf1e9a22b41e78033182102ee4618d01261a355c54b8a8f0842296455795af1709026e0018ab3118656bc04d893680b7230c08a863b00b5026e4fc894f083a0cdc082863f01762f7438881d2811300740078b7f24fa026c146801d001e2dfc03293db104604540078b7f0f1a176c36c80d101120482068c00f0276521ca2d8a8713ba071423291530fae20248bb409b803a003c5bf809a80b7000c4ee833718362ba45d1846500b5022619b8b7f0f1a176c0f6825b0536082c20885df0112547c25a8317036a1bec3548ffd050a1f5c404830a8113277c4ed8d7512d22abc42e87431d55019610180890cbe003c068801d00ca09f4249800313ba11fc3bb85db26ba199c33281010cc616ec31785ef03761bb41a7846522a61fc418b968c82034d7433286cd08fe09f40f385ef0aea51c437640658112197c00780d1003a13cc13e849300062acc4ee89b1083a11fc3bb87410e32199c99686db08ea51ec7df80650bde04040dd828d0dda3cbc1678d7105de0e1a0f3c5db04fa000c55989dd08fe06ec14686ed08ca03dc9a786a92e6502261018088839748e429a91b5003104be47d80c925e6)))) (q (q (q (ReplayFast.packedGroup 6 0x11e48c040038d8a11e44564001800200d40018741001a0e8c00a865f0dda0fe43bf83a90fe2200c40584f30e9e1e4c2f7800b08fe4d4424b925f09250056000800d006a060c001400d802a000c0008035001a216c00e93b303ee197a00ec001006a000c00a800d11f6024c096401580061d040008035002a00441d186ed10be248c1fc865f074e0ea4401880b09e61d3c3c985ef001611fc9a8845d04c90056000803500060e448f5885b002209f432f86f3075a17bc00a805910e621dc24786d50cd21b8c0058493083a224c80d8aa72c1a292c3b287770c0a175a00ac0110002000c01a91eb10b6197c1d685ef072200543bb801d092601d498c8231101a22f4a75401d80220004001803523d6197c23f82ad00990056008847f055a0004001803523d6216c32f83ad0bde1bcc13e83910bae1c5c10782ab092601d49759319101a0974a75853710f61d6c371876523b232ac1a64003800200d40018027003a00541cd877f0dda1d3c1d4817d0bdd005600e8003004e000401a803100b6216c00a81f6803b0424001802710e601640009395003a00441d1892307860d9c01b8aa6803b000401a800310e621dc0138059072223a4247801d04fa1784379800b0926175c334841d11262a9c5258de10e9e0cc4bad84df052e05ec18f801f1bd2077200fc33111d21b540cb85b30a19007600080350006009c00a804b0762026458d8ba88007000401a8391003a00ac32f80030bde0eb41d4874f0dda0cc400f80c90f1e4a5447d8db7063e075c245812509c1007e00e802b0006178423f85d70e0a012c32f80010bde0ea437688fb075a1d3c19886670dde09f401a8391021a009494a879b068e1b8c53e8337083a007c40386630d0a2c2c2f286bb08ba345a00fc001072223ec01a83310992007a001c02b0cbe0074000803500061dfc3a7809b0056197c00080030efe020c3a74003800200d41c8801d000600ac33385e10cbe09f45bf92e50cca198c2ee80770926107404386e300161c3412f40878f1a4b945bf81d9018e048c08580070266484c2e44077803a000c5bf802b01a6064a001c01d11f600ac23f865f04fa000401a804b022e124c0018ab311f60c4451d806308ba1aa44a688b0805701dc015928e80ef0074000803500ee3ef404d800100ee3ef4041c01d006a012c228879b0b621a5c043407780562f6c00e807716fe4a5a03bc01d11f600ac5ed8beb009601dc35486bb0d0a43da03bc02b17c2012c000801d17d6095c461803525ca018c331957d22d5018e47d811e8057007400083b1002a0e6c0158bad176a00041d88015073600ac11b88fb066200d41c888c300c6062406484b900ee0eac559917908ba0c7c94a407789061582031c001076200541cd802b046e230c5d288fb00962eac2f8876700ee018c35486bb0d0a380a03bc3b115a208dc36c83ab169a21ec5d74063956609e4454402b91f60cc40008035198a20e40ec848b0ba65b1c381806327bd00763b08109002217842eb88e50cce1bcc23f865f04fa0ab400e86ed10be08cc249887b0dc6344cad6401d8bae1c1402586f308fe197c13e82ad000200d404c885b013e1da4249887b06ba1b8c05c8ace801f354c83391311b350006000800f003a00ac03880b2805700ac13e801d10be0004439800b0dc6009c1b380590bc21c3433385e512ce2a844d2880f11260d6c331902080570074008802b0002003c038c80b11ce0bb42ed81ad04ce5ada015c011001e00ac5bf81f4805700ac411800110ee00442ed807700560004473801d004e21cc02c8071098e1b3ca9d40778056004400e8001004e21cc02c800f10ee026c038c81528b62a1c0388a91020e0cdca14949d0e1a02345ee8bbe80e3354c8b08082803b0004013800f003a029c13e86670db60d9c084807110ee2bc42498235000626c403b837b01fa17ba038c0590bca21cc37183670bc22a0c4d880650bde069403840b3a6ba175203bd21d25ae01da053c011000200ac052c065104501de0ec88e90bb64b94b00806313c21372032c1d911d2176c9728a3b2c02018c36796fb276e44da00ec001003a019433386650c5e17bc02d85d480cb000400e80111046016e36a83c703b213c4b7d401d800221cc43b84ad004e016445081b9005609f437785e10cce0d9c371800b09261794386841d12ce2a844d2888d112619a433986f311b200c400e8abf0e9e280c2f7402b801e00a65bf8010803b123c4748327112e5d8a000c103014a000406b810300ca007413e865f0dda199433388610aa90076000828d01ae040c0158065003a028c4118741001e1c64014866f150e032c316846b070a2f6c1af8edf018a072c0278130805312a45ec8c2f18362ba45f8805b066a1aec59e8b3108d626a46ef81f1202a09b2000c1030002029200bc9f50ca50006081882300ee035c0328103095200ac3a0801d001e1c6409780a7016a197c33286db002e1d3c371827d066a199c35d80b30cde1bbc08a84ad147600044bf89b1142a2acc01487130e2a033445883791b0e1fec07f40cd8e2a1c4c33386bb04fa1174451847d08f603342cc855b0c82194c0d58a2d134229b455587b911260a84b9740cd81fe054449b402984fa19bc377896912d628ac5538a110cda194c449855d085e10b449780611256267453289ef12421dbc28480290c0e) (ReplayFast.packedGroup 6 0x2abc48c91e513062cec8bc800d2b5e476c2c095e68103007c02b828d15c253c4609810717762a5c040876b14b21f2c3e493790479027e00080031a5e021c00f8057051a309c5de87f30ed60c145bf8c20810f000400f8057051a000c38c879f1b9e014c043809b001e02340cd8bbe801f119420b8a91153601046a9891922c247944c18ae9001d026e00f8057051a2b846038107177619bc2ef8a91151e35d43b58d57261a282c557842908562cec91f8b6d047a24b4021857f12b219ac0a24087980a2b9460d8bbd0646177c3b58d57261a340420f842115222a3c6ba8b8d155e010c59d800d2b5e050c1fb80f3126d014e36e8002803f014c9ed8053293a000402b80871df2014c146800310f2007c3b58093151e208ca1480991ab2066c1bb40998002301c5dd863b1ab22e7a049caaf19723cbc8bc93cb0e8e53c42028bfc810f014ca4e801f0ed60044029947d01071184000401f90f234045478aaf152e296400886d900ae0a3400187190106007ca3a861d1cc9020e02b828d00061c646808a97151e29645579475003e1c3472d91791b7e07e200fd4511826309c580801e80a7000c029801080ef3044612946d18c2105c08d86df249901d6014800280af0004001801100ae016c008806b80022bfc1de81910f1a012c028807500d611146a396b90a22122c298854a80eb00040c8804b00a21e3457f88fb1b6e352c0e687ab0a360ca42a5859f228d015e5bf8002809b015c0264013800223ec342887900ee36dc009964b0442147c7cf930f065e0ba415780750ba60a0400c407591f634540f086f8802701dc03a8db70106000428f85170e62004a041c0010d0a1cf43098d23011617642b3872e80ef000434281d7088a03ac0c2861323d2053a03ac8d30001016e004882280af000447d83bd00d6075c34596b90476122a026c0010322012c02888790f1a2bfc47d8db71a961eac0e686870a360ca415c85970b6e2072025c001077a1e3434f403580020ef47d48d4b0d1a0ffa009c08b2821000e009828d000607b409081c102be096c3b3885d151e2abc755810510f20af2001c003189e53140018c7300260a3463d876710ba2a445248c19185a13345478cb90cc6000463d87670e0a313c31a8bb50dae03a4af6860d05ae4dc2001c00100260a340018c6b1846303c6228af927ee007c970862d15ce20f49678c34803f34042668a91151e2a6c0208d53155e24648f29179001f476c2c08b8c8007004c146800315fa3044612946d188e003c97093e701360002007c4171a0213340258a91151e010408d8d53155e3a0c8f2916f0f9a27aa001c013051a1c143b38d0115222a5c5478a9b1492354c52c8aaf1232374c1298b8b003e521c123800f006a000c6cd80990082306a00fc00100260a343b38d01151e2abc3828a9714b22e2c5488a491aa6094c6e98a9b1232007c123800f006a000c6cd84211aae198c778900d0083119489e4035983a310c20b84651c920ff200fc00100260a343b38d01151e2abc3828a9714b22a445248d5304a6374c6048c051e52366c2158d570cc63bc4a0340138002004c02f801f004f18d40048236803f004c0fa80010026017c00f82ad00aa039a00fc0010026057c0f687670e0a017c0e0812110ba2a4454789e3155e004400f85e50d7645bc8cd89e5057a12fc15288fb0cc6015a00fc01302be0704008868503da1d9c47d8879057a0102009c0131186313ca62800100260ab44618092802700040138013188a18d40048baa80270074013801f18f62c346278c1918061c143b3833d10ba2a445478a491aa6279465c82530bca004c1218b3912da4a0c0b38cfc803f009c01a8077003e00d4013876710ba2a445248dd3048e016a00fc035004e01dc01a80270e0a1d9c42e8a91152e2a3c5248d53138229645578dd304a636fc2ea86d900b601340018b7508420264447801f17e100d60008027006a311c31a8074806b000401a80110ece21745488a491ba6091c0418c08806b000400886851de2346400886850db21d9c42e8a91149244e46e98035010d01360268bf2810f0004778940880c71214000402780c63114137800100c6303c04f8011010e00046398c4500221aec1de8fa915f2217476a80270fe24e9c7bd88fb15fe34549588056813f00040318c4500221a14778814a810f12fc9704063810e311c9f38001013e00041de885d1522295c63a8aa500c6004204fd2e101371b5c5524087810e313ca628087189e05940008093989e0154a1040878126021a04cc67f20c5024e3b3885d152229246e9824722722a3c55787051aa6094c54b8a59001e00d60b38034810f302400895710002020e02a9406809b11d419e8aaf197201345ab4077800230dc31d807580122eb2026d1271ae2013202dc001180e18ec0048b9e809b06646e3404b882e21742668a91151e2a6c89e867d1aa62abc48c8e8301ee3aac7248e05096500de0008aff11f60ef426487c108d2202442240358ece21745488a490e0a354c1298a8f261a223496a842119ee140c49385f907e500c625f800080570004111821925620dfa013ca9b12322a3c5578a911aa6009c20b898323ca119425984b50cea19cc8ed89811489009e0008027048e12fc6114027800212fc612401f82c63cc200ec349000100563398675124e2bbc4c3945e801b)) (q (ReplayFast.packedGroup 6 0x1e04765806281bb0a347978f3a81b3016c00187811566354ca0491e50225035e279931d0031035600085db0f024b3c34280c12692018c366802b0162094427981ff065a0b6c18540d38002176c3c094c910063b2c031808b2562562c96383da8193016c0088003013e032441140cd864619bc1518c3e81930004001805b01720a3400885db0f020f041ea82310122073cb20810b08ba3c7409986fb01b6198c2998b05122e1d6c23487f101774c346f689b4813f02e404f80a700a22cac1e680ba818f176c3c0806304ba3894b7082fd0df60bd425240bb8bb61e0434280c100c61b3471240b9add60002053c0010bb61e04a648aeb07aa0974031808b2c624ac47bd958b07b5027e000935d0f02038c04f405b8002004400188fb028e029c02d40b5800200942928a048167394c94a40a7802223ec00191eb0c46037441140a59246134c7aa8c208143000440583bd1b3e4cac99181af2de64bda04fc0e9078208c4563409d8c46208a04dc0010f020ef4118891707020f542998045808a2c5204cc0010c461e041de823126ba02749df8381045a0b740d0409380020024023816881033bc40004053800203a42e3401f9236367c00080e91c5a02fa001c01f001e007c0f6809302ba014c040825b000621cc142870d0242016404c827f1fc2179402f4099811a07d2049c01f001e00046ac80530006021e00083d711ce176c3cd9239009e5d842a884f72c7e5bec897978080ff07240c5807e8103007c029800f000201d602a81f480a705b400fc01100ea000400f8053002235645bf949d0ed651f2029c05300ea004203bd3670001014e0008053003e000c43980591ab200444738b7f007601dc6088c25186e19bc3bd4077800601642549429150e032c468941f15222a0c53f833d2ae100ee00085db0f1a0f040d39213257e02848e1803b06ae1c0a025c04b0001014e008805300eb007c5bf882280a7000400f804b8096002200fc001000621cc234801f00a6239c03a876525c2176c77f96fb00ee1d9c1868c11184a479420b8aad12321c040da84b52922125455240778002176c473887308d2303c61188d123ca105c55689190e0206d425a9443092a2b9a03ac01f000621cc2348075061a3044612935710b901d603a882300ea007c03b8a91102a217203bc075000621cc00f939508d201646a980810952279453f957100ee0cf44688bee810300046a9846900b20f04040881500ef4c348f2832280eb01dc0018873003e014c234800111ce176c9a48075204501de03b800310e6007c029939500b20234043966311a230146118bbd17de08fc19e8c1d0bca27944d88a55026a2832043ca8f19722a446a9800310e6007c029808d00ee4e542348059289e17944f28093067a021c5f740938002354c5248469181e30146098cfd1c9e0804207879c811b0004074961d168e0b8c9944077800621cc234801f00ee014a043c8d123c902060008c0f180a304c4688a5680ef239c02b85db2ec25bec70180758cc64c34468914280af4b3c00040538002000c02c805325c2015c3b38c610c6e18f461b85a91759015e0008c5f0c6e258c2d48c3480a7248c234885d261a2a443348d53184200f4606401f803e000c0528010803f000c00f801b25c1007e000800310e6007c234805900a60154552405398c20b54334930c803f00040018873272a11a402c801f25c2004402a854100a22b9ca049369067a015c02984ff25aa3f4c52385e519722dea029c001269202c422188e919160b942ed805309225bec262836880a700049a480b1088623a464582e100a6137202bc00100aa15049b4833d269202c422182bf11d2322c1708051095a21cc02c845d09ba014c27f92d51fa6291c52885e50bda17ac6728cb9130a2bb45e08c49174a05640f5823f023a2832029c5db0c161544375881f267101062108892803f000c00dc7ed0021003e11b863500bd000e001807503e900363c780b28007000400f8057051a000c0068c7b183230b420b801b18063be419e943317a2373c640870d17ba30fc39c8bb5073a003a00dcc2d003630fc33784cd0eca1dac0598bd0803700046978bd10ed61334334800f96fe31a2006c01f00ae0a3400180411df200346088c2517f601dc20b833d16fe30dc337916117ba49a455089bf00361ebc5a9400d80ae010477c801f051a000c0298081010e105c007800d1a02024c55089db22c247944c18ae917e230e4a1591db0cea0cf455980d52805003e0008081082e1c643cf8dcf001e02345dc8bbf067a45841ba8aa0810f000c02b828d003e010477c80530102026c1358098810300046028bef18360cf42ef943328062ef46e78c2680a7000402b80411df2007c1468003010e014c36e800d1a021d940498aa123ca260c3e086630ca25a6418740538002021c001805301021ce4a0440878002015c0208ef9051a000c6028bef067a50cc5de87392285010602b8003008201dc5bf949c8083007c02b828d0006021c020809f014e0034680808d0eca02cca5e8bbf0cde49a2059c001044e4f545b28822814f00040018057003e021c020809f180e026c11393d50f1e2d94ba9409f800230145728c2718360c8c05d876b177a356474840418002021c00f8057051a000c697809f01021af4006808d16fe2f12006c46515222a3c54d80411aa6) (ReplayFast.packedGroup 6 0x40668217016a4a54012840f261e16543f884f3111a00cc162411d800223ec1988783198a314498785d91ec24fe427981b12969036e00080db24da04ca019cdeb0065046613f83a5046d044e0018119072200dcb0d81130021046608c88230c4600da08cc03701bb02640084037800600dc06e81170232000c08dc0cb073e2a1a08cc00108b64b3c64f4117800605d4000800308b616a464f40dd806e000c00880dd022704440468106821b1aa45d84107a5d218b4073ca87076a2efa06ec001002200dc00180dd04b60edc24a823681bb03744118001092a004206ec001002200dc00192cf1a5e0374073876701ff2eac1db8c2281cf0004001803700224b3c06e800100060e4469792cf051a2b9c06c80d300561e6c2ed80b10cc60da4166832d081e0464421888f046a1fc475940dd975a0edc612409b800212149a4824f0432026c05840d38002036424280b10056093c04dc32d023101d612d83b502b900de01b800300ea08dc1dc815d074a09fc04d8031017f18ec105409b806e0e5c03ac037000201d40b640378002000c04d80c10006026c01b805100220e44411804b80022bfc02592b10d26110cb5c93c123aa122c10e860904d2022a025c00111f6380c03180231f2a286c98792c523a900de00080bf0022015404d93db0002015497280070cc6012c0ec88fb1a761aa400183910952230c01b80dd11165b7ca438aa71542154c55789c9115a117415284db161625a4069939481bb000402a80070cc623ec1c881d90f820d7402d858901a6136c246880913ae1efa069c001081e12f475487f10f7e42cca7a405b800201540038544806f127c9de803708ba103c02d40bf8002026c00180bf018300247d340bf80060e4400880a1104602ce000868500c6182c3078519258902860008aff11f607649ba80950dfe1a1c2dd930f065e0b0a04ac6c90805024619888fb0bb600943cd810d012a4fe440386f90122207204dc011008e017c411409580024c3c9d48a0516d60c4c6eb405f8166000202dc8c32bdd011e0238000805b0004074836d045200b430740458002122c5d38b1504b253aa013c0011aee1a346bc4003812a016c02f8003008a009c49180710271009e00087810142009a04ac05b008a0ab414688c10006051c0fa404580b6025402d8003008a04e40b6404580b6011404ac00326ba07d2022c05b0146025402d81c1008a0a6c090800302da027c13f833d00be22ec18d80d301b9025602d81f500b60114001816d013e0354060404580b6028c0008003012a394c022809991f6051a022c00100b6000c05f80010f020ef431180990612014498783d507024db402240958002016c00180e7012a02fc04d83cc81cf4a541b840958002025405fc009072d02560008781077a188c04a80990612014405f930f26da022a06cc00126920042066c0010eee0f8a020c675008101a60008e5300d103269d78000812b000486f8d770aca14642e5868d0b2d016e00080030f0200442ed805b012a21cc40588e705da01c41338195108e0674b7d8b9305c212840d18e1f0df9025606c8823012a1f0407f80d900b6032477c828d0022176c06680e70952000c3a08a87019650a4a4391e5067a4ae49ac8aa71542259c0a18e851aea1c4c38a85911f6e362c42e827309f1039e00885db00b6032406c80ff012a1f040738db717621aa45439487249e06dc62740e7851a2a1c065948701ce47945538e851aea398430f8488819b1f0477c828d0fae041c06681131115041e7bd87d70f822ec435480e7851a2a1ca4391e5249e039a04ac0d91046000c008805b01fe040c06c80c91df20a342ed8781012a042c2348117020d042e95f8000820f3be41468469150e032c08394870cc6133495c89b5062e39cc6f6409580020044001811500b603fc08180d901923be414685db0db21e04085921320ea2c14037822102b602a408d84a9012a198c54380cb2852521c08e8417067a4d642f1923d02821c4c38a81c70b22242208eca87019650a4a438417067a260c5538aa112d226fcb4d40958002075406d86fb01220ccc42184f324da052409983630309024604a80910c81046e5d886cd0d9213ccb61801882173be414684690216045e0668f1102274c345538aa1136a35d4557916f0911042e234828d0b76041e0018a870196041c37d81cf09e6210c18b92b9290d041e36684f310860c5c95c856c8207176c3c0880307b6245c1a5960b248503fe06c801100061e0407f81031046041600085db1ab20f5c027963f0aa2164c0c74103800203fc06c8011089e3dea07fc0d90022000c41180d78002176c3c083d7009e48e492e8b2b0a66035c06d8e2a81e700049588dbb00dd0366001801100b6032406c80dd079a030205dc5db0f024d7414680e310861fc427981cf01fe03cc33180ba81e7000414680630df6087435480f3240503fe00081cf051a4ac46dd86fb00de1aa40d58d1d01e7103c44695ef01cf2a9c6398d751665038e00080e92b164ca2060c0010bb61e04342934900c63bc430580b1043a0fa406085190f3a470c36682df2ea1037600085db0f0203741ed875505be0b743ce40dd80024d247bd40d98002000c00885db0f0253249ae805b01923be414692cf01a611a406a80d9073203743f880e12562088c196884305b64b1c917808a81c3))) (q (q (ReplayFast.packedGroup 6 0x1dc0c2939508d20074004807302220a340c480ae80e7002403988c3284501ce0c2939508d20074004801115ce062400480510722012c7d340338012000c1f68033187e01cc61b41198092264a069c009163d033e0048822803b0024411801d005f21dc001401d8146061c135818501a64e5414685f10012116c9f1930d15222a5c5478a491aa629645578dd3111a05bc01791e304a61c9c00e81e503d2259c08c86d9060217940678c4e805f31ac0178c7282330a34004845b272a06244b140d38006022409b80112562034a051c0a30006053408c80b1002103fe0518155023200aa057d395001231cc63693a701fe02ba0c4d30d10ba198c54882b70c1500be611802f18d9061e234818590f6000a0c1cc450d765332096c15d081604b2004c00310ee0022000d21700010606122800082fb15c4000417b862a00020bbcdcf000105d6971800082e73324000405580aa00020b6c545000105ae8ea800080f701ec0004169923600020b3c191000105961dd800082ab055400041618d6600020afc541000105765a3800082b75ae40004157898200020a9c4950001022e045800082a35874000414f96c200020a6d5e10001007600e8b488297562c0004149a58e00020a2ca57000104eeac68000826f3e3c0004135a95e0002099d425000104c63ce8000825f4c24000412da67e0002092d4db0001048e90d80008243471c000411f9aba000208ed0f30001046e8e4800082333ea40004117958e0002089cef30001043e6cf8000820f0ef400040eb81d60002074c0e9000104161b4800081f30d9400040f3803a084a078c36f0001039e1b5800081cb0db400040e3887a000206cc43f0001035e21a8000819b087400040cb84420002060c223000102f61138000815b086400040a387a20002044c3bf000101fe1e0800080eb0f5c000401b87a60002004c01b0012014c051405d9646306a021cd590001002600d805327b600040018009003600442ed807500ee00fc0298d590e320a34021805c80eb000401f878d1ab2042c5829213238e01bc07291e9029a07f496e807524023a5cb8b40758002471c79292008087002464f81150c3601d403f862d0086066c6234043803a19bc2ef800307da2a445478d751416354c4f18aaf05764a6c8b08891247e0b44021407f8c3611aca59876b177101d65df876b186d017600080770022006c6ac8009000600fc64f80530e320a3442e8a91151e354c557859100ea4a6c8b0805d01962a1c3e082d108d648fc0818d71059250a203acc1b17e23a4c617405d803a21745478aaf1522278c6a98a0b1aea002408a800307da177c33782bb25364584168805d247e224403a80439ae20b245c680430afe15ec30380f9015a401a03ac85d1522354c4488a8f155e48fc94d916105a2177c3378a0b0576278c00183ed08da52cc59d808880bb00745488d532536458416885df0cde282c15d8a8f155e278c6ba800307da2fbc61280d716a202f459d805d0d82264c4e68430807f00049098414803701fc0fa8009051a01fc0af801b00ea057430a8a8f155e07040018203007e02d41a980f0807f000c1018009051a01fc0af801b00ea057430a8a8f155e07040e48d4106a6013c43d803e817700043428ef080ff004400d8009051a000c1f68077019a327c05d807f161a31cc4da8b33185a30fc5488a970bbe19bc3168d5313c6296444a930d112202ac3e6804918f62d3c48689f10e0a256429589e509d6163203fc009193e030406c80ab00fe4c3206ccc9f0cde0c8c5df8c3517e230bc30a846b254d035e00e82d100060fb460d8c2517de2c742ef80bd16762d440b581610d82181c32c84cf132502ee000801b0012033407480d7000203a400d8009019a327c00885db00061e0407194c901024ac434992c7284a040c4218849043a11a427986f70dd202ec087926d08ba06ca06bcc9f051a000cb318a911aa6183c3318858819b01dc008801b00120a34001804f016a4f6c060c00901824b840838a87293a1644b31930d1aae10ac5488a97151e0b4452c8aaf247e366c9f640c1a5c219bc191867315d22efc61a80e7186e52246ec823c816b0004b0e8b4705c610fc07940ab8f82040c234407f80fe18b4976407f977e1db461a404f809e000203bc2030005013e3c083d5092e590200dc001009e4b3c00d80a2809f000400d807e804b076c055401b800200449678009051a006c9ed8001259e1e6c2ed804f0aa248e427b8e1b00021e6c1eb804f2c7e4d5403785db0aa2164c91c84f7006e1254967800902362a1c7ca80cb0b16340437d846b10862a6c0da83171c01006e0008037259e114c05a40098002000c0048cc90021000e03b88230002000c00d807708b60444012801101b2239c2ed85cd005602c498495b880ef000c00d8077020e014c06040778182000c1c880768183000c00d80c1020e000c060801b193e023400840c18002000c00d80c1004a021c0c58174818300440be8024816b30dc3b38c348127000448d8fa91a9636dc40d851f04c5006e00080250036000c0498fa70a820042049c0250126004200fc01f0001006e00d802480672efc1dc8ba2804b000c01281130066327c22d8057023500de000878326aa035c7bd81048067044c08b80258002044c00180c1022600dc0018391002204748d681191186) (ReplayFast.packedGroup 6 0x15a2018c00300021bb42f0874f1bb2119420b86db06aa219c04289b11d0a1ff44e089df1a4a3cc2017c02f104600040018009005e1994011847f001a1bb42498465082e0a342f085d70e0a199c2ee81530e6623842fd886515421b1436189c3156a479444884011e5e012417c8992805f000c0008023001a1bb4249847f051a009c33385e50d7649342fd86630057022404d4027800200343768493004b21e4008402380020024001800d0dda124c23f8465082e0a342f085d70e0a1bcc2ea817d0e9e1da4a448dd9004617bc83993d303860ecc4ef89dd0bc6292c6a991e30d69008e0018001092611fc472924d003b198c04040118002000c23f800b129a497a006c0010bae11fc2f0800d002223ec00e80230e9e1da401286650cce1aec43d86e3129a01e4000874f01ae006c0ec817309b61b6c22e8db51db5009600080030bc2175c0068011003a008c3a7876907da1c1423f80550bde199c2f280250db608fc43d86e30016253476d8d4314aa297419f8a49126a26e47ec87b702b203b423e82908047000406b88fb107217bc07f8882803b00040018009002200342f085d70e0a11fc249801d0cca19bc2ef80270e9e1da433386bb0056208c011873311c20a2c4328a470ffa1ffc5158fd909da30ec49840238bb623ec5498007004500ae0008009000617842eb87690cca177c337870508fe1b8c00580ef129a296c1a28343148e2a847ec8f0f00822d62011c0231c422022011c10700461f6c0b6402391f6041c0ec937500b604f415a91972166008c02280e5020a055c09440278002003400e86650022178423f86670d76020c00085df0bae1c1413c828a803b00042498011001a17842eb870508fe01542f786670bca00743a780250db61ccc23a83a113b1009602a8051020e012a00ec00d002200c404840118022175409a876080231754000847f001a1bcc35782ad02fa004425b85fa80230004001874f092611fc37986af0cd20ab42f085d70e0a00442f7815d0cce103c2f28d27154e2a844b48aaf13920a946c940118002000c00485d70ed2124c35786690e0a0074af588a91d521f3c3e68ab51566108473f89e312564814804874d149a1104008401d8002000c24986af0cd21ff43ff80110002000c00487ff0ffa175c3b486af0cd21c147aa932f154e2a845598a4b139244c44568cfd054a009449b40118002000c00485d70f9e1f340088ab31572354c51f906700da0462008c00300121f343e79131115a16745908a07155606fc7fb400f8002000c23f86e3129a3a92006c2030002003c332800d11f617842eb870508fe124c00886db0e6611d400e874f0ed208fc33385dd1a865b4c4a683910742060497285ee803b003c02388228023003c00681070142208a007c2030002003433380550bde1a1447d847f0bc2124c05986db0e6621e43718275239e2ad4742824100be1d3a006c2030002003436d8493055a1bcc2eb847f0bc205f43a78769047e199c4728dfb0bf62ad47428e7f24de189c6cc400d8baa0004156847f0bc2009c00085d70e9e1da408386f30cce08940018145159d002600086ee800709f4000c00f0012003445a800310ee0024411801d00020024028800d0eca000c015802f07d200442ed824929921464090811b01ce03ac04580cd016100be00e8009005606142348001136a230c028800d000600441248b2b09fe146406381210cc6182444580f1154e2b9c1008a4b1aea205c383872a80570374006401d8012007441140299e522b1200ec00d00021d9400180110bb6532400e80290d2e4ac401580f1011609441584029803a00340018063015a0944067401d8146003400480030242038c06c85190b9a1a4c015860d0072038407c8251105a591a006c009104600a4000800915ce1d9c5524001800621dc0048001046e02fc00e8b7f011e000600e8001118604041564001803a00240178391000200340ba8fa700660442006c001005e007402e801d00120444006845a80bb0e4400481230006035c08980e71f4e047c8e5944502f50006017801d0012000c0008fa70222047cb2d40338006035c0048107023e05ac09185af1b2d00be004801d116a00249e6802f10ba2a3c5578a9714b22a4449a801d0012000c0c2805d186e30fc5748c1b185e55e49e18c3900662db472d8e6522fa3234794919b1f9a1e3403d82350a46176c49e8051177e152c4fe897d0a22391c05482a1019607fa02ec029003900ce61f805d2855000605e878f0002166c6db80eb026500be42e801d000612b40898033030a18ec0174033803a000c08984ad030a457c019402f951e2abc54b8a590012000c1f68bb5175a025c5d74025840a29344b3401d803a003e004800e803b00bc00e8009004a230414682ad028e208a012c0091046009403b818508d201cc00480af022221745488d53111a103c5478aaf14924c343318051003a092459584ff018e3d2c098818304020e22012c18508d201cc00480af02224c3403b866910ba2a446a9888d02de292496c8a8f155e019c5e28c63184231a406f8024815f06142348073003a02bc00480030172116c9f1930d1522198c6a98063111a02b4128840f019f03c415880eb016102be057818508d201cc00e80090172116c986866901a502be00e807301aa0042039c0091046037400ec02f019e)) (q (ReplayFast.packedGroup 6 0x40028873119e002c3718059001e00343798923014a19a45538a4b00260044000800301d2175c0a8807f022e0804118876523b1004e0008003000a01643798669001e248c43988cf0016003412a80118e6607ba002c0010006002400786ed0bae11fc14680190e9e004405d801307da02d436d886106aa199c7498ab515663a146a9893525ce1adc010898f002a1b8c00588cf07ce22ec33a8673068224ac493818d000a01f4562401590f6004e00080030012004405d800f051a11fc37685d70926105c23280130db61ccc33386bb11763a4c926924f0e0e1c243858ab30f9e270400a4013811a0046001800108fe003c37686f30022007433486af003e1b6c0099170803f0044027800c803b080c008401980ae000c0008075001e0a3423f800d002204b408e8861081e2394af7801390f602da008c0010006003c379828d0dda124c20b80111566354c01e8d2710f10046000847f0dda124c23286f3051a364c333400f800203a42eb800d00aa04d400d800f0032202c4398069119e1d3c00980110eca1d7413080e480330004001800f0db604d424980550de6006c074847f055a007433486af16ae2acc6a98019111d00760008003001e1b6c09a849308fe11d402a82ad003a2394af7840f019100760008879016d006620780e6801f188c006c01f1046000400680590cce179400786ed0bc221cc37180190db600743a7852f080d0076021801c80330074006801911ce003c43b803a803f00645bf801d800200343338019001e21cc2eb801d003e021c411401f8002016433286ed0bc21b8c005874f080e000c00487690cde1794386841711262a9c5548aa1149639fc4b482d3139247047258cc726f20d14093401d8002003402c86670bca003c37685e110e61b8c386801d0bde007c36d845b01fa030c24988770019007e0018001003a17bc2eb800d00b2199c2f2800f0dda178443986e30e1a002c43b8493082e008c4498aa715522a845568a4b1cfe25a453691c101f60d140ac801f0e9e1da41698e4b26f213fc4c986110a02031409f81bd02e1007e006801911ce007c958869301820cb40978f4680470074331800d0032239c0078178803f00ac00c401d8002000c00680590cce179400c800f0dda178443986e30e1a002c046887711c2124c5508417003a224a00cc10900060024000800d10e6002c02c85e10dc61bcc334800f1246222c5548a6d02b22a844e485d70e1a21dc249866711ca0e542f28dc114b615748e0814102861fdc46a400f8002003400c815f004a00042f0800f02ce1d3c00c800d02be1b6c333805916fe21cc37188ff00ca26c400f40198baa00040068013001e059c3a788730dc6178400c86db0046009643b87328047016400086670bca2a0c4d88053003f09042f74019820e024a009ce312a9d003e00085e1001a21cc371870d00b2199c2f2800f02be1b6c03287ed0bde1d3c07e823f074221dc00086db09261ccc8648a0c801f1754000800d0bae178443986e30e1a05f43a78769001e21dc008c0030002016437986690cce1794005873312d24294515820d040a37040958394801f05f4006801f0ec10036000800308fe003c01180110cca003414686670d7621ec005894d01a10036006801100321f8c3f280128033000c000847f001e0094005894d2bd61bcc00688fb002207343d5971d065200642e082f0804b21ec011c0010006003c23f84930022199433780230dda1df49264023800600040088493001e003423f86670d76008c005894d01de57ac399806b0de5008e00680110f1a484c0b08013824a208a008c0030002004c007800d08fe004400595eb16fe1bca009c001001a11fc36e894c80231b74006400f84060004249800f004a1bb2007c0010926199c006847f0bc2059c3a788790dc6253438680110cca1774007828f00261b6c1458475047e5b4c35483a1147617ba007c0010cce004433285dd0bc221e4371847f129a002c249800f0de6004c36d873308ea500a009c04d00190046000847f10f2253400681670e9e124c2f080350db61ccc23a823f00223a24009828e802300041c883a1005a17ba007c0010012000c38686650cee2d6c6f68aa9154229b455787b7241a0a9c1fd8a19144a48f2006c0030002003401785d7051a199c23f80230d761994337800f10f60042017c00100060024333847f00461aec2f2801107da003414686ed0bc2175c38285f110f61b8c005894d001e3d347fe86750ce62ad45598a4b1aa624d435b80210f6e1ed40308973131e07cc2ae89ef01ea141c3b480f30e55009e00180090cfa19fc4c040238406004600080030012003414686ed0bc2175c382847f09261194017874f0ed252246ec80110bde199c01386bb22de493c9268ab515761f3433a8e7f01f62604a88899280230004001802f0e9e008c36c8493001a0a3437685d708fe04540188667011a199443480030012000433385dd0bc21da4382828d08fe0c0c3768dd9092600443cf8033069e49344c187fd0d8a2a9c5548aa1127a21948e089fd068a289c46a85630a0613d2019c001000600242f087690e0a11fc18186671bb2522433f898100661b1436189928067002400180010bc21da4382847f0606522433f892713ee199c2ee80110f3e03dc55a8ab30bfe292c73f886521da54441a28a430ac6) (q (ReplayFast.packedGroup 5 0x1994008866f08fe199c35d924d09260a34003801300162314430803f10450046003800d002222d2009c00f0012001c00687d702ee040a008c0030002001c00687770216484c037800f0bb611fc00486ed0406010c5d884930d52493c3e08103001500260038005001a05944114007801e003409c8001000600140068823001e001c00880090cca11fc14688610cce231401b80aa800f000400788fb0022001433280090bbe0034411801b03b246a43c08a3b0272001c354847f0026233c70f9173032a06c43f884db01ae0a2a009c005001a208c00d800f0bb607648d493a1027228ec3c088fb0022200c43d828908aa056a008c001002a00443768005001a208c2ea8139002611fa00ac00300020044002800d016e353c05585d48023001404e800c8013001441180030002001402c8115001e1b6400886ed08fe003401b874f0156004c1aa80150002000c00488cf0dc6218436d86650cce177414686ed08fe175c00b85030bfe37b48b8923d0ff61fe4362817e802f000400188cf0dc6218436d8667051a1bb423f85d7002e0f9c8b88aa70c3e292c74295a50e49005e00080030012218436d8667051a1bb4332867d0cfe005c392872b04e2083413b8027124e258400c8ab515763a1448c841306f90066000828d0dda11fc014829e802f000400188610cce0a34376847f148e29445578919053e35c47948dab0ff6009c4c940158002000c00680370bb61bb402c847f0406040c2498f7b021a493a009c001000600343c0807f009e08c41ea8493039e036c92f8533236100460028823001e006c2ed8a3b25ca4e8404a400f8baa0016006935d0002004c36d800f10e6233c02c80050bde0044376845b10ee124c399845f0ea5004e0078005002600343b0825505d9004e006880b029e4cac0878169020e06bc12e92a10275003e0048003000200142f785d7001a1d0423f80110dda0a34009800f0db6116c430801503c6199c35d85e501fa3a4c55a8ab31d0a377449a878123c20df43148341046a148c4fa875f0fe2200c67586e2802b00040048011001e1b6c009828d0dda11fc00285ef001a1d0433386bb0bca03f47498ab515663a146ee89e300c64784314866306820cfc00b400f8002000c0098011051a003c23f80050bae00343c080b90bb6029c02886671656154437186bb018e198c95886091d4a052c0a48e728027080c0008003001211fc00285ef0bae17c4249800f0db20044376828d082e119400986db0cce39444d88e851aa6270455a91e50d6e260c798916f0f9a058c4f540138022003c04f800c8023003c04c800c801f1d84002c00510ee001400681390006) (ReplayFast.packedGroup 0 0x340008007001e002403840018006000400486ed000a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458747 : (runProg 6 (evenMask 217) (s2458747,get4 s2458747 0) p2458747).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z536 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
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
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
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
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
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
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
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
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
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
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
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
  intro h44 h58 h59 h100 h107 h120 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u108 := (R u44 Z2223 44)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458747 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z2829 u56 56),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z845,Z3686,Z845,Z845⟩,⟨(R Z1450 u61 61),Z4075,(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R u44 Z2130 44)⟩,⟨⟨(R u7 Z297 7),Z3158,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z976,Z3833,Z976,Z976⟩,⟨Z1558,Z4161,Z1558,Z1558⟩,Z2351⟩,⟨⟨Z493,Z3318,Z493,Z493⟩,⟨(R u71 Z1139 71),Z3929,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1699,(R Z2486 u108 108)⟩,⟨⟨(R u70 Z677 70),Z3510,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1353,Z4001,Z1353,Z1353⟩,(R u6 Z1925 6),(R u120 (R u100 Z2679 100) 120)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u120 Z2887 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z880,Z3727,Z880,Z880⟩,⟨Z1491,Z4094,Z1491,Z1491⟩,(R u44 Z2179 44)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3211,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1004,Z3873,Z1004,Z1004⟩,Z1581,Z2377⟩,⟨⟨(R u44 Z540 44),Z3353,(R u44 Z540 44),(R u44 Z540 44)⟩,⟨Z1191,Z3947,Z1191,Z1191⟩,Z1744,Z2554⟩,⟨⟨(R u71 Z717 71),Z3553,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1383,Z4019,Z1383,Z1383⟩,(R u7 Z1971 7),Z2701⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u120 Z2907 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z911,Z3763,Z911,Z911⟩,⟨Z1516,(R Z4123 u107 107),Z1516,Z1516⟩,Z2276⟩,⟨⟨(R u65 Z405 65),Z3264,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1060 6),Z3891,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1617,Z2398⟩,⟨⟨Z596,Z3412,Z596,Z596⟩,⟨(R u57 Z1232 57),Z3965,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u100 Z1832 100),Z2594⟩,⟨⟨Z755,Z3591,Z755,Z755⟩,⟨Z1404,(R Z4038 u107 107),Z1404,Z1404⟩,(R u71 Z2004 71),Z2753⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z3100 u122 122) u123 123),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z945,Z3794,Z945,Z945⟩,⟨Z1536,Z4141,Z1536,Z1536⟩,(R Z2324 u105 105)⟩,⟨⟨Z454,(R u120 Z3295 120),Z454,Z454⟩,⟨(R u70 Z1099 70),Z3911,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1639,(R u44 Z2446 44)⟩,⟨⟨(R u6 Z641 6),Z3470,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1295 u58 58),Z3983,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R Z1875 u5 5),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z791,Z3619,Z791,Z791⟩,⟨Z1420,Z4056,Z1420,Z1420⟩,(R u57 Z2072 57),(R u120 Z2790 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u120 Z2836 120),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z854,Z3701,Z854,Z854⟩,⟨(R Z1454 u61 61),(R Z4080 u107 107),(R Z1454 u61 61),(R Z1454 u61 61)⟩,Z2161⟩,⟨⟨(R u71 Z303 71),Z3178,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z983,Z3840,Z983,Z983⟩,Z1564,Z2358⟩,⟨⟨Z503,Z3323,Z503,Z503⟩,⟨(R u71 Z1148 71),Z3935,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1716 u36 36),(R u57 Z2496 57)⟩,⟨⟨(R u7 Z688 7),Z3519,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R (R Z1371 u89 89) u123 123),Z4005,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u70 Z1940 70),(R u100 Z2683 100)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u120 Z2891 120),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z889,Z3735,Z889,Z889⟩,⟨Z1496,Z4099,Z1496,Z1496⟩,(R Z2196 u59 59)⟩,⟨⟨Z368,(R (R Z3232 u59 59) u61 61),Z368,Z368⟩,⟨(R Z1025 u5 5),Z3877,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1585,Z2382⟩,⟨⟨Z556,Z3373,Z556,Z556⟩,⟨(R u120 Z1198 120),Z3951,(R u120 Z1198 120),(R u120 Z1198 120)⟩,Z1763,(R Z2565 u58 58)⟩,⟨⟨(R u71 Z726 71),Z3566,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1387,Z4024,Z1387,Z1387⟩,(R u7 Z1977 7),Z2707⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u120 Z2911 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z921,Z3776,Z921,Z921⟩,⟨Z1522,(R Z4127 u107 107),Z1522,Z1522⟩,Z2283⟩,⟨⟨Z425,Z3270,Z425,Z425⟩,⟨(R u6 Z1071 6),Z3897,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1621,Z2410⟩,⟨⟨Z607,Z3418,Z607,Z607⟩,⟨Z1269,Z3969,Z1269,Z1269⟩,(R (R u100 Z1847 100) u108 108),Z2607⟩,⟨⟨Z768,Z3596,Z768,Z768⟩,⟨Z1408,Z4042,Z1408,Z1408⟩,(R (R Z2034 u36 36) u56 56),Z2761⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z3104 u108 108) u122 122),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z950,Z3803,Z950,Z950⟩,⟨Z1540,Z4146,Z1540,Z1540⟩,Z2332⟩,⟨⟨Z463,(R u120 Z3299 120),Z463,Z463⟩,⟨Z1105,Z3917,Z1105,Z1105⟩,(R u1 Z1649 1),Z2464⟩,⟨⟨(R u6 Z648 6),Z3481,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R (R Z1317 u89 89) u122 122),Z3987,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,Z1886,Z2651⟩,⟨⟨(R u1 Z800 1),Z3632,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨Z1426,Z4061,Z1426,Z1426⟩,(R u57 Z2080 57),(R u120 Z2794 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u120 Z2840 120),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z863,Z3713,Z863,Z863⟩,⟨Z1482,Z4084,Z1482,Z1482⟩,(R (R (R Z2167 u105 105) u108 108) u122 122)⟩,⟨⟨(R u71 Z311 71),(R Z3182 u61 61),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z988,Z3859,Z988,Z988⟩,Z1569,Z2362⟩,⟨⟨(R Z525 u107 107),Z3331,(R Z525 u107 107),(R Z525 u107 107)⟩,⟨(R u71 Z1155 71),Z3939,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u100 Z1722 100),(R u57 Z2503 57)⟩,⟨⟨(R u7 Z697 7),Z3525,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1375,Z4011,Z1375,Z1375⟩,(R u70 Z1949 70),(R u100 Z2687 100)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u120 Z2897 120),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z896,Z3741,Z896,Z896⟩,⟨Z1502,Z4114,Z1502,Z1502⟩,(R u44 Z2229 44)⟩,⟨⟨(R u1 Z377 1),(R (R Z3237 u59 59) u61 61),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1035,Z3881,Z1035,Z1035⟩,Z1601,Z2386⟩,⟨⟨(R Z575 u108 108),Z3380,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨(R u120 Z1207 120),Z3957,(R u120 Z1207 120),(R u120 Z1207 120)⟩,(R u100 Z1773 100),Z2583⟩,⟨⟨(R u71 Z732 71),Z3574,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1391,Z4029,Z1391,Z1391⟩,(R u71 Z1991 71),Z2716⟩⟩,⟨⟨⟨Z188,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z188,Z188⟩,⟨Z928,Z3783,Z928,Z928⟩,⟨Z1528,Z4132,Z1528,Z1528⟩,Z2294⟩,⟨⟨Z437,Z3277,Z437,Z437⟩,⟨(R u6 Z1077 6),Z3903,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1627,Z2418⟩,⟨⟨Z616,Z3427,Z616,Z616⟩,⟨Z1275,Z3975,Z1275,Z1275⟩,(R (R u100 Z1851 100) u108 108),(R Z2618 u59 59)⟩,⟨⟨Z775,Z3603,Z775,Z775⟩,⟨Z1412,Z4047,Z1412,Z1412⟩,(R u120 (R u100 Z2043 100) 120),(R Z2776 u56 56)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u125 (R u121 Z3138 121) 125),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z955,Z3810,Z955,Z955⟩,⟨Z1545,Z4151,Z1545,Z1545⟩,Z2336⟩,⟨⟨Z472,(R u120 Z3305 120),Z472,Z472⟩,⟨(R u7 Z1118 7),Z3921,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u1 Z1658 1),Z2471⟩,⟨⟨Z656,Z3491,Z656,Z656⟩,⟨(R Z1321 u122 122),Z3993,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R Z1904 u69 69),(R (R Z2670 u36 36) u56 56)⟩,⟨⟨(R u1 Z808 1),Z3644,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1430,Z4066,Z1430,Z1430⟩,Z2117,Z2806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2849,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z873,Z3721,Z873,Z873⟩,⟨Z1486,Z4089,Z1486,Z1486⟩,(R u44 Z2172 44)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u125 Z3192 125),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1000,Z3863,Z1000,Z1000⟩,Z1573,Z2369⟩,⟨⟨(R u44 Z531 44),Z3339,(R u44 Z531 44),(R u44 Z531 44)⟩,⟨Z1168,Z3943,Z1168,Z1168⟩,(R u100 Z1730 100),Z2541⟩,⟨⟨(R u7 Z704 7),Z3547,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1379,Z4015,Z1379,Z1379⟩,Z1958,(R u120 Z2691 120)⟩⟩,⟨⟨⟨Z88,(R u120 Z2902 120),Z88,Z88⟩,⟨Z902,Z3756,Z902,Z902⟩,⟨Z1510,Z4118,Z1510,Z1510⟩,(R u44 Z2236 44)⟩,⟨⟨(R u1 Z386 1),(R u125 Z3251 125),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R Z1054 u69 69),Z3885,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1612,Z2393⟩,⟨⟨(R Z579 u108 108),Z3386,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨(R u57 Z1225 57),Z3961,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R Z1798 u107 107),(R Z2590 u113 113)⟩,⟨⟨Z746,Z3579,Z746,Z746⟩,⟨Z1395,Z4033,Z1395,Z1395⟩,(R u71 Z1999 71),(R Z2724 u61 61)⟩⟩,⟨⟨⟨(R u6 Z258 6),(R u44 Z3071 44),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z935,Z3789,Z935,Z935⟩,⟨Z1532,Z4137,Z1532,Z1532⟩,(R Z2301 u61 61)⟩,⟨⟨Z448,(R Z3289 u56 56),Z448,Z448⟩,⟨(R u70 Z1091 70),Z3907,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1635,Z2435⟩,⟨⟨(R Z628 u69 69),Z3446,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1291 u58 58),Z3979,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1864,Z2639⟩,⟨⟨Z784,Z3613,Z784,Z784⟩,⟨Z1416,Z4052,Z1416,Z1416⟩,(R u120 Z2051 120),(R u120 Z2781 120)⟩⟩,⟨⟨⟨(R u7 Z293 7),(R u125 (R u121 Z3148 121) 125),(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z972,Z3823,Z972,Z972⟩,⟨Z1550,Z4156,Z1550,Z1550⟩,Z2343⟩,⟨⟨Z480,Z3309,Z480,Z480⟩,⟨(R u7 Z1126 7),Z3925,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u65 Z1673 65),(R Z2482 u108 108)⟩,⟨⟨(R u70 Z670 70),Z3501,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R Z1345 u59 59),Z3997,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u6 Z1914 6),Z2675⟩,⟨⟨(R u65 Z821 65),Z3663,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1436,Z4070,Z1436,Z1436⟩,Z2122,Z2820⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u120 Z2833 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z847,Z3689,Z847,Z847⟩,⟨(R Z1451 u61 61),Z4076,(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R u44 Z2132 44)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3172,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z977,Z3835,Z977,Z977⟩,⟨Z1561,Z4165,Z1561,Z1561⟩,Z2355⟩,⟨⟨Z495,Z3319,Z495,Z495⟩,⟨(R u71 Z1142 71),Z3930,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1701,(R Z2487 u108 108)⟩,⟨⟨(R u70 Z679 70),Z3512,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1356,Z4002,Z1356,Z1356⟩,Z1926,(R u120 Z2680 120)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u120 Z2888 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z882,Z3729,Z882,Z882⟩,⟨Z1492,Z4095,Z1492,Z1492⟩,Z2181⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3220,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1013,Z3874,Z1013,Z1013⟩,Z1582,Z2379⟩,⟨⟨(R u44 Z542 44),Z3355,(R u44 Z542 44),(R u44 Z542 44)⟩,⟨(R u120 Z1193 120),Z3948,(R u120 Z1193 120),(R u120 Z1193 120)⟩,Z1746,Z2560⟩,⟨⟨(R u71 Z720 71),Z3555,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1384,Z4021,Z1384,Z1384⟩,(R u7 Z1973 7),Z2703⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u120 Z2908 120),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z913,Z3767,Z913,Z913⟩,⟨Z1518,(R Z4124 u107 107),Z1518,Z1518⟩,Z2278⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3265,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u6 Z1063 6),Z3892,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1618,Z2399⟩,⟨⟨Z599,Z3413,Z599,Z599⟩,⟨(R u57 Z1234 57),Z3966,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u100 Z1837 100),Z2595⟩,⟨⟨Z758,Z3593,Z758,Z758⟩,⟨Z1405,Z4039,Z1405,Z1405⟩,Z2005,Z2758⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R (R Z3101 u108 108) u122 122) u123 123),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z947,Z3795,Z947,Z947⟩,⟨Z1537,Z4142,Z1537,Z1537⟩,Z2329⟩,⟨⟨Z457,Z3296,Z457,Z457⟩,⟨(R u70 Z1100 70),Z3912,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1640,(R u44 Z2448 44)⟩,⟨⟨(R u6 Z642 6),Z3472,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1306,Z3984,Z1306,Z1306⟩,(R Z1876 u5 5),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z792,Z3620,Z792,Z792⟩,⟨Z1421,Z4057,Z1421,Z1421⟩,(R u57 Z2074 57),(R u120 Z2791 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u120 Z2837 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z856,Z3708,Z856,Z856⟩,⟨(R u125 Z1458 125),Z4081,(R u125 Z1458 125),(R u125 Z1458 125)⟩,(R (R (R Z2164 u105 105) u108 108) u122 122)⟩,⟨⟨(R u71 Z308 71),(R (R Z3179 u58 58) u61 61),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z984,Z3841,Z984,Z984⟩,Z1565,Z2359⟩,⟨⟨Z506,Z3325,Z506,Z506⟩,⟨(R u71 Z1150 71),Z3936,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1717 u36 36),(R u57 Z2497 57)⟩,⟨⟨(R u7 Z691 7),Z3521,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R (R Z1372 u89 89) u123 123),Z4006,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u70 Z1944 70),(R u120 Z2684 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u120 Z2893 120),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z892,Z3737,Z892,Z892⟩,⟨Z1497,Z4100,Z1497,Z1497⟩,(R u44 Z2224 44)⟩,⟨⟨(R u1 Z370 1),(R (R Z3233 u59 59) u61 61),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1027 u5 5),Z3878,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1586,Z2383⟩,⟨⟨Z559,Z3375,Z559,Z559⟩,⟨Z1200,Z3952,Z1200,Z1200⟩,(R Z1768 u36 36),(R Z2566 u58 58)⟩,⟨⟨(R u71 Z727 71),Z3568,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1388,Z4025,Z1388,Z1388⟩,(R u7 Z1978 7),Z2710⟩⟩,⟨⟨⟨Z141,(R u57 Z2926 57),Z141,Z141⟩,⟨Z924,Z3778,Z924,Z924⟩,⟨Z1523,(R Z4129 u107 107),Z1523,Z1523⟩,Z2285⟩,⟨⟨Z427,Z3271,Z427,Z427⟩,⟨(R u6 Z1073 6),Z3899,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1622,Z2411⟩,⟨⟨Z610,Z3422,Z610,Z610⟩,⟨Z1270,Z3970,Z1270,Z1270⟩,(R u100 Z1848 100),Z2613⟩,⟨⟨Z769,Z3598,Z769,Z769⟩,⟨Z1409,Z4043,Z1409,Z1409⟩,(R u100 Z2038 100),Z2762⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u125 (R u121 Z3132 121) 125),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z951,Z3805,Z951,Z951⟩,⟨Z1541,Z4147,Z1541,Z1541⟩,Z2333⟩,⟨⟨Z466,Z3300,Z466,Z466⟩,⟨Z1110,Z3918,Z1110,Z1110⟩,(R u1 Z1653 1),Z2465⟩,⟨⟨(R u6 Z650 6),Z3483,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R (R Z1318 u89 89) u122 122),Z3988,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R Z1900 u69 69),Z2656⟩,⟨⟨(R u1 Z802 1),Z3633,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1427,Z4062,Z1427,Z1427⟩,(R u57 Z2081 57),Z2796⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u120 Z2841 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z866,Z3716,Z866,Z866⟩,⟨Z1483,Z4085,Z1483,Z1483⟩,(R (R Z2168 u105 105) u122 122)⟩,⟨⟨(R u71 Z312 71),(R (R Z3183 u58 58) u61 61),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z994,Z3860,Z994,Z994⟩,Z1570,Z2366⟩,⟨⟨(R Z526 u107 107),Z3333,(R Z526 u107 107),(R Z526 u107 107)⟩,⟨(R u71 Z1156 71),Z3940,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1724,(R u57 Z2505 57)⟩,⟨⟨(R u7 Z700 7),Z3531,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1376,Z4012,Z1376,Z1376⟩,(R u70 Z1950 70),Z2688⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u120 Z2899 120),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z897,Z3746,Z897,Z897⟩,⟨Z1505,Z4115,Z1505,Z1505⟩,(R u44 Z2230 44)⟩,⟨⟨(R u1 Z379 1),(R u125 Z3241 125),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1037,Z3882,Z1037,Z1037⟩,Z1609,Z2388⟩,⟨⟨(R Z576 u108 108),Z3382,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨Z1210,Z3958,Z1210,Z1210⟩,(R u100 Z1775 100),Z2586⟩,⟨⟨Z735,Z3575,Z735,Z735⟩,⟨Z1392,Z4030,Z1392,Z1392⟩,(R u71 Z1993 71),Z2719⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3052,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z929,Z3784,Z929,Z929⟩,⟨Z1529,Z4133,Z1529,Z1529⟩,(R Z2297 u61 61)⟩,⟨⟨Z440,Z3280,Z440,Z440⟩,⟨Z1079,Z3904,Z1079,Z1079⟩,Z1628,(R Z2430 u107 107)⟩,⟨⟨Z618,Z3441,Z618,Z618⟩,⟨Z1277,Z3976,Z1277,Z1277⟩,Z1852,(R Z2619 u59 59)⟩,⟨⟨Z777,Z3609,Z777,Z777⟩,⟨Z1413,Z4048,Z1413,Z1413⟩,(R u120 Z2045 120),(R Z2777 u56 56)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u125 (R u121 Z3142 121) 125),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z958,Z3816,Z958,Z958⟩,⟨Z1546,Z4152,Z1546,Z1546⟩,Z2337⟩,⟨⟨Z473,Z3306,Z473,Z473⟩,⟨(R u7 Z1120 7),Z3922,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u1 Z1659 1),Z2475⟩,⟨⟨(R u70 Z661 70),Z3495,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1322,Z3994,Z1322,Z1322⟩,Z1905,(R (R Z2672 u36 36) u56 56)⟩,⟨⟨(R u1 Z809 1),Z3645,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨Z1431,(R Z4067 u107 107),Z1431,Z1431⟩,(R u44 Z2118 44),Z2817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2850,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z875,Z3722,Z875,Z875⟩,⟨Z1487,Z4091,Z1487,Z1487⟩,(R u44 Z2174 44)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u125 Z3193 125),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1001,Z3864,Z1001,Z1001⟩,Z1575,Z2371⟩,⟨⟨Z532,Z3341,Z532,Z532⟩,⟨Z1174,Z3944,Z1174,Z1174⟩,(R u100 Z1731 100),Z2542⟩,⟨⟨(R u7 Z706 7),Z3548,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1380,Z4016,Z1380,Z1380⟩,(R u7 Z1962 7),(R u120 (R u100 Z2692 100) 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u120 Z2903 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z903,Z3757,Z903,Z903⟩,⟨Z1511,Z4120,Z1511,Z1511⟩,(R u44 Z2239 44)⟩,⟨⟨Z391,(R u125 Z3253 125),Z391,Z391⟩,⟨(R Z1055 u69 69),Z3886,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1613,Z2394⟩,⟨⟨Z580,Z3388,Z580,Z580⟩,⟨(R u57 Z1226 57),Z3962,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u100 Z1826 100),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z749,Z3582,Z749,Z749⟩,⟨Z1400,Z4034,Z1400,Z1400⟩,(R u71 Z2000 71),(R Z2725 u61 61)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u44 Z3072 44),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z937,Z3791,Z937,Z937⟩,⟨Z1533,Z4138,Z1533,Z1533⟩,(R Z2302 u61 61)⟩,⟨⟨Z450,(R Z3290 u56 56),Z450,Z450⟩,⟨(R u70 Z1093 70),Z3908,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1636,(R u44 Z2436 44)⟩,⟨⟨Z633,Z3458,Z633,Z633⟩,⟨(R Z1292 u58 58),Z3980,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1866,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z786,Z3614,Z786,Z786⟩,⟨Z1417,(R Z4053 u107 107),Z1417,Z1417⟩,(R u120 (R u100 Z2054 100) 120),(R u120 Z2782 120)⟩⟩,⟨⟨⟨(R u7 Z294 7),(R u125 (R u121 Z3149 121) 125),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z973,Z3824,Z973,Z973⟩,⟨Z1552,Z4157,Z1552,Z1552⟩,Z2345⟩,⟨⟨Z481,(R u120 Z3310 120),Z481,Z481⟩,⟨(R u7 Z1127 7),Z3926,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u65 Z1679 65),(R Z2483 u108 108)⟩,⟨⟨(R u70 Z673 70),Z3505,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R Z1346 u59 59),Z3998,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u6 Z1915 6),(R u100 Z2676 100)⟩,⟨⟨(R u65 Z824 65),Z3668,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1439,Z4071,Z1439,Z1439⟩,Z2124,Z2821⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u120 Z2834 120),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z849,Z3690,Z849,Z849⟩,⟨(R Z1452 u61 61),Z4077,(R Z1452 u61 61),(R Z1452 u61 61)⟩,Z2135⟩,⟨⟨(R u71 Z301 71),Z3173,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z979,Z3837,Z979,Z979⟩,⟨Z1562,Z4166,Z1562,Z1562⟩,Z2356⟩,⟨⟨Z496,Z3320,Z496,Z496⟩,⟨(R u71 Z1144 71),Z3933,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1710,(R u57 Z2490 57)⟩,⟨⟨Z682,Z3515,Z682,Z682⟩,⟨Z1365,Z4003,Z1365,Z1365⟩,(R u70 Z1935 70),(R u100 Z2681 100)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u120 Z2889 120),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z884,Z3732,Z884,Z884⟩,⟨Z1493,Z4096,Z1493,Z1493⟩,Z2183⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3221,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1019,Z3875,Z1019,Z1019⟩,Z1583,Z2380⟩,⟨⟨(R u44 Z543 44),Z3357,(R u44 Z543 44),(R u44 Z543 44)⟩,⟨Z1194,Z3949,Z1194,Z1194⟩,Z1758,(R Z2562 u58 58)⟩,⟨⟨(R u71 Z721 71),Z3563,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1385,(R Z4022 u107 107),Z1385,Z1385⟩,(R u7 Z1974 7),Z2704⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u120 Z2909 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z916,Z3773,Z916,Z916⟩,⟨Z1519,(R Z4125 u107 107),Z1519,Z1519⟩,Z2280⟩,⟨⟨Z421,Z3267,Z421,Z421⟩,⟨(R u6 Z1067 6),Z3895,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1619,Z2401⟩,⟨⟨(R Z601 u5 5),Z3415,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u57 Z1235 57),Z3967,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u100 Z1841 100),Z2598⟩,⟨⟨Z760,Z3594,Z760,Z760⟩,⟨Z1406,Z4040,Z1406,Z1406⟩,Z2011,Z2759⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R (R Z3102 u108 108) u122 122) u123 123),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z948,Z3799,Z948,Z948⟩,⟨Z1538,Z4144,Z1538,Z1538⟩,Z2330⟩,⟨⟨Z459,Z3297,Z459,Z459⟩,⟨(R u70 Z1102 70),Z3913,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u1 Z1644 1),Z2459⟩,⟨⟨(R u6 Z644 6),Z3477,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1307,Z3985,Z1307,Z1307⟩,Z1880,Z2647⟩,⟨⟨(R u1 Z795 1),Z3623,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1422,Z4058,Z1422,Z1422⟩,(R u57 Z2076 57),(R u120 Z2792 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u120 Z2838 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z858,Z3710,Z858,Z858⟩,⟨(R Z1475 u89 89),Z4082,(R Z1475 u89 89),(R Z1475 u89 89)⟩,(R (R Z2165 u105 105) u108 108)⟩,⟨⟨(R u71 Z309 71),(R (R Z3180 u58 58) u61 61),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z985,Z3854,Z985,Z985⟩,Z1566,Z2360⟩,⟨⟨Z512,Z3327,Z512,Z512⟩,⟨(R u71 Z1152 71),Z3937,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u100 Z1720 100),(R u57 Z2499 57)⟩,⟨⟨(R u7 Z694 7),Z3522,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R Z1373 u123 123),Z4009,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u70 Z1946 70),(R u120 (R u100 Z2685 100) 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u120 Z2894 120),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z894,Z3738,Z894,Z894⟩,⟨Z1499,Z4101,Z1499,Z1499⟩,(R u44 Z2226 44)⟩,⟨⟨(R u1 Z373 1),(R (R Z3234 u59 59) u61 61),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1028 u5 5),Z3879,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1587,Z2384⟩,⟨⟨Z567,Z3376,Z567,Z567⟩,⟨(R u120 Z1202 120),Z3953,(R u120 Z1202 120),(R u120 Z1202 120)⟩,(R Z1769 u36 36),(R Z2567 u58 58)⟩,⟨⟨(R u71 Z729 71),Z3570,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1389,Z4026,Z1389,Z1389⟩,Z1979,Z2712⟩⟩,⟨⟨⟨(R Z163 u36 36),(R u57 Z2927 57),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z925,Z3780,Z925,Z925⟩,⟨Z1525,(R Z4130 u107 107),Z1525,Z1525⟩,Z2287⟩,⟨⟨Z431,Z3274,Z431,Z431⟩,⟨(R u6 Z1074 6),Z3901,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1623,Z2412⟩,⟨⟨Z612,Z3424,Z612,Z612⟩,⟨Z1271,Z3973,Z1271,Z1271⟩,(R (R u100 Z1849 100) u108 108),(R Z2615 u59 59)⟩,⟨⟨Z771,Z3599,Z771,Z771⟩,⟨Z1410,Z4045,Z1410,Z1410⟩,(R u120 Z2040 120),Z2770⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u125 (R u121 Z3136 121) 125),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z952,Z3806,Z952,Z952⟩,⟨Z1543,Z4148,Z1543,Z1543⟩,Z2334⟩,⟨⟨Z468,(R u120 Z3301 120),Z468,Z468⟩,⟨(R u7 Z1113 7),(R Z3919 u107 107),(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u1 Z1655 1),Z2469⟩,⟨⟨(R u6 Z651 6),Z3488,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R (R Z1319 u89 89) u122 122),Z3989,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R Z1901 u69 69),Z2662⟩,⟨⟨(R u1 Z804 1),Z3635,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1428,Z4063,Z1428,Z1428⟩,(R u57 Z2083 57),Z2797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2843,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z868,Z3718,Z868,Z868⟩,⟨Z1484,Z4087,Z1484,Z1484⟩,(R (R Z2169 u108 108) u122 122)⟩,⟨⟨(R u71 Z313 71),(R Z3184 u58 58),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z998,Z3861,Z998,Z998⟩,Z1571,Z2367⟩,⟨⟨Z527,Z3335,Z527,Z527⟩,⟨Z1158,Z3941,Z1158,Z1158⟩,Z1725,(R u57 Z2506 57)⟩,⟨⟨(R u7 Z701 7),Z3545,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1377,Z4013,Z1377,Z1377⟩,(R u70 Z1951 70),(R u100 Z2689 100)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u120 Z2900 120),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z898,Z3749,Z898,Z898⟩,⟨Z1508,Z4116,Z1508,Z1508⟩,(R u44 Z2233 44)⟩,⟨⟨(R u1 Z382 1),Z3245,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R Z1051 u69 69),Z3883,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1610,Z2390⟩,⟨⟨(R Z577 u108 108),Z3384,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨(R u57 Z1220 57),(R Z3959 u107 107),(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u100 Z1778 100),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z739,Z3577,Z739,Z739⟩,⟨Z1393,Z4031,Z1393,Z1393⟩,(R u71 Z1994 71),(R Z2721 u61 61)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u44 Z3069 44),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z931,Z3786,Z931,Z931⟩,⟨Z1530,Z4134,Z1530,Z1530⟩,(R Z2299 u61 61)⟩,⟨⟨Z442,Z3283,Z442,Z442⟩,⟨(R u70 Z1086 70),Z3905,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1630,(R Z2433 u107 107)⟩,⟨⟨Z619,Z3443,Z619,Z619⟩,⟨Z1280,Z3977,Z1280,Z1280⟩,Z1858,(R Z2620 u59 59)⟩,⟨⟨Z778,Z3610,Z778,Z778⟩,⟨Z1414,Z4049,Z1414,Z1414⟩,(R u100 Z2048 100),(R Z2779 u56 56)⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u125 (R u121 Z3143 121) 125),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z960,Z3817,Z960,Z960⟩,⟨Z1547,Z4153,Z1547,Z1547⟩,Z2339⟩,⟨⟨Z474,(R u120 Z3307 120),Z474,Z474⟩,⟨(R u7 Z1122 7),Z3923,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1661,Z2476⟩,⟨⟨(R u70 Z664 70),Z3498,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1336,(R Z3995 u107 107),Z1336,Z1336⟩,(R u6 Z1909 6),(R (R Z2673 u36 36) u56 56)⟩,⟨⟨(R u1 Z811 1),Z3651,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1433,Z4068,Z1433,Z1433⟩,(R u44 Z2119 44),Z2818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2858,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z876,Z3724,Z876,Z876⟩,⟨Z1488,(R Z4092 u107 107),Z1488,Z1488⟩,(R u44 Z2175 44)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u125 Z3194 125),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1002,Z3866,Z1002,Z1002⟩,Z1578,Z2372⟩,⟨⟨(R u44 Z536 44),Z3351,(R u44 Z536 44),(R u44 Z536 44)⟩,⟨(R Z1186 u56 56),Z3945,(R Z1186 u56 56),(R Z1186 u56 56)⟩,(R u100 Z1733 100),Z2545⟩,⟨⟨Z709,Z3550,Z709,Z709⟩,⟨Z1381,Z4017,Z1381,Z1381⟩,(R u7 Z1967 7),(R u100 Z2693 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u120 Z2904 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z905,Z3759,Z905,Z905⟩,⟨Z1512,Z4121,Z1512,Z1512⟩,(R u44 Z2242 44)⟩,⟨⟨(R u65 Z396 65),Z3257,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1056 u69 69),Z3887,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1615,Z2395⟩,⟨⟨Z587,Z3390,Z587,Z587⟩,⟨(R u57 Z1229 57),Z3963,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u100 Z1828 100),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z751,Z3585,Z751,Z751⟩,⟨Z1402,Z4035,Z1402,Z1402⟩,(R u71 Z2002 71),(R Z2726 u61 61)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R Z3074 u58 58) u59 59),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z939,Z3792,Z939,Z939⟩,⟨Z1534,Z4139,Z1534,Z1534⟩,(R u125 Z2305 125)⟩,⟨⟨Z451,Z3291,Z451,Z451⟩,⟨(R u70 Z1095 70),Z3909,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1637,(R u44 Z2440 44)⟩,⟨⟨(R u6 Z635 6),Z3467,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1293 u58 58),Z3981,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1869,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z787,Z3615,Z787,Z787⟩,⟨Z1418,Z4054,Z1418,Z1418⟩,(R u57 Z2067 57),(R u120 Z2783 120)⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u125 (R u121 Z3150 121) 125),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z974,Z3825,Z974,Z974⟩,⟨Z1553,Z4159,Z1553,Z1553⟩,Z2346⟩,⟨⟨Z484,Z3313,Z484,Z484⟩,⟨(R u7 Z1129 7),Z3927,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R (R Z1687 u105 105) u113 113),(R Z2484 u108 108)⟩,⟨⟨(R u70 Z674 70),Z3508,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R Z1347 u59 59),Z3999,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u6 Z1923 6),Z2677⟩,⟨⟨(R u65 Z830 65),Z3670,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1440,Z4072,Z1440,Z1440⟩,Z2126,Z2823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u120 Z2835 120),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z850,Z3696,Z850,Z850⟩,⟨(R Z1453 u61 61),Z4079,(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R Z2142 u58 58)⟩,⟨⟨(R u71 Z302 71),Z3174,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z982,Z3839,Z982,Z982⟩,⟨Z1563,Z4167,Z1563,Z1563⟩,Z2357⟩,⟨⟨Z501,Z3321,Z501,Z501⟩,⟨(R u71 Z1146 71),Z3934,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1715 u36 36),(R u57 Z2493 57)⟩,⟨⟨Z686,Z3517,Z686,Z686⟩,⟨(R (R Z1370 u89 89) u123 123),Z4004,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u70 Z1938 70),Z2682⟩⟩,⟨⟨⟨Z35,(R u120 Z2890 120),Z35,Z35⟩,⟨Z886,Z3733,Z886,Z886⟩,⟨Z1494,Z4097,Z1494,Z1494⟩,Z2185⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3231,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1022,Z3876,Z1022,Z1022⟩,Z1584,Z2381⟩,⟨⟨Z554,Z3372,Z554,Z554⟩,⟨(R u120 Z1196 120),Z3950,(R u120 Z1196 120),(R u120 Z1196 120)⟩,Z1760,(R Z2563 u58 58)⟩,⟨⟨(R u71 Z723 71),Z3564,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1386,Z4023,Z1386,Z1386⟩,(R u7 Z1976 7),Z2706⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u120 Z2910 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z919,Z3775,Z919,Z919⟩,⟨Z1520,(R Z4126 u107 107),Z1520,Z1520⟩,Z2281⟩,⟨⟨Z424,Z3268,Z424,Z424⟩,⟨(R u6 Z1069 6),Z3896,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1620,Z2404⟩,⟨⟨(R Z602 u5 5),Z3417,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1237,Z3968,Z1237,Z1237⟩,(R (R u100 Z1846 100) u108 108),Z2601⟩,⟨⟨Z761,Z3595,Z761,Z761⟩,⟨Z1407,Z4041,Z1407,Z1407⟩,Z2013,Z2760⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R Z3103 u108 108) u123 123),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z949,Z3801,Z949,Z949⟩,⟨Z1539,Z4145,Z1539,Z1539⟩,Z2331⟩,⟨⟨Z460,(R u120 Z3298 120),Z460,Z460⟩,⟨(R u70 Z1103 70),Z3914,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u1 Z1647 1),Z2463⟩,⟨⟨(R u6 Z647 6),Z3479,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1312,Z3986,Z1312,Z1312⟩,Z1883,Z2649⟩,⟨⟨(R u1 Z798 1),Z3627,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1423,Z4060,Z1423,Z1423⟩,(R u57 Z2078 57),(R u120 Z2793 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u120 Z2839 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z860,Z3712,Z860,Z860⟩,⟨Z1481,Z4083,Z1481,Z1481⟩,(R (R (R Z2166 u105 105) u108 108) u122 122)⟩,⟨⟨(R u71 Z310 71),(R (R Z3181 u58 58) u61 61),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z987,Z3858,Z987,Z987⟩,Z1567,Z2361⟩,⟨⟨(R Z522 u107 107),Z3328,(R Z522 u107 107),(R Z522 u107 107)⟩,⟨(R u71 Z1153 71),Z3938,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u100 Z1721 100),(R u57 Z2502 57)⟩,⟨⟨(R u7 Z695 7),Z3524,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R (R Z1374 u89 89) u123 123),Z4010,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u70 Z1947 70),(R u120 Z2686 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u120 Z2895 120),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z895,Z3739,Z895,Z895⟩,⟨Z1500,(R Z4113 u107 107),Z1500,Z1500⟩,(R u44 Z2227 44)⟩,⟨⟨(R u1 Z376 1),(R Z3236 u59 59),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1031,Z3880,Z1031,Z1031⟩,Z1589,Z2385⟩,⟨⟨Z574,Z3378,Z574,Z574⟩,⟨(R u120 Z1204 120),Z3954,(R u120 Z1204 120),(R u120 Z1204 120)⟩,(R Z1770 u36 36),Z2580⟩,⟨⟨(R u71 Z730 71),Z3572,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1390,Z4027,Z1390,Z1390⟩,(R u71 Z1988 71),Z2713⟩⟩,⟨⟨⟨(R u100 Z187 100),(R u57 Z2928 57),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z926,Z3782,Z926,Z926⟩,⟨Z1526,(R Z4131 u107 107),Z1526,Z1526⟩,Z2289⟩,⟨⟨Z433,Z3276,Z433,Z433⟩,⟨(R u6 Z1076 6),Z3902,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1625,Z2416⟩,⟨⟨Z613,Z3425,Z613,Z613⟩,⟨Z1274,Z3974,Z1274,Z1274⟩,(R (R u100 Z1850 100) u108 108),(R Z2616 u59 59)⟩,⟨⟨Z772,Z3602,Z772,Z772⟩,⟨Z1411,Z4046,Z1411,Z1411⟩,(R u100 Z2042 100),Z2771⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u125 (R u121 Z3137 121) 125),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z953,Z3808,Z953,Z953⟩,⟨Z1544,Z4150,Z1544,Z1544⟩,Z2335⟩,⟨⟨Z469,(R u120 Z3304 120),Z469,Z469⟩,⟨(R u7 Z1116 7),(R Z3920 u107 107),(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u1 Z1656 1),Z2470⟩,⟨⟨(R u6 Z653 6),Z3489,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R (R Z1320 u89 89) u122 122),Z3990,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R Z1902 u69 69),(R (R Z2668 u36 36) u56 56)⟩,⟨⟨(R u1 Z806 1),Z3641,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1429,Z4064,Z1429,Z1429⟩,Z2086,Z2804⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2845,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z872,Z3719,Z872,Z872⟩,⟨Z1485,Z4088,Z1485,Z1485⟩,(R u44 Z2171 44)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u125 Z3187 125),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z999,Z3862,Z999,Z999⟩,Z1572,Z2368⟩,⟨⟨Z528,Z3337,Z528,Z528⟩,⟨Z1163,Z3942,Z1163,Z1163⟩,Z1727,Z2511⟩,⟨⟨(R u7 Z703 7),Z3546,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1378,Z4014,Z1378,Z1378⟩,Z1952,(R u120 (R u100 Z2690 100) 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u120 Z2901 120),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z900,Z3754,Z900,Z900⟩,⟨Z1509,Z4117,Z1509,Z1509⟩,(R u44 Z2235 44)⟩,⟨⟨(R u1 Z385 1),Z3247,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R Z1053 u69 69),Z3884,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1611,Z2392⟩,⟨⟨(R Z578 u108 108),Z3385,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨(R u57 Z1223 57),(R Z3960 u107 107),(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1784,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z745,Z3578,Z745,Z745⟩,⟨Z1394,Z4032,Z1394,Z1394⟩,(R u71 Z1997 71),(R Z2722 u61 61)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3070,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z933,Z3787,Z933,Z933⟩,⟨Z1531,Z4135,Z1531,Z1531⟩,(R Z2300 u61 61)⟩,⟨⟨Z443,(R Z3288 u56 56),Z443,Z443⟩,⟨(R u70 Z1089 70),Z3906,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1634,(R Z2434 u107 107)⟩,⟨⟨(R Z627 u69 69),Z3445,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1286,Z3978,Z1286,Z1286⟩,Z1860,Z2627⟩,⟨⟨Z781,Z3611,Z781,Z781⟩,⟨Z1415,Z4050,Z1415,Z1415⟩,(R u120 (R u100 Z2049 100) 120),(R u120 Z2780 120)⟩⟩,⟨⟨⟨(R u7 Z292 7),(R u125 (R u121 Z3144 121) 125),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z964,Z3818,Z964,Z964⟩,⟨Z1549,Z4155,Z1549,Z1549⟩,Z2341⟩,⟨⟨Z477,(R u120 Z3308 120),Z477,Z477⟩,⟨(R u7 Z1124 7),Z3924,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u65 Z1670 65),Z2477⟩,⟨⟨(R u70 Z668 70),Z3500,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R Z1344 u59 59),(R Z3996 u107 107),(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u6 Z1912 6),(R u120 Z2674 120)⟩,⟨⟨Z814,Z3661,Z814,Z814⟩,⟨Z1434,Z4069,Z1434,Z1434⟩,(R u44 Z2121 44),Z2819⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u120 Z2886 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z878,Z3725,Z878,Z878⟩,⟨Z1490,Z4093,Z1490,Z1490⟩,(R u44 Z2177 44)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z3210 u122 122),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1003,Z3868,Z1003,Z1003⟩,Z1579,Z2374⟩,⟨⟨Z538,Z3352,Z538,Z538⟩,⟨(R Z1187 u56 56),Z3946,(R Z1187 u56 56),(R Z1187 u56 56)⟩,Z1736,Z2548⟩,⟨⟨(R u71 Z714 71),Z3551,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1382,Z4018,Z1382,Z1382⟩,(R u7 Z1968 7),Z2700⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u120 Z2906 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z907,Z3762,Z907,Z907⟩,⟨Z1513,Z4122,Z1513,Z1513⟩,(R u44 (R Z2245 u36 36) 44)⟩,⟨⟨(R u65 Z399 65),(R Z3262 u123 123),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1057,Z3888,Z1057,Z1057⟩,Z1616,Z2396⟩,⟨⟨Z590,Z3408,Z590,Z590⟩,⟨(R u57 Z1231 57),Z3964,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u100 Z1829 100),(R Z2593 u122 122)⟩,⟨⟨Z752,Z3589,Z752,Z752⟩,⟨Z1403,Z4037,Z1403,Z1403⟩,(R u71 Z2003 71),(R Z2749 u113 113)⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R (R Z3099 u108 108) u122 122) u123 123),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z942,Z3793,Z942,Z942⟩,⟨Z1535,Z4140,Z1535,Z1535⟩,(R u125 Z2318 125)⟩,⟨⟨Z453,(R u120 Z3292 120),Z453,Z453⟩,⟨(R u70 Z1097 70),Z3910,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1638,(R u44 Z2442 44)⟩,⟨⟨(R u6 Z638 6),Z3469,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1294 u58 58),Z3982,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R Z1874 u5 5),(R Z2643 u113 113)⟩,⟨⟨Z789,Z3616,Z789,Z789⟩,⟨Z1419,Z4055,Z1419,Z1419⟩,(R u57 Z2070 57),Z2786⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u125 Z3155 125),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z975,Z3830,Z975,Z975⟩,⟨Z1555,Z4160,Z1555,Z1555⟩,Z2348⟩,⟨⟨Z490,Z3317,Z490,Z490⟩,⟨(R u7 Z1130 7),Z3928,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1693,Z2485⟩,⟨⟨(R u70 Z676 70),Z3509,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R Z1348 u59 59),Z4000,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u6 Z1924 6),(R u120 Z2678 120)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3675,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1442,Z4074,Z1442,Z1442⟩,(R u44 Z2128 44),Z2824⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458747 ok2458747)
