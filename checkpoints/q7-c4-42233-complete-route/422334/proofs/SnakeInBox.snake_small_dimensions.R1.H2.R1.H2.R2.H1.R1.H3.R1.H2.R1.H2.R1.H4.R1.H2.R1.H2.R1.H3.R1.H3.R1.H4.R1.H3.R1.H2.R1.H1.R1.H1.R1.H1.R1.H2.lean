import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s1835067 : Store4 := (node (node (node (node (node (node (lf 141841429446674) (lf 102264782405656) (lf 141841429446674) (lf 141841429446674)) (lf 3691405331) (lf 6375989319) (lf 68726792429645)) (node (node (lf 84628054252200188107210760) (lf 119860189937736) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 105016045559987) (lf 14564368585) (lf 132507192074417)) (node (lf 88521357631641) (lf 105015911309487) (lf 69825498701915) (lf 140203773386943)) (node (lf 129204361732267) (lf 1630279) (lf 1062977070778040516) (lf 3277119))) (node (node (node (lf 148439304618014) (lf 116560312827956) (lf 148439304618014) (lf 148439304618014)) (lf 101716973740197) (lf 12396644407632502292552) (lf 139104127590605)) (node (node (lf 1269787) (lf 139652204838996) (lf 1269787) (lf 1269787)) (lf 35738222026805) (lf 104576584825607806998102042) (lf 974899)) (node (lf 11476967587) (lf 106115691421873) (lf 123710025212121) (lf 3162371)) (node (lf 11879686315) (lf 99135754527527676485877768) (lf 1071984270166769830) (lf 3473749))) (node (node (node (lf 14161240211) (lf 123157516910646) (lf 14161240211) (lf 14161240211)) (lf 105015642742935) (lf 6107603027) (lf 61030076833839)) (node (node (lf 1946378261) (lf 125359358771296) (lf 1946378261) (lf 1946378261)) (lf 139100906021021) (lf 68725987057755) (lf 7852433461)) (node (lf 125905692565667) (lf 5570617411) (lf 6913040483) (lf 3293453)) (node (lf 4228243499) (lf 1663051) (lf 16175145191) (lf 3457383))) (node (node (node (lf 117110136348821) (lf 131953878499386) (lf 117110136348821) (lf 117110136348821)) (lf 106115288719541) (lf 121510599237829) (lf 140203773452495)) (node (node (lf 86441664369572614550798358) (lf 138554169589866) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 69823350956091) (lf 121510733455517) (lf 8523833403)) (node (lf 127005875364007) (lf 55531042086981) (lf 15772442787) (lf 3178801)) (node (lf 7583834161) (lf 1679437) (lf 131407411962027) (lf 3506547)))) (node (node (node (node (lf 13020446866) (lf 1245208) (lf 13020446866) (lf 13020446866)) (lf 12148170899) (lf 14966989007) (lf 132507057873101)) (node (node (lf 101715631349911) (lf 128656283091016) (lf 101715631349911) (lf 101715631349911)) (lf 103916399648923) (lf 123709622395033) (lf 132506789224625)) (node (lf 123708011454623) (lf 140200551866527) (lf 140202833862875) (lf 140203706269886)) (node (lf 102816082649251) (lf 1468229558850871362) (lf 1062977070777794724) (lf 3227975))) (node (node (node (lf 13825851550) (lf 125356405981236) (lf 13825851550) (lf 13825851550)) (lf 846777897163571364) (lf 132505178595533) (lf 8855504637150434525356)) (node (node (lf 102815008792731) (lf 1884262) (lf 102815008792731) (lf 102815008792731)) (lf 68723570860085) (lf 121510733439179) (lf 811059)) (node (lf 12013854883) (lf 106115691323553) (lf 123710025179297) (lf 3326211)) (node (lf 12685025453) (lf 119311039013063) (lf 57731273498697) (lf 3318163))) (node (node (node (lf 46732801122323) (lf 131953610063926) (lf 46732801122323) (lf 46732801122323)) (lf 855785096552431766) (lf 14698586323) (lf 132507192090831)) (node (node (lf 12684861595) (lf 138553498501216) (lf 12684861595) (lf 12684861595)) (lf 139101174472877) (lf 68725718605901) (lf 15638143161)) (node (lf 125355869642914) (lf 15235326147) (lf 7181492323) (lf 3260687)) (node (lf 11879702695) (lf 12175256455500821782594) (lf 132506789388489) (lf 3391851))) (node (node (node (lf 954862087519248530) (lf 116561118134336) (lf 954862087519248530) (lf 954862087519248530)) (lf 12953526455) (lf 990910679573217476) (lf 8855513644349823500462)) (node (node (lf 14966595743) (lf 139654889193596) (lf 14966595743) (lf 14966595743)) (lf 69823216705583) (lf 139103322218709) (lf 2072701)) (node (lf 126456052433063) (lf 117111747289283) (lf 107598678076773038304280644) (lf 3473717)) (node (lf 132504104607919) (lf 14832738507) (lf 1071986469458690218) (lf 3187075)))) (node (node (node (node (lf 1245321) (lf 126454038577176) (lf 1245321) (lf 1245321)) (lf 12550824099) (lf 16040714443) (lf 130307900350637)) (node (node (lf 119307817394325) (lf 1736788) (lf 119307817394325) (lf 119307817394325)) (lf 105015911211163) (lf 1794139) (lf 1085498367919390896)) (node (lf 123708011454617) (lf 9371810785588751548590) (lf 140202699612367) (lf 8523849793)) (node (lf 837765199746654370) (lf 127007486173379) (lf 108203214755541699262988326) (lf 3490121))) (node (node (node (lf 10134659219) (lf 138550545711156) (lf 10134659219) (lf 10134659219)) (lf 846777897163456660) (lf 123709085556937) (lf 1957999)) (node (node (lf 102815008776339) (lf 2080894) (lf 102815008776339) (lf 102815008776339)) (lf 106115557187765) (lf 120410684874907) (lf 1859763)) (node (lf 8338730055520019054755) (lf 7121298999747529801888) (lf 123709622460577) (lf 3482023)) (node (lf 15906349229) (lf 128106595131529) (lf 7047274569) (lf 3391845))) (node (node (node (lf 46732801187861) (lf 109963645616186) (lf 46732801187861) (lf 46732801187861)) (lf 3825655861) (lf 14698569875) (lf 132507192058031)) (node (node (lf 14832378013) (lf 131956697071716) (lf 14832378013) (lf 14832378013)) (lf 7084401006900703232156) (lf 53332555767837) (lf 15571026104)) (node (lf 3691307043) (lf 15235375299) (lf 15504023779) (lf 3440927)) (node (lf 12819226795) (lf 129207314784459) (lf 1925227) (lf 3285391))) (node (node (node (lf 100615985504407) (lf 125357211287616) (lf 100615985504407) (lf 100615985504407)) (lf 12953526425) (lf 990910679573102740) (lf 1974385)) (node (lf 12819095703) (lf 106115691405487) (lf 139103053717709) (lf 16980476124)) (node (lf 10920940896786848186376) (lf 125907840344261) (lf 107598678076773038304034852) (lf 3408183)) (node (lf 131954281685166) (lf 15906513101) (lf 1941613) (lf 3416479)))) (node (node (node (node (lf 1679517) (lf 100067638165556) (lf 1679517) (lf 1679517)) (lf 93091568025198314593337380) (lf 8781650092566125297862) (lf 132507057823949)) (node (node (lf 7969714099905612644488) (lf 126458065109076) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 855787295844155546) (lf 52232909905995) (lf 958563)) (node (lf 1008911880453079192) (lf 9371806279240076607646) (lf 1144037465621479582) (lf 8389533793)) (node (lf 3288703019) (lf 126457663250626) (lf 128108608413863) (lf 3244369))) (node (node (node (lf 10403111059) (lf 109963377180726) (lf 10403111059) (lf 10403111059)) (lf 105015777091763) (lf 1080978823360118984) (lf 62129856897103)) (node (node (lf 837756402579759250) (lf 128657491050586) (lf 837756402579759250) (lf 837756402579759250)) (lf 103916399665325) (lf 990912328639266970) (lf 8389566549)) (node (lf 3557138469) (lf 869299194036617376) (lf 1013431976714698912) (lf 3211529)) (node (lf 3288719399) (lf 7969930299079227113608) (lf 7584161865) (lf 3539301))) (node (node (node (lf 117110136283283) (lf 123157785346106) (lf 117110136283283) (lf 117110136283283)) (lf 4362543157) (lf 102762974726248130400632900) (lf 131407411994831)) (node (node (lf 8117414157133615939732) (lf 131956831289446) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 9298010295745849426076) (lf 139103322218715) (lf 8389615707)) (node (lf 56628540203047) (lf 55530236715075) (lf 15772475619) (lf 3522857)) (node (lf 16040583343) (lf 129207314768067) (lf 131407546245291) (lf 3359091))) (node (node (node (lf 100066162573463) (lf 138551351017536) (lf 100066162573463) (lf 100066162573463)) (lf 33539064487963) (lf 48933972287513) (lf 132507192107241)) (node (lf 1318945) (lf 106115691372703) (lf 9298167940976811344028) (lf 139104060407996)) (node (lf 58827831861283) (lf 1026932878649893058) (lf 130307497681093) (lf 3359035)) (node (lf 3557187619) (lf 8707854109071898132676) (lf 68726792478797) (lf 3408255))))) (node (node (node (node (node (lf 1335443) (lf 105563317338136) (lf 1335443) (lf 1335443)) (lf 12282405043) (lf 7449731143) (lf 68726792429613)) (node (node (lf 84628054252200188107194376) (lf 123158724870216) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 105016045559979) (lf 119311307448473) (lf 132507057856721)) (node (lf 106113677910173) (lf 105015911309471) (lf 69825364451359) (lf 17114710238)) (node (lf 102815948431523) (lf 56629748359235) (lf 1062977070778040484) (lf 3350935))) (node (node (node (lf 1433759) (lf 1474612) (lf 1433759) (lf 1433759)) (lf 101716973740181) (lf 12396716473473078771788) (lf 139104127590573)) (node (node (lf 50031738724379) (lf 1785946) (lf 50031738724379) (lf 50031738724379)) (lf 68723839311931) (lf 122610379350227) (lf 1007715)) (node (lf 12013838499) (lf 106115691421857) (lf 123710025212113) (lf 3195139)) (node (lf 11611234469) (lf 99135754527527676485861384) (lf 1071983720075411622) (lf 3490133))) (node (node (node (lf 7748434236364146507923) (lf 125356540198966) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 855785096552530086) (lf 5704933395) (lf 69826438291503)) (node (node (lf 4093878293) (lf 126458870415456) (lf 4093878293) (lf 4093878293)) (lf 106115557138605) (lf 53332555816989) (lf 8523800679)) (node (lf 125906229436579) (lf 13356277955) (lf 7181475939) (lf 3162383)) (node (lf 7449468971) (lf 58829979623499) (lf 132506789404873) (lf 3506535))) (node (node (node (lf 810733705035423890) (lf 138550948364346) (lf 810733705035423890) (lf 810733705035423890)) (lf 101717107974297) (lf 121510599237781) (lf 140203773452463)) (node (node (lf 10805829787) (lf 139653681234026) (lf 10805829787) (lf 10805829787)) (lf 69823350956087) (lf 139103053766861) (lf 8255266907)) (node (lf 100067236438178) (lf 112713432342723) (lf 8634112179769926238370) (lf 3375413)) (node (lf 11216124835161333678124) (lf 6241755211) (lf 131407411765419) (lf 3539315)))) (node (node (node (node (lf 1122313) (lf 119856968712216) (lf 1122313) (lf 1122313)) (lf 12550856883) (lf 16040730831) (lf 132507057873069)) (node (node (lf 119307817394327) (lf 131954818023496) (lf 119307817394327) (lf 119307817394327)) (lf 103916399583387) (lf 15101272217) (lf 1085498367919587536)) (node (lf 106113677893785) (lf 140200551833775) (lf 123710025195679) (lf 140203706269886)) (node (lf 129204361715875) (lf 113812943986883) (lf 1892455) (lf 3342663))) (node (node (node (lf 1204243) (lf 126455917625396) (lf 1204243) (lf 1204243)) (lf 846777897163571348) (lf 123709085573321) (lf 9298240007368015970476)) (node (node (lf 120407194837147) (lf 1917034) (lf 120407194837147) (lf 120407194837147)) (lf 35738221977645) (lf 121510733439131) (lf 679987)) (node (lf 15235080355) (lf 106115557171377) (lf 123710025113761) (lf 3350935)) (node (lf 15906250925) (lf 119311039013061) (lf 7047274597) (lf 3342687))) (node (node (node (lf 29139004497941) (lf 138550679928886) (lf 29139004497941) (lf 29139004497941)) (lf 855784546461073558) (lf 14295916739) (lf 132507192090799)) (node (node (lf 14832345243) (lf 139653010145376) (lf 14832345243) (lf 14832345243)) (lf 139101174472861) (lf 68725718605853) (lf 1900760)) (node (lf 125356406513826) (lf 13624729795) (lf 6913024067) (lf 3326223)) (node (lf 12819243183) (lf 120410416455883) (lf 15638241481) (lf 3441003))) (node (node (node (lf 954862087519273109) (lf 1572928) (lf 954862087519273109) (lf 954862087519273109)) (lf 12416639129) (lf 990910679573217428) (lf 9372026984762365821102)) (node (lf 10671579287) (lf 69823216705567) (lf 123709890928797) (lf 8389501021)) (node (lf 10920940896786848202788) (lf 125907840311491) (lf 107598678076773038304280612) (lf 3506485)) (node (lf 132504104607917) (lf 15906480331) (lf 1071986469458493610) (lf 3219847)))) (node (node (node (node (lf 1638537) (lf 128653061865496) (lf 1638537) (lf 1638537)) (lf 12550824083) (lf 14966972615) (lf 139104127639757)) (node (node (lf 119309428007061) (lf 119860995244116) (lf 119309428007061) (lf 119309428007061)) (lf 102816351084699) (lf 52233044189259) (lf 1085498367650955440)) (node (lf 864779649745649816) (lf 9371810785588751548574) (lf 140202699612319) (lf 8523751521)) (node (lf 1053937981860438178) (lf 113263121064130) (lf 131407277777123) (lf 3195211))) (node (node (node (lf 10403094675) (lf 139650057355316) (lf 10403094675) (lf 10403094675)) (lf 1499191) (lf 132506252353741) (lf 62129856929895)) (node (node (lf 120407194820755) (lf 123159932829786) (lf 120407194820755) (lf 120407194820755)) (lf 106115557187757) (lf 999920078253867210) (lf 1728691)) (node (lf 1351717) (lf 869299194305118384) (lf 1013431976714764496) (lf 3514795)) (node (lf 8707709976289488486564) (lf 128107668971721) (lf 62129454227529) (lf 3424613))) (node (node (node (lf 117108257235091) (lf 116560715481146) (lf 117108257235091) (lf 117108257235091)) (lf 31339772813337) (lf 981901281160872082) (lf 140203907735759)) (node (node (lf 12684861589) (lf 138553766936676) (lf 12684861589) (lf 12684861589)) (lf 9298023808194401697964) (lf 68725718556749) (lf 15571026104)) (node (lf 6912532515) (lf 8338874188302428700867) (lf 15772459235) (lf 3375401)) (node (lf 16040452267) (lf 120410416439491) (lf 109412288176133265261609034) (lf 3408241))) (node (node (node (lf 819742003801809042) (lf 126456722931776) (lf 819742003801809042) (lf 819742003801809042)) (lf 864792845495992472) (lf 1777753) (lf 7584211025)) (node (lf 14966579351) (lf 106115691405471) (lf 139103053717661) (lf 16980476092)) (node (lf 1400875) (lf 125908377215173) (lf 130307766132963) (lf 3424567)) (node (lf 1466419) (lf 14832738501) (lf 62129722712165) (lf 3441021)))) (node (node (node (node (lf 1679533) (lf 102266661453876) (lf 1679533) (lf 1679533)) (lf 93091568025198314593337364) (lf 1712209) (lf 132507057823917)) (node (node (lf 7969822186296669536392) (lf 128657088397396) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 846779546229620890) (lf 52232909905947) (lf 1007735)) (node (lf 1008911880453062808) (lf 1581121) (lf 1144037465621381278) (lf 8389533761)) (node (lf 3020251173) (lf 1646665) (lf 1071984270166999238) (lf 3375445))) (node (node (node (lf 12013723795) (lf 116560447045686) (lf 12013723795) (lf 12013723795)) (lf 101717107957927) (lf 1080987069898670284) (lf 62129856897071)) (node (node (lf 981871590655615122) (lf 131956025983066) (lf 981871590655615122) (lf 981871590655615122)) (lf 103916399665309) (lf 999919527894007962) (lf 8389566517)) (node (lf 6778363941) (lf 869298094524989600) (lf 1013431976446263456) (lf 3178765)) (node (lf 4228259887) (lf 8560226109437932765320) (lf 132506789404901) (lf 3359079))) (node (node (node (lf 99516339658901) (lf 125356808634426) (lf 99516339658901) (lf 99516339658901)) (lf 35737953542169) (lf 102762974726248130400632852) (lf 131407411994799)) (node (node (lf 1302559) (lf 138553901154406) (lf 1302559) (lf 1302559)) (lf 9298023808193998979228) (lf 123709890977949) (lf 8389615675)) (node (lf 100617059360931) (lf 46734412161093) (lf 15504007363) (lf 3162411)) (node (lf 8781505959783715651750) (lf 981897982156300482) (lf 130307900334251) (lf 3391859))) (node (node (node (lf 100066162565266) (lf 139650862661696) (lf 100066162565266) (lf 100066162565266)) (lf 94905178124558541550665770) (lf 53332287234073) (lf 132507192107217)) (node (lf 35736342749209) (lf 140200686117047) (lf 9298167940976811278492) (lf 2089087)) (node (lf 10994520702001000833058) (lf 1026937276696404162) (lf 130307766132933) (lf 3391803)) (node (lf 3557187603) (lf 1695823) (lf 68727060930661) (lf 3441023))))) (node (node (node (node (node (lf 1597587) (lf 109961363914776) (lf 1597587) (lf 1597587)) (lf 12550840499) (lf 14027448523) (lf 132507057873125)) (node (node (lf 101715094462613) (lf 125357748158536) (lf 101715094462613) (lf 101715094462613)) (lf 105016045559963) (lf 14564368537) (lf 132507057856689)) (node (lf 106113677910169) (lf 140200551866551) (lf 12913153249393756454942) (lf 17114710206)) (node (lf 129204227498147) (lf 56630151028807) (lf 1044961022799544484) (lf 3547567))) (node (node (node (lf 1695903) (lf 119858847760436) (lf 1695903) (lf 1695903)) (lf 103916265447589) (lf 114912858317001) (lf 9298240007368016167116)) (node (node (lf 50031738740763) (lf 1835104) (lf 50031738740763) (lf 50031738740763)) (lf 33539064504365) (lf 122610379350219) (lf 1007667)) (node (lf 15235063971) (lf 106115691389105) (lf 123710025212065) (lf 3219847)) (node (lf 12684992683) (lf 119310502125765) (lf 1908841) (lf 3539285))) (node (node (node (lf 1220629) (lf 126456051843126) (lf 1220629) (lf 1220629)) (lf 855785096552530070) (lf 6107586627) (lf 132507192090855)) (node (node (lf 10805813403) (lf 128657893703776) (lf 10805813403) (lf 10805813403)) (lf 106115557138589) (lf 51133398294605) (lf 8523800631)) (node (lf 125906229502117) (lf 13624713411) (lf 6778806339) (lf 3211535)) (node (lf 7449468967) (lf 58829979639883) (lf 15638257865) (lf 3539303))) (node (node (node (lf 954848893111279762) (lf 139650460008506) (lf 954848893111279762) (lf 954848893111279762)) (lf 12416639157) (lf 119311307415701) (lf 9372026984762366017742)) (node (node (lf 10805829783) (lf 138554572243056) (lf 10805829783) (lf 10805829783)) (lf 34638576148511) (lf 139103053766813) (lf 8255266875)) (node (lf 126455515504802) (lf 117111478853827) (lf 1876069) (lf 3391797)) (node (lf 106114751783085) (lf 14027432139) (lf 129207851638955) (lf 3252619)))) (node (node (node (node (lf 4899151881) (lf 123155503644696) (lf 4899151881) (lf 4899151881)) (lf 12282388643) (lf 13893198023) (lf 139104127639781)) (node (node (lf 119309428007063) (lf 138551887888456) (lf 119309428007063) (lf 119309428007063)) (lf 105015911276715) (lf 14564270233) (lf 1085498367919587504)) (node (lf 123705863938201) (lf 140200551833759) (lf 140202833862863) (lf 8523849841)) (node (lf 129205167055019) (lf 127007083520195) (lf 108203214782563847118798918) (lf 3408201))) (node (node (node (lf 1543675923) (lf 128654940913716) (lf 1543675923) (lf 1543675923)) (lf 828761849185206420) (lf 132505178595529) (lf 9298226494919463764140)) (node (node (lf 102814874558611) (lf 1966192) (lf 102814874558611) (lf 102814874558611)) (lf 68723839311925) (lf 122610245066907) (lf 111830139851395718072385586)) (node (lf 12013887651) (lf 106115557171361) (lf 123709890961617) (lf 3416479)) (node (lf 12684992677) (lf 128107132035269) (lf 62129454243913) (lf 3514795))) (node (node (node (lf 46731190542357) (lf 139650191573046) (lf 46731190542357) (lf 46731190542357)) (lf 1515577) (lf 14295916691) (lf 140203907735783)) (node (node (lf 10805813397) (lf 126459138850916) (lf 10805813397) (lf 10805813397)) (lf 139100905971885) (lf 53332555767885) (lf 1900728)) (node (lf 125356406571173) (lf 14161600707) (lf 6913024035) (lf 3408153)) (node (lf 16040468655) (lf 120410282221763) (lf 16175145161) (lf 3457387))) (node (node (node (lf 30238650343447) (lf 119859653066816) (lf 30238650343447) (lf 30238650343447)) (lf 12953526453) (lf 972894631594852500) (lf 9372026984762097385646)) (node (lf 12819095707) (lf 96114251527134608856825886) (lf 139103322218701) (lf 114852565098911132447113276)) (node (lf 10920940896786177097736) (lf 125908377182403) (lf 107598382910851810972958756) (lf 3522869)) (node (lf 105564995961004) (lf 14027432133) (lf 1062978719843958954) (lf 3375485)))) (node (node (node (node (lf 147339658756124) (lf 131951596797976) (lf 147339658756124) (lf 147339658756124)) (lf 6863008549520194945170) (lf 16040714439) (lf 139104127639725)) (node (node (lf 101715631349897) (lf 123159530176596) (lf 101715631349897) (lf 101715631349897)) (lf 855787295844221098) (lf 52233044189211) (lf 1085497268139327664)) (node (lf 1008894837821505688) (lf 9371810785588751483038) (lf 1144037465621479630) (lf 8523751489)) (node (lf 1053944579064430763) (lf 126457260597442) (lf 128108608643239) (lf 3178833))) (node (node (node (lf 12013707411) (lf 102266795671606) (lf 12013707411) (lf 12013707411)) (lf 93696104730989123407855654) (lf 132506252353737) (lf 69826572574827)) (node (node (lf 120409073901723) (lf 125358956118106) (lf 120409073901723) (lf 120409073901723)) (lf 106115557187741) (lf 999920078253867162) (lf 15168323762)) (node (lf 3557072931) (lf 869299194305118368) (lf 8302034753247350751392) (lf 3547567)) (node (lf 1433647) (lf 128107132035209) (lf 7584161893) (lf 3457381))) (node (node (node (lf 99516339626131) (lf 1523770) (lf 99516339626131) (lf 99516339626131)) (lf 4362543159) (lf 1744981) (lf 140203907735727)) (node (node (lf 14832345237) (lf 139653278580836) (lf 14832345237) (lf 14832345237)) (lf 9298023808194401697948) (lf 123709890978005) (lf 8523849851)) (node (lf 6912598055) (lf 1613893) (lf 15369789635) (lf 3408169)) (node (lf 12819226791) (lf 129206509461699) (lf 109412288176133265261609002) (lf 3441009))) (node (node (node (lf 86871620378770) (lf 128655746220096) (lf 86871620378770) (lf 86871620378770)) (lf 1531963) (lf 53332287332425) (lf 7584194609)) (node (lf 14966841503) (lf 140200686117051) (lf 9298167940976811344076) (lf 16980345020)) (node (lf 58827831877675) (lf 125908377247941) (lf 128108474425541) (lf 3473719)) (node (lf 3691421747) (lf 15906480325) (lf 68727060930667) (lf 3359103)))) (node (node (node (node (lf 13691617436) (lf 105565196386356) (lf 13691617436) (lf 13691617436)) (lf 93091568007182266614972436) (lf 53331750412361) (lf 139104396091597)) (node (node (lf 7969822190145161576584) (lf 131955623329876) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 855786745484361882) (lf 104576584825608357357961290) (lf 974947)) (node (lf 2885984291) (lf 35738356260913) (lf 1843297) (lf 8389402689)) (node (lf 3288703013) (lf 40136939708425) (lf 1071984270166999206) (lf 3391829))) (node (node (node (lf 14161207443) (lf 1490998) (lf 14161207443) (lf 14161207443)) (lf 105015777091751) (lf 1080987069898653896) (lf 69826438324327)) (node (node (lf 981886983818403986) (lf 138553095848026) (lf 981886983818403986) (lf 981886983818403986)) (lf 139100906021045) (lf 1810525) (lf 7852564565)) (node (lf 6778429477) (lf 4765294659) (lf 1013430876934635680) (lf 3195149)) (node (lf 7449485359) (lf 8560262142083443769480) (lf 15638257893) (lf 3408231))) (node (node (node (lf 117108525703317) (lf 126456320278586) (lf 117108525703317) (lf 117108525703317)) (lf 3825639449) (lf 102762974708232082422267924) (lf 140203773485263)) (node (node (lf 6375596059) (lf 139653412798566) (lf 6375596059) (lf 6375596059)) (lf 1564735) (lf 121510733455565) (lf 8523833451)) (node (lf 127005338427555) (lf 55530505183301) (lf 15504007331) (lf 3244331)) (node (lf 1450033) (lf 1053955576194228418) (lf 130307900137643) (lf 3424627))) (node (node (node (lf 1253401) (lf 116561655005256) (lf 1253401) (lf 1253401)) (lf 94905178124558541550665754) (lf 15101272277) (lf 132507192107185)) (node (lf 53328528793625) (lf 140200686117039) (lf 9298167940976408625308) (lf 8523735103)) (node (lf 10994736874783114616866) (lf 1026937276964839618) (lf 130307766132901) (lf 3440955)) (node (lf 3959873587) (lf 5436465223) (lf 62129722662989) (lf 98966247473176))))) (node (node (node (node (node (lf 1597603) (lf 116558433779736) (lf 1597603) (lf 1597603)) (lf 12148170915) (lf 14027448519) (lf 139104396091627)) (node (node (lf 119307280507029) (lf 126457259802696) (lf 119307280507029) (lf 119307280507029)) (lf 103916399648939) (lf 15101272265) (lf 132507057660081)) (node (lf 123705863954585) (lf 140200551866543) (lf 123710025195727) (lf 17114579134)) (node (lf 129205167038635) (lf 1468216364308684866) (lf 1062975421309026468) (lf 3211591))) (node (node (node (lf 1695919) (lf 123157382692916) (lf 1695919) (lf 1695919)) (lf 103916265447573) (lf 123709085573325) (lf 9298240007368016167084)) (node (node (lf 50031738707987) (lf 1867876) (lf 50031738707987) (lf 50031738707987)) (lf 33539064504349) (lf 122610379350171) (lf 811091)) (node (lf 11476983971) (lf 106115691389089) (lf 123710025179345) (lf 3227907)) (node (lf 15906218155) (lf 128106595147973) (lf 62129454243941) (lf 3359067))) (node (node (node (lf 46730922074131) (lf 128655075131446) (lf 46730922074131) (lf 46730922074131)) (lf 828762948696850582) (lf 6107586579) (lf 140203907735787)) (node (node (lf 10537361557) (lf 131956428636256) (lf 10537361557) (lf 10537361557)) (lf 139101174472885) (lf 68725718605909) (lf 7986798647)) (node (lf 98967590576290) (lf 14161584323) (lf 6778806307) (lf 3244303)) (node (lf 11879702699) (lf 58829979607107) (lf 16175145189) (lf 3359083))) (node (node (node (lf 954862087250813074) (lf 109964048269376) (lf 954862087250813074) (lf 954862087250813074)) (lf 106115288719513) (lf 121510330671253) (lf 9372026984762366017710)) (node (node (lf 12819112095) (lf 139654083887216) (lf 12819112095) (lf 12819112095)) (lf 69823216705591) (lf 123709890928845) (lf 8255135803)) (node (lf 126456052375714) (lf 125907571876035) (lf 59930162520101) (lf 3424565)) (node (lf 132503030849709) (lf 13758980293) (lf 1071986469458690250) (lf 3449251)))) (node (node (node (node (lf 145140366901257) (lf 125354526933016) (lf 145140366901257) (lf 145140366901257)) (lf 12282388627) (lf 14966972619) (lf 130307900350669)) (node (node (lf 101715631349909) (lf 139651399532616) (lf 101715631349909) (lf 101715631349909)) (lf 105015911276699) (lf 1008925627771322520) (lf 8892402629997261095088)) (node (lf 123708011454621) (lf 7084410014100092207262) (lf 140202833862815) (lf 8523849825)) (node (lf 129205167022243) (lf 127007486189767) (lf 108203214782563847118798886) (lf 3457353))) (node (node (node (lf 1812111379) (lf 131953475846196) (lf 1812111379) (lf 1812111379)) (lf 846776247694688404) (lf 132506252353743) (lf 9298240007367613317292)) (node (node (lf 120409073885339) (lf 2064508) (lf 120409073885339) (lf 120409073885339)) (lf 95509714830349899919622172) (lf 122610245001371) (lf 1859795)) (node (lf 15235113123) (lf 106115288670369) (lf 123709890961569) (lf 3449251)) (node (lf 15906218149) (lf 128107668906181) (lf 7584161895) (lf 3375461))) (node (node (node (lf 46732801155093) (lf 105565599039546) (lf 46732801155093) (lf 46732801155093)) (lf 35737953558581) (lf 14698569923) (lf 132507192058063)) (node (node (lf 12684894365) (lf 128658162139236) (lf 12684894365) (lf 12684894365)) (lf 139100905971869) (lf 68725987057749) (lf 1769656)) (node (lf 1368103) (lf 14161633475) (lf 7181459523) (lf 3490073)) (node (lf 11745452199) (lf 129206375243971) (lf 1080992019110461640) (lf 3506539))) (node (node (node (lf 100615582834835) (lf 123158187999296) (lf 100615582834835) (lf 100615582834835)) (lf 12416622745) (lf 990909030104334484) (lf 9372022478413690945710)) (node (lf 14966579355) (lf 106115691405495) (lf 139103322218653) (lf 139104127525053)) (node (lf 10920940896786848202760) (lf 117111747322053) (lf 107598678058756990325784612) (lf 3359031)) (node (lf 131953275027628) (lf 14832771277) (lf 1071985919098699946) (lf 3391869)))) (node (node (node (node (lf 1417373) (lf 139648178307096) (lf 1417373) (lf 1417373)) (lf 1482805) (lf 16040845519) (lf 139104396091621)) (node (node (lf 6789122479188201341064) (lf 125358553464916) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 855787295844221082) (lf 51133398212635) (lf 974965)) (node (lf 1008911880453079196) (lf 9371810785588483047582) (lf 1008928926708908190) (lf 8523620417)) (node (lf 1417261) (lf 126457663258823) (lf 131407277777063) (lf 3211601))) (node (node (node (lf 14161191059) (lf 105565330604086) (lf 14161191059) (lf 14161191059)) (lf 93696104703966975552176150) (lf 1008921229322191048) (lf 69826572574823)) (node (node (lf 120409073868947) (lf 126458467762266) (lf 120409073868947) (lf 120409073868947)) (lf 139101174472891) (lf 999920078253801626) (lf 8389566565)) (node (lf 6778298403) (lf 869299194305052832) (lf 1013431976714764448) (lf 3383707)) (node (lf 3288719403) (lf 8560262142083443769540) (lf 7047258185) (lf 3506533))) (node (node (node (lf 117108525670547) (lf 119859250413626) (lf 117108525670547) (lf 117108525670547)) (lf 3825655833) (lf 46734814781461) (lf 140203773485287)) (node (node (lf 14832607389) (lf 128658296356966) (lf 14832607389) (lf 14832607389)) (lf 9298023808194401632412) (lf 123709890977997) (lf 8389615723)) (node (lf 6912663591) (lf 46734143692867) (lf 15369789603) (lf 3457321)) (node (lf 16040452263) (lf 129207314800843) (lf 131407546245323) (lf 3482023))) (node (node (node (lf 100065759912082) (lf 131954281152576) (lf 100065759912082) (lf 100065759912082)) (lf 34638710399019) (lf 53332287332377) (lf 111225344864161882050265136)) (node (lf 8191210140627843104918) (lf 106115691372719) (lf 8265136760400524181660) (lf 139104060407996)) (node (lf 58827831894059) (lf 954875284611965122) (lf 128108474425509) (lf 3522871)) (node (lf 3959857203) (lf 15906611405) (lf 68726792478821) (lf 3383707)))) (node (node (node (node (lf 647199) (lf 109963242962996) (lf 647199) (lf 647199)) (lf 93091568025196665124454420) (lf 62128917192777) (lf 139104396091565)) (node (node (lf 7969822190145161560200) (lf 138552693194836) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1548349) (lf 104576584825608357357961242) (lf 974931)) (node (lf 11208532131) (lf 106115691421881) (lf 6510321745) (lf 7584096321)) (node (lf 4094042157) (lf 99135754527523827993837576) (lf 1044962122311188646) (lf 3424597))) (node (node (node (lf 12013756563) (lf 119858981978166) (lf 12013756563) (lf 12013756563)) (lf 105015642841255) (lf 1728595) (lf 61030076833871)) (node (node (lf 1286173) (lf 139652607492186) (lf 1286173) (lf 1286173)) (lf 139100906021037) (lf 53332555817045) (lf 7852564533)) (node (lf 99517413499043) (lf 6644342851) (lf 1859683) (lf 3244301)) (node (lf 3154468903) (lf 8560262142083443753096) (lf 128108608659657) (lf 3424615))) (node (node (node (lf 117110136316053) (lf 128655343566906) (lf 117110136316053) (lf 117110136316053)) (lf 4362543129) (lf 119311307530437) (lf 140203773485231)) (node (node (lf 4228112407) (lf 131957099724906) (lf 4228112407) (lf 4228112407)) (lf 35738356244535) (lf 139103053766869) (lf 8523833435)) (node (lf 127005875298467) (lf 55531042054213) (lf 15772442819) (lf 3309867)) (node (lf 4362477613) (lf 1053962173398221003) (lf 131407411962059) (lf 3473779))) (node (node (node (lf 13745439023113) (lf 1638472) (lf 13745439023113) (lf 13745439023113)) (lf 94905178115550791936065562) (lf 123709622493337) (lf 132507192074449)) (node (lf 53330676293657) (lf 140200686117023) (lf 1826911) (lf 115457101795695841518534718)) (node (lf 102816082665643) (lf 1026937276964864197) (lf 128108474179749) (lf 3178813)) (node (lf 3691405347) (lf 5302214727) (lf 62129722662957) (lf 100065759117336))))))
set_option maxRecDepth 524288 in
private def p1835067 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb4254bc0f506292a56116822901a60192549c3f1086d28162a08a0494b70b1c52d4a9184aa2a3e0fe82df0469280e220847514051f6e3ed86ac9253055c4944a8d8caa2a2e1838704951311d42208a2a950f171c2c44a85861a1c1a541c1f703ea20d2540c6c10d7e225a4a8c35f12a215a448e87de94ff0fbc3484a77827a29dc4ab4a7d800a001c52e4a7b896a12dc1a783dc94f315042a188d68fd3032425c47438fd21d0a53bc973043129d61a283dc8b1b16343c0856894e7034c4c04a7183ee0862537c4590f6a15ba536c927046929ae3f986ec94d3082c125479f8fce1e7a521c6570e051ece3f387b28f0b15042d58a428eef1e143bb4a678bca0a72532c03f0171298e2a882030d6929862a085fb1415297e326870294bb085435a4a5b857a0c3a52cc5770d69295e10486b494a317cc5284a558006001c2294a53853e1bca528c5430ad51d1e3a38020949f18c43484a1d800a02dc50e4a4d8d660f6439d82930975292e10282969493017c04f4a4785ba1c12522c04506aa11b24dbca2d0d69255e35f813d12ad1dbe4db876e948704f42b74a418bc20a7251fc04f043928f60ab858e947707d4396c1570d5a163c39687da94731fec3b9c7e70ee528de3fd87bf8fce1efa51ac6bd027a08644b9895894671ccc22c4a318ab2179a517c093011a010a516c003000a158a515c35f08b128a614f8218944f049435a4a2588a202e24d5c9ab0ad5288e0af85a29443057c2cf4a1f89b21bd250ec3dd0975286e2b186b48e5f1bb439787b2943309941018228942f18f42c74a1586ba15a2509c1570b2128462e086cc8e471fac391473d8e7a0082507c04b04352836027845a94170d7c2b44a0992f215a2503c04f043528161af8a038ad21ed422c4a0182ea05e424f849d014627fe05389fd878e0f0c39049fb92e615aa16ac34507ce0df2169c2d5002e0b4a4fcc449096926264fb897b0c3a26224fbc6f50de613cc4c049a78866269a4bdc2cb12f527d61f883ed0b0127ce328815d0b3927c64f884ed0c421bc24f8c98d0de21bcc277897a93df24c41ed49ed8e061c1c17f894893d70fdc00e84ef0c5927a61f9837693cf21fc24388a493cb0fcc1be49d193a216e42da888493c7194434949e1914e169c45449df9162228c389870f115a276c45749d193a223424ecc9d50c42188c4ec49dd8aa216124edc9d50c3e18744ecc90d003a275e16586f493ab1bc437982c91219274e12e800d010527462db888a939f16ac2db8886939b03940788336921b139448649cb8ca610b434949c985f61c1a4e3c4890a752716163822a93870e3c2cd49418ca225024e0c5c30b391eb606883f70f5926fe34a81cd0d151e3e3eb878e937b06b400e49bb84de1b3a3fac26f0d991cde3d786370e6e1fd437f49b98c8e1c0a4dbc7f70f5d1f460f081708f031eec3d747498e921f443c04427884e0fe24dac5530d691d2e10282b104511cae010872b0e9526ce154827c93631ac42f449af816e0a724d6c61900391d6616386f48e6b1cd43ac49ab92e21eba4d4c97912b1269e30c8694930318743d6469985f626022b8c5410b1915b62b686990ae126561778994934b082c18282969347105434949a18cc21c0a4cfc1d5005126762e086ca8eff099436742af8efe0aba4cdc26d0d9d1d963f887648f631fc43d847ad8c3e00723a7c7ad0e9d26662e686ca932f082c15b8296932b082c12249938406099412247578ed205b4398c7310ead264635687630fee1f624c7c3d709752636311801c93171934382498989e21bc23f7c7f10fdd261e37f89710ec526163ca876293070bd447b472d8e5a1ef24c0c20304c209124bec44912f925fe1ec84ba92fb135425a476d8e6a1db24bdc2c900391e8e22e87338e661e8a4bcc45d0f6b1ed43eb87a092ef08744bac7a30f5a1daa3cec7f10f3925ce48e876892e31fdc3fa496f88fa1b2a4b6c2690d991de639b877892d709b419d49698b7a1b2a3c8c7330f21259e30686f292cb1204365496384da1b323c4c7e50f1125861018265048d257e0fb82a9043125763b187bb8fee1eea4adc3f30039256635e835f0add255e2a0856a92ab035c27d83e907ee17b24a9c48b0d9d0b0e161801c92a31b8c22086ac92630fa4498494f836e05ea4a6c5850b060fd430d801c929716142c183f506ed252620a893a928f10540144945831e17ba4a1c5430be617524a0c64f005124fe32285ee927b150c2fb85d28f8f1fdc3e3493b83b200a249cc3eb034e007249bc3eb097124d612785a70d461a6c0f08157027a163c499c16b0f761fdc3a9493187d61bc2497c309060e00a2496c5570d6924ae3298702925308d42c789278eea1f063eb87c0924b046c07b4923808a0872490c0d7052d247e05b84b4923b1cc43da491b82ae08d248cc513122f144401449158ab21ad2489c4b912231144487c44f00112436271801c92170b0447c490985820afc00e4907842224161098008920717a42f781b107d60072480c0af11f123fe1e8801c91fb197c3a2c65d00511cf63a28725802a1c9439e48fb8c66163a39dc55f07b217b2390c001002a1c843f4873a8f2b1fdc3b7475b8eb61fa43ca48f98c2a184c00e48f7840a0ac414b48f586be220a479c3d306a523c63a280208e5f1cbc3f948ef86920d142f348ed86da11b2475c0c70039) (q (ReplayFast.packedGroup 6 0x133c44847418e821d7a5e4c5bd114d265e24689968e4b097447882a50e492f1e2268008978b2c1425c4bb3976612ca5e1c58717831f942f64bbf88a22ee610786b48987130c5dc4bbd841a2eee2b086b49773028c24f43e3893e0f8c2504bb787b200225dac0ef00852ece07784b89763031c0198062941f031c237433d801a0e8419e83a291e307dc1538a0e85d705cc2f442e985d60ba44784baf87ca10da55ec4cf15792eb626088a2975715042d5856e9753171c4b64ba784d21b3a5d2c48510112e8e53882a5174304d43904b9f86da11a210fc051043d110e221804908b52db626f86f10dea11245b68312973b150c4164b9b905a18d44174b998dea1bcc311890c8f57230c31e88c48a0b1cac3d58504972f154c2c14b95824e06425c9cb7f11f227525c8c48d17012e3e43d82df10992e3639f87af0ad52e2e0de81c502d515b61af856c971322b45c3c63511552e1631b88729707150c4554b818b961b2a5bfc4e513ad0a96152813914e12df62468b3a96f7171c3664b7981d20cda5bbc5530c22161a5bac00d07452dce2a885bb0b052dc609e856c96db0b2c4bd893107ea12e45b6846e86271bd4378831309692a8647c86f28fd3137c37a86f10362112455087e90c1a188400e80c901a612e42378b6f881e29d23f4c4df0dea1bc40d8844915421fa4069801d126212e45b6c03316091fa60d8844909be11ac237848107ea0de400e83450fd12dae322859a88af087435384570add2da64b9821c92ef013c4bb8a0d88ee28325b3c4470e4d0e2637986f509e623e219ec33d07112d963d887650ade291410e454f8a9e2d8e22287da96c316142c081af028d2d7e4fa843696b718345ad8a9d0de12d760ab8a1696b7188c2a986f3035a06942c385e90bda0db420889ee96b3035c27b4b5782c62d56003811f12952d4e2e3858296a309c43694b4f8b8e1b2a5a6c41507252d2e2a885bd0b352d2630b8580968f112c1b68352968b15442c04b43890a2d0613586ce967f029c3904b3d890a2cb259dc5c50d952ce659884f309e223e44bd86f2966f07dc3ed4a018f4e1f1c50085d4966b09ac3664b338dc21b9c45f4b318de21bd416588f8965f08340b24b2d84e21b3a000c0010f152cae2e286cc899b13341b0845892a30a844a84b298dc21b7c42b4b279162229428088a2964b07f411a4b23830217aa590c40908260ef24d6c18f13592c7e45588ad11521b5c31985d4963b0184162822a963703a408a4b1983a6075c0984b1782ba168a58acac10bcd2c4e013840f0bde1f9c0c84b118b86166a587c6db0dae217a586c413081e0d4a585c0f300f1285e2a486c3142d2c2617082e7106d2c0658088e30bee2352583c6330ba52c1607780b89603238c58088d4960729e42fb85689603150c2b44af395e6237c2fb88d09427235446e884d0a821b1c50945198ac2081c35a45158a32009428a4aff8db61b544324afd8896157c35a4afb81e601d257cc55b0b352bde1158231040e052257ac25f04aa1ffa579c5f50bf6233a578c84315ba2062577c4c111492bb657584fb08d12bae23680d508d12ba6104844d0d692aae26e8aaa95cf1b6436d885695cb06842f44ae3868a0da456f4a778006082453b4ae1803202e256fc5e70fce18ba3f2c1210fc92b7609e894e9557129427087e7003929de02c8a61845a08ac0d68148940b11241ec83d1094a0de423449978b8a1b424a8c1f704b204f410c47f7841a083c00447f187b20d4a3f5c5cb0da11f9e2f381a70bdd1f960d181468fc71af44a847e18b5629da3efc6bd14091f7635c8a608f070bbc4cb40018f060002393c7e50e4d1e4e3f587928ea31f9c3a847db8fe21f6a3bdc7f10ef51cfe3fb873e8f4f1fdc3d346ad8fc61ab23ecc7e10d591d463ee86ac8e7f1f6435647298fbe1ab2070c75101c1005639f801480031ca400047278e4e00024a2c561128928063728a0092a3150c4a842ed8c6e0bb251ac5b7146929de35f8a7694df1af4537458d8a821632502c5a9140926de01f89b694c316b45304a1d88a22872552c5a7155527ce1068aa492af16ac4ab495f8aba27ca4a7c6bb12bd24fe2ac893e927b1b5c49e474b84da1d2a0ccc199129d29d61f38a7495b7035c27e8ad980360b6a56bc3d709652b5615b87ad8f5a0cea569c6070de52b4620b84090d252b3e346840b0d292b360d5833a9597244425947d787ae10623e6c7d70f991d9e3f387668f931fc43e44ac9818a0cd2563c0cb052d2b160778296958710cc29c47ad8de61eb437a4ac18c12182c00e4743830e0a52010c74300411ea60d381928e8300543d48740957f1a9c2b440b18162002255ec4c111252aee298869495731a341f886929363043c19b47398e721c8e3918000837726c414a41b9837606e411a4ab7856e1bca3a4c033018e01a231dc129024e0a5231cc1a305290bb631c863b00421d241764ab5831e0a52559c0e3018a0452558c109016a03da557c3390666033c08a4aad886a1a4a4d6c29d052a032448146278c3626b2312c6250036189a4dbc041136d2aae2a086c30c6e163a554c1fd05ce09f2553c83d0d8a22c2552c15f04952a8e00c80170c512a8622484df0dea27e4189c4b303620324498801c86230c4c0118310944315745104a9f83a6064a54ec4f309e2007254dc4ed09de007254cc0190036) (ReplayFast.packedGroup 6 0x1afc60844d38692134a581c6b7160532be2a18cb4947f1b0451f4c6784b2319a155c25905550d862da8360980b1afc6024a0d8d822832261c6e709852f2e3608bca8a9f1b8c2a74b13882e2c4a505c5431415316e35c8c5a88871b042214b178aba2c5a4a8c6bf12a12aa63708aa8991b15846574c7b8cae31ea606c20b18192d1e2aa8b46972b073c5ca45798af23232642c1211909270e4e1802898d700e46354d0f84d62f3a686c2b70de9342e1738b249a13000c0a18a949a0f003412f81709a0b1fd42474d0384160c141214d018006018a3abc6c1001a1d5c51f4ccd84062a54666800318bd33fe2e3896299fb295435a4cfb809e094c10d4cf98252058a67bc251027a2dc44b98a7099eb04840a44cf3857a1bda241c48308d533c6022823099df063c2f44abf8f3a1ec455f4ced800601a2675c2f50e092afe55f845899d307d411b49c18c9a2702673c47108d6112c1bc4ce5967a266c0314ce3800a018a670cc21182a0ef266fc5410b1d33760a6813099b7080c6014cd9823e0522571c6070de1134e1b68ae286b71ae4269835b08b1335e13586d0965f0914597824899ab16f43664cd3862e049c14e491f889e1ad23e8c451123d16e62dc800d04be1f42668c3d90965333e1a386b4999b08b40188a94999702dc14d4cc98bee15aa663c09300d53316246848100d5330e1a4837c94171af42d98a0a998302dc25c4cbf86920de2176c6c705d932f612887e0991b0d246464cbb807a00ec35a4cb9813e0274018807a996f017c23543bf877a30541df49fb8b6e04f44fd8950996b17cc2e94bd191de2f42659c83510ca2d7442f4c5f848e317c1224cb1800a0192657c18f0bd932ae116822901a632aa656c2b905760072655c1b1003932a61378010941717cc5054ca787ee035c00e4b67888a2d9a652cca309de2a6c4c082bf0de5328e37a86f105822602650c8f9059e1bd250ac6b70c02285264fc2ff0e0d327633182fd0e0928063718a00993716742cd838d02be0022614c449185227e264cc03d15f5325e3598243048e03c403a4c95806e019a649c0d300c5324640e871f104d2f5e45488550d8e2f5a647c0d701960a62176c25105d932361fa837899170f9c1ed4c89819202e2643c2cd153932160d1819099070b1c06886f49903033419b4c7f81a2045263ec0cb017531ee2ac85a298f305241174b8b82aa2e2c2c74c77827604dc3904c758b9a31a2639c487167531c6027897898df121c6254c358ab2196c61a4c6d8cae1c12635c0eb00e919ee33d853892f31afc2db835f12f22e02634c4870d950e0e006838298cf0a840fb87e098af315c0b24c6583920ce262bc1d718ad2e0609e8b810d5225621acc3590a8a15ba1c1c383073d318e25984170bcd318632e85110e15317e0ea81648213042429a442385f61c121fec3fd084531761ab872089431b5c2504c5b8882131c22d42ab855604e410c4c59831a0a7262bc1cf0bd131560ec831698a70634183829c98a3064c14d4ba182722e82627c0e500f5313613986ce989717343694b81827a16dc5c04c4982c6168a623c44908dd3116116831f045d30fe2208c3e98870c9c29b4c4184e2254a528c5b514a130fe0278c00987b0ac414a4c3b8c6615243964c39839a07ba61bc5090e0d30d60c685e8986703d40778298949f1434495478f8b36106e2cf865102c507762a081570d8e2c943b887750f621cc43c787c10ad205bc1d1858f0be2077420d8a4e97030d7c3608959043a1a9c5c04c318a8a151c3904c2f86be04f4537423f847e168a616c5c5072530ae17a87069853103c25c4c278236044c29480e70e0d045e07481168c1f1844307801c984b017c1154c238032005c3164c218b9a0efa60fc2cd059e00724adc6f30de20b34167895a983b1bcc378858301ae26f260cc2bf0582306260dc7770d59306654e801d07ea1bc260bc7e909be1bd437882bf05820fd400e4c1586860e62609c4350a79169e14b81a505390bb60fa85a70a82255c3f081570f5e0ab43dd87950b1e08dc11a80df05d92f6e525829b03a21ea2528c6bf0a862f6c5284c118f661d9c2b586a9043128162248be509aa2ec425a8a0509712fae27486f10dea06c45f5801d07e214cc29e832d181f03a40894beb819e034c5f54c0d860a0a52605c6bd06be1104604cbdb0ad1301e1f4801c96d715645b54c058a8e07e43ed4c0384ca090a600c6c10552131c4bac21b12ea116a5ffc55b17fb15740044b1d963a0b0a47dc54911f52fee322859c97f304cc4a74bf788fa2e9a5fac21d12e62eaa5f9c1eb066d2fc6220849e833707ac348411d823a066c0be4bef835207ba5f6c7330fb1281e12d8a0697d713a4238853d0a6e10241f686cb075a10e25f4c1b105a12f9e1d3834306f12f9622484d508d509de3d782770f8e250a5f1c5b514a12f8614f8a7097bf2a8427786f494a304f45284b8192ea11724f8c4871701275e4f884ef13ad2f7623e86ce8bfb2cc427785fc97b72474394498d8c4226322fecb31154213161648a9a894315243ed40a78942127405380a3098a1c8210fc1f7054e087a1b0c3610bfa2dc219ec5f30ad1071623d833c837b06f40e2816e97b305bc0b6819d03c52f5e0ab8b2497ab15340a9858e97a70d145e8c3e706f12f3e24687ea979b160c2c385cb06ed2f2e12e8a068ebf))) (q (q (ReplayFast.packedGroup 6 0x141c71586f1115d38b636188a894f329e44678549119938ae71588e70e1e231a715c70d0e32232a714c8e70e2221da36bc6d50dae238a713cc8d09f210622ccc57f0aae3674108800706ee16641f38c8d096e13e41488597026136761088027000e0c142888d9d0aae172c2bf85bd0d6a05a4224813106ee0a441f384b69b3b14446ce84491c4b12cc70ac4110e05367600385111b3a0bd41828211004e0d542d2837d05aa0dec00d83ed096612dc70b83af0b8a1abc21f82911c2a05a40988133029a36d471288e510f21c7c4644e259c3e387670e8e238e361c644374e218d6e1ae444b4e1f914a224423b88089c3b2364468889d118e15042678a6e9c3720f436388a89b3b38641e58d9c9c3312dc14286f68b3315fc2ab8211000e0ddc1f383ed096e106414883950b3204c270bc4b308920df41bd83ed074e106270ac93b0a65384e1d583ed06ed355e6568d569c2303c4075829c9c1f17cc2a18c089c1b236c26388b685b3006400d82d89c1704f412c816c9c13084c14e4cd1889e3342703c5d50f921ef2702c1550c82163a701c3ed07e614f23c1c2f70671099e48682c909ca13643c182ef016a0ccc19b826702293806166861f0de5282635e8a089bff11246148a75097137f626f844917321bc4306898d0192034c61484b914ea11ba6a2c691038e35126fdc4591bf3110445149c7886a271a6fbc6570e1537d610480089be71ac41164b3f81462cfa6f8c1d502c528ae34f8697145537be077820b053a0abc0d281929bdb1bc437a82cb131937ae25f8a0c9bd319543824de7861a00a26f2c46d15d6018a6f1c46f010e11a26f0c50d0e052c0e186807104910d5e027884f160621e2053c357014d1e263c480149bbf0bbc14b4ddd887214f26edc1cb0d2124ee20b80f51275376617c82f70051375e32d865900513756349868b035607b21fec0cf02250e7e1cf83fd0745374e00883bc9ba300741ba84689b9f156c0044dcd880e0e4a6e5c47f09ce11aa6e4c013013932ae0a28cab0b0d371e182870a9b8b082410380089b870fdc6e1833706660344138801d034e0a6414a8ab301c6084c26c80ba9b870fdc0d5801d0196323c14b81c7042207bc30381929b8317ac2f3812f032136fe17f87049b7b2a343828653005136ee377822b00b62602161c2c5058523fe47f84b49b7311244fc88ff896602bc47f4041857e1acc37981a718fa010414d4db788a200226dac7f5137636ce24685ce9b6309ac0084743857e1d0a607c53d181e14ca6d7c6e50dc6215a6d3c9f71b4e321a4ccc4811331321e3798c870de136b6332897315b936ae0d281949b531bd43788da78c3a307a6d2c9510d7e15044c84b4d8b3a2d342cf418b831600a26d1c6630e09368631e88a89b3f0ad4159801c9b3b242437b473d87861cf26cdc2bf1539366635786610e16104c2d14d9785de090a6cac0bb003a03b415f8d9383060a526c8c6b70d7620a26c7c41700513636324864b0051120e029848298fb0a6c14a80ed18f9362e14a8297030e3626057801c9b0f170c327838f0b41361627084dd0039360e02f80cf01a23094359846a9993150c6644d81983e1bcc6bfc1af045d35f63828c3b049535ee35783f507ee11ba562c84102ae230a2c8c5370a760fbc21c441d836206bc11843b78b8a0eec1db848d0021100e47c85e887430b0415f8285003a24341e884b6863b032c6924073806201ca157c0f51589067e1c2841d0741030e12881570d8e16ac2a086bf027a15bc3d787b90f761e5439a876d19be164411a8237171605ac10c821d0806037c0cf831d018600841574d798d62167c57c84eb83ae058a273c4e709d60072107c20f00062584132803114c135de26e84b89aeb35d447486d9117d35d636a86df117935ce38f884e9ae317b42f381d3032135be03b80f69adb295428c4d698bce35a42f54d6b8c8e2c542f587051ad315846b3c1d10321359610182650455358e27184e5183e2a82650cca10de135860ab85b10b212ed635886af01e62ed26afc40d06960f6a6aec2110011356e00280749ab3198c3854d2581d634926abc0af05353556186830b0051354e17f8d5185fa00a26a7c1eb06753536078804299c300446704d4b887214ca6a4c65f0c9634da6a3c513005135160d081ec9a8714ac0878ac10d2135062f887de8b1b0d7c2c64d3f8fb61fe437f4d3d878224f269dc50d005134e62838028964309a41214aad890e1c44386881d105e17346258aad04e207a40088b21005134de417870d106534d61eb83d907251bae3d8879d0ad21bac22c4d338b9a10d42438c4b0a6609c40088c21077a0d0c4f2458d8b521632698c81b03fa2062697c3e907b934b6430885b10ba0bb441a4d2b827a216a694c0f1061d349e00b84fc9a4b00e405c4d238e3a21ca55ecabd112a131c4594d2185aa12ec25980cb07e613f268fc0d305b5347614e812702c9346e0798c3a9a330c2c68a4d178cba1c0a68ac65f0e09344e0ec86689a2304f44bb4cf784b21f8261dc1d7005130062fb85fb1156191c45640a78dce029a176c5fb05d92f8e2d78c3a9607110460046678ba22c0a332c6bf17c513e633280270ccd13d627a801909f1029e22080a696cb1afc5b24c3b8d8e30ea65ac6bf19ed2e062db8b80980307dc60049778d8225da55fc6bd157d30fe0fb8c3e9823) (ReplayFast.packedGroup 6 0x72c7538ea908923aaa727c7ab1d622fdc56547ab8b922b2c72f87ab0632009c28d8ea68f573ac42e48b0f1596397c16e83550b4a3acc27f8ba708ca146c20b84091c6e1704242869103d60c8457b88af1c5a394472787b90eda1eac46a8865102e3ade12e8adc9d6b234c35f88309d6711242e68bd309653ac62e48acb1cbe112418a8ea71c2e3abe23e8eaa9d5b01640044eab88d6394c6ff4ea98a4e1a42753cacb0892009c752ca7509653a8e1a183928b932b2c6ff80ed0b92144438085091d433a6c74fc02903960bf43488e709d3b20bc38d881c9d370eb41f684368b932b2c6ff80ed1ca6112425983e7068a172274cc14b03653a5e36e88aa9d2b11d44524e93922212e4748c0b700113a3e25c8e8d851e1ad247dc15711f52b2e5658e8785aa166448884b9016e0a3c725c00906921ad2565c5991c961bc456549c584062712565c2d51c4a2b2c7438ae1005224442598e8b8a0e3a262e68e329d0f0b544894acb85aa00a42888aca9d0b22bc741c70f114939f6191853c9c970b542cc89110972392c0118ae10b8a26dc64486f69cd339a437086dd10bd39a643286e511c5392e01182d50b32244425c8e5315c20ebc25981d919ba0d542d28e7d1d0639a417b85c5160238cc29e8323021e02e4002803f06fa006c63c8aad915e1c347258aac9ca700cc7294e6985aa244425c84b31d06008c57083550b4a17147348b009d070bf42848e709d0322b473fc71b10d52c3e58788630dca238273ec0230b9a2b8273dc6cf064e14f273cc8af1cef22b473ac70d11610cf646988e1067a2392735c0231c2f009c28d4ae186f60dfc0028ae099bb0eb41f6837e978b0fb434845bf8032006c16b43a7874e0d0c1bd45998b3216fc72f8029178a39ac66e8e169cd7155c2bf8e6a9c2f2f142cc85bf1cbe00a41838dff050a1bdc17881cb03b2001c70b8e679cba399c4744e5d9c523972739c2ad0fc139b672d884d0d8e237270bc5cd0d220fb41bc4bc58b3216fc72f8029039607440ec8bc50aae15fc2f48e6d14ea37fc70b80c9018a1bdc2e386c908fa0cec738c8af1c47388c4564e5f81ea03b44fc4b0191aa23a472f86b705ee2a9c5804e6d8892000c7364e6f88fa146a2b7c6bf0add39b62358e531bfd39961c98b1695e72bcc73288d299931adc6644bc5978a33762b08e60978b008c2df8449000e000c6ff80b91ca600642e4ce4d06f116fe2cc8007178a33742ab857f125e39ac01480b501ea12dc53a83d1031e0ddc2f485bf0b9219b2735c21103aa39560c481309c330c240144cdd978a08442cc800706aa16941be82d506f6006c1f68c8d075e386407a8029133e06241788307060217142e68e6b19e6395466e4e6b9c422a9c5808e699c52399e472871510f138a63868e289ccb23842f988e49cab1abc37b82850971386670c84b7016a00a418385cd0a6638ca71cc8d91c3b1c544394b0191d2237447188e7109a2c040ab87af0f7623ea36bc6d71c712f1600380031c3a1abc2ba837d05aa00645e284b29c3b166472a85cb1c39398e57f86e110c539860ec81d10bd138762cc8e55075a0e9c1d7800706aa0df416a8e250032385c00d802903b2179c70e814d13361dfc1884e5f91d2397643d871b11cd38e671c88e89cb71b0c36288449c3b000c05c84b70052072c0ec8d5505fa142425c8691162e10fc378814d1c4229e470d81330b4a36d470f8e1d1cb5388671088d30d7a227a72dc86311a6239447086e50be630240fe88370e3e210272ac00706f60ddc2ab857f00320f9c70bce171c4b03d407684b69c2f000c014899f0172074425c86b3026116662cc8e171c4a0ebc0128449000630a42358e53818e02e2712c5991c4a385c72a8e529cb3005c0ca4e558892009401383190aae395272bcbf71c65395610686b49ca700942cc8e17000e000c1bc8019017230a23d5c7ab027a229a728cd91160238f438788c09c9f209c38788329c4b385c22485111c4939361d7846a936707dc4d94e4b91be218446888e5109217dc724c2a9196939062d181290d69385e0038e170aae15fc72083cb1799391e2a4858e9c83385c2bf85570b32009400380031c822f3400c80b9096e141c3788e458b8e38ca721c2c304c208a2720ce170afe155c2cc8025000e000c4968e3f817200645e64e178b32009c012800700060df416a837b00320ebc05c892d144f0c645d38314925b144425b45998422385c224892d1c2e30a414286f70892166400382dd06aa16942e685c106f2006c1f383ed191a289c25984ff0a0e38b471f8133116238e445787ab8f5629e43d988a70d6e15ba71fc4490966170471684170a0e13fc6468c29050a1bdc13a82dd0b4a38fc177874b1c5e1b5c4588e410f571fec37f870f0f5539063d98e3d114d38fe01381ed0d2138f653c8d911c7715bc333813d105938b671688b09c731b5436e88e09c6f0c943484e35919e18f44664e178b32001c2e685c706f5289e28886531c2d16661088599089224b41088599089236746148285015e0a4400185cf075e0ec41b7846b144e0072713c569114d289e5138e269c5f234c46d884b1062030e0fa80c29c4f009c01281b303e20c9419482ef0e9632e40314d9d8aba1ad22cccd9d1c4e172c71785989c6738ac4574e3182d204c2713cd9d000e0df416a837b07da0e9c2e28e271c5f)) (q (ReplayFast.packedGroup 6 0x194c20c4b0181ea2c025c1cb83114d390e108814a9c2b1ac42b08ec08faf144432e87d6964708145914df59cc2061c2f485ed07ae19b23fbc0f100510cf615f8b9885030a3414081b2807700fc1f9833d0aea15fc01d8e610fee37d42e38bcd09aa137c7194df5800e3a3c251498f81ea00a23fbc03b067a15d4730857f007e0fcc6a884a30b962f34009844909c2119c23086b50fee2f446fa82ff131d37d61878d2901ce02646264d51894a1c042f3498f94ca263c01444a3889e128a5e8c6b50a3237d2251c00507b22f4201dc33d007e385401d85c70946136473c44a381ea146c013831513b239121b9c3730946231c38a886e89471c4c38b887686e7232c473871f10f508e626d801c80770cf401d8007000a385407a803f094615d428485110d6a35540148e9b042a0bf46ed895b1ce100ee01f833d1c86135426f8e45007e390c230846709c20cf41b984d51c2a03d425185750a221b3c0098d510d6a08e407a81170075385601f8e15000a113c72e4ebf91221ae44574e9f9b4222aa744c0d501ae08ba70ac33d007e390c26a84df1c2a391218cc0250631385601f8e4309c20cf4224857516021ad453284bb1c2a29d273ec1d90e05390e19e857f0aea00fc1f98bcc944f0c9c29d45c98406390a1d8c7f70d690cf601f833d076203d425285c9144e363c4774a27867a00fc1d884a50b9203d451384df09aa0fcc1bc85cd1c6603d448b4a2787e6279466180071cf90ec601f8737144e135426f8e89007e0cf439b8a2706ca119c1d683b1075e0fcc5f38ebf05fe0bf474f4ebf88923afc38181d9061e34a436780e701da026413984bb0a32177c574cae900113b1615482a310393b0602180089d7f0c341858e9f8e8a1f5c0144a2785aa2794002844f17a11cde1f98e9f06fd0cf601f833d09aa118439b8ebf01ea289a6edc1d91bb53afe39b803f067a137c26a8e89007e0fcc19e8e9f88922f4c74f83789d7b3a84464871710f13a86388870f10dd3a7e0028bd08633009c18c4737807e0cf426f84d50e6e03d438085111d413a2e35b88a680771ad47458ae900763a1a745c00900f6081c743c09904e51cde19e8449007e1cdc0028e5d868a2f4239bc33d08922c0401f84e107e60de439b8e5d0b8a1c0c20884bb136e02e272ecb0100512f4624184ba960300940768a7509751cde01f833d09c21124013802314ea12ec05c85c5136d0cf601f83f305aa2794661837f000a113c1d78483067a136425d80f50e6e289e28d8027144d1cde2278007000a14446aa85998de6307c52e433d807e0fcc1bf89e519ba0b541aa859917a203d419e8e8b00510cf627f8b0f1c420b742d285cd0b8a2c0453c8e5d1d66239419e873711b5397e0fe8c089cbb2a9c36182f71c712f4601f83f305aa33744f2837f075e16642e688af1cba38ac56bc53b064e1b3a2ccc0050906113c25d80f50e0214442848e9e8907032c07680b8807f166401f8ad7090615d47308bd106da397c7608eb900112f4624185cb1d8a2b5c01f8acb1d792c8e656822e89073a1c72f8ad71d8a120c75c803f0b323afc5e98ebc89073b147438e5f08922b5c01f8599004e0764178830716462f445e983af075a120c2358057181e146a762cad7007e1664761ccd11d831f440044e879d0e2b5a75ec93b17a3179c2f586af052212e2591c1d911de002256bcb231cbe00fc5e885751cc216641b68e7d1cc22b5c0044b23807e2f442ba8e610b322c8c747c0f51cfb2c4c0144b23807e2f442ba859919a2172c5914ad788a22b5c0144e4d81da002422884b496472b2c591837697a339f42cc803f1d7a397c2248eb11d1e00140148c29082e394c7268bd09d1f166401f8ebd1cbe11247478ebf86ca0022747cbd3097202e400c8017197e35c25e8cbd11d1e0de2758c449096612d45e98e531c9939f62cc803f1d7a397c224802703b207440e585c911de2f441e88009075e0eb4241846b1ca6016402b89f9003a3ac428d814b036639f46074eb180b2072c0e882fd0de2052c7584ebd85aa38942e48029122212cc589841719863a3e00d8d689647006c6b845c983b22c8c6b4403f8b32172401f8e8f06da3a446ff4e8f8b32172401f85750b962b2c6608009089e3a3a75dc7d10f5612ca75cc029081e33062288cc0807f1bc401f4b1d8406098458e8228807f00fc2e48eb58b8e39e2759c70d11593abe456870d115d3aae755889f0d8220c2755c6bb0d722082659ccb310b910f621e841897372e6c4194acb87ce0d141bb403f807e17242cc82fd0aea24445654bb997ae20f2565ceab122e2b2a01fceab0b9215d42cc803f06220c54013891114ea3abc37b84b901922ee405c4e6f9cde11aa758c05900ae0b4c0d9801c9d5f00fc2e485c71ccd385e45685f5115500fe2e485750b32385c1b684491bfe1ad401f80089c2f172470b85090de2171c7384eab804a29d47124ea783ee0a8413e4e178b32385c48884b5096603b453a8e3f804e0c3a70bc5c90afe15d42cc830d1596113c22887ab1c7e12da565c6b5096a12cc01f87aa8b932b2c2e485991bfe02dc1478e169caf18f437f4e178892392a3d5c345001117263788acb1cbe11242e48eb10f56395c18c8ea71d5e397c72b8e1706313aa6101822c9c9f393c0044d919b223ad2727c03118bd1eae2e48acb1cbe1eac727831903b2) (ReplayFast.packedGroup 6 0x144458c866886f316f42e2837a85b3063c14e403f821200ec10282d9007e0fcc2338d85195a18e4591403f85b21124084820513d200fc1d784650d922f4c11686b519820494004403f85b2112423580590012042416c8cf3089227a41bc803b08d6364c50d8bd3007e22c473181250e963af2731c2050d6900fe2248bb308d6016410285110d6a00246798125007e1d2c7384d9380b201846c9437985b211f45f2805900c200ec224847f021227a46c98bd306f2286c5d983ed0a0e0024102802903120a541588c0e9b2708141b78cad003a364c00449e9840a3bfa16cc2d913ca172c4f442d9821200ec16c8cc119e6398c1be837b19ba0e9c00c85cd0b8a3c1c0048f0b056239c2785c205052a04847764f07998233cc1028c371dee002464684f91d1a00a40c482950562399a781c02902b6395277bc0b50a1612da731c109007633cc2bf85c70e9639c43a58cf3186e399a72ace5500513526646800891d7179c76a866c85b308141f382d5195a15fc14a8a4b164602dc47581830f55042675a8109122e1bc2084c2d902123524724c5c11c6535260848f0d08923ad416c8f070b9a3b2c5e9801900360fcc25984b917662c1428d8003136e009c32481910bd5042678684491d6a0a0423e8be5021217140c04aad82c2090a084cf0d08fa2f9475a8281089204242e6818082133c3423e8be51d6a0a04224810903032f4c69841099e1a11f45f28eb50502112416c803b06aa16941d6836f1dee3c2c5fb81091c5a363c29e84ff0a0e043c0888029003a018c0f2800302ce3924731818109f22ab20c0ca830302076c3188d491d66236c469884b189e150409e82510dfe2d943fc4e4991aa219447488e7106639244264ef79e1a11f45f2805908923ad41408ef71e053c3675a837b0b9a3c1a785c2d91ccd3ad675a8dfd1d6a172c4f486f09e13285c0ab883c9e0f0b6473c4f05947a2062781c4491a6237fc53a80251ca53bfe2ba86b49def14640044ee79dce01d275ac2d91d693bbe173883c8b27122c4cd42d980763bbc16c85bd0b8a2f4c1bc837b00320fcc2248a650d6a164c3824eef8fd21bc437983f313ca24340d6857517990b6601d8c3706aa169416c8ef71dfe3c0c1d78eef0d9e09b413488af1e0a34b6696881a9e0b22b438c88c1104e2104724c5fb1c913c0e2248bd306f2286c00c8d770a26144458280291a2a26da777c03b1ddd3c06466887312a220aa777ceef1dff1c1c77ec7050a26144432a80289df7080c1328ea90d6a04945304ef98a323ab277bc03b186e171c77ac8af1de722b4778c71911493b6e43982df10890b6601d8c371db60df41bd801900360ebc2e68eef13361c1c38282d90a2630e4199833704e20452777cc371ce13b6e01d85750afe171c2e58bcd13d22b2c00c8a650d6a1c1c38285130a223b7476d86689d2b21fc74a88908ebf1d7c4574eed845e08a4137806494cb1acc25c8bb314c92a460ab8a909dd701c40144cb78d120ce223fc47f196d070622881c09dd300e40044b8f971e2192773c0f301d612da772c50b1dca12da6a2cd450bd13b96071853898c70f5c6314ee383ca06ca5c2cb8510ed3b7e0648a648213142c084427f896a12e42888a74838300a476f800882fb09fc13e81c102f92b260648ac89dc3215441e886b05be2ee276fc6b302b6092a76ec6b316322442640c0d319011d7e3af88a49db72b2c76cced500513b5e0148b17001100c601880089dab179c0e985ec9a9335244184ed3804619b2722c0b3001107c60f88dff1c8a11aa69cc50b1a713b4642782e31069062e2b0818b0bd106162b081850bd93b3e00e805780ae0022698c4b31c8a12e2541ca831a6139160778e52946f28dc37f4c4f90c60b9c4254a77813e29dc627809a9b1f0ebc1d6853294372f4c1bc83f30965245e26f89e48faf07a4348428189aa27920f8c4b31d62009453a403f9bd200a201dc03f07e600ec0f8844f068a0d246c78b01050215fc2e38e8f0fae286c48b8317156e39e26facdf50c6e18d446b4df591b218f446f491785e23b2415f8e66850300ec0f88d8f089e2c041a48345007e37d426a84df05021f5c7194281807607c42278349007e37d47478d8508ce363c5808343068a001c48b8e45062e0acc1408e430296392e136822a850300fc6fa8d85007607c422783491d1e363c58083450686245c722831703d6001c00282811c9539160e586b51c860a0248bc3071c8a245c381840b005137d601d81f11b1e113c580834906860d1401f83f306fe33742e685c5089e1f5c50d801709f237d427e8e6705e200a4746c507083137d67478ab7057e0c5c7648e430d69286e486801d09b638ca3ebc44f122e3a320f8c03b007e0fcc7658a1b0fae15d42bf85bd179a11246c281f11be91f5e50d803f07e63b2c01d8be706fa0de426a84df075a38cc18383090fae00a250dc03f07e600ec50d85750afe2f342248ecd920e1ad20f8c30705ea07c414086b4943700fc1f98ecb007609d41aa837d06f2112426a846709be36142e28a1b1c660c1417a8e231c5d286e1028b23027e286a721c2051c853b2e2e385cd06f13b260e881cb03653146180820b18a13b1e25d80cb09f9363e1a48345089e17b473088ef052212ec07a8d8e922f0c1c48b4e8d9d1a12ea747c20b0d6939760c385ec9c8b0c1c18480290a22)))) (q (q (ReplayFast.packedGroup 6 0x7440c9403b821200ec383827f007e0fcc25284d509be392216ac44f005202d425d427f821200ec38382d51d3600fc1f9812f09b209fa16ac03f07e63a6c19e837d089e042401d82d5186e348216ac36b1d3600fc1f9833d06fe0df42278005075e337416a81091a4212ec26d80b901c614ea1b5ce9b007e0fcc19e812f06fa113c66e8cc305aa2f9c084803b1a4212ec26d80b5003a397427c84190052399c570836a867b042401d8707007e0cf426c8e9b07e604bc13f433d867a3ad41a2844f1d36042401f83f300763c2c61b8ec69e1700fc1f981091d360cf475a844f068a0d9c0978005007612ec06580b9003a13f401280e31cce1644364833503520ce2784cb09171d2fce26d852f17e600722bfc8a9115620f40ab8e46867b042401d8707067915d635984ab0b4d0cf62e3857f0aea3a6c084803f07e6172c5e68acb089e12ec065801d067a39e2765c71110e93a362178e8c9d37042401d8707007e135413f8109007e0fcc2e38ecb000a17345e984d509be36142708449007612ec7848f0b017200940118e9b0cde066c0f84f0b83e207ac6cf8337066609c45594f098b8e17345e98449021212ec01f83f3197e3b2c26a84df1b0a00ec477873b1daa192434081a50052038c19b81f082cf07ac6cf81b2821300fc1f9810902ce12962de85c506fd059e0b3803b007e30dc1f98109025e12944ea8f07915a3bf64528c398e3e21aa475c8c50e3e21d2252c4fd1ce2005c06880d71871059e01f83f3021204bc01d827f094a330c0b3837c894b00fc1f98109025e09fc01d85750afe059c5e6427f9c6627541b94167800e129426c852109b6141c2928d391cce007447584f902cd04be2e385cd06fd042601f803b09be135408485c104fe38ca084c03f09aa137c6c284e1094e0fcc01d8f071dfa39c40978b3d1636173c1b281091dfe367c0d083369e0f00fc26a84df1b0a12941f9803b03e238cc0978e6b03d6173465f83a71d36146c0cd80e90cde0cdc781c1a50bd93bfe6cf8298960b2a0441086bd105124163608890825f00fc253803b06da3614084812f120a169a0b3c1e5174e0cdc0b381a503b509fe28885131b4600a2097c21103060a7201fc03f000a113c1a2834904fe04bc2594ac588fa14da13fc6f709722ecc35a8289191104be097803f068a0d24031844f000a00ec5628eff186e09fc2898b051912005c0628e7118730cdc61c87049dff04bc73c4d4994f23522771c4170cd5389e2858028958b04bc01f8345089e00ec25c8bb3015e389c7198ac51ce13b66460871911a1394631988aa958b14440148ae11b460dae1b580070296173c1b18ac49c4f04bc01d8c371cf12b8610282b104da2b826a4c7b31c4d2b8614a81c706650dae2bf836b158b367c562801c825f1bc4097803b1dfa11fe74288b083e33af447488cb0e3a21ea097c6f1007e0d141a4850b0a0e00a476a812f068a113c28585cd0b8e07c457084b883e3171c23e81f0825f00fc1a283490a16141c0148ed5007630dc2e085cd0b8e113c003800506aa169425c80af1a9214a4097837f0036052423f8e43916229a66c788ae88ff14ac13a81e902221d2c3488afb187622c4534847f1c5d38c623c880899cb221444b8479101d11fe7108a79114e38ec3d787bb11563c24454412f825e09d41a48007000a0d541b4846b1d1e007467281e7022611fc0a58e2f116206cc388829f10e221d441b8873103a17dc12881f50fc135261a2844f097209d42858c370b82171c1a483551d1e1ad44588205051238bc6a48d8f8e2221aa6a4c507066e07a40144cf3827a2082631ce4305292f161598ac582fe3b8a097c1c7025d0e9e20484170d2104be0bf81d3178a0072031c44f1766318c76c403f807604241d386f1007e1f442598cf307ce3b2c3838e3300c6363c75d8a7517a608446ce8183004e15fc781406382120f9c765803b1cce00241598ab4807f042437883a704ea00fc01d83551a922dbc6608bb300c630dc2888009042236740148eff151a39c42e783af174e38bc4568719104e210446182ed1181018e3788e7902120e9c1aa803f0de235245b78cc1001208446ce84b9015e2ecc13a803b0b4a171c2e68ecb06f6006c1f6814d025e0a5416d8063004e105c2838e310d2204ac1958243158904be13a8189025e00a47478507158b38bc72887af0f7622c438788c5158a285c4614f038aea38c2737c5f3115939562fb88aa9c633a3c7184063967a018c7374db7825e1ad26c9c63d1155352601d81091a923a4c01d81091a920e9c5338d89920a1ad26a4cc8d095e0b62533c6b1095e299a55ac21115690b6610882d89a6f19543eb4cf3896612d41f38d88964702d414e49e98826105c2d146398422157472a815d0051119e0c18130874f042422484510c720b546a486f10892119c31c837b0b9a38cc23384510c7211241bc837b0b9a002427c83a705aa3374359810900763bdc746802903120a742568d8e88cf112431c837b0b9a0df400d8379007e00ec0a684510d661abc23380088c73112422881090b962b2c6a486f10d5e11242bf8bcd07da0de42e583951596171c359843f021200fc01d8db70c7213e47198ee51d1a3c0c45789e911be1c3447149e99d5634dc4f486d71d5e239c42681f517c527a646c870d11b918e62e3857f0d661abc233c7070e0a) (q (ReplayFast.packedGroup 6 0x164c0aa8e828b2703742e38e211d061c4443585c70b26229a71ac87f1a7b150469e4e318ec625426c9c541163b21ac411825903ee28d2587c48b1681164e42a85cd0792171c2d2859310fe169458e8b0f196f173400982710222122c04e853b197203c465b4b1d8a822c7469ec8911012208c0fb82a919e3097451a4b1d84d2173400981110916027404f853700de136c0344593802609b41618593135221fc587cb0f1c622242587c891107a20244d9c35f03b926a6088848b013a32e4078833492b30d7c2e481f30e7e1ebc3cd895919e211722e4c35f045608a402281331351164e13684a90b92164c228844f192e146608f80088953099428c82031df61ad462f855f0061037645784a91162037474140b996862c7426e84b71dce02e4076899283bb0034173825703b925f674188b0927b237446d87378e2221ca06ec0dd0952390a333c86b0ad31c4445845058e2221c218cc35f1c79083e736887f115e22ac44888a71a460d7c2bf87810ccd037625485c70b9a169471680dd02aa388445888a910fe22bc4558891114e348c2fb835f0cce35243d787cb0f7624f42bf8a17078209a40a7824904861acc18e4155889213544be847d158a394c23540dd89521734716851d161e171c2d2849105ba1cdc7108569004a0fec18c8d3d0c6222c442a88a910fe22bc4558891114e17dc1af86671a921ebc3be87fb0f761bfc0aa8a170a0a053c06e89b31046164c4b0820f00e915a67108e2d14f222a443f88af115622444538d230bee0d7c2b487af0f7637642bf47378b8e173426a897d1e6203b439b4d3d8952171c2e685a5063210bc5fb8e211c5a21fc45788ab1122229c2fb835f1a921f2c45488ab0bee348c2c683811a7a1062691cd9311613006444863d111d2afe71a88d48ebf009400c84d707962892254c5c70b4a1c1c69087030c621954254875f089200a418682ff01da386c25d83c1180221544578abf0afd30064618d2311b52afe3de87c50f921ddc7b3893d1e851d7e25487030b8e17342d28f451d2a1d7c55f44a98e0619e401d84a90e0634843838d531e8a171c33f86550b9a16947a9830f097a039c29d8473157f386c318887f115e2244453857f18020d7c55f87bc988f112426f83128c43188427186f0895312a433f8c4689533d6c384431d89660c7425d4185921a12a430a81849edb21a440e8a3f10053dae20883dc9ed321dc54888489ecf235c43a8a91108d2976003855514b93d9626c87031eba3d9c2288a1f0e0e32247b28d129ecf13641894f65882212da7b1c8a7115a32bc7b0c8a90c6622b271fc0251c7d0f4e012800507a602e425d4f5f908220ec40c8a0d0ffd3d7601280230cd13d6e26a8f309eb31d945d14f578c1e175c26d8f569c8b12ec0c28e449eaf02ac25b4f558d6215dc1144f3d82860022583c549160d1f9e1eb87e69e231c1c6b5c1d91bcd351600c83f7144934de1848009075f114478841918aa60eba0c5c5530c8e18146b58f3d0bd2062c6a2819b1a6e0642623c4d512fa311c29c8e5381c6394a7a9c67f0caa14e4073830e9ea30fa425d47938db61e4a798c9f9188e03b47294eb187ae3cc265ec1fd055232f239bc7371d613d3e56083ae9e471b947914f4d860a36f21bec4a706f93d2e38186790de13d166908f449e9307f413e4f4786161c127a2c7030e0e19546f34f4390e22a444214f418a12136c08785389e7f0c1c4d680089e7b26e428884369ad7006400d8d6a80c7157c1ec80629e7717a4358829c9497005c5254d6b9ad60072321c44f0c8535ae1e88d6a9e73137c22486f50de20af460f83f507d634c4623400180020e1a79bc8f909ca3cd648586f49e67061c5f34b378dc22cda6b1cd6319413cc63f38db8918f1c344634f2f831e04c2796c0cd019e08aa795c4d7086214ca794c89d0e1a227a5d7c691175e17aa6a6c21105351a0e3418d4d13012de607a8b789e4f07d436e8541027a09445ae84570f793c960e882969e4707dc39f4ac38566367c11c8ac29e430f2c79083f89a8707a43258d42944b12cc51284b69e4319e420c4f1f82fe0a526ffc4df13ee2b8c378898114e603246ff8c469e3b187c16486f89e37367c178833688af1ec43b284570fb53c6610986b49e2f11242344f15857e061c72e86b10535362e42a81f710451fc66cf8d8a879310cc3f842e985d20f22678c13319e1392605782391c9235360678538894b084c2528d4d00513c4e05784ba9aaf08146ab801c935b158410889ac9e23084c2524db99b0a36e2787cc1f0ded1fc6304803b1e1d190e2af87f082ab05543218cde9e1f18241e88cf589ae0fe20d1c1a319e93c3607180c5022532ae00d8caa9e1718f443a405980b2311a727c0250a1629ea118c2030b0e08b42aa85571c9d016e02d8230949711240308a4a9d8f212c627891a8f270aa40fb827a85d31e4c174427f8af609fa75ac5f917453a6e6cf8dde9c9323fc25b86b30bba0a6a6efc20b1bbd349e6c289f89a4314444954cdd851e0f4c25d4ccb857e24325f3c2131995292e6c2846e89f3113c25a84b3015e0f3400e44a5816e1f442d382970976361411c80d707d213f2233c2b30c76119a1d9c539076614da11cc4d704710ebe1eb86490bcd0df62d38d8483c700843b081e286d70f4c014433d8036349a084c8c516ba210201fca4b0536) (ReplayFast.packedGroup 6 0x77645788a710aa077445443d389162d420eec3d30d06077471080590aee1b4c4568e75186e1c0c17e8a2708163d122bbc6db0a3a0164456870d0bf622c461b870305fa3d14208840b1e822f4425e896310462244154857713cd26ce513842b005124b613286cc8d07077474043bd80b21b2a0eec3d3125a093444881dd04d234cc13688a7150622a442a82818a8221fc341882283bb215445488a700b21b2c2a0892d03ba099476283d31122147458e89e683bb215445488a71c420f4c496889100b215044d9886b054607741378281163a21fa0eec83d10d601644048ce110fe11e41af85a91db207744584281886a271c299809518420ef41a1828099c310d429d853301a2044c0128ce0936738841e9892d11221474245880910d6279c2d48ed9136622c276cc83d05be16a412689b90e0618c45664c7184ba31c269ecd3d13cd26ce23989e7136620f2696cc3712bb34846a943d3915e0f4c7a587030c62272479e892d049a09b46968ed912ba1c642fd88c3104e32f4420495d91b220bc42485410d8e2b742d5895d14793d2e79e8e709e8715044534f3d87a61c1c6908d531dfb22bc722c8a511971c7443548c79192231c4654c97840611442278c970a322a526b9c033018e01921e9c3d303e134a62a08b7786be388a4efc8c1112a232c41388c5108216ac793474987ee1d22496c0590d9923ae4e788a68e930fbc34a4683855228d21e9c49113be22921d9c749012d016602c87e900b20ecc1e985c711d6136434148eb8c422e64383870306261bc4227860d131a3dac68980c912591a0e1e985c700b2276478343d380b20ecc5bb83d309b2287c37881b10d0637d41688f65019232421e9cb771a520f4c4758e1b19ef3bf43974c918e061bc42eb84b690c3391435785ec8e5f218446c88d1105e21dc3978f6891d70f4c1d98d2916ee342445688eb19223cf467b8d7310b13cf6461871f10e533de0fb886b0e3e0a8446085f319ed3b9641485f310593a1e4db8f2a87a734a42e783b300b21c1c38189d513da2dfc5c982ff1a2610442058ee5121a1bbc0d58e870d9209c400883b913ca113c1e94e878d9e0cec24681149a532ddc02c83b30e061c1c0ec85cd1372276c49580131e96138c2728d55061e34a407380ed1e5601a479886c91d0d3cc63678097091d3cae00284511ed612ea5bbc059076629646b187030e0e344c2088ee516ee36d4472823104ca3332772c7070de22a8c5e84b7789c6243460f81af0de50ece02c83b316ee136450f86210de218344c68e538192033c53d84b7080a14e25bbc059076627642e38372920b24144114a539732188460f43b380b22ddc52984d9143e1bc434181b11bea2a6416886290192033c25b853907ae0ecc21c4df5943e13645bf897b12620fc47728a2494a7294c2e68e531bea2362529ca5311513b4e38988a49d5312345a04e53914a38f638988b09c472fb422c4df594a617344564a5380b2173c5298a1f09b21a0c3784a5380b2173c4ed8b771be6294c6fa86f49957207c633886694a7276c6f984e5195626045294df5853e32aa6f9c8d510e21c5c4604cab98be22c465588549b270d7c5374cab9b26220c38b886698bf228444a871710d1300e26c8a1f0de2307c1f583f11dca35125e8ce2514492dde02c8a590b9e23941b98487143e3cac60f48e594b227541368b7f058e1d644868db5045306bc20e88e504512966700890d1b51239601a806480b322bc06e8f4300b238f44728c370e0618c416e85a514b208c46208823145a2b3670d857f124e2ee252cc8ad186e1c0c32e81d91e8a39fa516c25104ba1ffa472c8af13923a023eec48b022209c42c8802519711d7e1ca84188e5f26144a845778e5e1f722b9c35f1811158e472863711d10c760128ed284ff0fdc31740598ebe394c13f8573063a15cc729827f00b21d7c06e8d85028a2ddc2b1826d046115ce06e8e530ebe09fc56645638ebe394c13f8d850ac6118c3674563828a37cc20e8586863b3cc438342318e0e1c0c71f8d128257120436740b99bea18cc47140598ebe11241328203025609fc52582311956361400e805908d2121405c82d70452050c62f8009079a3b9a05cc449040609946558d8508d2121402c8a4b003a0c740a1858707d602e218ec20304ca2f42118c5770ae608c2095c20304ca1d7c22480dd14b21ad46848625145a00ec525831d0ac604ac092896118063aa4186805f00e90c7610186b507a60d446aa831d1325342638387031a3219746f34bd198be01d4101802305f205946014a5994b2189401d8acd9c6629de22484d508fa11a252cc44909511d7e4578f431ca609fc06e8a5917a229dc61b87031a263d7420584111c7e1d7c7a0826d13360b0c00e8a251eaa05142978acd0b0d2f4652c8f431ca6172c13f85531a1230dc381865f0cba0e5c3218f45061e3d5c5e8858708a23cf2684cf4301ba1c0c32f865d1e8a388a52ccf431ca603741328203139239c44a98ccd1a12244452c4f7588a2113c79e4f439e8622ba7b9c07900853dc6136886a9edf00c45304f5b86be223a729ce53115d3d4e243877e9e8b327c0144f4381ba39da72fc35f1cbd394e71e80dd0b9e121c4cd8e809c7b22bc53bc0dd1de51d16383870302ab0bf417f874481bb22a406e89b911620554457459380be09bc2428a7682ab))) (q (q (ReplayFast.packedGroup 6 0xdcc4db854103e218846f949b78a9214442898d51136d37f64ec8b9314f135464558c89005126de28985110a92150429f89b7114e22ac014860d0cbe398438249b79ce2144c2888d510a92150429f89b695271a4c549868c9aa314fc3108a790c8e2b8c3038d510e0926de01488af115626dc438871d118126de6fe8de884b702e412d8e21136e39364588db393be22924dbce21136e09c477a89d90d9a36cc3674d158e3222ba644c2fd1a2926de2898511042e3bd45bf8b1b005227545c989d905fa1c140e6833712f60b24118814d07d6271425c89b7191139264578e418e3222b2714c271189712346254e2193b6384c23f4e158e1e22ba709c5110a2638160148df585fa37a24c2c71f115925764a889851521096e7838855090622447228217115e18846fa80b903ee2244288851310d600a440482a11bd2096c50382dd061625726fec6051cc137d66f7886b114e2c7643f82a1163918862e386210d9537be2e6886099f70014003821489131b0467d41078912041c29b44d18d820144268845a83171b040c540bd800602f26bbc0f51aed1bbe3778ab69bd7185478a48fb8b5e23ea6a2c55f1a892d6e6fe8b5a9b87380454d8da89abf195c38185090ab2143438280f5133e168c01481d10bde39841f58d5e88af1afc22b418b8d8e3c9a0a0c141031536563618ec6894b02dc25246eb8d6e1baa2bfce1b0afd360600b8e48817b365405e475784ba1d5a5f5c47d17d532de65b83d2807f081401f44678422119a5f9c4d717e535e62ae8e409aef008c6f746ef8dde370a2c6c6bd0b19358e00d8d8093f71afc4fd43838b620e0a5edc20517b5281e3608a0695c30bc45704a3d8d8e28f2266c6bd0999059e00d816691f71b1c47d4d6181ea39326a2c6af1c29070622781c098e311e46384d2d8a923812684c6c71ac133de0038d78843f1b0410f4cd18cbe3cfa653c50f193d324675c87d08947128c6684a918d8e2a42645c4411bd5288e2ae8a22983b11246bb4c1589be3c5a4e2c6af1db9098613089c497831bec7144b9788260e4a584c2891dbd245e1a28c8a846306c465341918c1a2e5a0acc64102b2391a0a0c605032102e602c8141122e02e41188b9309b2300c50f86f1153223e406480cf0d9612dc29c848707ae10e2118c231028202e45c9891706e52c16357844f12952bd63608b36959735cc25a49ed87d618a205cc231122e050402c86e5017225b41b946e589b2300c50f86f1036237d454c8e5305a102e61188917028202e44ec83728173245c118805901721fd437240b98282245c11889ed11ca22a442a80b915ea21aa05ccf09115a02e434149ed8462245c372c8b10dca277e38988ac922f08c40a089df15c6136448b49df8282276c52c89df09b2287c3788a991302033c0648539085e29ea310cb990c2e18843788555121a06b40d48a871c261a524efc2310282245e4ed848290c3123436546e5960a39b44ef88c28bbf1a5456784368b332c24458448390d622c41a8c717114908c60a080590d9a0d442418d6304da09941184483890634240a0848313920d447b28f068907050402c83510e061c1c0ec8e1b09062e4c18780ed1922138c272890d09b2128c55088f9034a21842ef8c1d19ed120e0a080590d960d4436687070e063d941188d131eba27644ea827113da0c7c20584111a8a004424786f507763a1c2418917089e12ea1a8c7071a4235540a089db14b226e402c86cb0d9a1c0c38381d905ba1ba4541830f01da0d44357843f0c42166442a8e1b160a2244411886b14f20a8445588091e461d8c5034599960a093424688910b32217442d881b106a030c1af88508c43188430b8c1c8b332244435882314f22a0c70d82a10aee1b943568777177115de4678a3511110d4669089b9062612ec2bb84e309ca3a1c1ee8981000e0d442cc4155912a1c3c450414180b205044b1814100b225b4755814102aa22bc02c83d315062b2c4488855115a20f441188090552013c129821b0ec61e5473a8c3705ba2ee2565c05907a62a0c696889110aa20f441188b110120b9c154804f04a6086c4aec7630f2a2ee20eec3d30aa618145af81910b02121c21a8c151ba5055645781dd1c6607740a080590e0e1c0c36682dd02aa09343188683915222b42d78acc83bb05044be895d0e0d050645781dd02822b2c3414b5183fa20f2565cacb0ccd2c062458b009597016461b8703125a07645658169061d1a0e3418e80959701643658487186e1c0c0ec8231061e154c7ab85810b062b2c5a846838d0605025afc5530c0a25362c0858315962f02341c66700b230dc36586cd1a42122c6aa8272828322bc45481f100b225340a086cb166a123a0a0c1411ce201643fa86828283215470d88910d7225340ee8e711d8a1b6c541805913721c0c32a86530e0e0c3c07685770d5e10fc228844f16be00244a5814103da1a542f8861914f612f437687f30ee61d442a48f6699c3050c4a54c219daa2d4664285ec960309bc368494d929a07c252ec549115525364a68e70938f38fc385494d80b21b2c24686838e0e1c0c3298d550e0e077402c86cd0e061954187827302d31c1c02c86cd0e06194c32a89b902d21a0c35786b308a2113c0048143129a3964098468381da2c0425a84bb07d20f742aa86b5044216122bbc4b509760fa41ee8f2b14b9) (ReplayFast.packedGroup 6 0xa40cd85f1184624e427c8d9f052a0844004836b1d1a208c1c0889108ae38b40c588a7115222ac31e858c8317221c41c88890316221227cc01b09ae18620cdc42f033600ec11c84f90a720e540878f210039190e65b850b11c90f261e487f10d621acc69c88e914b200a2316c20b04d22c3c4ca824318d63472039c26700ce32941e9896d1a720ebc0398077156200a421786930d1607ac11c862d0c3313e41e58f0880e734e452c8029085e3604345406784ce2ea42e383d316be019c2198d9f0c321a3403981eb0fca051c10882948c3310cc6cf861b0c4e1a1c11c810f015e320406c40738b8e2a1c762858280cf1a4c34581eb0c32189c11c8d9f021e02bc06c85390a7a0cd4727806700e632542838a128a4f1a4c1bfc5270d9504be0c683c906fe04bc79d80b70c850dfe3048ac106fe02bc70486429e4b31ac14e4f2390e6207443a818b106d3c5e3d98319114d3c5629686ca8c8726b432180089e270c643d787bb0afd24e63d48939000e00a4784c3951d1936066c08ac09def14941338ca51c853b960128a590cdd3b7e11c84f89dbb10cc2968e4e9db3072c3494ecb800e2d820e0cc9903813b161a483768a4b099c0f281dd0c42208c107826703ba18844ec8e7883cb099c76285070a1634f4765852509ae08e401481e51e353b2e69e8d0d1cf12396138811111c93b1e066833a935309c44d44529974e0bbc13485290672332c0e480289137173c36545778d4a1b7444d857710593b161338aaf1cf112260fa84889d730bcc17880289d5f08e447f4eab8b0a06bc2c04e87955e399a52cce75016a0ebc52c4e75804600946274aaf89b2287c6298d0d058224241f889310a7214cc77b848b02250bde0f482f7155d396600c80170c5d331e2d5818a9427084c05b8029008638840698cc688af39b442688d51426094409e81f508ae1ef2315c3f70c55394e0128023016a002416a819307d23bfa71ac85910de2a444204e219e4a0a6a5ddc6950d1607340f64109918616c40844a17913e234c446835f1c5d21f61088bba8f031e0450b44779c4221f423b88049c4311d423d880692c325844cf89929c3303540354d2f897634bc25a4e13918a1c7c46f4dfd9dca20ba5f6c843108e17cc42449db81a601aa49ec1ad029914160d882da84ff06c413f42e19e6e314a133c2e1127a229413385a91bb23922133c8a5127a22c413389db1c29099e5f688a7116222a4448893d05c222b475789e1172627542828d0d1156208c48681ab04ce062c41e4bed914a22c449e89d91c2928365f68a0c9bb30bd46cac6ef1a19244e1eb89129a8709c42474bcf84e22f3a69bccb9005108061008726926f068c0a481ad17cd09fe317827f126d319601485130e0d3186630892f0a22345a630cb2118c231940144cd18b4e064a665c20b048532e628983090e0d24f649e8f06930b26144524c538de2332c3794b219642084c05b8c5298cb02d416c80230a2634dc627c3d905a92c8632f818d19a2157c540c3d90bdd296616c8008927b0b8449e8a399946138c272890913021bca157c213055e169c68f8042936f082c68e824a927b24f40f8491f8abe247a49ec5a905c123a61eb8f131e9d129601180b5096a12ec1f48adb067a13f414d80d5094a23a41ee8007032523a61ec818f001116a65468d211a8e2a3470c8706841f02e4284820f0a0a39e21dfcf291141083e45480b90a16141c10782c384da2e9c1018dd9048614a46328028841f02e428383bf0a0a1424136850b114e00a443f85a9041e07a43258d4306760b0c1e48ab891cb122c65c43bf8b9a121c21a86d319520efa3f5c4870fd5188641180b90a12188452c8d3c8c4302e42848e4286831b6c37088e885c3077417088230682141423f45638f3e116a1a0c50506823bd2282c9d911c912463f987bf0afd0d0670980b885d307cc5908a8285031444289828085c307747838efd14b2208a140c02904b70c2c6f441dd8172096c0ee85090a0e142c27f82e1115237f435486a30a82152445882811cf2085c17442819c5a085c24382810682172c5d386d3049a3acc62785630dfe28e46ca434191a61c3446842e18a120b8426c8d3d0c422b8c53c42e18a1224f428482170a8215241708e6705d3229c2e38b5f11550b8628485070a16399c2a4854105c20ba41a086051d9623821a0c9b700510ba62a0850511a50b8601488d511c618144db41dd9152215405c825b0a1238b427f849103ee077426c86f10dea17c417089d91726276c4bd8a811cd20f841f888911c4222c443f88ad114e278469188ab14160d7c2c687af18120d041c289710f8e1bfc1748f629c43121c29e8d49865a1b3a170c2e11a7b22c44c3c8ad0e2a21aa170c4d90dea085c37881b105a2033c2f88e2d0c42181c5408e691122261c458886b10fe229c69182e106be16a437f8d490ff5261e2438c1283bb02e412d81dd115d0a0604e85cd1be5077628585070a1213fc73b82171c86224404e81dd0b8e173445382171c69077636d82a903ee38b410b8df3050222c440488a71752077441e8d2305ce261c244428183ee147410b8d3d0da609341404df3890e10d44dfc011077d02760888271091638a40098cb9013e0274037802900d207a417b8c80936f173421a89be84b702e412d88a91be637f44db8df31c66276c23f4df3936e)) (q (ReplayFast.packedGroup 6 0x12d41a582390c3205fc7648298865307740c28aaf00ce244431e83b3001213e41a1834b04720b5425d83b71d560614557862500ce16740e6823902fe24447318e9900460ca21dbc17f0046398c0e48b610c4a052c0d9832996121ad20eec06703ba000c00384a50b8a0e4c3138067030a077455783b7065113f61088d9c894b019c0c28aaf03ba0ca427283b785e6399a194ca590c5907764888067076e16f40c28aaf03ba3abc19484a50fa23ccc014823118691296310800907b22b7a1dbc185155e019c48881dd1d5e0edc27283af0c86002430883d90052196c56f43b792220ca673a8d88830b019c0c28a3906521abc2ae855917fe02dc3e883b309760cf401383cb09f90ece05b861b0fa10ca603381850b820edc2528003000e08444af87e5004a193c1e489c30b36057c08f81271b9a004c18b807b0e961a4c194832506421b4c14d83b3091d1f961db81851472019c2e087e49273006456c47e589ca0bcc0f844a580ce06142e08911094a193c22b859b09760e4474844a5830a28e41db80670b8213941798303016a129425d821300120d2c67b418580ce061401387e50d5e156c2ae8559001202dc3e884bb07d224e419e84fd89fa064c06b8be6927306143f286af00ce15742ad8009016e12ec3e883e90ab2009c4848be70f52314a492c66511552406138899691e70f5c47948ff8422367403347e58fca38ca479c65912891f963f282110d6a23cc68684ab11d123ce1db87e500ce084435a8185004e009418b840d11e60a1425586f491e723a425b440d8822103451148e98422138c4868909102f060c14d47e5876e061448884070d6a3374004461b9ea228720c2c1851c65129673184a489cb14644cf89490b390616033861b076e019c20384e5000e08446ce81850a4a1f942e283931dae168c05a8127053624242718931096d1f961db806709ca08446ce81850a4a16744cf82f306e514960ec866a874318d4456418584220e840c2818f0dee240414d44e5880e243c20386b51d1e0a3c25a84bb09ca1494004834b0c3207640ea85a28a4b1494004440788a23c621dbc7e514720ebc03385c117fe0edc32783c90b360e4420380090c7607c4349832b0d991fc61af887e876f28e41d780670b820edc3f8821112be00a405a829712da1b34138832d1add1fc651c83af00ce17043f88009089e13e419e8e530a3200a41c681e90ca22a4a1dbca39075e019c2e083b7000e08444af85d50052191405a85a7052e0a7409081270b3e0e4c40b801901ae29ea40bc2db19b6205c13780771249205e6258a94876f28e41d780670b821fc4004844f09f20edc1a582d509761944057859d09fa07241fb83ef0d1d13e625984b5016a13e428c47f1875e190c5608009015e24444bf43b794720cf403385c10b3e166c00486511876113c0c980b51cc62b6c14c438f871e0eda3f5c39111e51f961b98d951c651e061e4863b1b3e0fe420584070b351a8e244880c8d0f20a40fa88428cdf22844478833102e31c446a45778d4615da321ca59186a00a231ec59f0b36075c335462d8c4226b2313ced70c43196c014461b8ab2186c2718a1d17fd186e03387d117fd18663358c488bab16740ae8127164600a22c6c5a31dae049c59145318c2a1bda292c8f9149914662cf8c3b0b3513e61a58008817315441c980b91295115e208840d0b350f262ce84150b3d02e628c859e80cf099c0338509017216a413380670a1202e45578c2b070321ac457836b8e3622b2107c26f12a50796600888683bb006c26b88fe80cf099c03381e503ba1884411826d0fd6083a0f2c26700ce3bdc0f28e290b9a37cc28389f11a650cbe17882f313650c6624383d3137d08ae073853a83b7315476c8316834738845f38d5c833720dc38a884882cf276c710412f842626ba033c2670a4a019c0ee8621104633fc107406784ce149477b8067040a1d2c158826d045604bc1778cff02ce35cc0c5c1a30535059e00989a8825f0ac447b8335022235ca033cef70a4a099c652827500ce0bcc17782f1025e285c0148d39112210bc0b386491b02066c04e416791d622c474f818a825f099c2e38029085e141c04e8073159e186c3138239021e19ea04ec42f0a0e1a4c0f58329047214e2033c52504ce329477b8067004e008c04e8167115e0dac448812f0c62192c47588b10317062c78988a6825f149477b806702ce099c0138023013a32941b58891115e0e5c0f4832f0b4a04bc36b88b11156368418c8381029e05cc0ed4319831622ac45388a90f020c621b5c2690a5226541d78074865f07a455c86931e3614c4365416783d2099c2e389a71e36043c3138abb0d95019e2928267194a3bdc13a80670c620cbc3168a171a723b94014842f0822192436b836b0cf21a0401d8cf51b3e0cdc087801d1156059c0b9889111620e0653c83810f960f242ea416798c6059a1e4c5f7114d0dae2928267194a019c77b832f0c5a34e477280290c921b5c53c8411085e09d450b863100e62b3c2f8836b11560f243e585d502e60a5435984b317e61b2a1e4c89111620e0645389cf1e2e062e0c5881e86d72b0c19686cc865f099c2e38b5f0cde10bc2838073134e2b3c6cf89b10c4d01ce0f582390a720cbc36640678a4a099c6528ef700ce004c03985a50c5a0f2453c86d70c8634e41d780771562) (ReplayFast.packedGroup 6 0x5a202cc3af025e12c4318899911d600a4289870700b20b74366824d159912c638187050a260c3a255c71d118221644fd8826825f0ebc255812f1bfe3bf2257cf0110b912b62bc803a8957112426a8a770a123a92097c3af025e1c141838426825f0ebc09784851ce2129e60b8c14825f07640e9812f08ce0ebc73844678892137c79c86f5182e324c237412f875e04bc213443b875e109e3f48e70879714444d043b7993a0de61bc8028875f0f2c1db83af1de9101e2e58964879737645b643b789aa11f42848c3718862f721d9c36d16c10ebe1bc8d211c090dee17d8269165d0de62898c9e86ef0e4c28c414792962d840a3801b06ed0cf622b834b0a31076e0218cb903b50ca6709887485e3001c01483930cc62c5a0edc04303b614440338029055f198c54541db80ce010c0c481a3934200a20c4c3071ab105861f7843a827f19841c8859a816f2684497404380ce01cc09f855b0aba156402180b501ea060a021c067008617040c4896d02c206240218a3900ce170409f85590aba156c35880730a3639ac0048409082e02dc648814b067a07b462882310d1d05860c480670086170409f855b00e6141c6348d39072619440b085a08313019c02185c1027e1574039818903461b3436582710a3639ac24781631b0d068e0c4806705e204fa0c4c0670086170403981a3031234e20d1c06700e6010c2e0837f0a0e076c0d18029025e071c4f141a380ce2ffc09f404380ce010c157813f0ab215742ad80731cd6002471989d5056e1ea45f3416782c61682021c2af00ce04fc2a8855d0d621abc03985070a52068c2e2801311ca01e45ff80b7126e00a4021874b02cd0abe157837285e32ffc05b85590aba1ac40398e6b062e052a157c0730a0e019c09f86b117fe02dc0148e211cce1364484827f926233020d1c067027e15642ae855b00e6141c63483930346267c29285a08347068c01485a10012073c09741a39dc6074c0978008827f01cc09f8a390346142c23f41838046060a0f3cd430d99068e0338073027e17040ee809d0a36077471381898ca207a44f18ab90a563c6a0c2c34316c104fe039813f01ea02746ca850b1c6504fe0398067030a04fc227845103120024479851a831312b422786b300ce141c0c48910827f02740c28b9300e6019c09f827f0b7a068c0f388f30051079e0338073013a06145c9813f04fe16f40d18029172616f40d181e713d109fe0ee851a827f019c5c98507027e16f40d18028827f141c272862d0a0e04fc7134185813a01cc0338e791b2a343417782f1094e00a477188e90826312204ec07300ce02742e08a3903ba06144af82af005106160338073013a17040ee8a39030a09fc157c50b03e109fe272813f00510616033809d1222398c51c807304fe008c28580b5030a0024157834b17660cf456d819318650abe0338073013a09fc0118d770b82058c2cf427f8b820774014851b0ca202bc29341dd8826105c2cd409d80e6019c04e840703ba001c1088d9d095a062401180f505b219ac2ea8c2d0b190776203890f1cce027403981dd0a160dca11cc8e711aa16cc44741dd80e6101c35a80090a36136450f890916120f3425c41898052062414e84e503b2171473241a3986a196c0c685ef095e0f6413f81a28367073c0e985a2830b03cc07a82ae8307241c0a5ccd1053904fe32d818d0bde04bc5db40af839a07242ce409d80e6019c01389e9013a1ad47478cf8813b009c01286b3122212b40af8cd280e7019c0c28aaf00e61abc2ad855d0ab204fc2e080af013a0ecc004409d8012193c04e83ae815f156435780af0b82009c327842f1ba904fe0c2806700e615642a8855d0ab61ac435783b7015e2abc0338025001202dc1d787d1126e0bbc26d89e50e96184400987dd00d63dca057c3b317fd01ce0c28067029602bc2e0864f085e115c349868b035608e429c8533096e122c0398f0c815f019c0c2814b03ba00945578329000e186421f83b7015e16f42e283790c4a004c0c182ef11ca06cc1e5837b0e96048409f8d5686f722bc456870d0cdd06ce10884d7047212ac6cf8816830706cc1e58d9f030506ce2ba8238815f0844003806707921b34365811f024e121c582837b0c4a109c18f832503660a6c11c80af07960072213c3c9023e115c23382390f010f2e1e584268307084414a8297030602bc25884270039186647f83288c2310ac1c744f987a6121c6e9432980ce052c488818503ba2abc19485bd0c4a00ec3f58ecc894b2e24458432980ce052c48880270792079e747816283bb23cc1eb86590fce244411c84b282970614033814b0b8207740f380070422257c01480b50d9a1b2c243848b1dba0e4c2cf8a21024e0a6c14e831f01ce09cc29c84d71959079e0338185029607742e089110766002427c8edf09ae0ca46cf81eb03ce00a417989cd1561079e2e081e71e2a278a194c185155e390a0eec5c10c8a2dac0bf8edf065105fe0c3860b0bd1052e0c2806703ba052c00383b7094a16f42e283930c2200a431c8ae1127a05fa308c211000e000c01182f30cd61632252c63d06531b2c243839282ff084408f81210b46149414a414b9222061455781dd00ce0ca42de86251cc60ecc0a58009076e3b7c00d8bc5056600a405a8e9b02fd0ede743818482ff0ecc00485bd1cc6052c55786250976))))) (q (q (q (ReplayFast.packedGroup 6 0x17044b1848283ab229c35e88908393123c36540739b8601ca04ec8a7107a21fc5c186bd0b6e397a039c5c1125a01cc003855b013a1704326859d02c60754315837f0e11059e4588059086501ce2e08221125a258c365848702ce01cc0e4864d1b8602720e4c59b0b4215740b18cd9039206bc346416787263734013841a80e71704496896300e6370c1138e430b8219345468166844f17044968dc312c6027432687030e0a168428781d5061d02762e089631c8501ce2e08b6b0d9a0934365847d125a2c044b18003040e157403b859b0b3e19343278c3b029e027411383a50a1601cc188862d045e0a7c2df84250a5e02843218599971e16647684643954e190c41b884d0e22212a321c6d70c7a1dc43bd8f490c862192297c50b096e14bc07b4643909e1c44431463d964a2152316cd7300ca033407b43a58b821b2c23e8003040e0e922bac4c71145114e62d845d111a0d7c46944339bf2224216bc35f1411089e113822f059a307c2198bba844f089c03280d50df1027632685c10d9611f411089631b861574103800318463bb40d882d7013a0e962298d9c844317042a88221000e050c36583a5090e11f44a543a58b82258c1d285750c9a08840a18b730c2e07c21d2c5510b8208840a1858512be001c4b186cb074a37341c9841b8c9e3752110c62d0aa2170449686cd08360d0c1a689dd04421ad231cc879098e21a2316c5510b8224b4365841b0c72120424383a5169218b231ccdcd072618ac0b183c88c5b17042a8892d08361b2c3fa8963091e0ea43158163138207c2315c0af13c5106e2a8841b0ae9189e2d38d1f052d037627480dc8c43210438b88368c371b7436f88b8889b084440b412f890a1134097421d8dea185454d407f83ea1ebc3dc87950e6a1db4674816d00fe087230ccabd117a232425f889e88ef11dc44184791019184637986f1057e2a6a307c04514c1115e35e8958884b115c1ee438b81e6145a1a9c6b10d660d4a1b1c36300520e2c21245178a2e016428d45d587ee13da212c425077516ee002807a8af31bc41f8853c8897102c20b853a813f112c5e3406180c209bc2428d83013d14ae12a8157126628f2284c441117d0f2e16386f2876f1bcc378805189da307a024c13d14de25e40248051186105162a9860f0b0e05140a18c071ae10de64508f5b11a9016602c83b70a12019c52f88ad06f239fc2954379876e142402c8067079617541bc452b876e142402c806703b6357c37288ae8a27182c572868c884f197c21344b1860a1c1a1dbc059076e12c403383cb0a5512c62898a84876f016403383cb076e016403383cb0b763c1c2e0899d14be19342bc851309621c144cf81cb13c60ea42d045bb80b2076a2d4ce891dd915ee05a8d2e8aeb15442dd859a8a4f38d446145198b023aac31545118aba2982251c92b1bcd098e101807104c510ee44a88f511810ef62de85510a310ece58e8822827f1bd409f86f0841b0014059802882b70c2c0ad820d04950ebe1188d7e871b3d74076870a85e30c1c78f418983122172170c38d06a5098e131824485ab004c04b41b3931a007437b81ad0b05062641582a911b504fe5518be881bb306437a40b3816634ba01dc57b0075016606e848116760162091c95112e6199206ec059075e112429381230ab2195c09f82d50a22144c0c480291d4606cc5a580dd0bd10b5632b85591bee1844251839318f635e40ea8c488313048c09f80590892245432b85590a22144c55582f108de34c401a8bb6827f0164224891510fa2c8410982e10012246462741238a4e01641d784490b5204fc2a885bd0d6a0624091836d05aa184475183770b3e008c67c42d58a22144c1bb412388923aac2c28d850442048c23780350429062622480590aa21ad42de84fd1cc6084c1d98008827f149c02c83af027e186421d852700b211243128189077a286c2ad8cf70d69062621d8625027e149c02c83af0a22144c01486630af104fe02c8575133a10ec5e980590892189430d81891436156c09f82d48c3710ec312844900b213f45e985110a263a8c30d8cc10c41189601d8c170c4918866e785188c37137426f8cbf0c4a00ec28c457580b210ec5e985a90d9211841e58cb919823a8c5ff85188877149c02c83af0aea10ec30cc5c10c9a15e221dc57514ee10ea2bcc3cb0e061c14289830f03aa15e4272434b86962be22d4c059142216a2308c661138d175633187028b5315d45ee843a8b1b156c35a45758aea016415789188af316842ad8b968aeb01640c483cb1a6d149e02c85270a261444295c0290616368a294c20d1b39149e02c83cb09b73c4438144d78b2a091a259c54313f512ae635824a884f0c2c38543bd8686286a170c4490a2219741eb8eb10976157c748412f80a611b202cc059025e0b8463042818cba24ba097c12f08fa14241de412f875e04bc21341698d9a1214139414197a603742f5412f8b5201644dc828100b226e428485131332050432387051a4237fc1d784b103a2072c5d785f115820374525886b115e22a4453854110aa12ac65540dd97a615e42f7405980b2144462383af1a4211243818411096613547384059825e01643348d470e0501662d48059090a1b2c6ff812f1a8e037202cc12f00b2379c140870680b304bc69b83af025e12c402c85c70d9a09cc632830f0e02) (q (ReplayFast.packedGroup 6 0x1dbc54d47838222304c6e4476f8592353a0f4c1e90f051b564e48ca71a750af615e880689d713ac2cd45d58dea175437942cf859e269a2c4c2c716620f2c55086150edd07562c481d48453192c1144051994201445ef45898b1224122c3c6d50b0d259e09489a88b13224435c8589115d256e003855719c11f4651e883680b70b1c4b1805b0de516263e882cd1da616223e8c2cd0b1219c445888a5007e256c3e8896318711f4641e88ab024216f43e8885b1ec221ac16e82550d05256e45882cd114a1624338892d0b7a1f4461c492981ea145a2c4c8ad0b120752469c2c71302187c3428ec715ed162675f85891209196e3788b590de5162630b85c712b61622166c65b059a0b3c4c681448017002c1dc414595361bc201fc03f0c1a32844b3895b01ae051232dc6f30dea188c54d405580aa0022325c50d0c95051e2a88b610d9a09cc5be865b028e0e44751485b8e0e267c382484d882e145a2becb0f04ca24b41db8f53199a15f42e748358b8e24b23f6c3430cb51ea62a9860516a51dbe06a826d15ed161e2a9860d12ce1bc406b801d035a161c5e646d58c261bc449883f30f51192e28780288baf0e4c6e689a287930f242cf8b4d1d463b2a2d4c67f0a7a03a429941e78b7a079c4b443118006288464d84150cd50b4e01285a8858b094436a41898c0a2b0430385f105ba192c2ec86490c8a19f42eb8647005203b407382c505a639b40c488d311b6212c18888310ede21e412786d48edf20c442588db11a6039c16e833b049a1b560fa89570ede246a188c4f512d60c4227ac205053506263028e8b0c8e191430386050c96192401482d31cda19e431882dd0312235446e884d0a821b3412684f510ca07f42d589288cf7249c51e44f58c0e181432585d90c8a19e43238649005203b456085d7058a1b3412688dd11aa17c4179829b10f607cc1028e731065062632386450c0e2b0430285d70c96192401482c505a639b407380f501da19e42ec81890cf60c4414d86b3040a12ec36686cb04e6122c242809309ea036233dc0e701ea19f42f882dd05e60cec12687ed150620d433d87f30ece1dcc42d467b8daa17c44e3882905521bb438784bd0cf623024e3c24d0c6217c42d58541138e3c1415487e0938f1ef43e287650eee216e48d8af0906b093442d8835103609c469588010b56255c0ab807e8fdb19f4073896a8e6f07f460d8b248313039c07a867d119a1cdc179833b10ba1fb413686d50be20624376870f097a19ec46147ed849a1fcc3b3826d15ba20aa169c5f10cf20be418182d3139a1fb446e89c711a9273618182f9109e1c4443249c7860617c433c82f905a61fb4496887b18ce20ca3f6c2f91b1d0b4e46988db10c621e44968c6710610b1607380f50cf218c42f882311c4a19ec16282f9060624b416942c59aea0a7c16e8e6d115e0b146c88b270fda0e9437647ed8fda25c437f88b0917f22cc38788be858b0aec162831093871abc2f484110bd927062f485ef07d60f6a4c7c7030e0a2a344c749bf87e611b24d9c30118b126c648484f11945026e242826f00be026a23bc265192e298c0908efb08ee2b2a18ac025004e0c52114c3b70916272438187071ad619742058aa3184e14e411884ed045126be10889a994aa36724d3caa30de5267e20b8f5d0a2d265e3ef88a689c31384033497988fa25e42358b9f00ad0d6e46e887b109a2a44432404d9e5a0452023c6b9088211e462d845906b601340238c5c92ff063c6a6454b8a962d8a2cec55d02ba2c642ce497989ce37424b9ca9b0a66328437883f10c5125964f28523077106be014816313d105260d781488a0323544608501116908a655182290c5102ae05584b892bf367c179833692b3013c23c813d04a207d451f89731701254e35e8d28926f122c4ce49338ab22fea48cc6e10dce22c402c88a2921f202443f889118e2229a0f7c1a103dd23fe5a888548c87190c29948f58dc21b9c43d805910d923ce27486f491d3329c64488c98052143468b489f8fa2258a446c13d0d7e13a43478469008a0d545fa48178c22263427782c10de920364c88f6c8fd71bc42f485eb09da157c1ed47e59c7e1c1420b87068b53009c18b42bd86be2012090c2bd0dea16a409080590fbb137c02145a9857a1bcc37a83f7007e08140018143154200745ed80331ac5050e00b80d518f1048615e86f30dea0fdc01f820518fa069c54e801d0b5203540908c78807f081415e86f30dea259c4c6862301963a240a1803e8fa309b41e582c713361d643ee87d113ae121c2e747dd858e0f2c1368db500b726342be805a8fa31f4419a870701a22c6a3e8c2ff05fa31fc19d81ab03dd1ea630685531785087610e86108f1f23e437b4781897e11044bb421d921608723a5c1f71b49189650286248df304f45b246d785f609222c4c5890d9a0894379468f89d211aa21bca93086e3752345caa30ba9196e2a88b4b09d713ac2cf464f8a6614ec321c0d1022518fe1e2863f0ba5161e11880d70abe161c1f983451e06007201dc03b14ed18b623e8be4886f10dc00d81ec8c33005c27d45bf95fa2ba2297c265142111de10182651cd62a5c66d899302be3dbc0028afa8837156c1a1878e874b22945d688ae845f12f402c8da90c31089e44a843b08ee11620c5c20519460af437989811d12032c0c5422180e6) (ReplayFast.packedGroup 6 0x36a4366812913021bd416586cb038212341398c7504ce0934651861f0be206b4458805904b607b417088a7040e200c437881d10d2213c43681f7027a1e02103c20710a610b442e4207840e106c415420783ee319c09e88c3116e20443c088988383099c36586cd0252260405786f5059636a465186070be206b40e08207091609ac0b383bb10662354471886510f612cc44743bb950607540d680590fca0eac17181430c62193453c8e1b11d60dfe39487c10afd081e0d6827302ce123c3378a4f025a096c6f341c18d9a093405786f5053e36a40948607035a099c2bb86fb03aa1b2c4c080c90596328c30e85f10382122c13588a715062a9c1dd820706fe1cfc40f88511c62219a103c43f040e10ca1ddc54310ea1c5c462437f8df62a9c0ea88910b6e15ca0e0c6cd015e1bd414f8da90252181c0d6826713020b2c65185f111560704453824d10fe10cc6c583ba8383099c365848f015e36a4366812913021bd416582731946181c3728067038234e41bf81cb13c50eee2a18325104628d44fd8852864b200c40e8c7110d1070659a82670252260405786f50192328c30e86070dca142c0338d3906fe141c0e0862b0972156c1ee42678d9604a44c080af0dea0b2c6d48ca30c0e17c40d684811046229c42a8b8310d627ec43f42218ece1afc09e8a71182216dc428420784ce12e425a840f07ba156c53e41e5914e1afc411412d9bd204963258706815f04a430f812d0cfa02bc38286cd064a072c0f640af835a04a4303861f153a02bc1ef81251162208c44888a7115220f466388aa815f06b409486070c3e27ac4868a9d086604b44c080cb097a28444ce8221049a07940f681cb038e02bc64786af0d62156c5fe8a2f1b16081a0f2c43304d20c941388aa71b2a2a0c1d581e485ab2e7441441e583aa208c44888a510122e0c50641438e0a03d4381412d824a1b340d681290c0e187c4f5814303ca0eec0968def05aa0b8e01485170caa1c0a16ac61f153a1bec0b3860713020344065890d13d608c425e85f105aa09cc4d2830d0e0e1c1427f863105c6229c20d8853085b106c40d885910ae20044ab87b51915106e4118c6710d50b8e53c88b711ae21742578a010ec50b5617f8336825b07941dd8143024a1b2c36681290c3e2a740d6860713d608c44c085f1091e09c41358a930caa00a441e8e1b035a2a74411890d05aa04b444c82c5112d04b637d8167025a1c1c18482e2825b03d409682e287772b4449542e39c360eac04e885485ab0b746f4886b05be2154096c0cb191e0a5c096819283cb04a430381ad0286049436584730d9a187c54e890d13d612f41ef8e6d05aa23ac0e4827108662c9c458882318be186c41e81f5114e07941718f2283cb29e40ea8d3f114e388c1af81e485ab39b430381ad14f21b2c366861f153a07544c080d1121a27ac11884bd0c3a12342198b271162004413982d50c360cdc78d895f05ba00a421686930c62105469f83bb03e6330c66789e487bf04a430381ad0c3e27ac4b684828753231445988830fc62252113c66f0c3623ac53c81d50fb61f643fc8733044e084c55f85010dfd084e0ea8729123a15ac1098cf2828704a4303861f02862cd44b681ad0d962a744f5848f05c2120a1c8c86503ee20ca170c25b0c9a297c4e58029042b03d43824207914e229444888231a2220220a1c1250d9a1b2c094898101a2032c30f8a9d121a06b430389eb0462050c1398207066d084e10a882d104a084c40f4215827a25dc4058813100a084e2a185b71815081e24782070d260ea458885a10aba37c2103c43305ba18c43268941164e2a9c1798a83075622c40ea8b831a7d050e36586cd03aa2df40468433040e1ac435981f3028613f410984eb00120e4454986310c9a25045938aa70a2a03dc16e88b11706186c69f4207840e001c2ad86b5069a13aa103c5d7040e1abc2ae8a2f0011081e35a8a5509d5050e3588cfb0bae2d342cd81d719f1049636586cd049a04a430f8a9d121a06b430389eb0462260430e896304ca04843fa81430df61f940b3848f024a0f7c35886b3040e0824004821508360b8210ac3ab14f208521d5cdaf10be1b9c45c42159c3607cc0ea8214828708847348a7902850d6e28488a0828739b40ea8433116204940f986ad0eee21ac38b8526824b3a240a1812519f90cae173885485ab29e40ea8e6915061d443ec873f0d5a1fec39987630eee0b547148599095e0d6c29386ff0e2e3c2a16ace691ebe215445488ab11620b9c72b423b85aa123a10ac6ad041b1ddc77041a9950612bc48d8819108604f435f821882530eac37886f301ae1b34365832b049a007460f897b121206a434a868d159e14b431885df091a12041d4865b04ce2dac328859f041a04a435a8911144209ca094c23b02520852106c14f00b239a45df8451041a166455384ff11621bfc3fd87730c7a18821d5c6f10de6035c35786cb0656007460f81a90d2a1a34567852d0bbe120466283a90cb6099c5b589410ca22ffc5da820c86571b3400d874907de0cac5dd41ad8b8e185c0d686cd0de21bcc06b81a9065600741f78bba835b185c2e386950d961bc4379852d0e92035c2ef801d075606b4543417b827604dc0bd499f903e282c410496b8b2200640688d4a85ef008c17b404d81ca013236ac25b0da9241642687048edf))) (q (q (ReplayFast.packedGroup 6 0x220a085c1ad015e173400a820703161154337808707760b5436f8e1f0b8239b40ea87d91c461ccc21d810b0555081e0578049035a09b410341e9897e22920efc8cd07be221a043c04904d202bc04586f30de21314043410b88aa0d7c15e88811916207a045c61d0d0a25ec3d640878776115402481df04d22e9c0c580af0b9a145424782130216021c045807104c207a40148249045e1874342897b06750926024826903d202bc2e0818b1c5a2e9c239845503aa00541dd85cd035a365419a833912f61a2434289310de2370420c84bd14f20eac1ca800702ca0ba445387f11c45042e109804904d211541dd80af0b82042c378865b045e0fbc3eb8b2e821701245d380af0b9a11542478981021602bc342804904d211542e680131e6229cc19d422f809211541dd86f30de2196c1908a7e842701245d380af0b9a115424783bb03162c9c2e08e2d08e609a40ea8015002606b431886790d020f2c55b86f30de212f411782130c9229e41d588b104922cbc16e83230dfe3cc43fd80450ac5092622a81d501160ce416e8d8b1a7d08be0ec81d703d2022c1244213805201c417c8b2e8317012405785c11bea062c4e484230daa0dec329838a8317012405781ad031609c40e0820791a60f2a0e0c015107a089c411418b815e01246ec83bb1bea062c01486530e0a115452781df1256103c1ce83ab096a10242e08e1b002a17342d2848f0d9e266c126831f1c6e2a0c15586f50be212f410983a8831702bc2e08e1b0092376422a81d5002a0eec2e681ad02860bfc65386790d02191c3838e95096a0f2c37883ab01d22a0c25e82ab067220f4711824d04e2070410382bc809311540ea8015077602bc2e081ad06a2110c131818b0766386c3f280491b8608bc70f84b505c6229c0a1835f0c8e0eac25743b386a2096c1d984a30e0d0ece1a8825b04c6115400a80af0b9a06b4325848f0efe04a20c5c26308aa005405785cd035a062c094426386a206b4131818b07ba0122131c35108aa02bc2e681ad04c6012458784b5114e0ecc42a44cd8de62a6432d44b5877602bc2e081ad0a7e29e457186070c8e179c1f4865a84c7110c1a8845503aa00541dd80af0b9a17040d6820f045e098c74a8e1b0fca0b8c0a1864714f20eac453835f095f23fc7114443815e173443f43e185be1cda131ce011b5209bc10783bb0406096c6dd81ed0cb60fbc348865305c635ac13143dd896209ac1058305048a03cc6de4351815e173443f83dd116221ac6e1835087bf20ac638881087bb0eec45188b1015e170400a85cd035a0f746528ca3097a229c22a8e9503aa0d7c22c87a1123a22a43c2882287bb1b7c05785c11c5a005419fc1ad085900561dd801508650bae45b84411131077e00d801709ee3c7200ac9891b4e0bac5a182670d4e0eec05785cd0b8216940d6833f08e611f443588a7114621fc45488551012208c4528259001a04f44a880ff0ed21dac48e87310e9e15bc7058d0701060d740a981df0096005219fc2eb1686099c05785cd0b8216940d686cf049a1aac353843f10d6229c43f88a910aa2024411888d027a25444528b650ed211ec07f874d123a274c522856e85d7262413380af0b9a17042d281ad10d6229c43f883d1152215454880c31b4e208a113c0af0b820bac73681f505561afc02483bb0b4a06b41138b3904ce0f7c3b887bd167a32cc458880906570b9c1298bb8844f02bc2e081f505d60124736822706560cfc1ee432b865622c2113c3bb015e17342e081ad194a343455b86ef097a17c4303868505ba2b541268271044d0cfe15586bf009202bc2e685c10ee21ec43ce833f194a343455b8e95112212f42f8845912ae0d7c443433f85561afc05787710eca1e742e082eb1cda07d402483bb0b9a06b41ef85fd16622b4c74a8891114a12f414f885508861344266845911622cdc128833f17450bae0fa82ab0d7e01241dd80af0b8206b44c48dd91c3610cc175877107be17f4303864713722b4c38281430a2e103c1648d6887bf29e41d587da85d7012405785c11bb20bac16e83dd84a22ee21cec6071ad10bae1dd8989086602bc2e681ad0e0e1c1409684170a2e1a04074833904e2243a155c1ad114d030e35f87750f821cc43b887b10a82055c684813d1c160e745d54049835a229c0248267015e170442a882310d620f44ae88a88093224405785cd10fe06b445382eb194612f405785cd194a3a5413a83bb08660754374835f1bf61e843d2891d0eda20f402480c3104501260ea80af06be0eec2e085a5105621cc0fa8b71055609542f8804907c2196a175c3bb015e17042e685a5035a12d442a84331c360f7417588810dce0f7a1eec8930dce0f72175c8a705d615041d9c3b310d50bae1af8a83105622dc4228873095e3b6c373825505421d8c51a8cb50ef214fc53c85f104f6191c17544b5877610cc05785c11c3606b42598b29085912ce41988d510ca21ec46e8b330e9510b64538855104621ac3a588a887bf221440f885110ce1d2c44343dd912e214c44c88210e9621a21ddc0af0b8237fc03342e1903220ec3ff8c7110710b560e0883e84cf26c44fb401596ce0052103c207104e0b5440f84bf16ed081e4ac813d0f02220a0e0c8b5110220944058959112504a64878822815f04a44c080af0dea0b2c0e08c75040e1bec2414207815e) (ReplayFast.packedGroup 6 0x25e06a809681370d0457f886280f70b6449d894480c314dc29e850d0871017e02f826f090a004c0308a4901360394097807b0b2608241ba8c25137a08b2097c09b04de121452480e5025e01ea11cc1f50a8209442d586f88367340c18287070e0a143c2868c3a835f07d409e8b8c8093156432b8c6d1abe290c0248143060e06bc28b840f1289051e2de8b3512d216f42a88b91090a1fd40a38b55079102e607a84e4816712fc1af85b71405028674588ae80cb112403284bb0f563792037c487133901962288005004a02ca021c23900de019427184d9121a005412c80590086084c4ec89d512f606ac048826904da22b45418aa70171024619d833301ce31fa037c06509c6136448684bd002a096402c8043014201bc11c89d913aa1b3c4bd81ab0676024420e82131d2a36cc45088e311ce059c447839111aa282c0d987b5145508e603284d904b901be03284d900b20054138837280cb005412c806700b2010c032806f091625a436789bb04e204fa037c06f04b20194050825f04d60054033805900861abc359844f08a200240af8247048601c411c840d062a27a45bf8bd084730e4c2928ed680df097c032825900ce01bc35a8203047101be13586b117fe01bc12385950d9908e612f806504d61b3400a825900ce1ad402c80430b7a1bd409f897b059624c453241b391ce075411c81b284bf01645538065014209640218015042609744ec89d50be21bd43ac829f1506215412f80b99da6059c05c425f93a220bc44e888b11a221241af8cb484bb016400a8372836723541bc8e0e8143005412c806700b224041b940658142019412c8067036616f42a88a530d9a2efc13941b3802a0964033805900ca00140508043027e371422886f10dea06c44f68d3114ae14447b888ad032b1c5445840a180ca114400a825900ce016402189d913aa17c455186f50eb20c4c14f897b12620fd41f884b9176629940508d250d6a06cc27f825d154e22c40ca8854836709a426b896c832b14fc10981b312da065212ec38f18e6146a0cac9d1032906ce29f82130b4a16540ca8269048d06560ea883d05ce2aa43be877b0f661fe445386ff0ad604f45cd4065802a09640338059008609745ff806513b22754551875914ca1ad421f81950b8a04a20cac01504b2019c5ff825d00b2010c03289d913aa2a8c53286b5089e002421f86f505921d6449e81d5042625b4366859d154e2a0c12681950262053c42a80b91dde097a05cc8e31066239c52888d480cb09640338bff04ba016402180650b7a02e44c68a6503661bdc2c186b51eea2a6205cc01504b2019c03285bd17fe016402180b903ba1b941b940b984ba0964033806504c2001c13185bd0172005412c806704ba01941308bff0b7a016452986f50d9a032413984b71cd60c42131c0670b7a31cc05c4261922212e40648b9880cb005412c8059008604fc00a806500322a8c787406584ba09640338059008629940328009089e1632032c6f504b20194033825d00b2010c5328d9d1dce001c0ea821304c616942e28261076e300c2f884ff0a0e142c1c9896100523b5c55385991162271431888a702661bfc5c189aa84c309640338059008629946ce82630b8a10fc2ae801103aa084c08d847704ce2a9c2cc8dab1e620934112826084cf01640118e6b1449098e12c806700b2010c5328d9d087e15740ea8213125a1b345538599049a08942ce8dab04c304c40a7825f907a2e0c39b885484bb1bc400a825900ce01641f5825d0b7a18a40d886f484bb09741a58bfd08490976208866b1ed6008c5ff833c84b308bc3f4424f802a22b2124c0591161084e10980591d2e22c2117c0590fba076c25386f5090a242413f8466816f02dc383422783c2055c2d7824f0d4a1a6c1134213845e084c45c422f8dc622aa113c13d126a05ac31887530e0a1e5416e891a84271b8c451403984160c142588705082e3d743348d7d03a6303414e82c1007202ea103cbe31059077e40e81f517c621d20e0c1f512ed06b640e8715105d065e225840b0c85042e085818b81ce16420a9c12d100609643fe412d84ba097c40e410b8b2225ac089410990d2200c4338479015d03fe2a08c0a815f21a4401881d06ae21b2045c13f0d161332043c82f133e20a2040c3c50e7901262ac8c6d0cae290c07a85170fca2c4c2098a22805b005423e8beb0d9d005600a898901150056024808710aa012444883bb1146110c6d38109168602bc2e085a5035a0054716825b0216208c453869d0d2e22a443588090836229412f800d12a204f42f8847b01fe1da43b586f1123a1cc43a78a9d0ade0d6470589d30102065c1ae8153005a012c39040158dce369c00a80af0b820cfa088c6bf03ee1f62085ca4f1bce04b2084c1c11b4e022e0248890810f099c4484049802a02bc2e681ad040e012422a81288093022c0438049015e1734009811104e223942458cb70ede03cc3c1408b840e062c05785c1010e39b4024845503aa00541dd85cd055604241388e9501162adc3788a83097a22c441e8b29044e20ac694881e82130aac10380870092115400a80af0b9a17040d68e1f03be0b840848a8303ea343455b881f097a3502084c1ad015e17042e68015040e077c155854103161154337808707760b5436f8e6d009207543ed810b0f7a12f425f8b310212)) (q (ReplayFast.packedGroup 6 0x2b5a07fc305036612c4382826b0a1e192c28681d306ed03ee27488f3005a011c36780dd011f2424238808f0af1029e10986e7045a2152041c121008e266c3bf87e5076e0054107864b0e06042c4b98c730c2a19a2023c0a7008e0444453404781fe029c02380fb00e6020c23e830b04ca08a2088c47d01060b741d58855008e357c10980fb014e03fc448807303aa121c2398111017f274402c887f114622ac47f88ad06be003450587af0f6e1f1c3bc87330f2237ec1d184bd0dea0a7c13e84970ce632ba053c04701f601cc6af83ab0106121c23e8cd50b7a1544166826504da02fc71f84e50172029c75180e70a3214e207dc047010603ec185830d0c96068a07fc0ff008d03ee02380fb002a03fe6af8425115d03ee07f80471abe1bec23e8167090e11cc456811110fe22444558823114e2e0c02785f301f50446245880881ff011c07f841d115d03fe0238cd50916275c13940a793ea10e2023c3ab10aa020c16e86fb08fa059c0ea8487091611cc02c887f1146224440488a9123205d470d883d008e208c1298c3f009e22bc07f88a7077a275c290886b0de2029c12388aa81ff15041af87a30221011e1d5817511fe386c42a89191152122c404847d11220164451848710fe020c16e86fb02ce075402388af002a0b341db88ad114e27842f880fe808f20f470d8855123222a400685b104ae055c5dc87370ee21dd42a6879d0e62011c0b6819d02dd05d6454848b101211f444880591146121c43f83ab10aa020c16e86fb02ce075423982fb04b221ac45580a7125a05d445784c7081a171c1b5417588e611f40ea86fb02ce020c16e83ab10aa121c43f805911462244245880905f621ac12c88ab014e00542be40a79232208c6c5804f0542281c3b1876b0ef21e9c3998ea704f6116c22e8495092e05d40bc80a6877b0eac041847d002a1c0c4eb87e51a2600fe01f85868757020c18383090c9600a43818653115a08b415783ab01060c1402c8e1b090e11f443f88a3112222ac454883d115e16b40908611102e208c2f888a703ea1f8a1d5c08306120c1c014864b0e06194c17a8e8086ef082c7928d7c830b28b43fe8257103105761e482c3004e008c0ae8377030a0ef2161cb570791011e263804681f716cc16b40bf92b613aa041c20904261bec23e816703aa121c245847300b221fc4518891101222ac21388a90a92020c263840d017e22b42e386cd049a03ec42a8c3f104633fc496886b1c3620f4092c15707c103ee5468124817f11f4104848710fe22440418427115222ac245880903aa11cc31985ad017e208c1618124817f22ac2fa88a90c6619c402c88a3098e1524109804f18b61e6c3cf87bb0f8e1fcc58f86ed02e60a7c1548855181a15fa041c2091156109c45485490916202423e889100b2228c243887f04261bec0b381d508e622bc00a8707115a3d8432585210b5a06d416186f50de2208c14f85f1009e0eac41e80391b160b5c45389d7131a21ac0a980bf140e00343b4876b0e621f343a785b9160e020c09c80fb0101109e6d18124884b0abc42a88ab08fa224402c88a3090e21fc10981d508e6131c20e8391114e0d7c6fd87a10f3e24743f98a0b0dda22b415480731045107615788550916202423e889100b2228c2398cd5049a30fc411807304da3a02161c209115611f444880591146121c43f82130df6059c0ea82c3115a00540398a8d115e22a426385490b6210342e3892d1c3623fc1bf440d88e60e444cb42c39b460824455847d1122121c43f82130df6059c0ea88a90a920b0c4578121059a1c1445381d71416336c3d78e1b11fe1cfa161c2c315c239fa161c47d0df6059c10488ab0426075401180270e3621ac1f58cdb0586075c38443eb91fe2f8c41e43df85fa3a72157c0b7055e192a1ddc3bb107a2fdc4b683df05ef170413482f706f62724211841707150f7e41e83dd97ee25f21ddcb4310790ece63b816c87632d0c02f42198b5607d409e82190ed21d8c3e08795147a1bf416543ab8d8e07d44c88488875302dc204898e873b02d447b423f8d6208fa1c9ce2306be229a1c8ce55114d0e3e3268cea81d70e3c0758002871f3ba407580ba871b103c494437988fa26721bac55907610d6610185290d6a156c7564357890a338a1a8c48116750d2e16586a91479096612c8208834b1234596414597be01640a281a51bc21faa09dc5b30bfe04ec2b643418266286219fc09f0d69027648c809c867b1af42e441af8d7e06ba01cc059007101fe12b807e86431b0450643158d6e38ea189c01510b502ce35e80b2818716dc0614311813e25e217cc0ef07190b1636382c485ab152431f42cb8d8e246a164c6bd1511060e0588182857b244475d41598d8e0562155c20b136502b632b8a3080d32e4c0214009815a0022029c053001100d601a8008806f00dc00440338066002201ec03d001100ae0158008800b001403440bb800a02ea03bc00500ed000e00180ba80eb000c03a427f8c7221b20cbc1970e0509be01380230a2e109a133cd0f10fd033e48389b4818b033c062897e848f181430682471cf1098e436844110d109862d788a884bf32ec03b425d80ba121404c4247848e18343028ef484b3346418688c8848f23a43068605070108b61048309060e2322104c7070e0a197c325412f840a26d2072ce0d1131) (ReplayFast.packedGroup 6 0x344c193844a80c3011c002800f174e266c65388e913ae1b3c36585a512d22d3c325850d115e22b417e87050c6222a442a8213049a01646a8882305521aec02088a30afe132c26483eb0f7a11142238f58808317d441186bb09221bb2007c86b000a011c5a788ad0e36202400280470d96172c43f8b4f021a22bc40b82cd005a21546c5882303aa22441508bcb009e11e43b587330e9e116c4e984bd01f215e40304005800a028c023800f0c9a198c3308427006b192c01480250315003e05180470d96003c38381d9006a194c33f822b005100d602386cb000a173a007c0470d960014051864b0caa173a005c0bb120d001600788230016215402386cf0d96169401a80a3000a192c32f866314f2084c32a850d0a1e18c4453820f0efe32a470d8e81021a029c01683b7059e0754089807d0dea2a6c0208cb1075e07cc1bf407d983e08c42bc400b808e1b3c01a80a3000a192c0e986630e021434287805900fa002c1078ca9040a0a5414e8cad05760ff405d84310a7a01061cc896480171bec03e816703aa028c002864b0cc603fc70d8275001e011c367824d0d96169401a865f14f2084c0e98655036a1c04286850f073618c445380590a3a206440e882b105e37f41038f0503c201040ab81f30f8a184414a829d0e6a2a8c48480bb02de10c41fa8399001501f600780350146001432581d303ae1c0441180470d9e1b2c1078205052a0ae411282bb09ce042c607404183c2010451e852b0e361ef43df88e10f921f54583894305aa19dc1e1817b0eb61082020c8bb10da1c6c45e400f808e1b3c12686cb0b4a028c002864b0cbe198c53c8631114e016409e800f087e1aac2198b650f7a010407f857e808301640078433042e00d405180050c96197c3318655114e21540d184e9027d003e01a80a3000a192c32a865f114e0164451886b115622b4007812310a9003e02087cb042e011c367824d0d96169401a80a3000a192c32f866314f2084c32a839b0c62229c07f8e1b04e601f4456800f0be21844579400f827a1afc0d7856b106e211c3dc81e114a232bc39a817103f607e41e38739001d010645380470d9e093436585a501460014325865f0cc629e432a813d0ece1ecc35f856b0be22bcc30886f317c2215201ac0471336028c002864b0cbe198c53c821303ae1c0431886cb18822e9c2d28e1b006a1ba46ec802d021a0ba40ea837e806b028c002864b0cc6011c5d386cf049a266c32f8655114e208c41e88ab115a22a44578dad05d900160518047000a1d143678c7516761c1c513842b1a250016051870703b20b7404488a7008e016437d86cb0d9e31d459d824d017e020c0208855012a09645ef830f1c3609cc14f80e70e5e041c29d84ef09d20ed40ea8167013200146768035006e1ad429f80c30dce23d445b883f044e2092061ca830fb61cfc3b88763035102560238d131eba38fc587819680831c1c05181d9017e020c02386cb0b4a2cec63a86cf114e016437d822d060a0c2430880fb0426344c53c8e1b04e625242f881d502ce10ac2258533012a2a6c27683b90082330c1aa86b503e6302205fc0470d96169459d8c750d9e1c1c0518631114e02fc13a822d060a24bc1848a790856112c20a864f012a083c45683b906aa38bc18a87af0e361eec3e88872817f011c36585a5167631d405187070c62229c42a80bf04b23a04053c8791096236c2a080a6817f215468981a30efe38fa053c67b1521022605180890e0e07643fb40898146011c012842b0896193c04486ce8147011c053877f107a029c023899b10d6229c0d98047014e266c107877f0d961b3c0618059049a028c4548d5f042601cc42a82df022221fc40488af005a07544488479017d043602c810d0865044602381b3014e030c4cd820f114e1b2c3678059049a028c454807306d5028e42a85a50b16173c4358015115e0a8c57386b705be1b1c2a0858b03fa055c5eb81250ee21dd43d8877b0e62228c43f8809142a09f42228447001a028c1d940c38e0a011c053877f107a011c05386cb0b8a22a463a88ad0366011c4cd86cb0d9e31d42e2824d1d020b740618051115d042e29183ad08e211a411186af0262027a061cbd70eea1f0447d88aa814f05d445480a7008e1b2c0bc81750366215445380c30b9e00540858209104620f445783911979030e0618822821b00b445740c3914e029c0bc81750366011c367824d10fe3b8443580c31079029e02386cb02f205d40d986fb0b9a04443828de1028600a417e8e1b014e084c09f84e902ce10b2053c0470d9e05e408887050286378401482fd04e605d470d81d1049a1b2c2d282290366215445380590df62f7c0a2829f0be223e4118810d01a614f41d683b508e202640ea81670b7627bc2f7853f04a622dc4158845014e06ba129c0590fc2209440c881d014e0492088c0470d961734367824d045205d4453811104121c0c32588ad04a623a40d98855055e0c34154871b0fc221ca186c8db18ce21e2157c5fb115d094e1ef88308223011c36585cd0d9e09340d988550222229a0d1c8a91156068c4574229836605e454141b38e0a1c0c183864a834717dc20d41799bc2050c7a3802882eb229c41182af10aa357c023899d115622b46f08143024600a464e886a8223208c45788ad1b5a22aa085c2fd05fe00a43258047085e)))) (q (q (q (ReplayFast.packedGroup 6 0x30ac38387031d020c2432982e2820f082c6cb40ff86ca11a2072cac901d501162ac8dd70b4500be2f58173148e09ea015c02f000a3bcc36d80450fde00bc01582a90d761bb41c885f1000a1dec32380c0808b00bc00286e9008a0e92060c7030e0a0b7407a87930a2e05cc20785ea808b0164017c02f116100ae0178249114600bc458800515de1d9415486db005e22c43f786bb0dda17c401581070b8e1b342c1824d17f100ae3f782a90db61aec376802f008a03942b2876503ee14fc2a885550aae154c01580ff145a253c0998e171c3603043ed8167174a22ac4788eb481ff12140b38e1b0fb5039601788b101fe03920cbc70506f619741c540e581ca2ea445640e5800a3912022c02f11621b2c2e38106805f3acc388886b1d0603941bc847d0ef61d9436d82a90d7607dc10b8bf71cb62cf4516894f043604cc0228be515ba047445a80c115e22aa4173802f0f25047623e8b4e8183152c2a788cd0f52235a017c7650d762fdc59e8a2d043600bc060813502660de472d87ef17421c9c264875d0dda17c42fc811d037e070c11a87730ff61bfc24d87db0a7e2d4c45340e58df61d9415486e901ca019c6c781971122066c3878e3311822ea466a884104e21a8a0cdc6fb032e38ac3b280e500ce28441268adc832f363c0728067042e065c0cd889718e616f42a8896d02b9066e0cb8d8f01ca019c3b2870d113a17041e98eb7100d065e6c780e500ce1c343b281970d9a1704456419785521aec0fb824d04e209a44a7821b15ba04cc027819b101d03966c78e8301ca1d940cb824d04d2253c0998add114e066e2de855113ba31cc4a580070fd9065e0728c41042e33543868433115a31bc09440e58e221bec3b282a903ee03940cb8893116a21b445f819b1796202a0cdc3d30b8e1c3445d419781ca224438884410e1a05f457a853f115a110426388a70fde0aa436d86bb0dda17c43b2879d0b8e16042c18355026611645388473049a1b4a0bec6fb0d8622b473688cd175221ca072c6fb0fde1b6c15486bb0dd2065c44c88b701ca0bac3768e2d0bee1804301877b0eca1b6c15481f715ea30142a28567167e05f410f8740832f1b6c35d81f70d86150421987da8323244415e8b6f0971062e1c383ff080212720bdc1791b360e220bccf350de102ae48880d701a602ac1ec8ec082eb2ab4775824482e3135405a850b13f105160038561021904fe2c482cf0ba9026e6ba81db013504c64f88e4c824b154c0c8860d1842160448b837106ce009c642810c80fb0aa403e412386da033a08fc2390f790456029846a82272d6c01f411181da000a087c2050b7e063c481897e821b17a42f6841107b5042e63a8c690b96171442a8005166622b4126810b1d5238e4361871504c60754438881d0a8204f40fb880c82172ccc0ea8e6d0e5e04340d6810b053e0a840cd8bdf10e6098c0ef410d86b612ca085c1ad0e2a066c43888730a82086207dc4a700cd030e3fd87bf04c215fa05cc26d058e0ccc19d80e719060452053c479014d003e5c480c3001d022e38180b90e09003e318808b001e129407d87030e0a03d428b8027082607742d0855d02c503ee252800f011618c43818705061603d43668029047a104c2d040dd8b0a047c5b040bf88261c0a059c9631045029e02782d68123258c5e0408f88fa1b3c27480dd11e6023c016408b915a2e1c00788ad0b4a03ec45886310e0a050c381808b0b1616f42e280050a2e009c1fd8005008621fc45588a31706229c452883d0be602cc44880a71012261412b886b1bb2215405f88230eb2321c52d826d153a06ac04840bf88f6107c35f86650f6e1ee43c8876d16ea0714152810a814f00144528b3d1871022e31888b101f6050c3828703000a010c2d28f4705f60c1401488550826022c75488ad04d62d0c74a8167017e16f4511823f014e043443f88ab1706229c44885f30165043638f886c814f2314460886f112a10ec2f985430246282430788268117022c5e4800e811703ec318870505f6001404585c51ec20ca2045c5650e06050c7a3802908261c14182885505f600142e78a230116027c0538329021a222c4338123103d04361948e6f0a86043443b89fb105d0436435871f0246209a045c0050086123c3bf808a81f722ac07d88ae821723c41ae878881f703ec083c8ad01ff1c6400288a481f70e8445840f988fa266a061c005116102fe72888a8814f0d6477d40a38416247c2248e8f177a3b0c74882ab097230a40148d6114cd026620785ee812b16f45a240898dba18d465740839762189a03ec1db10a9018649382ca808f08845354035818e03aa005c0d305310016002806111550016002800b161e011c36782710d96172c5a7822d0412091c2a987e51cc200d2030c00500162c3c41e804712d222a4367827110d62d3c456824d0e3623ec45787c5102e0832020c8ab1ec21a0a007cf611155002e00780470d9e0164653807d0c9601841838ceb03a60104087832d052a002c14c4041801e01f4325806119d607343188307008e00145d3896913362d3c36588ad13ae23a4457850d194e084c2d28337053e35440208047001e01f4325806119d6073478d8e03060e0cdc15a82b3000a275c4578059097a020c2ba88908107011c007899b000a0c44680847080fb23a402380050d9e25a45a787030e0e) (ReplayFast.packedGroup 6 0x28ca0ccc849108e206442187ff107220ec2d980a78a86029a0cac22f011e10cc00288b10d8a08bc45186110be208740478817024200544488195105e207c41688290b661f8a0cac817011e08741098891000a22c4362822f114618442f88015033206544458a5111110656030801513a206520ccc817114d06563f18c71102500b6457800110d600b44eb88a68317208c45588ad107a22a4516821e821716f44b7815c805b01a42fe802d01f2266c4b1826d058e10cc08580f900d210cc4b185a5133611cc163826d0bfa080c2b2887f17060cf4448410b8b4a11cc2b28005116221543708aa710fe2e0c22b8890805b0184016810a82d71afc45588ad027a2da4332410b912201a445180610aca03ee2208128814f1104053406189161b3c13881ca8003001445888af002a0e6c63984870d961b3c2e58061041e09c458788ad03be005400288b101f606b41038e6d0d9e093436585a50456228c09e8089106e2e14439815703ea2a9400087bd10ea1d945148bde811300140ca4061915e00544568089090e01445d380051162018438a88748113121c0288ba71ea61b3c63980fb000a22c410e802d021501862438ba71ea61b2c2e585a5000a31cc07d822b11460e6c458851d02d601840fc81fb03ee215430885f103be18d433287af0f621f1c3e9808912860f141e383c30e461c9c3cb875d0842066433b416b8e2a2072030c0051162121c5d38c731c3a00144588635090e2e9c36585cb0b4a31cc07d822b11460e6c36181df000317cc3328a510f5e111422387bb0f8e15c45ea82d50001014624386cf049a1b2c2e5800518e603ec11588b1002a39b4028899b0bfa003c13a806105ba365442a8a8305ce21244238bed1032210c4ab82770fc1018600a8c73090e03ec002822b0d96172c367824d1cda01444cd85fd04ea1694458806111be21244178b5d02ae07d45364061802a31cc24380fb000a08ac36585cb0d9e09347368051133617f413a800f0b4a018442388cf105a07a40ab813d058a1d4c33a816a80c3014400a8c73090e03ec002822b0d96172c367824d1cda266c2fe827503161a1c030884283170054639848701f6001411586cb0b961b3c1268e6d133617f413a800f14f21694451839b116217cc0ee88190cca04f43d787b912e21eec3e387a70e6a1bfc2b88b8b01120b54281872b0932124c1e3878b0315077600a8c73090e03ec002822b0d96172c367824d1cda266c2fe8275001e1694458806102ae2a0c0ee8d9509fe0cba13ac845119a236441588d703ea04f435f866514a21ee421f82eb0eda248c3474051800a31cc24386cf049a0054139812100a2166402042619582061c74885eb05560f5c014411f8a82047c51e403b807625ba12dc48d19ad096612c81630e89096617d800510b5083618289ac804f00143268a5f004e0832129cbef06690926013870a8047008c184814a847f03240754035853e0a8c6b28855060a269401a8992847b39144be84ff1de61c1c38186531aa502f62788a9d09be242405e844c84731abc23541a38b8619340d18dd4845b3aa42e78b3484371bcc55185d4837f00144c18c2b037e33aa10cc26500e6086c1078ccc83d7150435b82510431006e00d81eb030e051474c40e584d2265417780e51bbd08ae45882131aea0874594422988ea30ba112c30504b63d3407980ef136d065e382838d0bcd058e644800505f6065a06ec5bd12da258c4b48551193a0894161816319f2037422f8d9c844f001400a82fb10b508962a885bd0791088e1a989068443081461e4027804e008c28b421f85ce018210dc47d0efd0836381843708123752104c205128a32b463c4207835a1afc0ef406180c223ea100c01503aa13a423e808f11e61bc401681b1154626ec59e82d081732cf405c4143800a0c4c00a80b51a26050a0d3c01b0c3102e605c875903562a720c8c305095626920b8cead08d502d628b80291cfa1c1a055c87f0b6222a2049c6f10de613c44bd408580ba0362032c08500860192046c05903e1019602c806502e207c2042c0ab089239d41ec855f176636140c38e5d036230ca032c0ab000e05c405a805905e60e74103809313f2349c26f84dd05663bfc0d381a1010a0414032833309021b242ef8e78810b0bcc05a809313f2137477f8d270342081c0128449097629d415980ab000e008c0a5820b0d6203dc198825f011a02142364093840e0bcc1ce80ab000e02d422480e904122ecc0c883cd08de11a41008d9f1dfe005c0d08ce301260cc2104c0e905e602d46c284dd1dfe06844af420785e602ac05a844907b22ecc60e8d85030e3bfa055c0b5015627e426f8d2700b2241c2d382f31c8502ae1038907089203d4079837d01562eca103c907016a0094224857b01ea0a746db8182815702d414b85a707a20b64055801c8403001c01184491b0a064c5d9846f18660f3448480d31b3e0b6a0ffc8ad0c6e1c4c46141ef89e22a744bd86230de507b67a188a883d31eec3ca834a83c306740f141df8e2a21c20eeca3719bd076664683e9028907363488ddb03d9072e00288b1002a261a0e3c0151e0d070e38e88a4837f03bc42641b58bde103c4e041b3838e07ba07dc06708fa03ea0d4c1ff0401068e2e189e30396262a0cdc82f040e20aa05fc1e91121022e32b85590b3602fc0454173800a)) (q (ReplayFast.packedGroup 6 0x27c234846b06de3b3a07dc09f02e1018e0328063120e3a4414e8c29031a00a2040c6e70b6a150c2f986bf0cca1ebc3dc87b10f8e1e9c500876d0fa6250c65784c30a3e0a9433b81b7010103d6247899a819f04ec1b08b3e818324144e4407380e6000204ec0e9022e046400c80cd01a21214673409b810611ac23683f309f6032c490409184160194224887d1b1a028c57e84e104c23612044c18f156a24e40a2407d91da033a039c0050ad101be448802782160224013800511621c34037807d115a21fc453882300e603ea03ec0270122122c044806f08aa085c09480270916022403784550d5610cc03e86a710fe229c6788808812303040448391004e001403786e908aa026c35c899b013a228c07a8a791c5a23ac4118c41174e024207ac027000a22c4386899d11590276013800511621c344568455133a019a048c44108aa0244672880f0d0e013c39f879b08a502462208455035e0b82044c027000a22c43748a690aca0304013800511621c44386806f0dd2115404d86b90122019c0be8df9011233fc5d48823115222ac41e8d230a9202ac51d409180de009c2de8091013903060138005018203d40858cff1ced042e0138109800a199a07ac0c1004e001407a81078b8e39da07ac0c1048e11540378553129902460138005116201cc04840c1804e001406080f500e639da07ac8a7004e03d44b1806f0b9e266c28e89e701f7115403388a3098e009c6fc80051c5a266c23986b906be37ec3d0891d11520d7c01389630b4a266c239826d0dd21154002809b0d7215044a98bab08ae04cc158821911fd03d6013820f000a22c4388870d00de1ba422a809b0a3a1ae45e0886710e2200c07a807306be16dc006806710e6098c13f86c30a8229bc3ef8e230dd604cc300878d04320e7c1c1883703521e62060c027000a22c438880c1188221aa060c027000a22c4037870d115a030422a806701f503065088027000a22c4386806f020e09c413480c1105e205444588d112b22122060c10704e201bc22a80c101f703ec45140c18b82076c0604107804e0014458871100de11545e0881d10ce21c42e08933027a16dc0a7810704d60c9440186ab0ead041e49b827281eb200c23c886681831564322893316d6144c5ca8d35127d02be2a885bd02b902762a885bd12da042a044c027000a39da037c0270dd2001463a8e7880ab173421a806f1a6613e42098318804f3bcc04480270b9a258c722402f8fca08541714027811211540138b4f0b8e3412013c02f004e386c4be80591146015404e80af10a902761c88441013902be044897d037e391202ac97d011200bc02c88a508aa26e4323870501ea0b8c20780af0c162b0430480551ada2c4c0df88ca80ab1ac42b0855f0292015462282091c7d02be4dc8409081e191c38285e70bd60e9c2b081a11ace06fc0e64089914a1ba468a8089015e00bc0138e1b12fa016445186d90882229426786b9115a070c41e88a7104607b443581f50e7e38a43cd8106811302bc4528ef1115a171c04488ca815f208c40484551c3e00bc0138e1b12fa016445186d9088222942678c8b0f4a1db4454871d10d628b461f885519d630ac426883d03ea1224190829f0a922de461988ab0c8e06ca013c8a5119602bc01384551c3e25f402c88a31de222b4508838f049a21544048c3f104502be01384551c8a258c4cd85c5091d022613886cc806b259c6f8402796fa25f477985c1142209c4013402f92fa00bc01a826b01120bec5088e80811325f4017803501121c14135884d166a165c5814089805e25f4044866109b50226017897d011226846aa40898e1625f201ac02f12fa229422a80351c3e0164374871d070219342e0852f0d962844247824d03460ea4057403584d22e9c595848e805f25f40448109091a21fc452802f0e3206b4453402f805e0424239823d12fa016445186d90882229426786b90aca0b243cd879f0ef21e9c3f9849f0e3222b40cc8855006a0a8c13c873f12a629e44398163137100d60cc885500b2228c36c86ed0be20e4438e89b90c8e065c21180c10d5e12a440e402f821211cc11e897d00b2228c36c8441114a133c35c86a1025a229c01a8153091a21fc51587190f361e7c45687790f4e1fcc0cc849d0dda21541e085f10722191c017415392fa022608488a508aa123c465804d84d21b342e68258806b25f40a9803510460ab4044886a806b0a7c02c820304ca00d443582fb066a013434c41538212123443f8109091a0a7c09688a712fa1a7423980591146110445284cf06be1c64456819910aa273c1548a6f0682208a096c8a50e3225f4084847300b2228c22a81ad091e0e6c2e588ad02a625b441a8199104604b461f8854835b09ac5bd88ac821304245d38e8082a7099c4044109974e25f40cc897d0efe016445284550dd21b2c5a081530b9a1c740844199844a12c20cac5b70451041e164887e814f095c09e81c081130aa442a808799d609a42588107132a105c68d4061819a046a000c001011200b612788ae800322bc0008061002a00b4090821d0c2208bc40b808f0be2228c04380e510ce21dc401881d10ea21c42d980a710d1039611782b701c9021e11788a30c2217c410e88170402023c0908061002a06640ca86ab03ea1a1c40e87fd103e20b4410808706be343423c87b7097a) (ReplayFast.packedGroup 6 0x25fc043818f0ac2242c457800705ea0ad46cf83231162240c56083f1127614e438788c6800f00f44bf890b031e158400380370046141403d81f1125e19740da89b90123091c72c407b807a25fc48580370a0a031449c8023010e063c2b080070022001416983db138201ec0c480831cb2101c21c4087831e08c40ec403d82f600f457e828d0abe021c04885ef0bda06241c04091915e00f404383d5125e199a01ec087013e00dc01189071d9a00f42f2829b02f622bc048893907b6103c0b9403d813605ec1848307005200f404f8ecd120e021c381840901460a6c0c385db039a0e0205ec4651899028e04d817b061200f44838087013e00dc00882830bd61414118805700e201e4760409b807a027c7668907010e004416980911bd62a7404d802901e2351402b88f90f1e0a0c2f5409b83a2388448585ea8123021c7214053821222ba01ec09f1d9a15640438037002201d418480f11a8a0c740298015007a07c2043cb3905ea22bc4588091010e0c7c367809788fa3a0a048c2f511622ce44578eb915fa157c1ea828d0bde24ec324840b0e1e231c23e8ad6810f004417a802316720bcc75c809f120e3b3414d8559030e176c2f285e1010e3b0459e8078811b027c03c8485137e01c2043c057003a021c204808d09ce1452046c3f908ca39ec28a40879cf200e64cc84290ebd00de1028afd00720ac4725897f006e3be201cc121002200e4357809f12fe0aec08780750612390a041c47d0a6900e61028afd002221f4731812f1df23b04078803900ea020c0c3828318f1020e27a85eb1af632b203ac8fd18a900e62f284f5195a0fa41f3846e8047004402c844900ca21f401c83170046074427a8cad07a2307201cc4491d72244c1eb84dd1b0a12ec6cf818712760a6c35887e68047112443e805900220b4c01189f909720f640388039007b11f4626403980ca145a011c05902f601d2008c20b0022008c02c844900722bf4051837509be024473c40398046010c1058011007209a41358265007a020c316808c807b00e41328023008609ac134801100b201941808029010e2ec401e408780860164614807589aa07c201ec62d03e100e6008812b0022008c10584490d6a00e423e8a77095a1b4201cc023008622bc02c8011046607c41dd8e2a804700f41828011041601d401c80870e0a12c454e817b082e008c15f82f10051021e0088039013e01d401e8305010e001410581a7012e035c0898cdb132603ac14e81cf02ca24540a54097860a082c60689a5019603ac12581cf02ca24540c9403980ea00f401c8305010e0014008820b017a069c04b80e50136044c4d282f90196000a089c0d705b5026e01e83050416336c0898992812f2ad42b0818f12a901d601e8305010e082c04b80750136083455a82d9031e23f40648e111326022628280888137004401e820b00ea2bf404b8305010e001404f833f00e224544da84a90106026c237848104de32fc0b28939032101d601e8305000a00441058075067e045404f81191dd231ac1a48de282330a742d3814b153e092208ac03d0022082c19f809f012e0c14043800513260914135808308de0d2425887050306213203ac03d00720c1410580e500ea092c0ad863b136e032417c800280eb00f401c83050416044c681826b00ea3d740798dc68227049c09d863a81cb00f4002830513e6057c27e8d99071612c204bc305000a004438284b1034605ec330884d071627cc6bb403d807a05f2038c09f090a0452022c045127a14c40a640458ac2046201ec03d07ba004201ec8b11d4201cc0088bf710d500e6182898b033100460d08891002200f401c8170807b00443748001041600f40cb83050e0a12c4011884c807b076c4d74011802206bc38281708023076c01e8071008a1ba4000809702ca00440d78ccb04d60722008c1db0022025e180812c8023076c01e807102ca06bc1058011049500f652a8bbc8023076c096804504b600440388015041631ac09982d9052e178448486b5007a32641b184b1063901c6022808b02e1011608981db08661ba40008121002a082c07289150ab2171452a801302f205d413581ad06060c0418280290a2a196402280710baa034404b41ad82f21564105824302c2165c0384175822603942e281db086604840944161958e1752038c909121624c42f340458ab2082c01e834d069e04a403880451bae09042f381750c2610f2072c1af02f21ba400081db02c21abc2b0855f0242044c00a822d1c3206b4072820b026617840d9c705090506b60bc820b1d82032c47c8aa109ee0a141458931049617ac096816482c3076c10586b514aa05840bc81ad035f0c140b841ad8416092c62b816511f20634647416183b6295400a81130b9e1ba4000803d069a0d1c0d781ad04d61b246d88d5b077205e40128160835f076c52a803d02260054181822d1ab506b60ed820b0266332c0c681648353157c2ed80090535068e0bc8038834301bc4574197804e05f645781718dd20004072848282c711a41ab846e8073005401c415d8ac233ba0a9cc9d13423d120a4c1ef1bd9042e0718336817b13cc05e40ef956a0b6407780c90005008e077802281830bec36b80f3018103fe04f80ff021504ee11f829c82670a5414e82c101d504b610581d303ae0aac14a823f049504661088f2e8217))) (q (q (ReplayFast.packedGroup 6 0x2bf410280198052338a00bcafd00160a24003847d090a2acc19b8380802700240058017015236340bd862e80170024003801100262bf4102800b0bb20a640d88231121600641b4836d003a3bfc31780d30cf205a4235401988de11a406983568017001c004801315fa21f400c8023001611b4237817b08fa00c2005c36900160072018c481003622bc57e800908c213ec1e78223082a0e5c32b86451c55008e00380090026006457e82050046338a00dc01b0e75008e0bd80090046191c014cb3d07010096002808f00472cf47214019800e0024009855f10fa004400c802301a6035402e80cd0532018c37b825f031a178c018836506da11940128033005237742d4896e8067105c20585348063001c004801315fa088c575841508fa12041cb80290cae00ca011c0070012004c01183450bc6323c2374023800e00240098afd0abe17b41438023090200c405688fd0cba0e5c1a9846101b203a438340318022001c00480130abe008c242825f08fa21f42f6801b15fa0a1c76a88b10a2a00dc37b80d90062040c75e403788c2034411180f7128d008e43e80070012004c2af85ed0036005c575846b00fa0d9454e84e701a2008c012c0250a2a03dc018cd8d1cf1009605686471135008e45780110b7601dc07981730d9e22c41388a688027241c5208ecc80171ac448383451cb9002600580090526241c3588007135a006c0c68187013e004400985e711de0f3c1ea801d00522bac23e848504be1c1428a80f701a20334237401382f6002448380130686002c0c680370052009414986b1000e26b400d809f002200c4237846908fa121412f8061004500c6004890700260d0c005818d006e00a414986b1000e26b400d8187013e004427383f70062007424280d104be008e01180f68027002c0c6803700521774012800905260a1c4838205000e061c0088b4706a60d941b4801d02f622bc01c846101a23134009825d01e61c2c3334039807204040424039989a11f423280d9013a1c2c2414037806e002c0128009040a001c4d68187013e00440d9847d1b96313201bc17b001617740128009120e08143588007135a027c008803709a62c343858e78806f1ac458a805d006e104c3858e42806f02f41a94025800e26b404f800b030e00244838205004a33ac59c847e806311a457683f707d2179a012cb3908fa139c4b78b3d08d211ac67184d311de1a146404009800e26b4005801b031a061c04f8afd067e26d42ac85e500120a5c012803701f611a423580ff197e0fb40188395007a24e46758d490072380c28a403d800e26b419f8559004a2bf4038800b030e00dc07f8395013e11ac0188057136a11a465f83ed0012179400d818d011e1c1459c8515023600e620c80f7005100de003847d006e00543828b3906e500de00389ad067e156457e8009052e0a7c04f89b5006e3b0477c862719d600e201bc47d000e26b419f855900222bf4012807100120a5c14f809f136a01e4079803c804b001c0048297053e26b419f8559013e26d457e800b030e2a742738025006e3b041c5803d8e16120c01cc8b1115e0044003883d11ee208c45481eb114d00de005818d004a00a400389ad0036061c54e8009052e139c04f8afd1df200c4231862719d63524019c51501ed009600389ad0016006c0c38a9d115e002414b80d7003a139c19f85e50ab2027c57e8011004a00cc77c862719d6145401c8e2a8067027c0468ec08013002c00389ad067e15642f2809f15fa006c0c68187001200cc058801d005200f427383f307de11b42408036807b001c4d6833f0ab2027c57e80330016061c004801d031a02c401485e5003608e4237847d09020fb401bc3950832008e3828514803706340c380651b723614014840f18523a4c149891e8017001c4d6800b00361ac4540890680372bf4748829c8017001c4d6801b00162bf4019829c8017008c00d8007135a027c3588205120e17bc1a28469090a338c5d8800a8047006c0038c8f006e007401181b111f22b0414a829909f608145d88005167a399a011c9ad037617a465689091b3e1ac42af80330c4d006e011801b006f0fdc1f485ea8037001c0118c8f135a027c00d8b391b3e13ec14a81bb08fa241c56084d308d9008e00389ad013e11ac23784810246050200dc007135a027c00e801b1d9a100c0bf84d308de11b423e84fa8037001c00e89ad013e1ac42a987430036014c27d400782f6001a00dc23908de12040a04007803600440038291051e2bf4011809f1d2200cc00480ed00ea0e0456085eb006e0f6c48b83e908dd00de169840f0e05006e003828f00462bf4748809f136a00240198291050a2ce475c82f51c9600dc73c89991582050400d85eb180e11ba01bcb390c9239e2011c007051e2bf4148887d0ac211240888019021a008c59c80370312024201bc87d00460bd42248b39116222bc0038111051e3ae406580c50ac22bf41488945036a10140418e828047001c148887d08920a3c57e85610222006408680ed002201d44e081b505a626e40bd8090800f0b74008883d0046228c01b803d10fa15840c7897f010e001c0a28c8d02ba39844e183e707ca18c449d80291d7224bc073893911622a9c04180150dbe2c9c456866d0dfe02543fd8773114a01140a7807b03ea094411a407b8e3e2072003c023007a) (ReplayFast.packedGroup 6 0x11540ea88a30882006c001803f044e20f4541819b06260b741288027115e00540018040803b22c438980270059003643f8021001a20f401182690d9a1714026400d801a008c010801d004a17142e68029113e0682014c01d0042003401181a51046001437d8167112201644518809114e229405f80a6804b2184012800310aa07f403788af002a1b3412680291122229c404804f02d500a601180050df6059c03788af004a2cc444884bd114a229c0538808804b02cc011400d8046008402c86fb003a07540018bcf0b9625b44b18167107a2a0c03788af001a00a4012882280530054011801b09fe22b4455815317c622a2012c0230d9a09344b6800312c62a0c0028e1f03aa224437d816700de22bc6f684bd00b2228c00d8855114a2024455804f191625dc4ba879b026a04e415387a7093a27fc5f84021803a00842e58c69026200540124021803a00a4011896d1162173401086e9000236ca014c01d005200bc457801d00dd00be2e288b1002a1b2c456871313cd00a601180290042069402881ed00ce2c9c21988b10006215441e82e703fa2a9c0ea801b03fe34fa014c023002a0154012c8af004e0552010c8af004e0efa00ec87f06a2007445884810046266473c899b0006362c011885516722cf45d3818a803b12040118999000a2e9c59e899b107a101c1a886cb0b4a229441188ad1012229c0f288a91c36055c09e871900fe22bc3328b391155006e001891910a9005e41e8011801222a2006c0030b960492004c0050466000c004800d00222cf411e8809115e095c00a831305ba0102008c00d00120014119800310aa21ac11e82df04aa22bc00a8040801b002427f80050e8a26e47834009800a08cc004800d1e0e001400189b90c8e00ba006c0090ba2055c001885500b2228c00286c704660c6c59c8b3d115e202443f88a50156095c006801b1de619c43238dbf0e0a354416e83fb17721dc43ba802b0e621f04411816f02da33fc0ce81ed03c606f42c74009800a08cc0018009115e0054007831302860b7471f8683167a227c0c24009800a229402c88a302ae000c42a86e70d8e08cc455887f01561524004882300be202412b871d08f600344358719115a33fc1c88017003600440bb86411c0e34b200dc1fd01fa01b417280a5046e1dcc070401180421d1c3b08010802f0b540cf87910f9d004643586e902ae1b1c001885503fa22b45ec8cff0eaa229c05087b10942332409b8b66801315240ab86c7000621540fe8233005609443aa87710f7a33a41658a8f1dc234240ac88fb01be2cf41c2802110121d840068bd88007004441e80030012386c00d801d03ea00940118029115e009c00b86710062224445488ab13322cf40ab80ab04a221fc404847b001a1c3c4588c2b19d618c44268e4701b61f0c3e287910e6a1ddc0cf816f02da06e40f04031804a229200bc025002d00a601180250022002470d8003042600540218dd91b2a003c4588b2705ba22b406186fe804b00244548001003a001c4b785a508fa00140018011107a009421f8d23023e041c45340258012000400e800712de169435d80051162004441e81f51c36000c109802514f21ca43e08b5d115500960048001003a001c4b785a50d76004441e81f51c36000c10985c7001e2974396401d803a008c4118001004e03e4448401d803621ac00e8015115e208c0df897c8047006c435401d8012000c00e80231c660bd442d4023803a04846ec88271c7a20ba00ec01b103a04841c0401b80e6006c00a81c3115d006e0398984801700540d040098016006c00a88af12fa0e3c004401b8016005e6d988b11e0e376477a400b80160de4009c0051cee0002005c0131122009c45780b70002376400180150242076c45184410022002c10d82c1002e2df443f88a5003312fc41188a71706065200bc11704e62c2c03586cd0d9e171411d40139122009c45780150002076c0018013056e086c09881e68027224401388af002a00041b9400b828e09cc66a40098b82193454683a91ba9001e03780008007001c0018000800f001c4578003804e000c4484007800e2adc0e34007802220f40018015024205e448588f9000e183406581db02c20a6c2ec8e4d19d6012445482dd0be2229c1628822800f000c00388f902f2032c48585d905320a0416e81f30c1a002432c8eb9090500260ed8b270866228c45886df0c6207540088e1b03da34fa003c8f9000e242c0048015001634f43828703051a0264497400b920e36541468eb907aa17ba004c6b10351001e00181db14aa21f2001c17b0006001c004809f089203bc457801300161d144be4013800600242248007013e03bc0c782210e0e07c2001c0070012027c16c8449156a032400180e3010e03bc562400b85b22ad40648088801321f4009800b001202c447e8d8d02f639e2009c00b000e2bf42af8293002617b41a28017191e283a00bc00b15fa0a4c2af80130bda0d141e7887d0036081400b816302f613ea00bc00b15fa0a4c2af80130bda0d14102847d08da0094671401380162bf41448293000e004c64783f711f22b0400e88af0356005c1c0801909f6016471540198c5a042c05d4017800e002c57e82930026323c10288f915820062009cafd040a002c009846f08d2031c1ab401386d20db400988f9158200740d5801708d6)) (q (ReplayFast.packedGroup 5 0x3a12002c023000600341cd8001076203e44b182f7107a09b450880108007002c011800103420b1c0348003000e04fa001c0030342008c000826d00b5000e003800d0736008c07a800180060004004806e80070014011801700d2004c458800f00120754006839b1d2a2c9c21981e713a2006455388ad11221c4c41388c10876000a00cc005001e007c4564003804601a4451800d0036000c42a81f7027a29444628b31097a364c6fd85470a8a1e6c3d087a7123a033c5f8401780120682009c013000a008c02c8009001a0e6c21980af002e09c40944017804600140a98c9d002601640078009001a0e6c367848f002e0bfc01a80b5082631ec0028009001a0e6c0098059015e10cc45188a50032224200bc0230e0a0074082884c8027008c0028269002d003e0058009800a008c007805900d222c4457870f00120de445240098046003c03488af00b22cf4004800d073638ac4b7847d0c4a29da007c00903ca0014004800f002a0de42e08a11115e0934009808b0722208c452800310aa0aa4451800d0736006c2608047114d004e0028015115e0de44be400f8026003c4568005003f229401182690e26005c458400f9c9a008c77a8b3900062a0c0048005167a162c0a9809309fe17c445688a5104600341cd800f107a2744451801b00062154516801f0d4e1a7c2238809114e22ac0b58021027a012c3d787b900fe1f1c3b681510ba60a944fe401f803e1ec4010c925114d007e0068a2d083e228c00d800310aa1e3445588a70cca02043d787b9003e029440481c50f4e1db41f187250f0d00761298338802f008c4b682fb02a61c142cb80c08013008c00285bd001a0e6c4b6800901ba2a9a004c823001200341cd8005004616f466a824d12da20f400185510792053c42a8d0b01ba22c2004c023000621543b8802b029222ba002c023000a01640348067116222bc0048017023a3a0a00bc023000a01a402c8067115e22c400e801709aa3a0a00ec023000a019c0348059115e025c4584017800a019c224800d0736000c235818108d10026002800900ce00341cd803b0b9e25ba004c00500b2008c0348e32800b0074448800d0736008c01088b1000a2ce41138016800b22a4002851d004222c40118b3d115e009c012883d001a0e6c00440279c820012012c02305ee25b2010c005004200544ef40219c2a00164528823003a000c42a800100561dc400288b10046224459e8bf710120cac41e401d804e0004452801d0042009c4578023002a00341cd8e1b0b9e25b2010c01d1046000c42a81f703da003423a88a3097e11540ea844100360e4a00ec027115e007401180150002) (ReplayFast.packedGroup 1 0x380051c920004001802301f202e41e540078002000c01180f91149001601180030002001445880f9002a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1835067 : (runProg 6 (evenMask 217) (s1835067,get4 s1835067 0) p1835067).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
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
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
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
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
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
  intro h43 h60 h64 h84 h107 h122 h123 h125 h128
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3919 u43 43) u107 107)
  have u66 := (R (R Z3920 u43 43) u107 107)
  have u3 := (R (R Z3959 u43 43) u107 107)
  have u67 := (R (R Z3960 u43 43) u107 107)
  have u8 := (R (R Z3995 u43 43) u107 107)
  have u72 := (R (R Z3996 u43 43) u107 107)
  have u20 := (R (R (R Z4038 u43 43) u84 84) u107 107)
  have u124 := (R (R (R Z4129 u43 43) u60 60) u107 107)
  have good : Claims4 f s1835067 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4018,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u57 Z1232 57),(R u7 Z1976 7),Z2770⟩,⟨⟨Z552,Z4104,Z552,Z552⟩,Z1455,(R u124 Z2263 124),Z2892⟩,⟨Z766,Z1571,Z2385,Z3257⟩,⟨Z1034,Z1746,(R Z2588 u122 122),Z3610⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4052,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,Z1297,(R Z2033 u8 8),Z2796⟩,⟨⟨Z580,Z4122,Z580,Z580⟩,Z1482,Z2302,(R u57 Z2922 57)⟩,⟨(R u65 Z824 65),Z1615,Z2462,Z3317⟩,⟨(R u70 Z1086 70),Z1824,(R Z2645 u123 123),Z3712⟩⟩,⟨⟨⟨(R u65 Z412 65),Z4069,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1365,(R u57 Z2070 57),Z2819⟩,⟨⟨(R u6 Z638 6),Z4140,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1517,Z2332,(R u57 Z2956 57)⟩,⟨Z878,(R u1 Z1655 1),(R u57 Z2490 57),Z3378⟩,⟨(R u7 Z1124 7),Z1852,(R u124 Z2678 124),Z3789⟩⟩,⟨⟨⟨Z466,Z4086,Z466,Z466⟩,Z1402,Z2154,Z2849⟩,⟨⟨Z709,Z4160,Z709,Z709⟩,Z1538,Z2362,(R u57 Z3118 57)⟩,⟨Z942,Z1710,(R u121 Z2532 121),Z3545⟩,⟨(R u20 Z1181 20),Z1905,Z2739,Z3840⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R Z4022 u43 43) u107 107),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u121 Z1252 121),(R u71 Z1993 71),Z2782⟩,⟨⟨Z559,Z4108,Z559,Z559⟩,Z1460,Z2267,Z2904⟩,⟨Z775,Z1576,Z2411,(R (R Z3262 u123 123) u128 128)⟩,⟨Z1041,(R (R Z1772 u3 3) u43 43),(R Z2593 u122 122),Z3645⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4056,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R Z1317 u122 122),Z2040,Z2802⟩,⟨⟨Z609,(R (R Z4126 u43 43) u107 107),Z609,Z609⟩,Z1488,Z2307,(R u57 Z2927 57)⟩,⟨(R u65 Z832 65),Z1621,Z2468,Z3327⟩,⟨(R u70 Z1097 70),Z1830,Z2650,Z3756⟩⟩,⟨⟨⟨Z431,Z4073,Z431,Z431⟩,(R Z1373 u123 123),(R u121 Z2096 121),Z2835⟩,⟨⟨(R u70 Z667 70),Z4145,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1522,Z2337,(R u124 Z3098 124)⟩,⟨(R (R Z894 u66 66) u84 84),(R u65 Z1676 65),(R u57 Z2499 57),Z3386⟩,⟨(R u71 Z1142 71),(R Z1874 u5 5),Z2685,Z3803⟩⟩,⟨⟨⟨(R Z472 u66 66),Z4091,(R Z472 u66 66),(R Z472 u66 66)⟩,(R u124 Z1408 124),(R Z2164 u122 122),Z2855⟩,⟨⟨(R u71 Z721 71),Z4167,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1549,Z2367,Z3158⟩,⟨(R (R Z949 u67 67) u84 84),Z1724,Z2562,Z3568⟩,⟨Z1198,(R u70 Z1940 70),(R Z2748 u125 125),Z3866⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84),Z4026,(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84),(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84)⟩,(R u121 Z1260 121),(R u71 Z2000 71),Z2786⟩,⟨⟨Z566,(R (R Z4113 u43 43) u107 107),Z566,Z566⟩,Z1468,Z2276,(R Z2909 u128 128)⟩,⟨Z784,Z1582,Z2422,(R u64 Z3268 64)⟩,⟨(R Z1051 u69 69),Z1784,Z2618,Z3658⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4061,(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1321 u122 122),Z2048,Z2806⟩,⟨⟨Z618,(R (R Z4131 u43 43) u107 107),Z618,Z618⟩,Z1508,Z2320,(R u121 Z2943 121)⟩,⟨Z840,Z1634,Z2479,Z3335⟩,⟨(R u70 Z1103 70),Z1841,(R u20 Z2657 20),Z3776⟩⟩,⟨⟨⟨Z440,Z4078,Z440,Z440⟩,(R u20 Z1377 20),(R u121 Z2109 121),Z2839⟩,⟨⟨(R u70 Z674 70),Z4149,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1528,Z2342,(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩,⟨(R u20 Z900 20),(R u65 Z1685 65),(R u121 Z2516 121),Z3463⟩,⟨(R u71 Z1150 71),Z1886,Z2700,Z3823⟩⟩,⟨⟨⟨Z506,Z4095,Z506,Z506⟩,(R u124 Z1420 124),(R Z2169 u122 122),Z2859⟩,⟨(R u71 Z729 71),Z1562,Z2372,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨(R u20 Z977 20),Z1731,Z2567,Z3574⟩,⟨(R (R Z1214 u72 72) u84 84),(R u70 Z1947 70),Z2753,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z4048,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1291,Z2005,Z2791⟩,⟨⟨Z575,Z4117,Z575,Z575⟩,(R Z1478 u125 125),Z2287,(R u57 Z2916 57)⟩,⟨(R Z790 u72 72),Z1586,(R Z2431 u107 107),(R u64 Z3278 64)⟩,⟨(R u6 Z1060 6),(R (R Z1798 u67 67) u107 107),Z2630,Z3691⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4065,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1349,(R Z2060 u72 72),Z2812⟩,⟨⟨(R Z627 u69 69),Z4135,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1512,(R Z2327 u125 125),(R u57 Z2952 57)⟩,⟨(R u20 Z856 20),(R Z1638 u128 128),(R Z2485 u128 128),Z3352⟩,⟨(R u7 Z1116 7),Z1847,(R u20 Z2666 20),Z3783⟩⟩,⟨⟨⟨Z457,Z4082,Z457,Z457⟩,(R u20 Z1386 20),Z2138,Z2844⟩,⟨⟨Z682,Z4154,Z682,Z682⟩,Z1532,Z2358,(R u57 Z3111 57)⟩,⟨Z916,Z1696,(R u121 Z2525 121),Z3515⟩,⟨(R u71 Z1156 71),Z1895,Z2730,Z3833⟩⟩,⟨⟨⟨(R (R Z525 u67 67) u107 107),Z4100,(R (R Z525 u67 67) u107 107),(R (R Z525 u67 67) u107 107)⟩,Z1434,Z2238,Z2886⟩,⟨Z739,Z1566,Z2378,(R (R Z3210 u122 122) u128 128)⟩,⟨Z1022,(R Z1742 u66 66),Z2573,Z3589⟩,⟨(R u57 Z1225 57),Z1952,Z2761,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4019,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u121 Z1246 121),(R u7 Z1977 7),Z2771⟩,⟨⟨Z553,Z4105,Z553,Z553⟩,Z1456,Z2264,Z2897⟩,⟨Z768,Z1572,Z2398,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨Z1035,Z1749,(R Z2589 u122 122),Z3613⟩⟩,⟨⟨⟨(R u71 Z311 71),(R (R Z4053 u43 43) u107 107),(R u71 Z311 71),(R u71 Z311 71)⟩,Z1298,(R Z2035 u8 8),Z2797⟩,⟨⟨Z590,(R (R Z4123 u43 43) u107 107),Z590,Z590⟩,Z1485,Z2303,(R u57 Z2923 57)⟩,⟨(R u65 Z826 65),Z1616,Z2463,Z3319⟩,⟨(R u70 Z1089 70),Z1825,(R Z2646 u123 123),Z3713⟩⟩,⟨⟨⟨Z417,Z4070,Z417,Z417⟩,(R Z1370 u123 123),(R u57 Z2074 57),Z2824⟩,⟨⟨(R u6 Z650 6),Z4141,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1518,Z2333,(R u57 Z3010 57)⟩,⟨Z880,(R u65 Z1670 65),(R u57 Z2493 57),Z3382⟩,⟨(R u7 Z1126 7),Z1860,Z2679,Z3791⟩⟩,⟨⟨⟨(R Z468 u66 66),Z4088,(R Z468 u66 66),(R Z468 u66 66)⟩,Z1404,Z2156,Z2850⟩,⟨⟨(R u71 Z714 71),Z4161,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1541,Z2363,(R u57 Z3122 57)⟩,⟨(R (R Z945 u67 67) u84 84),Z1720,Z2537,Z3563⟩,⟨(R Z1187 u8 8),(R u6 Z1914 6),Z2742,Z3841⟩⟩⟩,⟨⟨⟨⟨Z141,Z4023,Z141,Z141⟩,(R u121 Z1255 121),(R u71 Z1994 71),Z2783⟩,⟨⟨Z560,Z4109,Z560,Z560⟩,Z1462,(R u124 Z2268 124),(R Z2906 u128 128)⟩,⟨Z777,Z1578,Z2412,(R (R Z3263 u123 123) u125 125)⟩,⟨Z1043,Z1773,Z2594,Z3651⟩⟩,⟨⟨⟨Z368,Z4057,Z368,Z368⟩,(R Z1318 u122 122),Z2042,Z2803⟩,⟨⟨Z610,(R (R Z4127 u43 43) u107 107),Z610,Z610⟩,Z1492,Z2309,(R u57 Z2928 57)⟩,⟨(R u65 Z834 65),Z1624,Z2470,Z3328⟩,⟨(R u70 Z1099 70),Z1836,(R u20 Z2651 20),Z3757⟩⟩,⟨⟨⟨Z433,Z4075,Z433,Z433⟩,(R Z1374 u123 123),(R u121 Z2098 121),Z2836⟩,⟨⟨(R u70 Z668 70),Z4146,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1523,Z2339,(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128)⟩,⟨(R (R Z895 u66 66) u84 84),(R u65 Z1679 65),(R u57 Z2502 57),Z3390⟩,⟨(R u71 Z1144 71),Z1880,(R u124 Z2687 124),Z3805⟩⟩,⟨⟨⟨(R Z473 u66 66),(R (R Z4092 u43 43) u107 107),(R Z473 u66 66),(R Z473 u66 66)⟩,(R u124 Z1411 124),(R Z2166 u122 122),Z2856⟩,⟨(R u71 Z723 71),Z1550,Z2368,(R u64 Z3172 64)⟩,⟨(R u20 Z973 20),Z1725,Z2563,Z3569⟩,⟨Z1204,(R u70 Z1941 70),(R Z2750 u125 125),Z3868⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84),Z4027,(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84),(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84)⟩,(R u121 Z1261 121),(R u71 Z2002 71),Z2787⟩,⟨⟨Z569,Z4114,Z569,Z569⟩,Z1471,Z2278,(R Z2910 u128 128)⟩,⟨(R Z786 u72 72),Z1583,Z2424,(R u64 Z3272 64)⟩,⟨(R Z1053 u69 69),(R (R Z1794 u67 67) u107 107),Z2621,Z3663⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4062,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1322,Z2051,Z2807⟩,⟨⟨Z619,Z4132,Z619,Z619⟩,Z1509,(R Z2323 u125 125),(R u121 Z2944 121)⟩,⟨Z845,(R Z1635 u128 128),(R Z2482 u128 128),Z3337⟩,⟨Z1105,Z1842,Z2659,Z3778⟩⟩,⟨⟨⟨Z451,Z4079,Z451,Z451⟩,Z1378,(R Z2112 u107 107),Z2840⟩,⟨⟨(R u70 Z676 70),Z4151,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1529,Z2346,(R (R u124 (R Z3104 u122 122) 124) u128 128)⟩,⟨(R u20 Z902 20),Z1687,(R u121 Z2519 121),Z3508⟩,⟨(R u71 Z1152 71),Z1889,Z2721,Z3827⟩⟩,⟨⟨⟨(R Z521 u67 67),Z4096,(R Z521 u67 67),(R Z521 u67 67)⟩,(R Z1422 u84 84),Z2223,(R u64 Z2867 64)⟩,⟨(R u71 Z730 71),Z1563,Z2374,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨Z1004,Z1733,Z2568,Z3575⟩,⟨Z1216,(R u70 Z1949 70),Z2754,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z4049,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1292,Z2011,Z2792⟩,⟨⟨Z577,Z4118,Z577,Z577⟩,(R Z1479 u125 125),Z2289,(R u57 Z2919 57)⟩,⟨(R Z791 u72 72),Z1587,(R Z2433 u107 107),(R u64 Z3279 64)⟩,⟨(R u6 Z1063 6),Z1799,(R Z2641 u123 123),Z3707⟩⟩,⟨⟨⟨(R u65 Z408 65),Z4066,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1350,(R Z2061 u72 72),Z2813⟩,⟨⟨(R Z628 u69 69),Z4136,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1513,(R Z2328 u125 125),(R u57 Z2953 57)⟩,⟨(R u20 Z858 20),(R Z1639 u128 128),(R Z2486 u128 128),Z3372⟩,⟨(R u7 Z1118 7),Z1848,Z2674,Z3784⟩⟩,⟨⟨⟨Z459,Z4083,Z459,Z459⟩,Z1387,Z2140,Z2845⟩,⟨⟨Z686,Z4156,Z686,Z686⟩,Z1533,Z2359,(R u57 Z3112 57)⟩,⟨Z935,Z1704,(R u121 Z2528 121),Z3517⟩,⟨Z1158,(R Z1900 u69 69),Z2733,Z3835⟩⟩,⟨⟨⟨(R (R Z526 u67 67) u107 107),Z4101,(R (R Z526 u67 67) u107 107),(R (R Z526 u67 67) u107 107)⟩,Z1450,Z2241,Z2888⟩,⟨Z745,Z1567,Z2379,Z3211⟩,⟨(R Z1025 u5 5),(R Z1743 u66 66),Z2579,Z3591⟩,⟨(R u57 Z1226 57),Z1958,Z2764,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z4020,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u121 Z1249 121),(R u71 Z1988 71),Z2780⟩,⟨⟨Z556,Z4106,Z556,Z556⟩,Z1457,(R u124 Z2265 124),Z2898⟩,⟨Z771,Z1573,(R Z2404 u43 43),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨Z1037,Z1752,(R Z2591 u122 122),Z3620⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4054,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1306,Z2038,Z2800⟩,⟨⟨Z596,(R (R Z4124 u43 43) u107 107),Z596,Z596⟩,Z1486,Z2304,(R u57 Z2925 57)⟩,⟨(R u65 Z828 65),Z1618,Z2465,Z3320⟩,⟨(R u70 Z1091 70),Z1827,Z2647,Z3715⟩⟩,⟨⟨⟨Z421,Z4071,Z421,Z421⟩,(R Z1371 u123 123),(R u57 Z2081 57),Z2833⟩,⟨⟨(R u70 Z661 70),Z4142,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1519,Z2334,(R u57 Z3012 57)⟩,⟨Z889,(R u65 Z1673 65),(R u57 Z2496 57),Z3384⟩,⟨(R u7 Z1129 7),Z1866,(R u124 Z2681 124),Z3792⟩⟩,⟨⟨⟨(R Z469 u66 66),Z4089,(R Z469 u66 66),(R Z469 u66 66)⟩,(R u124 Z1405 124),Z2158,Z2853⟩,⟨⟨(R u71 Z717 71),Z4163,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1546,Z2365,(R u57 Z3123 57)⟩,⟨(R (R Z947 u67 67) u84 84),Z1721,Z2541,Z3564⟩,⟨Z1191,(R u70 Z1935 70),Z2745,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u20 Z161 20),Z4024,(R u20 Z161 20),(R u20 Z161 20)⟩,(R u121 Z1257 121),(R u71 Z1997 71),Z2784⟩,⟨⟨Z563,Z4111,Z563,Z563⟩,Z1465,(R u124 Z2269 124),(R Z2907 u128 128)⟩,⟨Z778,Z1579,Z2416,(R u64 Z3266 64)⟩,⟨Z1045,Z1775,Z2615,Z3653⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4058,(R u1 Z370 1),(R u1 Z370 1)⟩,(R Z1319 u122 122),Z2043,Z2804⟩,⟨⟨Z612,(R (R Z4128 u43 43) u107 107),Z612,Z612⟩,Z1494,Z2315,(R u57 Z2929 57)⟩,⟨(R u65 Z835 65),Z1625,Z2472,Z3331⟩,⟨(R u70 Z1100 70),Z1837,Z2653,Z3763⟩⟩,⟨⟨⟨Z434,Z4076,Z434,Z434⟩,Z1375,(R u121 Z2100 121),Z2837⟩,⟨⟨(R u70 Z670 70),Z4147,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1525,Z2340,(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128)⟩,⟨(R (R Z897 u66 66) u84 84),(R u65 Z1681 65),(R u57 Z2503 57),Z3433⟩,⟨(R u71 Z1146 71),Z1883,(R u124 Z2690 124),Z3806⟩⟩,⟨⟨⟨Z480,Z4093,Z480,Z480⟩,(R u124 Z1414 124),(R Z2167 u122 122),Z2857⟩,⟨(R u71 Z726 71),Z1558,Z2369,Z3183⟩,⟨(R u20 Z975 20),Z1727,Z2564,Z3570⟩,⟨(R (R Z1210 u72 72) u84 84),(R u70 Z1944 70),(R Z2751 u125 125),Z3873⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4028,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,Z1263,(R u71 Z2003 71),Z2788⟩,⟨⟨Z570,Z4115,Z570,Z570⟩,(R Z1476 u125 125),Z2280,(R Z2911 u128 128)⟩,⟨(R Z787 u72 72),Z1584,(R Z2429 u107 107),(R u64 Z3273 64)⟩,⟨(R Z1054 u69 69),(R (R Z1796 u67 67) u107 107),Z2624,Z3689⟩⟩,⟨⟨⟨(R u65 Z402 65),Z4063,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1344,Z2054,Z2808⟩,⟨⟨Z622,Z4133,Z622,Z622⟩,Z1510,(R Z2325 u125 125),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨(R u20 Z847 20),(R Z1636 u128 128),Z2483,Z3339⟩,⟨Z1110,Z1844,(R u20 Z2660 20),Z3780⟩⟩,⟨⟨⟨Z453,(R (R Z4080 u43 43) u107 107),Z453,Z453⟩,(R u20 Z1380 20),Z2117,Z2841⟩,⟨⟨(R u70 Z677 70),Z4152,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1530,Z2356,(R u57 Z3106 57)⟩,⟨(R u20 Z905 20),Z1693,(R u121 Z2522 121),Z3509⟩,⟨(R u71 Z1153 71),Z1890,Z2722,Z3828⟩⟩,⟨⟨⟨(R (R Z522 u67 67) u107 107),Z4097,(R (R Z522 u67 67) u107 107),(R (R Z522 u67 67) u107 107)⟩,Z1428,Z2234,(R u64 Z2874 64)⟩,⟨(R u71 Z732 71),Z1564,Z2376,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨Z1013,Z1736,Z2570,Z3577⟩,⟨(R u57 Z1220 57),(R u70 Z1950 70),Z2755,Z3880⟩⟩⟩,⟨⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4050,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,Z1293,Z2016,Z2793⟩,⟨⟨Z578,Z4119,Z578,Z578⟩,(R Z1480 u125 125),Z2297,(R u57 Z2920 57)⟩,⟨(R u1 Z798 1),Z1589,Z2435,(R u64 Z3280 64)⟩,⟨(R u6 Z1069 6),Z1803,(R Z2642 u123 123),Z3708⟩⟩,⟨⟨⟨(R u65 Z409 65),(R (R Z4067 u43 43) u107 107),(R u65 Z409 65),(R u65 Z409 65)⟩,Z1353,(R Z2063 u72 72),Z2817⟩,⟨⟨(R Z631 u69 69),Z4138,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1514,Z2329,(R u57 Z2954 57)⟩,⟨(R u20 Z860 20),(R u1 Z1644 1),(R Z2487 u128 128),Z3373⟩,⟨(R u7 Z1120 7),Z1850,(R u124 Z2675 124),Z3786⟩⟩,⟨⟨⟨Z460,Z4084,Z460,Z460⟩,(R u20 Z1389 20),Z2141,Z2846⟩,⟨⟨(R u7 Z701 7),Z4157,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1534,Z2360,(R u57 Z3116 57)⟩,⟨Z937,Z1705,(R u121 Z2529 121),Z3521⟩,⟨Z1163,(R Z1901 u69 69),Z2736,Z3837⟩⟩,⟨⟨⟨Z527,Z4102,Z527,Z527⟩,Z1451,(R u124 Z2261 124),Z2889⟩,⟨Z746,Z1569,Z2381,(R u64 Z3220 64)⟩,⟨(R Z1027 u5 5),(R Z1744 u66 66),Z2580,Z3593⟩,⟨(R u57 Z1229 57),(R u7 Z1965 7),Z2765,Z4016⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z33 65),Z4021,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u121 Z1251 121),(R u71 Z1991 71),Z2781⟩,⟨⟨Z557,Z4107,Z557,Z557⟩,Z1459,(R u124 Z2266 124),Z2901⟩,⟨Z772,Z1575,Z2410,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨Z1039,(R (R Z1768 u3 3) u43 43),(R Z2592 u122 122),Z3644⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4055,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1307,Z2039,Z2801⟩,⟨⟨Z599,(R (R Z4125 u43 43) u107 107),Z599,Z599⟩,Z1487,Z2306,(R u57 Z2926 57)⟩,⟨(R u65 Z830 65),Z1619,Z2466,Z3321⟩,⟨(R u70 Z1093 70),Z1828,Z2648,Z3733⟩⟩,⟨⟨⟨Z425,Z4072,Z425,Z425⟩,(R Z1372 u123 123),(R u57 Z2083 57),Z2834⟩,⟨⟨(R u70 Z664 70),Z4143,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1520,Z2335,(R u57 Z3014 57)⟩,⟨(R (R Z892 u66 66) u84 84),(R u65 Z1675 65),(R u57 Z2497 57),Z3385⟩,⟨(R u71 Z1139 71),Z1869,(R u124 Z2684 124),Z3801⟩⟩,⟨⟨⟨(R Z471 u66 66),Z4090,(R Z471 u66 66),(R Z471 u66 66)⟩,Z1407,Z2161,Z2854⟩,⟨⟨(R u71 Z720 71),Z4164,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1547,Z2366,(R u57 Z3124 57)⟩,⟨(R (R Z948 u67 67) u84 84),Z1722,Z2548,Z3566⟩,⟨Z1193,(R u70 Z1938 70),(R Z2747 u125 125),Z3861⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z4025,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u121 Z1258 121),(R u71 Z1999 71),Z2785⟩,⟨⟨Z565,Z4112,Z565,Z565⟩,Z1466,(R Z2271 u107 107),Z2908⟩,⟨Z781,Z1581,Z2418,(R u64 Z3267 64)⟩,⟨Z1048,Z1778,Z2616,Z3656⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4059,(R u1 Z373 1),(R u1 Z373 1)⟩,(R Z1320 u122 122),Z2045,Z2805⟩,⟨⟨Z616,(R (R Z4130 u43 43) u107 107),Z616,Z616⟩,Z1505,Z2317,(R u121 Z2942 121)⟩,⟨(R u65 Z837 65),Z1630,Z2474,Z3333⟩,⟨(R u70 Z1102 70),Z1839,(R u20 Z2654 20),Z3775⟩⟩,⟨⟨⟨Z437,Z4077,Z437,Z437⟩,Z1376,(R u121 Z2107 121),Z2838⟩,⟨⟨(R u70 Z673 70),Z4148,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1526,Z2341,(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128)⟩,⟨Z898,(R u65 Z1684 65),(R u57 Z2505 57),Z3437⟩,⟨(R u71 Z1148 71),Z1884,(R Z2696 u84 84),Z3808⟩⟩,⟨⟨⟨Z503,Z4094,Z503,Z503⟩,(R u124 Z1417 124),(R Z2168 u122 122),Z2858⟩,⟨(R u71 Z727 71),Z1561,Z2371,Z3204⟩,⟨(R u20 Z976 20),Z1730,Z2565,Z3572⟩,⟨(R (R Z1212 u72 72) u84 84),(R u70 Z1946 70),(R Z2752 u125 125),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z4031,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1269,(R u71 Z2004 71),Z2790⟩,⟨⟨Z574,Z4116,Z574,Z574⟩,(R Z1477 u125 125),Z2285,(R u57 Z2914 57)⟩,⟨(R Z789 u72 72),Z1585,(R Z2430 u107 107),(R u64 Z3274 64)⟩,⟨Z1057,(R (R Z1797 u67 67) u107 107),Z2627,Z3690⟩⟩,⟨⟨⟨(R u65 Z403 65),Z4064,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1346,(R Z2059 u72 72),Z2811⟩,⟨⟨Z625,Z4134,Z625,Z625⟩,Z1511,(R Z2326 u125 125),(R u57 Z2951 57)⟩,⟨(R u20 Z849 20),(R Z1637 u128 128),(R Z2484 u128 128),Z3341⟩,⟨(R u7 Z1113 7),Z1846,(R u20 Z2663 20),Z3782⟩⟩,⟨⟨⟨Z454,Z4081,Z454,Z454⟩,(R u20 Z1383 20),Z2126,Z2843⟩,⟨⟨(R u70 Z679 70),Z4153,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1531,Z2357,(R u57 Z3110 57)⟩,⟨(R u20 Z907 20),Z1695,(R u121 Z2523 121),Z3512⟩,⟨(R u71 Z1155 71),Z1892,Z2729,Z3830⟩⟩,⟨⟨⟨(R (R Z524 u67 67) u107 107),Z4098,(R (R Z524 u67 67) u107 107),(R (R Z524 u67 67) u107 107)⟩,Z1430,Z2236,Z2882⟩,⟨Z735,Z1565,Z2377,(R (R Z3209 u122 122) u125 125)⟩,⟨Z1019,(R Z1741 u66 66),Z2571,Z3579⟩,⟨(R u57 Z1223 57),(R u70 Z1951 70),Z2758,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u7 Z296 7),Z4051,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1294,Z2028,Z2794⟩,⟨⟨Z579,Z4121,Z579,Z579⟩,Z1481,Z2299,(R u57 Z2921 57)⟩,⟨(R u65 Z821 65),Z1614,(R u64 Z2449 64),(R u64 Z3284 64)⟩,⟨(R u6 Z1071 6),Z1823,(R Z2644 u123 123),Z3710⟩⟩,⟨⟨⟨(R u65 Z411 65),Z4068,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1359,Z2064,Z2818⟩,⟨⟨Z633,Z4139,Z633,Z633⟩,Z1516,Z2330,(R u57 Z2955 57)⟩,⟨Z876,(R u1 Z1650 1),Z2488,Z3375⟩,⟨(R u7 Z1122 7),Z1851,Z2676,Z3787⟩⟩,⟨⟨⟨Z463,Z4085,Z463,Z463⟩,(R u20 Z1392 20),Z2145,Z2847⟩,⟨⟨(R u7 Z703 7),Z4158,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1535,Z2361,(R u57 Z3117 57)⟩,⟨Z939,Z1707,(R u121 Z2531 121),Z3524⟩,⟨(R u20 Z1174 20),(R Z1902 u69 69),Z2738,Z3839⟩⟩,⟨⟨⟨Z529,(R (R Z4103 u43 43) u107 107),Z529,Z529⟩,Z1453,Z2262,Z2891⟩,⟨Z758,Z1570,Z2382,Z3237⟩,⟨Z1032,(R Z1745 u66 66),Z2583,Z3598⟩,⟨(R u57 Z1231 57),(R u7 Z1971 7),Z2766,Z4017⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1835067 ok1835067)
