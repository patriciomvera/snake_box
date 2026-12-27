import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s2398580 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 61030076833839) (lf 155653) (lf 155653)) (node (lf 11476983971) (lf 14227767301) (lf 11476983971) (lf 11476983971)) (lf 17114341567) (lf 9150562459341049888920)) (node (node (lf 647215) (lf 679987) (lf 647215) (lf 647215)) (node (lf 3837174995301750308872) (lf 12885426193) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 56630687899719) (lf 123710025195735)) (node (node (lf 47830836387863) (lf 1157564758855778496) (lf 47830836387863) (lf 47830836387863)) (node (lf 35737416622121) (lf 136351522422836) (lf 35737416622121) (lf 35737416622121)) (lf 5436465223) (lf 59930430971941)) (node (node (lf 2214830101) (lf 3277119) (lf 2214830101) (lf 2214830101)) (node (lf 66524279136297) (lf 139653010145376) (lf 66524279136297) (lf 66524279136297)) (lf 120960776315076) (lf 136905372803301))) (node (node (node (lf 1089541) (lf 140203907735759) (lf 1089541) (lf 1089541)) (node (lf 125905424130211) (lf 16643981317) (lf 125905424130211) (lf 125905424130211)) (lf 35738289111072) (lf 999920078253801626)) (node (node (lf 663569) (lf 17249018041) (lf 663569) (lf 663569)) (node (lf 1342097980676988962) (lf 15704342545) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 1646665) (lf 9371954918371161129118)) (node (node (lf 7896026202252887867526) (lf 3195149) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 106114751766697) (lf 117660629778496) (lf 106114751766697) (lf 106114751766697)) (lf 16040714439) (lf 129757741613220)) (node (node (lf 6375612447) (lf 3211601) (lf 6375612447) (lf 6375612447)) (lf 106115288719529) (lf 14967054551) (lf 61030211084363))) (node (node (node (lf 1368199) (lf 62129856946225) (lf 1368199) (lf 1368199)) (node (lf 56628003282983) (lf 12885426183) (lf 56628003282983) (lf 56628003282983)) (lf 3615931174303144902723) (lf 6510321693)) (node (node (lf 10403111059) (lf 8188166236) (lf 10403111059) (lf 10403111059)) (node (lf 7315234853) (lf 123155503644696) (lf 7315234853) (lf 7315234853)) (lf 114912455598217) (lf 123710025179345)) (node (node (lf 88520954929301) (lf 3162391) (lf 88520954929301) (lf 88520954929301)) (node (lf 29140480991253) (lf 131954818023496) (lf 29140480991253) (lf 29140480991253)) (lf 132506252353743) (lf 1071984270166769830)) (node (node (lf 8191210140627843104918) (lf 3195245) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 7084382990303170461848) (lf 53332287332425) (lf 62129722712165))) (node (node (node (lf 630789) (lf 132507057660081) (lf 630789) (lf 630789)) (node (lf 127005875298467) (lf 15704342535) (lf 127005875298467) (lf 127005875298467)) (lf 97926681079912863791333380) (lf 53332690034719)) (node (node (lf 99516071190675) (lf 17114718399) (lf 99516071190675) (lf 99516071190675)) (node (lf 4228243499) (lf 126455112319016) (lf 4228243499) (lf 4228243499)) (lf 12175328519692063703115) (lf 9445746397715736690848)) (node (node (lf 1270031589472165906) (lf 3162407) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 279253966913945622) (lf 128657222615126) (lf 279253966913945622) (lf 279253966913945622)) (lf 1744981) (lf 66527500738601)) (node (node (lf 106113677893785) (lf 139269) (lf 106113677893785) (lf 106113677893785)) (lf 12953493661) (lf 123709622509721) (lf 130307900350637)))) (node (node (node (node (lf 548899) (lf 69826438291503) (lf 548899) (lf 548899)) (node (lf 55528088969251) (lf 14630469637) (lf 55528088969251) (lf 55528088969251)) (lf 140200686117023) (lf 3468402267056396386330)) (node (node (lf 1695889) (lf 2040023) (lf 1695889) (lf 1695889)) (node (lf 128105521160359) (lf 14227767313) (lf 128105521160359) (lf 128105521160359)) (lf 98531217785703672605851654) (lf 123710025162959)) (node (node (lf 84022336846697872777953286) (lf 3187075) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 62125695672361) (lf 116560447045686) (lf 62125695672361) (lf 62125695672361)) (lf 7449731147) (lf 486445941139456036)) (node (node (lf 10537361557) (lf 3195205) (lf 10537361557) (lf 10537361557)) (node (lf 66524816023605) (lf 136354743648356) (lf 66524816023605) (lf 66524816023605)) (lf 120960574849172) (lf 136904835899561))) (node (node (node (lf 565253) (lf 131407411994799) (lf 565253) (lf 565253)) (node (lf 99517413531813) (lf 139271) (lf 99517413531813) (lf 99517413531813)) (lf 17248559289) (lf 53332555817045)) (node (node (lf 1712273) (lf 141303956185305) (lf 1712273) (lf 1712273)) (node (lf 11611234467) (lf 16643981329) (lf 11611234467) (lf 11611234467)) (lf 44535120437257) (lf 53332690051153)) (node (node (lf 18143619768341) (lf 3326221) (lf 18143619768341) (lf 18143619768341)) (node (lf 7084346957107568115856) (lf 126456722931776) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 53331750412361) (lf 56631493189671)) (node (node (lf 6375596055) (lf 3178845) (lf 6375596055) (lf 6375596055)) (lf 136901614297257) (lf 999917878962077846) (lf 4501501009324950503466))) (node (node (node (lf 79790579942186610048679940) (lf 508967238281003056) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 56628540203047) (lf 14227767303) (lf 56628540203047) (lf 56628540203047)) (lf 111063963566275) (lf 123709890978005)) (node (node (lf 46730922074131) (lf 69827243532351) (lf 46730922074131) (lf 46730922074131)) (node (lf 15906218155) (lf 131951596797976) (lf 15906218155) (lf 15906218155)) (lf 119311039013001) (lf 141302345490593)) (node (node (lf 119307817394325) (lf 3162395) (lf 119307817394325) (lf 119307817394325)) (node (lf 29140413874196) (lf 119860995244116) (lf 29140413874196) (lf 29140413874196)) (lf 1080987069898670224) (lf 57731273498697)) (node (node (lf 53330676293663) (lf 3211631) (lf 53330676293663) (lf 53330676293663)) (lf 9150449853405299277976) (lf 48933972287513) (lf 7315742797))) (node (node (node (lf 9887797121271134814212) (lf 141303419117745) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8486322024707362447494) (lf 16643981319) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 125907571876035) (lf 69825498701903)) (node (node (lf 99516339658901) (lf 141304358969585) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879702699) (lf 139649252048936) (lf 11879702699) (lf 11879702699)) (lf 129207314768067) (lf 6778806339)) (node (node (lf 120407194837147) (lf 3162411) (lf 120407194837147) (lf 120407194837147)) (node (lf 12416639143) (lf 123159932829786) (lf 12416639143) (lf 12416639143)) (lf 51133264076821) (lf 62129453998121)) (node (node (lf 7084274890716363292816) (lf 10200743941) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 35738356211743) (lf 123709622493385) (lf 130307833233580)))) (node (node (node (node (lf 1597573) (lf 110621361574202983892762670) (lf 1597573) (lf 1597573)) (node (lf 55528357437477) (lf 15301640197) (lf 55528357437477) (lf 55528357437477)) (lf 17114325167) (lf 4501428942383386017818)) (node (node (lf 1433759) (lf 2089143) (lf 1433759) (lf 1433759)) (node (lf 101716705222793) (lf 14630469649) (lf 101716705222793) (lf 101716705222793)) (lf 127007486189767) (lf 140202833862815)) (node (node (lf 118207768879251) (lf 3285391) (lf 118207768879251) (lf 118207768879251)) (node (lf 91882494582086001678942224) (lf 125356540198966) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 14027448523) (lf 130307766132933)) (node (node (lf 1319069) (lf 3211591) (lf 1319069) (lf 1319069)) (node (lf 35737953443865) (lf 136354877866086) (lf 35737953443865) (lf 35737953443865)) (lf 52232641470487) (lf 132506789159081))) (node (node (node (lf 1613957) (lf 140203773452463) (lf 1613957) (lf 1613957)) (node (lf 6641602578041397330052) (lf 10200743943) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1597507) (lf 6241869909)) (node (node (lf 3422724115) (lf 1007707) (lf 3422724115) (lf 3422724115)) (node (lf 129204361715875) (lf 92369177608216) (lf 129204361715875) (lf 129204361715875)) (lf 3837319128084159971336) (lf 436900847076180048)) (node (node (lf 31337759301641) (lf 3260687) (lf 31337759301641) (lf 31337759301641)) (node (lf 3557187619) (lf 139650862661696) (lf 3557187619) (lf 3557187619)) (lf 62127843418185) (lf 468430992672604198)) (node (node (lf 12819112095) (lf 3342685) (lf 12819112095) (lf 12819112095)) (lf 136902151184565) (lf 66526426882133) (lf 130307900137643))) (node (node (node (lf 6198790635083801870468) (lf 132507192107185) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 96218610196643) (lf 14630469639) (lf 96218610196643) (lf 96218610196643)) (lf 46734412128323) (lf 1008927827197329564)) (node (node (lf 29139004497941) (lf 69827176415294) (lf 29139004497941) (lf 29139004497941)) (node (lf 1417381) (lf 100066832859176) (lf 1417381) (lf 1417381)) (lf 8560226109437932765320) (lf 123709890896033)) (node (node (lf 101715631349897) (lf 3211553) (lf 101715631349897) (lf 101715631349897)) (node (lf 1499191) (lf 128657088397396) (lf 1499191) (lf 1499191)) (lf 5704933443) (lf 62129454243881)) (node (node (lf 53330676293657) (lf 3342703) (lf 53330676293657) (lf 53330676293657)) (lf 12819194011) (lf 66526963769369) (lf 62129722662957))) (node (node (node (lf 1417349) (lf 9445818464107209818288) (lf 1417349) (lf 1417349)) (node (lf 22542605918217) (lf 10200743953) (lf 22542605918217) (lf 22542605918217)) (lf 1026930679425286276) (lf 52232909938719)) (node (node (lf 6641530511650192507012) (lf 141304358904001) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11745452199) (lf 116560312827956) (lf 11745452199) (lf 11745452199)) (lf 7315497035) (lf 6913024035)) (node (node (lf 120407194820755) (lf 3178801) (lf 120407194820755) (lf 120407194820755)) (node (lf 35737953558581) (lf 131956025983066) (lf 35737953558581) (lf 35737953558581)) (lf 414379549934632980) (lf 128108608659657)) (node (node (lf 2617548835) (lf 12080021509) (lf 2617548835) (lf 2617548835)) (lf 69823216672815) (lf 119311307448473) (lf 69826572574827)))) (node (node (node (node (lf 1335443) (lf 132507192090799) (lf 1335443) (lf 1335443)) (node (lf 88255274378863047984037892) (lf 15704342533) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1581121) (lf 122610245001371)) (node (node (lf 1187857) (lf 1144050660230742198) (lf 1187857) (lf 1187857)) (node (lf 8560081976655523119240) (lf 15301640209) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 8486430125394151096454) (lf 140202699612367)) (node (node (lf 100615985488019) (lf 3211529) (lf 100615985488019) (lf 100615985488019)) (node (lf 132503030849709) (lf 136351656640566) (lf 132503030849709) (lf 132503030849709)) (lf 13893198023) (lf 129757943210180)) (node (node (lf 1810589) (lf 3195211) (lf 1810589) (lf 1810589)) (node (lf 106115288719541) (lf 139653681234026) (lf 106115288719541) (lf 106115288719541)) (lf 423386749323591702) (lf 8855486620552901755048))) (node (node (node (lf 319495) (lf 9372026984762097385646) (lf 319495) (lf 319495)) (node (lf 1368103) (lf 12080021511) (lf 1368103) (lf 1368103)) (lf 6644342851) (lf 53332555767885)) (node (node (lf 5570224147) (lf 8255283293) (lf 5570224147) (lf 5570224147)) (node (lf 1417261) (lf 109961363914776) (lf 1417261) (lf 1417261)) (lf 110514274869385) (lf 436899747296051232)) (node (node (lf 3246879176145877778452) (lf 3195157) (lf 3246879176145877778452) (lf 3246879176145877778452)) (node (lf 11289650596080848748562) (lf 123158724870216) (lf 11289650596080848748562) (lf 11289650596080848748562)) (lf 101553901283135817486237712) (lf 15638257831)) (node (node (lf 14966579355) (lf 3277151) (lf 14966579355) (lf 14966579355)) (lf 106115288604825) (lf 53332287348761) (lf 1071986469458493610))) (node (node (node (lf 368657) (lf 141303419347177) (lf 368657) (lf 368657)) (node (lf 127005338443943) (lf 15301640199) (lf 127005338443943) (lf 127005338443943)) (lf 55530505183301) (lf 1826911)) (node (node (lf 83417800140907063963435012) (lf 17249067199) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3288719399) (lf 117659019165736) (lf 3288719399) (lf 3288719399)) (lf 1663051) (lf 9445746397716005191888)) (node (node (lf 7969822186296669536392) (lf 3195173) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 34638307680279) (lf 119861129461846) (lf 34638307680279) (lf 34638307680279)) (lf 5839151123) (lf 66528037642341)) (node (node (lf 123705863954589) (lf 57349) (lf 123705863954589) (lf 123705863954589)) (lf 1581213) (lf 136903762043093) (lf 7315693613))) (node (node (node (lf 385041) (lf 1007699) (lf 385041) (lf 385041)) (node (lf 2066251531580122365960) (lf 12080021521) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 47833655337027) (lf 69825364418591)) (node (node (lf 1237015) (lf 141303956119745) (lf 1237015) (lf 1237015)) (node (lf 16040452263) (lf 125356405981236) (lf 16040452263) (lf 16040452263)) (lf 6241755205) (lf 59930162520133)) (node (node (lf 1286173) (lf 3195187) (lf 1286173) (lf 1286173)) (node (lf 35737953558569) (lf 126458870415456) (lf 35737953558569) (lf 35737953558569)) (lf 121510599237829) (lf 132506789404841)) (node (node (lf 3422871587) (lf 12885426181) (lf 3422871587) (lf 3422871587)) (lf 11732696719070564040734) (lf 136904298930329) (lf 69826572574799))))) (node (node (node (node (node (lf 548869) (lf 69826438324303) (lf 548869) (lf 548869)) (node (lf 93469629776035) (lf 14228168788) (lf 93469629776035) (lf 93469629776035)) (lf 106115691372719) (lf 9150593986187843141784)) (node (node (lf 9961593105864873607174) (lf 67076786634802) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 97318121824421) (lf 12886089792) (lf 97318121824421) (lf 97318121824421)) (lf 56630687883331) (lf 123710025195727)) (node (node (lf 47832447000599) (lf 1157564758318907584) (lf 47832447000599) (lf 47832447000599)) (node (lf 62125695688745) (lf 139650057355316) (lf 62125695688745) (lf 62125695688745)) (lf 6376005711) (lf 57731139018789)) (node (node (lf 6241394717) (lf 3309887) (lf 6241394717) (lf 6241394717)) (node (lf 66524279136281) (lf 126459138850916) (lf 66524279136281) (lf 66524279136281)) (lf 990910679573102740) (lf 132506789388489))) (node (node (node (lf 73733) (lf 140203907735727) (lf 73733) (lf 73733)) (node (lf 99517413499043) (lf 16644087928) (lf 99517413499043) (lf 99517413499043)) (lf 292768064398032928) (lf 120960977551514)) (node (node (lf 1187977) (lf 16712016089) (lf 1187977) (lf 1187977)) (node (lf 1342130966160048171) (lf 15704662122) (lf 1342130966160048171) (lf 1342130966160048171)) (lf 44535120453701) (lf 9371954918370892693662)) (node (node (lf 7896026205551489900678) (lf 3244301) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 132503030833321) (lf 119859653066816) (lf 132503030833321) (lf 132503030833321)) (lf 16040845519) (lf 1892455)) (node (node (lf 4228112411) (lf 3342673) (lf 4228112411) (lf 4228112411)) (lf 106115288719513) (lf 14967038151) (lf 4501501009324950700106))) (node (node (node (lf 1630343) (lf 62129856716849) (lf 1630343) (lf 1630343)) (node (lf 56628540153895) (lf 12886007872) (lf 56628540153895) (lf 56628540153895)) (lf 13356277955) (lf 6241820749)) (node (node (lf 84672462880915) (lf 884828) (lf 84672462880915) (lf 84672462880915)) (node (lf 11879686315) (lf 125354526933016) (lf 11879686315) (lf 11879686315)) (lf 128107668906181) (lf 141302345490649)) (node (node (lf 84122774184073) (lf 3211543) (lf 84122774184073) (lf 84122774184073)) (node (lf 30789882757156) (lf 136352864600136) (lf 30789882757156) (lf 30789882757156)) (lf 132506252353737) (lf 1908841)) (node (node (lf 1318945) (lf 3309933) (lf 1318945) (lf 1318945)) (lf 9150449853405433594024) (lf 66526963769429) (lf 7584194667))) (node (node (node (lf 368669) (lf 141303419314385) (lf 368669) (lf 368669)) (node (lf 6715398561535624495238) (lf 15704580202) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 97926681115943859833552900) (lf 53332690001999)) (node (node (lf 117108257235091) (lf 17114587327) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228243495) (lf 128654135607336) (lf 4228243495) (lf 4228243495)) (lf 120410416439491) (lf 9445746396616225063072)) (node (node (lf 1270064574955225115) (lf 3211559) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 252231819058266134) (lf 131955757547606) (lf 252231819058266134) (lf 252231819058266134)) (lf 48933972369429) (lf 57731139051561)) (node (node (lf 123705863938201) (lf 1187845) (lf 123705863938201) (lf 123705863938201)) (lf 105565197271196) (lf 136903762043081) (lf 132507057823917)))) (node (node (node (node (lf 9518817198302440767492) (lf 110620845065368920025317422) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528357404707) (lf 14630821978) (lf 55528357404707) (lf 55528357404707)) (lf 12819292335) (lf 4501428942933745877018)) (node (node (lf 1302663) (lf 2039991) (lf 1302663) (lf 1302663)) (node (lf 128104447402121) (lf 14228267092) (lf 128104447402121) (lf 128104447402121)) (lf 113812943986883) (lf 140202833862871)) (node (node (lf 84023517438318590189256710) (lf 3195139) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 62126769446957) (lf 117659958689846) (lf 62126769446957) (lf 62126769446957)) (lf 6375989319) (lf 468429893160960036)) (node (node (lf 1286299) (lf 3227973) (lf 1286299) (lf 1286299)) (node (lf 31339638497305) (lf 139653278580836) (lf 31339638497305) (lf 31339638497305)) (lf 990910679573102740) (lf 128108474212521))) (node (node (node (lf 1122437) (lf 140203773485263) (lf 1122437) (lf 1122437)) (node (lf 125905692598437) (lf 1187847) (lf 125905692598437) (lf 125905692598437)) (lf 17248559281) (lf 6510321755)) (node (node (lf 1204243) (lf 1153058409375531192) (lf 1204243) (lf 1204243)) (node (lf 129204227498147) (lf 16644186232) (lf 129204227498147) (lf 129204227498147)) (lf 3837319128084159971396) (lf 53332690051105)) (node (node (lf 13745439023113) (lf 3162383) (lf 13745439023113) (lf 13745439023113)) (node (lf 8855234388183685070992) (lf 128655746220096) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 62127843434569) (lf 61029808136231)) (node (node (lf 6375858207) (lf 3195229) (lf 6375858207) (lf 6375858207)) (lf 136901614297241) (lf 1777753) (lf 4501492001575335968810))) (node (node (node (lf 79791760533807327459983364) (lf 508967238012370992) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 88858040197222780681601030) (lf 14228185172) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1613893) (lf 123709890977949)) (node (node (lf 29139004465171) (lf 69826438225983) (lf 29139004465171) (lf 29139004465171)) (node (lf 11879686309) (lf 136349643374616) (lf 11879686309) (lf 11879686309)) (lf 128107132035209) (lf 123709890961617)) (node (node (lf 101715094446217) (lf 3195163) (lf 101715094446217) (lf 101715094446217)) (node (lf 30789882642452) (lf 123159530176596) (lf 30789882642452) (lf 30789882642452)) (lf 1080987069898621072) (lf 57731273498665)) (node (node (lf 35736342732825) (lf 3244399) (lf 35736342732825) (lf 35736342732825)) (lf 1564843) (lf 66526426865689) (lf 7315742765))) (node (node (node (lf 1286289) (lf 9445818464107210014928) (lf 1286289) (lf 1286289)) (node (lf 8486322024707295297670) (lf 16644104312) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 125908377182403) (lf 69825498701855)) (node (node (lf 117108525703317) (lf 141304358969569) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879702695) (lf 100067638165556) (lf 11879702695) (lf 11879702695)) (lf 119860593516738) (lf 6778806307)) (node (node (lf 10537361555) (lf 3195179) (lf 10537361555) (lf 10537361555)) (node (lf 12282290327) (lf 125358956118106) (lf 12282290327) (lf 12282290327)) (lf 48933972254741) (lf 66527500509225)) (node (node (lf 8265006124671624773776) (lf 10201636888) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 69823350956087) (lf 136904298930389) (lf 131957302001836)))) (node (node (node (node (lf 1204359) (lf 132507192090855) (lf 1204359) (lf 1204359)) (node (lf 55528894308389) (lf 15301910628) (lf 55528894308389) (lf 55528894308389)) (lf 17114325151) (lf 122610379350219)) (node (node (lf 1695903) (lf 1892567) (lf 1695903) (lf 1695903)) (node (lf 128105521160329) (lf 14630920282) (lf 128105521160329) (lf 128105521160329)) (lf 127008023060679) (lf 122610245099727)) (node (node (lf 100615985504407) (lf 3326211) (lf 100615985504407) (lf 100615985504407)) (node (lf 91882494649641645491191824) (lf 126456051843126) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 14027448519) (lf 130307766132901)) (node (node (lf 14832378013) (lf 3227975) (lf 14832378013) (lf 14832378013)) (node (lf 66524816023593) (lf 139653412798566) (lf 66524816023593) (lf 66524816023593)) (lf 47834326425623) (lf 136904835670185))) (node (node (node (lf 1105927) (lf 9372026984762366017742) (lf 1105927) (lf 1105927)) (node (lf 8412490009117514285188) (lf 10201653272) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 4765294659) (lf 51133398294557)) (node (node (lf 5570207763) (lf 8523833451) (lf 5570207763) (lf 5570207763)) (node (lf 15772016811) (lf 98966247473176) (lf 15772016811) (lf 15772016811)) (lf 3837319128084159954952) (lf 436900847076180000)) (node (node (lf 48932092846103) (lf 3293455) (lf 48932092846103) (lf 48932092846103)) (node (lf 3557187603) (lf 116561655005256) (lf 3557187603) (lf 3557187603)) (lf 62128917192781) (lf 495453140528185382)) (node (node (lf 14966595743) (lf 3162463) (lf 14966595743) (lf 14966595743)) (lf 101716973658265) (lf 48934106603545) (lf 131407411765419))) (node (node (node (lf 7379382255801213173892) (lf 141303419363561) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 100616656707747) (lf 14630838362) (lf 100616656707747) (lf 100616656707747)) (lf 55530505150531) (lf 123160135155868)) (node (node (lf 46731190542357) (lf 69826371108926) (lf 46731190542357) (lf 46731190542357)) (node (lf 15906218149) (lf 105564391079976) (lf 15906218149) (lf 15906218149)) (lf 8560262138234951729288) (lf 141302345441489)) (node (node (lf 6789122479188201341064) (lf 3277089) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 34638441930775) (lf 131955623329876) (lf 34638441930775) (lf 34638441930775)) (lf 5704933395) (lf 66527500755017)) (node (node (lf 87045020344130017658339344) (lf 3252619) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 12752076954) (lf 66526426767385) (lf 7584194637))) (node (node (node (lf 1417373) (lf 9445818464106941382832) (lf 1417373) (lf 1417373)) (node (lf 26940786663433) (lf 10201735192) (lf 26940786663433) (lf 26940786663433)) (lf 1026937276495052932) (lf 69825364451407)) (node (node (lf 7822122132367603810436) (lf 141304358772929) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12819226795) (lf 117659824472116) (lf 12819226795) (lf 12819226795)) (lf 5436448837) (lf 7181459523)) (node (node (lf 14698143899) (lf 3211569) (lf 14698143899) (lf 14698143899)) (node (lf 31339772813353) (lf 136354072559706) (lf 31339772813353) (lf 31339772813353)) (lf 396363501956268052) (lf 128108608659625)) (node (node (lf 3422855203) (lf 12080685108) (lf 3422855203) (lf 3422855203)) (lf 69823216672799) (lf 136903762026649) (lf 69826572574823)))) (node (node (node (node (lf 1597587) (lf 140203907735783) (lf 1597587) (lf 1597587)) (node (lf 88255274414894044227608580) (lf 15704563818) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 35738356228129) (lf 122060556427466)) (node (node (lf 139273) (lf 2039929) (lf 139273) (lf 139273)) (node (lf 8560118005452542083208) (lf 15302008932) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 8486466154191170060422) (lf 140202699612319)) (node (node (lf 118208171532435) (lf 3227913) (lf 118208171532435) (lf 118208171532435)) (node (lf 106114751783081) (lf 139650191573046) (lf 106114751783081) (lf 106114751783081)) (lf 14966972619) (lf 129757943210148)) (node (node (lf 1302559) (lf 3244363) (lf 1302559) (lf 1302559)) (node (lf 101717107974313) (lf 136355548954736) (lf 101717107974313) (lf 101717107974313)) (lf 396364601467912214) (lf 9150634525732254580904))) (node (node (node (lf 581639) (lf 9372022478413690945710) (lf 581639) (lf 581639)) (node (lf 30239321546787) (lf 12080701492) (lf 30239321546787) (lf 30239321546787)) (lf 5033746499) (lf 6510321749)) (node (node (lf 3025491222364862709779) (lf 8188166236) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 7315234859) (lf 116558433779736) (lf 7315234859) (lf 7315234859)) (lf 128106595147913) (lf 123710025212113)) (node (node (lf 3246879172297385738248) (lf 3227925) (lf 3246879172297385738248) (lf 3246879172297385738248)) (node (lf 1482805) (lf 125357748158536) (lf 1482805) (lf 1482805)) (lf 101553901350691461298487312) (lf 16040911047)) (node (node (lf 12819095703) (lf 3318163) (lf 12819095703) (lf 12819095703)) (lf 136902151184553) (lf 66526426882121) (lf 129758144315562))) (node (node (node (lf 630801) (lf 132507057856721) (lf 630801) (lf 630801)) (node (lf 127005875314855) (lf 15301927012) (lf 127005875314855) (lf 127005875314855)) (lf 55531042054213) (lf 53332690034775)) (node (node (lf 83418980732527781374738436) (lf 141304358887647) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4228259887) (lf 119858042454056) (lf 4228259887) (lf 4228259887)) (lf 50033081278531) (lf 8302034753247350751392)) (node (node (lf 7969822190145161576584) (lf 3227941) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 30239992635415) (lf 123159664394326) (lf 30239992635415) (lf 30239992635415)) (lf 6107586627) (lf 62129454227529)) (node (node (lf 106113677910169) (lf 1105925) (lf 106113677910169) (lf 106113677910169)) (lf 1482925) (lf 119311441764505) (lf 110016382146554406048989228))) (node (node (node (lf 647185) (lf 1007667) (lf 647185) (lf 647185)) (node (lf 3837174995301750325284) (lf 12080783412) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 56629748359235) (lf 105784551419033653416149022)) (node (node (lf 30238247673875) (lf 141303419248833) (lf 30238247673875) (lf 30238247673875)) (node (lf 16040583343) (lf 126455917625396) (lf 16040583343) (lf 16040583343)) (lf 7315497029) (lf 59930162520101)) (node (node (lf 2214830107) (lf 3309875) (lf 2214830107) (lf 2214830107)) (node (lf 35737953558553) (lf 128657893703776) (lf 35737953558553) (lf 35737953558553)) (lf 121510599237781) (lf 136904835915977)) (node (node (lf 3615787041520735256611) (lf 12885991488) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 12953575607) (lf 136903761928345) (lf 69826572574767))))) (node (node (node (node (node (lf 286739) (lf 69826438324271) (lf 286739) (lf 286739)) (node (lf 1351717) (lf 14362001413) (lf 1351717) (lf 1351717)) (lf 140200686117047) (lf 1794139)) (node (node (lf 1302673) (lf 2089209) (lf 1302673) (lf 1302673)) (node (lf 101716705222823) (lf 13422362641) (lf 101716705222823) (lf 101716705222823)) (lf 56630687948871) (lf 140202833862875)) (node (node (lf 47832446984211) (lf 1157561459784024256) (lf 47832446984211) (lf 47832446984211)) (node (lf 62126769446959) (lf 105565330604086) (lf 62126769446959) (lf 62126769446959)) (lf 7449747535) (lf 59930162274341)) (node (node (lf 6241361941) (lf 3350935) (lf 6241361941) (lf 6241361941)) (node (lf 35737953542185) (lf 128658162139236) (lf 35737953542185) (lf 35737953542185)) (lf 120960776315028) (lf 132506789388457))) (node (node (node (lf 172037) (lf 140203773485287) (lf 172037) (lf 172037)) (node (lf 125905692565667) (lf 17046683653) (lf 125905692565667) (lf 125905692565667)) (lf 35737886392352) (lf 122060489179290)) (node (node (lf 1319057) (lf 16712016057) (lf 1319057) (lf 1319057)) (node (lf 11745468587) (lf 16107044881) (lf 11745468587) (lf 11745468587)) (lf 40136939708425) (lf 9371950412022486253726)) (node (node (lf 7896026205551422750854) (lf 3260685) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 132504104607917) (lf 123158187999296) (lf 132504104607917) (lf 132504104607917)) (lf 8781650092566125297862) (lf 61029942616135)) (node (node (lf 6375596059) (lf 3162451) (lf 6375596059) (lf 6375596059)) (lf 136902151184567) (lf 14967038103) (lf 4501501009324950700074))) (node (node (node (lf 1122313) (lf 62129722499121) (lf 1122313) (lf 1122313)) (node (lf 56628003266595) (lf 13422362631) (lf 56628003266595) (lf 56628003266595)) (lf 13624713411) (lf 6241820701)) (node (node (lf 1220629) (lf 2089087) (lf 1220629) (lf 1220629)) (node (lf 11611234469) (lf 126454038577176) (lf 11611234469) (lf 11611234469)) (lf 128106595131529) (lf 141302345490641)) (node (node (lf 119307817394327) (lf 3227927) (lf 119307817394327) (lf 119307817394327)) (node (lf 30789882757140) (lf 139651399532616) (lf 30789882757140) (lf 30789882757140)) (lf 1008921229322158224) (lf 62129454243941)) (node (node (lf 35736342749209) (lf 3342701) (lf 35736342749209) (lf 35736342749209)) (lf 9150449853405433594008) (lf 53332287332377) (lf 7315742821))) (node (node (node (lf 630813) (lf 141303419314353) (lf 630813) (lf 630813)) (node (lf 8486285992611741450374) (lf 16107044871) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 97926681115943860034904068) (lf 69825498701911)) (node (node (lf 117108525670547) (lf 140203773386943) (lf 117108525670547) (lf 117108525670547)) (node (lf 7449468967) (lf 131952670539816) (lf 7449468967) (lf 7449468967)) (lf 129206509461699) (lf 6913040483)) (node (node (lf 87421711769747) (lf 3227943) (lf 87421711769747) (lf 87421711769747)) (node (lf 279253966913847318) (lf 136353804124246) (lf 279253966913847318) (lf 279253966913847318)) (lf 51132995624981) (lf 66528037642313)) (node (node (lf 123708011454621) (lf 1089553) (lf 123708011454621) (lf 123708011454621)) (lf 1564735) (lf 119311441666201) (lf 131957302051044)))) (node (node (node (node (lf 1204357) (lf 110621361578709332567638062) (lf 1204357) (lf 1204357)) (node (lf 55528894275619) (lf 15033171973) (lf 55528894275619) (lf 55528894275619)) (lf 12819292319) (lf 4501428942933745811482)) (node (node (lf 1433735) (lf 2089191) (lf 1433735) (lf 1433735)) (node (lf 101716705222821) (lf 14362001425) (lf 101716705222821) (lf 101716705222821)) (lf 118210990497987) (lf 123710025162911)) (node (node (lf 87421443301523) (lf 3219847) (lf 87421443301523) (lf 87421443301523)) (node (lf 62126769446953) (lf 119858981978166) (lf 62126769446953) (lf 62126769446953)) (lf 7449731143) (lf 486444291670442020)) (node (node (lf 14832345243) (lf 3342661) (lf 14832345243) (lf 14832345243)) (node (lf 66524279119913) (lf 128658296356966) (lf 66524279119913) (lf 66524279119913)) (lf 1761367) (lf 136905372803273))) (node (node (node (lf 1220741) (lf 140203773485231) (lf 1220741) (lf 1220741)) (node (lf 125906229469349) (lf 1105937) (lf 125906229469349) (lf 125906229469349)) (lf 106115288670369) (lf 53332555816989)) (node (node (lf 1543675923) (lf 1040507) (lf 1543675923) (lf 1543675923)) (node (lf 15772000427) (lf 17046683665) (lf 15772000427) (lf 15772000427)) (lf 3246987285079943315464) (lf 53332555800609)) (node (node (lf 18143619768329) (lf 3211535) (lf 18143619768329) (lf 18143619768329)) (node (lf 8855301943827497320592) (lf 131954281152576) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 62128917192783) (lf 495453140528414790)) (node (node (lf 10805829787) (lf 3244381) (lf 10805829787) (lf 10805829787)) (lf 106115288703145) (lf 53332287348821) (lf 4501501008774590709802))) (node (node (node (lf 79791760605864921497911300) (lf 508966138500743216) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 88859811084653856798556166) (lf 14362001415) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 46734143692867) (lf 121510733455517)) (node (node (lf 46731190509587) (lf 69827176546398) (lf 46731190509587) (lf 46731190509587)) (node (lf 1450157) (lf 139648178307096) (lf 1450157) (lf 1450157)) (lf 8560262142083443769540) (lf 141302345474265)) (node (node (lf 119307280490633) (lf 3277083) (lf 119307280490633) (lf 119307280490633)) (node (lf 12416622741) (lf 125358553464916) (lf 12416622741) (lf 12416622741)) (lf 5839167571) (lf 66528037642343)) (node (node (lf 53328528777241) (lf 3285391) (lf 53328528777241) (lf 53328528777241)) (lf 1564827) (lf 66526963769417) (lf 7584194661))) (node (node (node (lf 1417361) (lf 9445818464107210014896) (lf 1417361) (lf 1417361)) (node (lf 1384489) (lf 17046683655) (lf 1384489) (lf 1384489)) (lf 125908377215173) (lf 52232909938767)) (node (node (lf 117110136316053) (lf 141304358969537) (lf 117110136316053) (lf 117110136316053)) (node (lf 12819243183) (lf 105565196386356) (lf 12819243183) (lf 12819243183)) (lf 128656686538946) (lf 7181492323)) (node (node (lf 120407060603027) (lf 3244331) (lf 120407060603027) (lf 120407060603027)) (node (lf 855785096552431766) (lf 126458467762266) (lf 855785096552431766) (lf 855785096552431766)) (lf 51132995510293) (lf 132506789404901)) (node (node (lf 8265006124671490523280) (lf 11274616837) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 69823350956079) (lf 123709622493337) (lf 1957999)))) (node (node (node (node (lf 1335431) (lf 140203907735787) (lf 1335431) (lf 1335431)) (node (lf 55528894341157) (lf 15435874309) (lf 55528894341157) (lf 55528894341157)) (lf 140200551833759) (lf 122610379350171)) (node (node (lf 1695919) (lf 1892535) (lf 1695919) (lf 1695919)) (node (lf 6789194545579406164104) (lf 15033171985) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 127007486173379) (lf 140202699612375)) (node (node (lf 118208171548823) (lf 3350935) (lf 118208171548823) (lf 118208171548823)) (node (lf 91882494649641645356941328) (lf 128655075131446) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 14966989007) (lf 128108474179749)) (node (node (lf 1286293) (lf 3342663) (lf 1286293) (lf 1286293)) (node (lf 66524816023577) (lf 131957099724906) (lf 66524816023577) (lf 66524816023577)) (lf 52232641372183) (lf 9150666052579048063176))) (node (node (node (lf 73735) (lf 9372026984762366017710) (lf 73735) (lf 73735)) (node (lf 8412526040113556504708) (lf 11274616839) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 5033730115) (lf 6241869901)) (node (node (lf 1812127763) (lf 8523833435) (lf 1812127763) (lf 1812127763)) (node (lf 15771984035) (lf 100065759117336) (lf 15771984035) (lf 15771984035)) (lf 114912455614661) (lf 436900847076114464)) (node (node (lf 18143619751945) (lf 3326223) (lf 18143619751945) (lf 18143619751945)) (node (lf 3691405347) (lf 117661166649416) (lf 3691405347) (lf 3691405347)) (lf 62128917192777) (lf 495452590436827174)) (node (node (lf 10671579287) (lf 3211615) (lf 10671579287) (lf 10671579287)) (lf 136901614280873) (lf 53332287348809) (lf 130857723322570))) (node (node (node (lf 7379454313395251101828) (lf 132507192074449) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 127004935774371) (lf 15033171975) (lf 127004935774371) (lf 127004935774371)) (lf 55531042021443) (lf 121510666338460)) (node (node (lf 46732801155093) (lf 17249067247) (lf 46732801155093) (lf 46732801155093)) (node (lf 1941677) (lf 109962437656616) (lf 1941677) (lf 1941677)) (lf 8560262142083443769480) (lf 141302345441441)) (node (node (lf 7969714099905612644488) (lf 3326241) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 31339772698647) (lf 136353669906516) (lf 31339772698647) (lf 31339772698647)) (lf 6107619411) (lf 66527500754985)) (node (node (lf 87046200935750735069642768) (lf 3187075) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 1581237) (lf 123709622509781) (lf 7584194605))) (node (node (node (lf 94568470151300) (lf 9445818463007429755056) (lf 94568470151300) (lf 94568470151300)) (node (lf 57727649128487) (lf 11274616849) (lf 57727649128487) (lf 57727649128487)) (lf 1026937276696404100) (lf 69825364451359)) (node (node (lf 7822230220957683957892) (lf 141303956250849) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16040452267) (lf 119858847760436) (lf 16040452267) (lf 16040452267)) (lf 6241787981) (lf 7181459491)) (node (node (lf 14698111123) (lf 3244337) (lf 14698111123) (lf 14698111123)) (node (lf 31339772813337) (lf 139652607492186) (lf 31339772813337) (lf 31339772813337)) (lf 414377900465750036) (lf 136905372803303)) (node (node (lf 6644080675) (lf 12214255621) (lf 6644080675) (lf 6644080675)) (lf 11732417495893667069982) (lf 136904298930377) (lf 62129856897103)))) (node (node (node (node (lf 1597603) (lf 132507192058063) (lf 1597603) (lf 1597603)) (node (lf 95119098552483) (lf 16107044869) (lf 95119098552483) (lf 95119098552483)) (lf 35738356162593) (lf 999920078253801626)) (node (node (lf 270353) (lf 17249018089) (lf 270353) (lf 270353)) (node (lf 8560118009301034123400) (lf 15435874321) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 8486466157489772093574) (lf 140202699579551)) (node (node (lf 118209782145171) (lf 3326217) (lf 118209782145171) (lf 118209782145171)) (node (lf 132503030849705) (lf 109964048269376) (lf 132503030849705) (lf 132503030849705)) (lf 16040714443) (lf 1062977070777794724)) (node (node (lf 2214846487) (lf 3342667) (lf 2214846487) (lf 2214846487)) (node (lf 101717107974297) (lf 139654083887216) (lf 101717107974297) (lf 101717107974297)) (lf 423386749323493398) (lf 9150666052579047833768))) (node (node (node (lf 1122439) (lf 1974385) (lf 1122439) (lf 1122439)) (node (lf 56627600613411) (lf 12214255623) (lf 56627600613411) (lf 56627600613411)) (lf 5570617411) (lf 53332555767837)) (node (node (lf 10134659219) (lf 999532) (lf 10134659219) (lf 10134659219)) (node (lf 3288703013) (lf 117657945423896) (lf 3288703013) (lf 3288703013)) (lf 119311039013061) (lf 141302345490653)) (node (node (lf 3246879176145877778440) (lf 3277077) (lf 3246879176145877778440) (lf 3246879176145877778440)) (node (lf 31339638579237) (lf 126457259802696) (lf 31339638579237) (lf 31339638579237)) (lf 123709085573321) (lf 16040911015)) (node (node (lf 14966579351) (lf 3342687) (lf 14966579351) (lf 14966579351)) (lf 136902151184537) (lf 48934106505241) (lf 130857655943338))) (node (node (node (lf 237573) (lf 141303419347153) (lf 237573) (lf 237573)) (node (lf 100617059360931) (lf 15435874311) (lf 100617059360931) (lf 100617059360931)) (lf 55531042086981) (lf 53332690034767)) (node (node (lf 83418980840616371454885892) (lf 141304358756543) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 7449485359) (lf 123156577386536) (lf 7449485359) (lf 7449485359)) (lf 12175256455500821782594) (lf 9445746397716005191840)) (node (node (lf 7969822190145161560200) (lf 3309861) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 34638307581975) (lf 125358687682646) (lf 34638307581975) (lf 34638307581975)) (lf 6107586579) (lf 62129454227497)) (node (node (lf 123705863954585) (lf 1089543) (lf 123705863954585) (lf 123705863954585)) (lf 1482909) (lf 123709622509769) (lf 132507057873125))) (node (node (node (lf 385055) (lf 811091) (lf 385055) (lf 385055)) (node (lf 3837174991453258285064) (lf 12214255633) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 47834058006599) (lf 105785658228184424664121374)) (node (node (lf 47830433718291) (lf 1157564758855909600) (lf 47830433718291) (lf 47830433718291)) (node (lf 8781505959783715651750) (lf 128654940913716) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 7315628109) (lf 55531981545509)) (node (node (lf 1946378261) (lf 3162431) (lf 1946378261) (lf 1946378261)) (node (lf 66524816023607) (lf 131956428636256) (lf 66524816023607) (lf 66524816023607)) (lf 119311307415701) (lf 136904835915945)) (node (node (lf 11208532131) (lf 13422362629) (lf 11208532131) (lf 11208532131)) (lf 12953575599) (lf 9150593986187843240136) (lf 69826438324327))))) (node (node (node (node (node (lf 548883) (lf 69826438291535) (lf 548883) (lf 548883)) (node (lf 29139809902627) (lf 14362386518) (lf 29139809902627) (lf 29139809902627)) (lf 140200686117039) (lf 4501428942933745877066)) (node (node (lf 1433745) (lf 2040039) (lf 1433745) (lf 1433745)) (node (lf 97318121824393) (lf 13422960712) (lf 97318121824393) (lf 97318121824393)) (lf 98530627489893313900199942) (lf 123710025195679)) (node (node (lf 47832447049751) (lf 3162371) (lf 47832447049751) (lf 47832447049751)) (node (lf 35737416605737) (lf 109963377180726) (lf 35737416605737) (lf 35737416605737)) (lf 6375989323) (lf 486445941139456068)) (node (node (lf 10805813403) (lf 3178821) (lf 10805813403) (lf 10805813403)) (node (lf 35737953542169) (lf 131956697071716) (lf 35737953542169) (lf 35737953542169)) (lf 118761551593620) (lf 136904835899593))) (node (node (node (lf 303109) (lf 131407411994831) (lf 303109) (lf 303109)) (node (lf 125906229436579) (lf 17046741118) (lf 125906229436579) (lf 125906229436579)) (lf 12953575609) (lf 1810525)) (node (node (lf 1450129) (lf 16711884985) (lf 1450129) (lf 1450129)) (node (lf 129204361732267) (lf 16107315312) (lf 129204361732267) (lf 129204361732267)) (lf 44535120453641) (lf 1843297)) (node (node (lf 1253401) (lf 3293453) (lf 1253401) (lf 1253401)) (node (lf 132504104607913) (lf 125357211287616) (lf 132504104607913) (lf 132504104607913)) (lf 1712209) (lf 61029808365639)) (node (node (lf 4228112407) (lf 3227987) (lf 4228112407) (lf 4228112407)) (lf 101717107875993) (lf 14430036119) (lf 4058770143806306730026))) (node (node (node (lf 40134926082057) (lf 508967238281003088) (lf 40134926082057) (lf 40134926082057)) (node (lf 56628540137507) (lf 13422878792) (lf 56628540137507) (lf 56628540137507)) (lf 13624729795) (lf 105180088500219139439820828)) (node (node (lf 29138736029715) (lf 69827243663423) (lf 29138736029715) (lf 29138736029715)) (node (lf 1417387) (lf 128653061865496) (lf 1417387) (lf 1417387)) (lf 128107668971721) (lf 123710025113761)) (node (node (lf 88520954912905) (lf 3277079) (lf 88520954912905) (lf 88520954912905)) (node (lf 252230719546621972) (lf 117661971955796) (lf 252230719546621972) (lf 252230719546621972)) (lf 1080978823360086160) (lf 66527500755045)) (node (node (lf 53328528793625) (lf 3162479) (lf 53328528793625) (lf 53328528793625)) (lf 9150449853405433495704) (lf 66526426865737) (lf 59930565189709))) (node (node (node (lf 630829) (lf 132506789224625) (lf 630829) (lf 630829)) (node (lf 8486322021408760414342) (lf 16107233392) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 117111478853827) (lf 53332690001951)) (node (node (lf 117110136283283) (lf 1153061708313116862) (lf 117110136283283) (lf 117110136283283)) (node (lf 7449600047) (lf 136350717116456) (lf 7449600047) (lf 7449600047)) (lf 129207314800843) (lf 7181475939)) (node (node (lf 10671595675) (lf 3309863) (lf 10671595675) (lf 10671595675)) (node (lf 105015777091735) (lf 139652339056726) (lf 105015777091735) (lf 105015777091735)) (lf 46734814781461) (lf 66528037642281)) (node (node (lf 123708011454617) (lf 1187973) (lf 123708011454617) (lf 123708011454617)) (lf 35738356211759) (lf 136903762043033) (lf 131957302050988)))) (node (node (node (node (lf 1335429) (lf 110621361578709332299202606) (lf 1335429) (lf 1335429)) (node (lf 29140078370853) (lf 15033475168) (lf 29140078370853) (lf 29140078370853)) (lf 17114325175) (lf 4501419935184131276826)) (node (node (lf 1695879) (lf 2089175) (lf 1695879) (lf 1695879)) (node (lf 128105521160357) (lf 14362484822) (lf 128105521160357) (lf 128105521160357)) (lf 127007083520195) (lf 140202833862863)) (node (node (lf 100615582834835) (lf 3227907) (lf 100615582834835) (lf 100615582834835)) (node (lf 91880723694654925561987088) (lf 123157516910646) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 7449862223) (lf 486445941139210276)) (node (node (lf 10805813397) (lf 3162439) (lf 10805813397) (lf 10805813397)) (node (lf 66524279119897) (lf 131956831289446) (lf 66524279119897) (lf 66524279119897)) (lf 52232641470535) (lf 136905372803241))) (node (node (node (lf 1351813) (lf 140203773452495) (lf 1351813) (lf 1351813)) (node (lf 125906229502117) (lf 1187975) (lf 125906229502117) (lf 125906229502117)) (lf 9445602264933327044768) (lf 51133398294605)) (node (node (lf 1812111379) (lf 1007723) (lf 1812111379) (lf 1812111379)) (node (lf 11745452195) (lf 17046839422) (lf 11745452195) (lf 11745452195)) (lf 3837319124235667931144) (lf 53332555735073)) (node (node (lf 48930482233367) (lf 3244303) (lf 48930482233367) (lf 48930482233367)) (node (lf 3691421747) (lf 136352327729216) (lf 3691421747) (lf 3691421747)) (lf 53331750395977) (lf 495453140528414758)) (node (node (lf 10805829783) (lf 3277149) (lf 10805829783) (lf 10805829783)) (lf 106115288703129) (lf 48934106603593) (lf 131407546245323))) (node (node (node (lf 110512261243017) (lf 132507192107217) (lf 110512261243017) (lf 110512261243017)) (node (lf 88859811120685952352403462) (lf 14362402902) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 55530236715075) (lf 123709890928797)) (node (node (lf 46732801122323) (lf 69827176546366) (lf 46732801122323) (lf 46732801122323)) (node (lf 15906250925) (lf 98967321215016) (lf 15906250925) (lf 15906250925)) (lf 7969930299079227113608) (lf 141302345474257)) (node (node (lf 119309428007061) (lf 3178785) (lf 119309428007061) (lf 119309428007061)) (node (lf 101167217803412) (lf 126458065109076) (lf 101167217803412) (lf 101167217803412)) (lf 6107603027) (lf 62129454243913)) (node (node (lf 53330676293661) (lf 3309935) (lf 53330676293661) (lf 53330676293661)) (lf 1400987) (lf 53332287234073) (lf 62129722662989))) (node (node (node (lf 1286277) (lf 8892402629997261095088) (lf 1286277) (lf 1286277)) (node (lf 26940786663461) (lf 17046757502) (lf 26940786663461) (lf 26940786663461)) (lf 954873085387358340) (lf 69825364451415)) (node (node (lf 117110136348821) (lf 141304358904033) (lf 117110136348821) (lf 117110136348821)) (node (lf 16040468655) (lf 109963242962996) (lf 16040468655) (lf 16040468655)) (lf 6241755211) (lf 6913024067)) (node (node (lf 14698127515) (lf 3309867) (lf 14698127515) (lf 14698127515)) (node (lf 1515577) (lf 128657491050586) (lf 1515577) (lf 1515577)) (lf 414379549934633028) (lf 136904835916005)) (node (node (lf 1335331) (lf 11275378728) (lf 1335331) (lf 1335331)) (lf 69823350956063) (lf 136903762026697) (lf 62129856929895)))) (node (node (node (node (lf 1597575) (lf 132507192090831) (lf 1597575) (lf 1597575)) (node (lf 88253503491431971867082756) (lf 15436128358) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 9371810785588483047582) (lf 121510733373595)) (node (node (lf 927837191354318982) (lf 1761463) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 8560118009301034123428) (lf 15033573472) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 7896134315035445444742) (lf 122610245099679)) (node (node (lf 118209782161559) (lf 3178761) (lf 118209782161559) (lf 118209782161559)) (node (lf 97318524526761) (lf 131953610063926) (lf 97318524526761) (lf 97318524526761)) (lf 16040730831) (lf 130307497435301)) (node (node (lf 14832345237) (lf 3162443) (lf 14832345237) (lf 14832345237)) (node (lf 66524279021593) (lf 136355146301546) (lf 66524279021593) (lf 66524279021593)) (lf 423386749323591750) (lf 9150666052579048063144))) (node (node (node (lf 188423) (lf 8855513644349823500462) (lf 188423) (lf 188423)) (node (lf 8412526040113757855876) (lf 11275395112) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 5570601027) (lf 6241869853)) (node (node (lf 3422740499) (lf 8255266907) (lf 3422740499) (lf 3422740499)) (node (lf 1053937981860438178) (lf 105563317338136) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 128106595147973) (lf 436900846807679008)) (node (node (lf 48930482233365) (lf 3178773) (lf 48930482233365) (lf 48930482233365)) (node (lf 3691405331) (lf 119860189937736) (lf 3691405331) (lf 3691405331)) (lf 101553310987325458780586000) (lf 16040927463)) (node (node (lf 12819095707) (lf 3244383) (lf 12819095707) (lf 12819095707)) (lf 136901614280857) (lf 66526963769431) (lf 130857723322538))) (node (node (node (lf 237585) (lf 141303419363537) (lf 237585) (lf 237585)) (node (lf 100617059377319) (lf 15033491552) (lf 100617059377319) (lf 100617059377319)) (lf 46734412161093) (lf 123160135106716)) (node (node (lf 46732801187861) (lf 17249067231) (lf 46732801187861) (lf 46732801187861)) (node (lf 1433647) (lf 116559507521576) (lf 1433647) (lf 1433647)) (lf 8560262142083443753096) (lf 141302345375905)) (node (node (lf 7969822190145161576596) (lf 3178789) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 34638307680295) (lf 139652204838996) (lf 34638307680295) (lf 34638307680295)) (lf 5839151171) (lf 57731273269289)) (node (node (lf 87046201075363972919820304) (lf 3219847) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 1581229) (lf 119311441764553) (lf 7315693645))) (node (node (node (lf 253969) (lf 1007715) (lf 253969) (lf 253969)) (node (lf 26940786647049) (lf 11275477032) (lf 26940786647049) (lf 26940786647049)) (lf 1630279) (lf 69825364418639)) (node (node (lf 7822230220957885309060) (lf 141303956250817) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12819226791) (lf 123157382692916) (lf 12819226791) (lf 12819226791)) (lf 7315529805) (lf 1876069)) (node (node (lf 981871590655615122) (lf 3309873) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 66524279136309) (lf 125359358771296) (lf 66524279136309) (lf 66524279136309)) (lf 414379549934518292) (lf 132506789404873)) (node (node (lf 2886000675) (lf 12214902838) (lf 2886000675) (lf 2886000675)) (lf 11732696719620923834398) (lf 123709622395033) (lf 62129856897071)))) (node (node (node (node (lf 873787397950718084) (lf 132507192058031) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 99517145063587) (lf 16107217008) (lf 99517145063587) (lf 99517145063587)) (lf 35738289111088) (lf 122060556427418)) (node (node (lf 401425) (lf 17249018073) (lf 401425) (lf 401425)) (node (lf 8560118009301034107016) (lf 15436226662) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 8486466157489704943750) (lf 8265145767599913156766)) (node (node (lf 6715326495144419672198) (lf 3178765) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 132504104607919) (lf 116561118134336) (lf 132504104607919) (lf 132504104607919)) (lf 14966972615) (lf 127558718357668)) (node (node (lf 4228128799) (lf 3178833) (lf 4228128799) (lf 4228128799)) (node (lf 136901614297269) (lf 139654620758136) (lf 136901614297269) (lf 136901614297269)) (lf 423386199232135190) (lf 1925227))) (node (node (node (lf 1237127) (lf 62129856946257) (lf 1237127) (lf 1237127)) (node (lf 30239724216359) (lf 12214919222) (lf 30239724216359) (lf 30239724216359)) (lf 6644359235) (lf 6510321741)) (node (node (lf 10403094675) (lf 999516) (lf 10403094675) (lf 10403094675)) (node (lf 7315267629) (lf 119856968712216) (lf 7315267629) (lf 7315267629)) (lf 128107132035269) (lf 123710025212065)) (node (node (lf 3246879176145877762056) (lf 3326229) (lf 3246879176145877762056) (lf 3246879176145877762056)) (node (lf 31339638579221) (lf 128656283091016) (lf 31339638579221) (lf 31339638579221)) (lf 132505178595529) (lf 131407143297191)) (node (node (lf 14966841503) (lf 3178861) (lf 14966841503) (lf 14966841503)) (lf 136901614182553) (lf 66526426882073) (lf 1941613))) (node (node (node (lf 368645) (lf 141303419347121) (lf 368645) (lf 368645)) (node (lf 127005338427555) (lf 15436144742) (lf 127005338427555) (lf 127005338427555)) (lf 97926090784102505085681668) (lf 69825498701915)) (node (node (lf 86321931657363) (lf 17114718431) (lf 86321931657363) (lf 86321931657363)) (node (lf 3154468903) (lf 125355600674856) (lf 3154468903) (lf 3154468903)) (lf 12175328513094859710530) (lf 9445746397716005126304)) (node (node (lf 1269787) (lf 3326245) (lf 1269787) (lf 1269787)) (node (lf 279253966913945638) (lf 126458199326806) (lf 279253966913945638) (lf 279253966913945638)) (lf 102157552558725185994768402) (lf 66527500738633)) (node (node (lf 123708011454623) (lf 1106053) (lf 123708011454623) (lf 123708011454623)) (lf 12953493677) (lf 136904298930391) (lf 132507057873069))) (node (node (node (lf 647199) (lf 811059) (lf 647199) (lf 647199)) (node (lf 3837174995301750325256) (lf 12215001142) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 56630151028807) (lf 105785658223678075989245982)) (node (node (lf 30238650343447) (lf 1157564758855909568) (lf 30238650343447) (lf 30238650343447)) (node (lf 1450033) (lf 131953475846196) (lf 1450033) (lf 1450033)) (lf 1695823) (lf 59930430971973)) (node (node (lf 6241361947) (lf 3211583) (lf 6241361947) (lf 6241361947)) (node (lf 31339772715033) (lf 136354475212896) (lf 31339772715033) (lf 31339772715033)) (lf 121510330671253) (lf 128108608430249)) (node (node (lf 11476967587) (lf 13422862408) (lf 11476967587) (lf 11476967587)) (lf 12953575583) (lf 9150593986187843240088) (lf 61030076833871))))))
set_option maxRecDepth 524288 in
private def p2398580 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x23f43328c77119a0f943fe8c83143227b43ee8c3080bf009c012805f069627c202fc9f5112228945108895142a00940118c4f027e28040e88a0d18fe01840e188bf117a189c02f8a1d0fe630bc466841d0cb2212c29386de80c3225450a8023004a224409f8a25083222f447f805f907a30b4508806100be009c01187bf186227b4140841d119e30d43fe89350fb624544e24c31845a1e1438d4c258dda1d3460cc4810e5924464888c191409244650289111926322c510838f1885244650289111925307e2818c6c922327c46188c8b144204cc07c80ff184a0e0c5028893111e285451283eb140a01844f08029004a008c61a892b12622424488899f1372233c468813f0fe6201c32c81c303a2287433d8a0d0a76307c50085d50b521b8423b854318e526ce4ea89b2986327c46188c8498a700a4011876518a530c664580ff026603e45108383140a00a40128023027e07445068c310baa28042b98c1f110231a44f089d907d6233c468835f0a1e19ec1728c8f937a31860418915126930c6011802514420e0c09f81d1141a070c20c8a0500c2017c4f08029111e289447f83eb107a30c446886590a1e224c2d48a1508ee30d43fe892b12622424488899f137e26e429d867b095a307c4fe8a010a86318436d8c2d0c4e1f6c45d4c8b9916040c44589f498eb234c21188430d6d319e29a86b698cb22042b94c6388861262629c535096504ce63a8a050266306644788ad14492ee60ba83d28267281409985ab01f2322c51085cb0ba2174c4478a01141a27f45128c8f13f2314c44b889313ea28541ae83591772324450e4bb9804e00940118c19068e30b413e89f1142227b43c18bb89833278c01087430eaa1d1c4f68a11064e11b460c871f03ca08ac03a4c5398c6223c51285d1141a174c4fe85cb140204cc44b889313ea28546338c4313e231840138023119e31946294c6381f2223c51285d1141a16ac47d8a1d112e224c63189f5142a0d74648c74d0fe61ccc46684770cb216a2647cc8b144228144478a25192a324c4478a250ba228342e989fd0b962804099812f1126285464888cf0fe628742a18c8e992b28141f58c93912e27d2648cc61188627c2647c8cf185a108c3f687fd14220bfc50c8783191b1f744374c8b91122812644c8071199321e1c78395190b30944f84c83804e008c1cc836d112a08e450a875504f93206236871898ff1d4c63089fc98fb1fcc63dc6e50e5931e6372873098ef19944684c75820627d42df888b144131ce25689fc98e30bdc04b4c6f8cd21adc636c505119931ae1ec83d700e9319e6338c69911e2892633c889144217442e98a0d13fa224c50a824313da233c632c7ed0fe628742a18791064e21ca631c8931112285451085d1141a23ec6178a1c98c31d0c3a3875514222ee44f64c5f88da1c7a62ec7fd0e6925264ea894898b706fc20b4c4591a2143c467494b93ae252a61ec399112a22442178a15144a30f433289ed119a0c9c6224c598b2e14344664c578ff2233262ac327085d314e13e89ec98a3009c012834a989f00a40128c4a989b1bb43974c4b8a9a15ca624c693188f139c3124c1f8052009460f4c458fe62872621c027004a31061978346987f197c4684c3d8eaa009c011827c986b27844ec88d1119e143c61a4c3b89d2189261cc39b06d930de324861e986b20240414c3387760c9c14e4c1993c600842ee854311f61b8c43a87e3183130c647788cf144930be3f988ce985b1b9401480270e1530ae31588be985311fc396496593a62592613c46d09ad2436041892d121a252c0b04c2587aa27e2611c4850b2e143c396499393a6264a610c5550cda12142cb4c1f8a9e15ca60ec32f06e60d1a60dc5851833066403a4c1788b61c2a60ac6e50e11304e0cc865298231c6c607c7e300e93036237871e98170ad43de4c0990261ef2603c6e70f8a1e8a602c7c51179300e27482b5003d30063f78b7897cf2f9c4578b7a97ff041c0828bfd848e09245e1cbc300152fd6102872097e303141a34be797ce0ab454b8a0f00ea06645fa8be705660ad454b8a57141e22b44588b8116d213a45f8801f17f705d430f4bf982060d825fbc24306bd2fd65f382b3152e295c1e788ad170222c45b4862517e31a6c34c809697d71c8438c878904612f56005821517a92f9e52b8a97115a2e045f88be70f7a2fac4588b6909ce025c5f9c41107a52fc64568b8117d6104c1e94beb952e295c507818b17d605cc5f78be7115a2e025f7c7b705aa01d25f6c2f704052fae4588b6897d308e4102820297cf20b4415809697cb24b45f1c06917c324344904bdf8fde1cba5eec90700152f6e27487ba97b3035c5ebc00b17ab01a448389d5123d2f4e3ac8708979f2f3c4954bd1932e2f3e4ea899e979b139c5e5c6990c352f263e688bc978f122c5e2c4e308912f0e041890b13ae24b25e0c92d01052efe22287b4977b0e9c0ad4bbb81da161a5dcc46d045a1c7a5dbcafb0e9a2bfa5dac38916092ece1c98ad097632d3c3a68b52975f16ac5d0858108da2eb65d68b5b0b9a2cd25d6c5b70b762ce25d5cb070b762c2a5d4cba7160a0e245754ba786ee0df45764ba5974a2e245c8874517352e965d28b830e9a2e1a5d2c7470eb22e3a5d1cb5d0b6e2dda5d0cba117462d1c2db8b4a9747170c2d88b5a97432d545b285ad16fd) (ReplayFast.packedGroup 6 0x16626e2c7cd1185370e45787c31175370600d81751a1536f62678a86980701b40358dbd14f60f8c47888ed11e610a45538aab0cae194c31380a50146021451789e7112223544478a7f065e0ddc1a28343117e230c0628205115e1efc3e68aa315361edc3da8721079e300c2bc80c302ba048a6dec6270152028c0448a2f1b7a1b3447588ef15562a9c46a888f111a2a3c45f88c310f222bc45887bf0f9a2a8c5498a9b0f6a19242748a8b093e16c42b7844b0e421c642678d769b7f1f343834dbd910a224453f806b0cae194c54b83d515062aac482837d1b7a03140768a730ba2074409c8103197136f61be86271456278c05480a7013228bc4f38dbd111e22345478a9f0b6e22fc461887710f221ec45787bf15461ed443787b70c2e1d0c6018c230156030c07c83610b3616641b181ab09062ff26dec8151b4a2a8a6ddc21314ed36e607c859c9b6f15546954d9390f216626a3cd931a8e34c26d9c7bf0e3536166d98a769a8f36545478d47152e16dc6c24d478c4e351c3248a931b5322c445f4d859b26189c6d48aa70cb22a5c6be8a87112229fc6d58d95151e351c32c80a9014a028c2cc85971a5603e423b8a730be236140aa4db586ee34fa6d9cc97153d36c646f87b49b53364c46b8da89b5f01b403583e29b5b0e741f14dab90f222fa6d4c6271b2602a405388bf118622bc3df8da7954620544384da5915e22fa6d1c32f19f5368640d8815153e1bb45514d9f8eee1e0c54f86e5153536766b28a9e9b371f344604d998dca33926cbc8390f6936564478d939b162aba6c8c0a501460dbc1bb838314f629cc2ed8d8f81da05726c6c7bf1175362e4568d898c4e22fa6c3c0a50146045c1d5815a9b0b15fc2674d838fde3606376872c9aff0cbc1a24d7d8a6a17343584d1d88ee34726b8c0c51ae135ee19783429af30f1c1a74d77845a1e726bac0a501460dbc1be839514fe29cc08b85db02b534ce2e88d329ae70f0c07683c69ae3112c2c34d6f842630526b6c2130e1535ae1f58cb69ad322cc68d4d678f7e1c1a6b2c7f31199358e06a83469ac3090c3974d5f8a6a1ac26aec8891555356e15a87ba9ab3084c1a14d57822e0e8c0ad4d558b9632aa6a7c0a501460dbc1c78d4e9aa71fc46a8c7b51545353e539811702b5353603589e7022e04740794d478c4e351c6a5caaf1a9322b445f4d4780d6195c342865499ff029c0528cfe9a8b15346514d4382b629ca6a0cd2b1a7f224453f4ca1814e02941b78383194134f654f8aaf0486337269dc213068d32b62d98cac9a73084c1a54d37820616cc2cc4d35861a09fa699c1d10d6534c64428aaa9a5f16c4696c54d0b3134ae08185989a530c344244d2788b615ba692c7ed10dd348e3e287089a4315342b74d1f8cb61ac268ec7ed0e59346e3f888cc9a331b9c3e087089a2f116c2b94d158ebe305a689cca9150d34462a685709a1f071c35b4d0d98322a7a657c0a701460dbc1c18cae9a1713b43124d09814e028c3a18761053e29da683c889151d34163fe872c9a07221c54f4d018cca233267fc401085d33f631d857099f70f5453d4cf9820629ca67bc1d10722109267ac535109933ce240873099e3029c051825b052933be3fe872e99db1fb43974ceb88b21c1a674c44f08f212ba673c55712113396121873099c715442a98bd68f8f1b9c3e3845d0e0d338651589e3013203240698bd699bf0f545414cdd87d60d7a667c103199d0eb61b7836506c60fac19783ac99b71b9c3e087590e0d336644a8a7e9217275c4854cd7839e2f965f2808299ab03b41a28a7a99a722345574cd18206166a667c893151d333615e84249997040c1b14cc98a6a211a663c32f06c133163d687a509e21372661cca51545330645987fd122132fe05380a507120ddc6508a82997b03441a24c4b81aa312a65dc1d10d6d32e64478a8e996f225c53f43ad94f60eb45414cb584721cba48fc91f00d11c0e381857299672abc3f88aa699631a545474caf853a096c53f4cad8a9a32ae06a857099531d7c64e4ca7915e22f2652c8af18092f7622584d0921324245ee4ca38902165a650ca7f080a10ba64fc0d50689327622d87069937020c40589331376273a4cbc9d5132d32662228472992f0e8412d829c992b207c4394c9390362a7a648c06d01521fa443a4c8b8e3e284a643c38b190b011c09f45d996ce17645ab4c8399062cf43b18ae099071d243a58ad498ff0ee40f3815a98e717dc3704c6d8cb20182634c8b500c130f643a82ef10d530d63df871893b316c4627493594321f14508491187d6233a0ebcc4313e904ce332806187d6234202fc05f142901766458a21190e017202fcc2d14210176488810313ea0174456889114490176645806113e204cc48881030202017c4fa8895142a2244512805d13c2009c0128023068e04fc43f893503ae253c484892b12fa30d41fa82e305ce1cd42ca88cc926b27844ec866518ee23346448809122b020c1fa88fd926227344c040618266322c48881030202017c4fc89f50732225450a8891144a288407c80250046313c09f8a0118fe30b450888fd143a245447d8060922b070c4fc839900ba278448a81d7129e24244958c3507ca320c217832713d924561cc8c7707ca0db411c8c3c91fb03e43f98c2f119a0f942ca836d04721cca030c895142a22445128a21141a)) (q (ReplayFast.packedGroup 6 0x27544b0493393aa25022afc9a50abd24c64d3855e867325e419c492992f60ce2041c93301052496498808280d324a40344923924601a2489c92500d1002e489800a921f243c0054e9f8fe63a7a73fc5bb1cfd39a63a48e6897ff00dc5ff4bfd80722ff25d7c89b175d241e01389069cd71b947354e458bde3912648c0a7192130963f78c2498bb1bb462e4eb5877e3ad2741c7451d053aa61df8ea89adf1d2c6b74cbf86de32fa621c3771885314e2e68c52821700dc0854313813e0c4a188c09f06210c5604f831483a702740e941d5813a075206dc02501b5037601280dc861f027c1874217804e085a10dc027043508660138218821300dc084424d80720932125c0390495093e01c824e890f00ec243448980761222230c02908c1117e014845e88c700a42314537814214da025c0230095012601180488a77028429d4539814214e2026c02300991196014846481b3009406c4f0b915a233a603c8af180d3c160538f049b0f179c6c34c8d8eda3232631c04318c5127e021849e892f010c24b449b8086126a24ec04309391266021849880ab00f402a454b8152152a2a2c0a90a89152605485488a8f02a42a340f1805a03c207ac02d01e90cae053832a8653029c19441e9814a07a2028c03d00a107b605281ec80a700f4029411f807e047a091c03f0245048601f812084d3010413442638082098a092c03f024911be018846e81ef00b407b432d814e0cb211bc02f046d07ae05281ea84cf0104133426b808209aa132c04104c911ce018847288e300c42384475806211d211ac02f046908ce0178232846300bc1184eb1805a3ac264cc0311931241e37286ef0de2002c10c890713aa255a784c5bf1a553c1e43f8335042e1c22782c2c306593c0e0e8838708413c060cc86569dff013c0ad4efd89ce186a77dc4e70f753be636f86d903ce180277bc4e70f693bd6436851710e93bce27388270f693bc63de87b5055a1faa777c04f09a93bb627385249dd70dd45fc492d809e0572490c8ad1cfa200c041892d13ae248445e87cb0f9201a2774c555168d3b9e3ef80749dcb061445f492b9256020a771c2c9056d3b862408d809dbf0b041a14edd896212cc21984629db70b9c172835e9db30fcc76bc66b11a13b560c28344924f01a44dd89269da719bc768c5550b2d3b3e0cb86da9d9b1efc3904ecb915e3b263e188bc9d8f18ac5a44ec5889612aa761c32f02060dd41b14ec181f20d8a75fc6e516993af61eb87e89217242c0054ebb861e2f860348be112e5262e4e9898a9d730b6c16c835e9d6f03141a2498993ae262275ac7931d6717ec4554e97840a3a5a757c7ed11963aba758c0bf031203d2757c59d1d5b11dc3a04eab809e054a754c04f0bf6056a753c8b10c5622ea752c04f09ad3a8e45688bc9d43091c378872e9d3f1fd43fb88fd810623f41fb4e9d8ffa23325e7cbcf01053a6e32c88cc9d3308141a14e9784720a52749c4771d253a3e747872c9d2b22b45e44e938a4e133a748c55516913a3e43e859a9d1b23ec2a188729b27364c4664c6b9516280c6354e8b87a6062c5f74e8987aa2bc2743c7bf1099263e4ea898e9d0b1c2438786e908bd3a0e37287f30e5d3a063ae8d289cff12042ce4e7d8c8222fa73dc3f31cf319e44684e77820616f42cd4e7590f60d0a739c6630d6e39c628085969cdf14d43f7874f0f86211a736c5ad1a4139ae3a3873081e70d3c0ca80f2981b3034018871e9cd31b9464e4e6784421c6a638c04118e1399618e882310e5398e01680310b0d398622384ec9cbf29ac04b4e5d910a223c5b24e5b8dca1b9c5c6492b93aa24aa72cc44509d9395e01680310b11395654f8e539b16334a728c7771c1d271e4ea89c69c9f22cc4664e4d8106042449889cd128d392e1218d3e9c83189c7204e498fda3402723c7fd1a0139163c68e149c8722bc3e288ba9a0322b46804e41910a352a6c6cd8d10dd38fe11c87309c7b0c344264e3b88961c1a6dec0a9014611dc2408dbc9c731d143834e37915a384a646c0a9014e204c6464e0b8bde382a71ac6e50e9635b26cacd95151d38ce54b8649151538c605480a70f7e21c443a88130eda2a8c3e28a9a9c5f03e46634d918e8e1d4c54d8a870bae3642716c8b3119d38ae42184229c5322b44604e27911e352a712c32f193d388e4498a9e9c43116c2bb4e1f90ee22fa70ec36110f6233a70dc57f02a938664478aae9b7736ec1a34e1785ce243270ac0a9014628bc04484d509ae119c24f4e13910a2aba708c06114fd357e2da8d5e9aa71fb46a94e0f8152029c3df87c510de204c5514e0d8fda3542703c7f30e5936463a187531c0d353e6c88d4f14fd382e3c38c269c13336454f4e07984e2a1a702c5551945309e05480a3184d380e23b85969c0316d46ffc4810a6a12aa6fec887107137ee2e3856e9bf31dc46404df78f0632026fac78110e937ce32f88b5119937c611687730e3d37be44988389bdb112c2b74deb8ee61c626f4c35d0e65379e1b08bff06bd24be49780829bcb2a4c6f1c6271b51374e3a18dd29bc31fb440d8d0d9b4234326efc1031bbb12042cd4ddb8fda206c6d08a9f0ea630626ecc8b5117d375e0be81609bab03e40a94dd390e61d4c6494dd1911a2a7a6e7c7ed1199373644786029b971e1453b4dc98aaa1662657c397195e29da6e3c5550cb6) (ReplayFast.packedGroup 6 0x18fc297502d8b3a165c05c8108a05702b42ac8598a0530c9443a50278ffa2e42812c665112e2d92811c0250046017409d502188da1c7280fc11702b140762368580a037081c5eb501988d6160280bceb70b0940560cf86b298b319dc62c50138a1a165a808c6771911403e3ec87d717ad3f8e3348fe2a00324ac8008bc0a01b11745f2500b8dce2bf2804caff0fe62bea803cafd0fe22bfa802c5c312562f047dc8ff90ae215bc22e8455123e0334485500381a60324800c91f08a2242a7ffc6eb0dd2242a7fec6651a593fee3fe8b7a9ff315442a9890a9fef24ac5e0892f121e247c7dc84509feb035c067891f1246242448d823d1fe7012c13e4ff18a9a2d9a7f7cc61125e26544a28109019e345c2444fed8136027c1404feb85ba0b9413d4fe98872220a7f3c553019e15c2228c55108a215ba7f2c44b0e413f8e60f86b09b0f29fc5398d87151d3f8622d870e9fbf1fcc5944fb1964e3ec43c087f316593f7615587b69fb7035c1a24fd9802e004c0204fd7808e09fa7eac7dd0f393f4e3ee8fcc9fa31f843904fcf808e12ca7e6c76d0e353f2e3e78533108d3eae10986e51ade20247d54fc984261c3a7e3c0db127624ba7e2c51b1cb13f0e16882309f831fb474d4fbf8de22f0a7dec76f0f023eee5bc87f316f93ee631e863917c53ede1a3856790fa159c3854ce3840e083c6714fb58ede1c7a7d9c5510aa624227d8cb270ede2ca27d7c5c519553eb62ae890e9f571c2c5e084fb17c53ea654e8a5d17c93e9e18982809f4b1dac59d4d718e1635c41a34fa38de63e862ad88829f3f090411e8bc29f3b149c3584f9b838e3e6649589868a5f14bc3584f978e3e1c6416982309f2b0c3420f4f93850209fc0f8824e9f23090c6774f8f972a14d459f4f8d8a3a13aa7c5c025004e0d1a49fc46101b224fc4c64f898f021c6a7c3c76f0f0e2cf27c2c3bd11553e0e37688829f0324dc06d4f7f8a4e1fb44354f7d861a33d27bdc46b08913de63a187089eef24ec4914f7589fa247a7b9c53509613dc6050809d0d6d2a4e5498017002600544d34f6f88c23dae005898c82f710fc28085710ade033c25184f31ed502d60ce80b502f605827b6c45509113dae2308987131e242437884889ed318e47b3c45d0add3d9637288829ec72bd432d8af29ec33d841c98389159d3d86569838d15d93d7e7af8381071a2baa7afcacf06ee2b427aecf5d1ebe2da43378b5a9ebf197c3328b589ebb2e045b3865b16e93d6e15387b89eb32dfc3158b729eaf145428f84d49eab0ad47454f538a6614b45f24f51897a130c4374f4f937632944eb4f4d820616727a5cf4b15a20e5c55a4f4b87060e045584f49962a1f145884177837205da7a3c397008e0a027a2cb810c562dd27a1cb8b0ec22ba27a0c2f505f2080a79fc2b51dce1eda79ecee70f693cee28f851b08913ce603786531cad3cde28f849e9e6b22c44578b6e99df1bb46774f319e623cce5cc87c517153cc65cc8f2917153cbe04480850d453cb672d87c50e0d3cae4eb89bb1e531b9c3834f179e2e2e543e28b869b332e2c5748b931b322c6a793c0910d453c96017802d069d3c8e047808b0d453c8642988590f693c7e78f8f210b9a174c5604f219672174455c4f1f96fe2b2c2e78b429e1b119c2674c7d9e1a31f278ec1bd024930066008b7a9e371d743b38b8880ab028c02a4f199e322b441bd8ab09e330e441bc8ab49e2f1f0c3e68b849e2b2ddc3158b6a9e272afc0818b0c9e1b3c345ad85bf15813c462c381970b01298e6a38a629e1f0b0c3db4f0d8b6e174455e4f07941616dc51b4f05934e18ac5054c7d96fe2d942dc8aca94df2bdc57985b7160129ae12188830e62164e2c9836294cf1c84529c1ff14a5298e309864d059201d2119c34f05a208ca52fc4e90c2611c42c04a5b88d6295e274844885931ed416487bc94a70b141184a4f977e292e27587b4948f084460a4a43865e3c1a51fc5af1a8928ee3a28c7c803f287c00f4a37940e28fa519ca03147528be4fd8a36945b27dc5194a0b941e28ba4f3ca231459276e51389da93af286c4eb49d593fe27524e9c9f313a527364f589cc9383285c4e049bb942626ea4d5c9ef1355269e50589a6812f279c04b49a593ce26924ccc9e5133100f6015803c806727740194985804226124efc2e91e090156015805480a300ac02840538056014a025c09b0095012604d8048809b026c026404b806a012a024c0350091013601a804c812f277c04b4017802e025a00ac015012d004e0098096803f299c00f4a3f949e007a51dca4b003d28de521801e946728fc00f4a2f94ae007a516ca6b003d276e537801e93af298c00f49d5948e007a4e9ca3b003d2736519801e9383297c00f49bb94b6007a4d5ca37003d269e529801e934b28bc00f4999945a007a046c08d003d022e045801e8087010c00f40418082007a01ec03d003d00ce019801e930b276c00f408f811e007a01fc03f003d01a64c28068801726140054955930a25524afc98512bd24764c2891c927f261449f40839376020a492c9cd1249244e4e689129263274c498490f93a6243a4adc9d312b525164e989449277274c49d491b93a6246a19cc9d7067125f64eb89c092f7275c4d5497993ae26624b5c9d712d525664eb89589273275c49c455f93aa157a4b4c9d512f925864ea89689283))) (q (q (ReplayFast.packedGroup 6 0x27dc8df91c1915e3e0a8dfc32f237546f643c8031005a0044007800d111e281c2a68a330b12189c6cd51bb87aa27ca8dcc3b913dd46de016802b03ce17dc0aa51b589e613d469051b38842060c0c08d10a363073c21051af8d5610828d6c30b083d46ae425841d0d7146a61828edb1091469e33b8c56a34b033c1a2516b806200bc8b551a387e23b6c46751a1915a3f8c46688d1233f22b44f289dd0042232c1738e7d231e1aca8cec5871465466e15987b6a3330044007800d0c4e18ec72b8a32825f070c07c802d005616ac097815513d51be637c88baa32f1efc45e51958dfa15ca8c9c56d068d1be644186f90add464664f89cca31f067c5f25189805600bc8c4518d8ec2084c384518b8d22025a8c4c327053d461e3ee8720a30b1ba43758908a307024c24c5181861a45fe3f98848a03f00b4015901ea2fb1b7c45486daa2f71dec50b51798c862f5a8bbc4811b0534de2a68d36835f05740ac81af03d545d6018802b20db134c83684d6a2e7090c4d551718e6204047cf516f8f9a007a8b6c45d08aa2f5a8b5c7bf0f9a45a63908a12a2cf146c3115165836607aa8b1c7d9118545862ea8584a2bf1f8403a515b84861bbc1b18105121d1fa603987e8a2971e3426b5147890239da8a1c483090a2f0a80bd1471716229480b87bf0e360814445914b1635405e8a1844b11162c6c197888916ce229c1b7915b228e2e2c8a1844b11162c6c1978887172622245b388a5114e0dbc5578aad14da289c51283bf15d2405c1a18345118622f45ab8205041e081c06780d70c4e18c4321887710f222bc38d8b7512462e6448787e10906110403a84d922bb05bc311515b959a45345ab9017a29e405a8acc0c50b0945362a685b32181451e8a1844b11162c6c1978887172622245b388a706de451c1dd83bf16622b348a5914d0689455e2a184d4a2ab110c24f51538a861b8a8a6c215041a0cbc06280d501a2031c5ab858502062ab45368a25229a453a8a8c5b90cc63d328a7c6271185453637287d71246247c48785570906167c22085072275452e197836f0685451e5c98e3515d1450e4458b1b065e22941b79143077e2ba41a1820504261c7c5c55143914e2b348a19146a2930f4c16383e2a28f222c58d832f06de0d128a2c2c707a5450e06280d50b0e2d5a16fc2df03ee0a828a0c22d0e3544fe186876710951d763ae8f28a27b072c212513b86c2448489cc3e9125544de43f834294bf439c32490570c3e297c3115135836607a2899c39f073a31f2898c22d0fc20d3c0ca8074a25f2a5c00a801314152f561068bd4a25b1f6445e512b8dd60cc444151278dca1d143f991270e5944a601d912aa24f22b43f988cd0a1644a401d88cf224e06ac3a286e50f9a436c423892b18c2267c4ca87070a1610cc27984870cca14da895cbe3224944a63f987450dca1f3442384a30e0d449e1718e82823f06d408f51258a16448e0d58bc0a2430d84171836288f3155c23c859aa23f39f443d8cbca23b031c88dc333068944663c59117809e134a88acb9917262f7e3768bdea227005400b803ea22317dc2f48abaa21f079c0ae510d8ce63222885c02d0062162a884c5d30b7a2d92883c44b0b014416050809b09662a12881c673119944063378b5ca1ff153c30550fd864a21c287dc31304f543e63ac8adea1ef07d410c50f5840a36ca879c7cd108d43c60f386dca1df0e1c64f50ed8a9a2b5a875c5110a8d12de25b844308e143a68688bc0a1cf19242c250e18eba4382872cc8f0cf5438e2238519092d43861098d18a1bf23346b487f31719437634686891fb1436e050809f1095436605280a91b2a1b7a86bc7fb119d43567f68213153143467ff88829a8f434405280a91a8e1b8a869c1e70bc2355a868c0a501521b82867c03b006e166a866c9170095432e03489a2a1931b9c3e08706a18f16ec81650c5871a0e1459750c39652224c59050c181aa15ca85fc5e9217b192480e50bb8b6a42e624090b78e5a21f42cb50b59316248a859ce7d0a5e247a858c7d5117942be16e82e504fd42b616088bca1571f2c45e50a98722429e0e88422a14b1bc411e872ea1471604850c44508e1427e24084aaa13b246c491509b8d62068435c50998a6613ec4234fe5840a3f9284bcbbf08dd42562a7856ea12711e483d5091839e0614359508f88da422a846c0c50b11422e2eb8580a11302b408550878dca2e4a5f8c20517e142162ed8584a1070b6c13f50818fa6211a83fc71b0e421e1c237507d88da161a83dc5570b2d41e618487d5109141de44b8a8c9ea702847a95075910e222c58950738fb22f8a838c15902b6063c0f5506f8a9a165a836c5130a91417682e861aa0d71e0c834c7dd0e31419e49d80daa0cb294c3dd5063972e1b9c5c450618b6a14d46af81830d6d417e02384aea0bb06e4311505b83a624944a950598d6e13d43595057831202fc0784f73807600d47b98a44a0ab225c59050538dd61ba427e8bd6a0a313f45f1504f840e0d1a826c0490961412e294847d096141263ec8a46a08f17c480e504594f6004c00b801513a5410e7cf872ea08316dc5b34ec78c763b1a81fc19302b940f65a787f316a540ee0d3819f027940e60d58663178140de372874b0e1540d63238913135d40ce00a89aaa06300544f35025a04a2c62817cc4313e93dde7bb80da8a5f) (ReplayFast.packedGroup 6 0x176c2c351f98c7635228fbc2b307a547d684e8048a3e7176c73151f192b608628f7c50b0e5947b617887b6a3d70acc3de51e985f6105a0bbc06f0022003c006868f0d221a140bb8097134e22dc4eb8bf385662fca8f3c68502ed4796456866f11a1478e197837107d2041c1b0501b841e406a13ac2ff047200ac017874304ea0a644f751df8cee11f42cb51dd838610828bdc7f11c5945d6374890ea0a727944ee80211a421c3c829870aa01f27944ee8fc991a231148724fb59216449279cc07100de0f8a78ec3eb110a289a710c17b00e201bc19d83e291fb1724710417b801e0034008817b144e23f45198d8b1cad23f678e8a231e7216ac4448a070b5a16cc50788fd13d53ce6007800d00223c7451183d513a627dc7e48a131e7227341ba80d5201e27fc8ba87891356011c09d81031f6945d68078561002200bc6064ec384863b0a807c031005e1e1c38f4fb5911228da79ccfc914263c74511817b144e403c5078f390bf6179c4ff8a070a9a1994018802f19463ed450b4f399e3a3ce45114fc9801e00340088f1d14460f544e9817b144e22b44fb91df13d60ef48ba89ff1f9227bc8ee801f1b3618ec507900f8bf223f27e4c45b065e27944ee802106e6084c3b18c171a763f2437586e901ae033c8075175877a0044007800d0bf623f48f0801f22ea449c8bd51e191ee1e3445551df93ee003c00680111e3a288c1ea89d302f6289c8ef8887142d477e8938a1f23ae27bc1dd91dd8f1e46228ebc0d5183b084c60e4f1da37627dc0bd8a270022003c0068f1d1356472c8eb8a12a3b7200c49551d9983e14da8ebc8ad006200bc8ead1970e414746018802f0e861c7a8e6c987122e012c06a845ea397084c8e4c3771af546fe1f98361035223428c8c7d71f9213e445d5173815e058278ed173236e45cc3138e5713ee45cc8df83770c4e0cbc008800f001a280c31889a7232200b4015800d0772079c2f08153024a3c7441851bf8022003c00691c3139a0cbc1bb8627221646fa8e3c3f301fe0d828e1c3b9084d46fe64f8a02a36f4664507519d806200ac2a185dd09ad45ce0bd8d49144d443e018802f0f0a1c7279cc02d005600341de888902ba05640ed812491fb0ef4213469d8c8622ea213c02d0056443a204c5f9221d05ee006800f002227dc204888513ce1964446888f1382281c78e919d11fa283c8cc83d50d62274c197817b0d361a6404b82d71b56003c0068011111e281c8ce888d1382471c1ea89d3065e19644628d2b13d61a74213417b801a003c0088a0f2332277401089a71e7222c42aa8a0311061be40bd859691fb1964008800f001a1a144d385551a56328c4f591b713a91a7620c89e513ba16642cb8107090a23f2213c65913ca27740158011001e0084006802f111a223c4e08a07233a0d7c1b082390492090c1238107020a450c4f7859707720a5434e85570636025c27f8bfc881310244fb84270b2310044734427801e0034008842713a60cbc462841913ca2774016802b11e623b44788a0f13ce007c8e38c8b111a223c4e08a071e0e46646e189d723720acc8e18e63237e03e4083810313d617c44ff8d7d0a6a164435c91cb03863a7c0a9835f077245ca8dfc9e513ba0d848e291bf1d3e121474751c58cce40528e1c06f0cae474404b8bcd238546f60838598a3731edc417c7bf1185109e016802f069e20bc21388e6881310248dd482f805a00bc214834e88130044007800d0812223c51b44098022003c00689f7105e46f444289e7012200ac01791b908121d0c6458a1f10362704135875513de0c9c14c4c8b8e8600c4017875919151946008800f001a22348e289c08813003c008800d110a279c2c68f0706ee0cbc204819b0fda27944ee806f0042473450191d10c4e19446aa8fe70d3627ac0ed888d13823a840b991c90381474e34d861aa3a3470c34d8830a39f05cc31087b307a54736442819b0fda398c8e5888d142d472e008800f001a279c2c68f07141e27940108ea1239627ac2f889ff21761204331859b0e5a1ccc3778bfea397003c008800d13ce16347838a0f06ee0cbc4f289dd0042049c0818d2b0c0644841b1859b0cc6128412191431256031c48b804d027546e64fb882f237a0044007800d110a279c20487ed11e61a4444689c1238a46748dc8a331cc617b42f489cd228e27fa8dcc9f706ee3a840ef858d065e066c4f289dd0022003c010800d239646e44e68121020603540e091210b36057c05d9142a37300b401585f713fe12042cd873301f2090c8dc8152a3970ddc19789e513ba00b401580210dba189c6aa8fe713d605548e4c0f92242450c2cd519d806200b4008800f001a16ac2d8919ca38b00c401787430e8e322a8e1c00d0022003c4d38f051b5146fe4f289dd224223f41b051bd93ee1fb4417819b10fa21e44f28031005a00440078021001a00bc442888d111e279c4e08a070ab215342ab8a330b12189c45d87bf0e42284c3a3872d0e5e12145fe469d8022003c006869b0d3a470a418c1730c3d20be4178823105a47144fb882f104620c44168a1b237a22bc8df8011001a003c7c189c0a37b284c008800d001e46f400f482f812e208441591c5105d471e1b783771e4a27ca8e2c071006200bc3f38720a387269c2aa8a06905f025c4158a1b0022003c0068821003e284c41789c1237a)) (q (ReplayFast.packedGroup 6 0x8ec4958f7520014756097817b13f60044007800d0bca17744e681d1141d473e04b89f70022003c006812f241a0cdc1b080fb020a27ac2f28a36a3170044007800d025e16ac906809702f627ec0e791b3141e177451b504b866e154c441427580220034007884513aa48340bd89fb012e107c17f8177143e45ac11c827512ea26ac1378fe18e1235e643b88bc9917229c0978e2113e605ec016802f0be235e24bac02b005e1e4414c4845a41a05ec4fd80970022003c00688a713ce107c0bb875f209645ac16c8c8b108a1164387870703e209bc372824d062225944ba4c8b8022003c00688a713ce412c8b582390ebe48340bd89fb012e107c17f8177143e00ac01782bd060e30544f78a170ef20a62422d20d02f627ec04b8011001e003445389e7083e412c8b582d90ebe10840bb89e5004221140c18be312e6322c1888a0304de3f828b5c9f7241a025c1af887b1179412e008800f001a229c4f3875f02f627ec906809713ee04bc2d58421083e38844f289dd00420afc825818309fa248c48f895b22d60d941af819d10fe0cdc19a890f089e1c2c10b8277060212cc2578501125545ae4f2904b09fa0084906817b13f6025c008800f001a229c4f3812f0b56107c15f842103062f8c4d089730ebe05dc16c8c8b0622280c139845b096612bc35791698a0214ea825d20d02f627ec04b841f057e1f5c422c011001e003445389e71e3a1d7c0bd89fb241a025c210841f108a322c5194f1d93ee483404b8e6306bd322e4f280211e3a2f8c4b9802d005e38844f9834f02ee229c097817b13f60b64188826d078e17b464581c9141d3c76097817b13f6073c0e58a0f0bda27aa645c02d005e38844f9834f02ee229c09785ab02f627944ee8021123e2f8c495895112e60c441368273078e049c8f981d52096281a422c011001e003445389e70ebe05ec4fd920d012e27dc09785ab084227944ee802108b615dc2b781811102154c2a8856712460d7c0f8890e86af074469986b90a0614e20bbc011001e00344fb812f241a025c0bb8a0f108a27542ee8a070bee2734081836110f60d5a422c17b13f6025c9068e2113e600b401784a1069e45ac20f8c8b117a0c3431388ad13de289c1d98f1c8ca3116c654887d0ae505de0bd89fb012e27dc9068e2113e600b4015802f083e108417f830d038607444f789eb0766054c14a80f904720d9204bc00d13ee05ec4fd83eb144e0f940378097143e05dc40a865111de45a447391e717e51946008800d001e05ec4fd89f707d6289c44689c1012e287c0bb884514261b943cf888f140e229c4f38651025e16ac1f483e713ca27740108a0f236e22fc461916310f21f5c611892b0106267c48f89cf039e203435c872d230f120429c516991de462c4734845806200bc8c341778022003c0068031005e286c7a788af23a9025e41e8011001e003445389e702f627ec4fb812f1c4227cc1f58a27006200b4017834f191645ac45e8877012e46dc4f585f70bda0ecc4ff8a0319522234509879d0e3d025e0068011001e27dc0bd89fb22d622f445889a7115e275c6458627107a0fac51383e500e2049c422817722d21fac04b92110f6d025e415882d239e025a8b4c8a7005a00bc71089f3069e05ec1e389fb13ee0fac51380310e3e1e2c78ec8a7025e223c72b8600991745ac461484582f627ec09785ab241a283c8db81d111861ae44228424914f04bc71089f3005a00bc453834e86af45ac45e412f825e21ec45f89f7025e189c8858a030c8619140bd89fb06ae289c1f5887b241a27944ee8021117a233c62288d10842107c16e81a1057e2f921abc00d001e00444fb812f10fe3c74313910b140618ec3188a0f134e1a1444289e722d20f941ab8c8b143e23bc44688e7138219446764c8b825e003400780111e3a189c8858a030c76283c31889a7191645a643d88bd0f7e1a14018802f22d221ec906817b13f622f421087cd0386287c47786dca42b27348dcc10306c93c760978e6390f622fa097c17b13f627dc0378031005e04bc1f58a271e3a398c32b91b7118646e43df9168a3730044007800d117e230c6e28ca511621efc50f89d7134e20548dc869b0d32025c5f982b3242718643dc51b9a37248461e7861e9e3b05ec4fd89f7025e0fac513800d0022003c90888ef003e322e3538011001e003478e89e7005a322c0bd89fb13ee0fac51383e907ce48344f289dd006200440078021001a223c446916b0b0e281c4e088bd1186280c2d8887710f222c4322864318462f04495892517c6253c4dc830b0cfa109478481d4a4230044007800d025e3c744f389f702f627ec1f58a2707ca00c4016888f111a194450385871382280c2a6921111ce1fb48e089d7102a007c8b588471186149c31386d8a4230044007800d0d0a05dc4d3920f8c6222fa78ec9f702f63c744fd412fa41a04ba8c5c68f2315483671089f306de3c9209bc9e513ba0084398872f0a1a2f045f1845d206e1c1c10484fd1ff215bc09b8574a01f18c46d4412f93ee0d8407c817b13f600b40158011001e0034210841f038606740978eb902aa2734081812903a2398c501800d0022003c51b920b111e289c456900ea417153c3188570a4131cac2cb5207861a481629a884aa407398c5195201841e0d0a8ffc1f1068547f61a182bd083d02ee06780baa3f7) (ReplayFast.packedGroup 6 0x44006800f139a26ac0bb89d301aa287a7fac74b0902116c82f4e578c92395a792c4fb08aa3fd4908901e944f011c8694a1f82f634e45094a1b8c6e22fa4ffc0d50695034604b800d0022003c4fb80d1144e224404b44a58202099607e914281a305ec5098011001e00340178097074a279c20c839913a60e8c4e683a11356084c3728177231a286c80889ff206e13ec4f2802104ca129408091d51cfe167469681390906117c06890b4943705dc73a49ff82f6284c008800f001a00bc04b83a50732274c0bb83a11356084c1d189cd083219dc33c8e7504cb05ec5098011001e00344f386e513a626ac3a3809706a227944ee84a504ca1cbc4678241122912960bd912d142509964f289dd02f6284c10980211f5601be068834a805f025c03783fb002200340078097112a27040bd8a131116279c3a38f2513a6225c5038891144e01bc13284a5143e23ec0178a0f236e26ac4568665225a46448d044a5802200340078097112a27040bd8a131122449c5134265894a0044006800f012e22544e0817b1426222c4f387471e4a274c44b8a071122289c0379127143e00bc4d58d6f14361efc07c826506d900be0bd8a13005600bc8c4832713fe0a54240920c9437025c4488a27112e281c008800d001e22544e0817b1426222c4f388ad20223c944e9806f083205dc1368d6f14361e6c3df817b1426084c8938a1f0dca1d1c397827b243a1fb417f91ed141d286e007800d0022025c44a89c1112e281c4488a2700de10641a889e513ba090450d872b1e163b346c94a1b802200340078097112a270444b8a071122289c4f289dd0042166c2ce855723391296008800d001e025c44a89c102f6284c44589e70e8e3c944e98897140e2244513806f02ee27944ee8021243626ac1098d6f206e1efc27d826506da03e4252919f143627fc2408e7f242a166c33b919d8cf215647cf4a1b8f7e0044006800f012e22544e0817b1426225c5038891144e22b489387d90f8a287c4eb919d1435467e0068011001e025c44b8a071122289c44a89c102f6284c03788ad224e1f6450f88fb1437283c8db8d0118ee3f8c8cf44a582f6284c10986e50e8e1064008800f001a3a0c397827b094a287c3f682ff13aa3a3490e8a0e84cb0044006800f138208e41328cef143546263c89188a43f449c00f51ed8a8621c2132d1ed04c948760bd8a130ec222b44f28021042646448968e7d04f6249c4bb831305ba0b6c785521b82f6284c04b802b0022003c006802f0536462412d8239003e3a0c4e051ed85f247b28e6c555239948661098d3b10fe305a252c75f1cd6129413e521785fe21ba90ac44f0dd21c2a908c9dd00420ccc1988908a41b08e473540718a4e1342037c07100de3c941f1519d806200ac0088543233a134443585211026127a8ffc4771cd547363378598a387307c29d51bb90f222e42b7516b8c86230a885c9170091434e23d84ae9feb05ec509845508ba084c4f289dd004203548e68ff5057e0a0280fc17b1426084c4f289dd00420d1c90080d51fe93ebe44a8796944718ec64f88811f5d27be1f78be493d71a5430f41778022003c006836f239e279c79289d302ee0e244fd41778022003c006916b13820044007800d02ee28cc8e789e706de3c944e9838f13d60e344f7817b142600ac01787470dca288c2f885db21a627fc5038327090238fc14a4a23801a004400781771466473c4f3836f1e4a274c1c689ef071e27ac5118a0f012e00b4015815d203e442c0e18a070c4e1acc8c5c665025d434e008800f001a279c0bd8a130dca1d1c391802b005e17c42ed89ff0f2a281c2408e3f0535288e2f691c282ef025c0bb888b1445285e31d8d20884f225450b4177884e283c04b863b02ee22fa213c427231537562a6859a884f0dbc016802f084e27ec1c4834f13e5109e44d856106de0044007800d084e27341c791ba884f025c01590d3084e17dc6ea51f38c36479e29187b4a3ab067c0d088d0a3a30bb419651cf9116025a8c5ca1722d7225404b510f924a3dd64c083f89e3b0ccc4414ecd83562452710c6271c51375650189ff005a00ac50386010bfa153424081e71baa166a645c897012d27de44b8a3692eb0e6c1a748a792c6092a0bdc031005e3b340bd427585c609d2422c1f923fd09d616c841e82f7025c45e8177915a04be4488a26812f05dc50f812f1426025c4f7910f0f7e1f746538a1a812f0044006800f04ea27040978a13012e27dc906817b13f627944ee802123a2107c21083070602090c1af887f06ca1cc4397819d1e3a45ac286818309fa2f9213ac12f142605dc50f8031005e1db438f412f8022003c0068177143e025c4fb920d1c4227cc0bd89fb005600bc20f842105fe21144ea91d5140e04bc3c88975053e08e41d99214825f05ec4fd920d012e0044007800d025e16ac210884513aa475450391cf083e09d415f89e513ba00844d58c8b0602280c8c58f7513d617dc50781c9114e24bc491866309ee13f435848a78022003c00688a713ce27dc09785ab241a05ec4fd8097084209d420f82bf108a27548e791d5140e26ac1808c8b1406462c7ba854d0ec238844ee8021123624ec02580d90ae61c1422a827d0476243a7bac54d012e27dc008800f001a229c4f3812f0b5648340bd89fb13ca27740108103038a3c241b2859b0a16)))) (q (q (q (ReplayFast.packedGroup 6 0x69c2cb850d1935462e63089d0a313199446685970a1a12228b8c8b10c56197c3064bed8f5e0b4c5f68a46a2cf0acc41687b6a2bf0b6c86b513187a606641638074a24742dc2cb859d100e21f42ab855922e1444e1da83b700a143fe226856d06960d1416081f306662f5a7d6c5bd194532763e08c9c9c2f066403a490d8ab63eb20bec8b50c0e43fc4688509034602bc0be8e1682ff184430381a302fe2432887d1370e1543762a185e90db133ae3eb8ceaa1a729fc00a8013002e28b285ad1af117d41ee4678c4523aa0b745e046518b8e1942829c54311f61b8a387c029004e1c3a80fc9e914e2249a806d04b066a243a801c389117e230c7f3887b115e39d48dd8fdb1fb30b0431984fb138b01a44e287da9f6b1bec89b4f77a2ce187a7b5ca73002a005c00989cc9eab0cbc7b24f3f865e0dc41af4f3d839e18f43594f39832a03c2791c7ef15f9330e261846e931f0c2c5f24031842a00c2108c44b0ba216340e881270ac21a9c44d8a2b0152028c04c8087010a278c04485890b0203143018139027e128408080fd19862a4c2aa865b0b2e39cc6998f2508ee13e4316845f09a2261c4c68743131e247424482110099330e2e881d108961624062813901fa163444d81270d4e160430184a119861584515808513c6022479186a3155e187c30d8665017e13a46998f25134a13e422f81ef1ed53c8e22585d103a23c8a792c43320f53c8e2c480c50272040c69f4ee790821092006c00d21b93a4e00691129d1700348af4e57801a44c260dc00d1835322e0068fd89823003479f4c0f801a3d52046c00d01192fbe0068f2297d7003479e4a63801a298a045c00d011500fe006803e811f00340474041801a0102021c00d00852f560068c0e948f00347454a1f801a3b9a079c00d01e5284e0068c10941f00345f54075801a01d2503c00d17dd280e0ca858493f722d433788cc93ef17c407849f38be205524f2c2cd065927763e68c148f43140c89147638cf20fbc469463388ba11545ea44f190f621fc05888cd119e1cb4397843303f20b8c7da44a5801a010402187430e8e27041cfc8130e8109c6611848309c21102108c6e5042209c4139839e884f166c285859884e330545238270873f3e7c5e0827b057e2f8a139c2411fd61cba132c26f04ee1cc4397813f02760b740ce826484230844138c20917ad05ee1978177912228b209bc20d06620d1a097c3a106d9025e08181388043035401740118bea4782007c78f1155003601080970022003c006812f239e279c2d889f6825f00842d5800d0022003c90140d19052466a018ce75225900be3b192188043025c0108426805b1204015c5550cb6165a010c0d1012e00bc010839b1e7100866458a070022003c00689ab01a227ec0bd8a13006200ac0168a0f004215842a691cf026e27342ff81d11fea275409785971d261ada097cc8b140e00b4507918b012d00868e7800d0022003c0168a0f1916281c4d580d1005e05dc0bd8a13012e2794010812f024e0e744e982131ade1f5c3ec834b1cea0d0c73e83331eed04be008800f001a279c4d589fb02ee025c1a889e513ba27340e891990d7234cc28186650cce33dc2108301221d00b6008800f001a04bc4d38271146600c40168de30b1109c60bd8a131916281c2aa8011001e00344d5874b01a227ec372802f02ee025c09b89cd094a084c10489f3073e279c611827304e239ac397920b02f6284c3a589e513ba0084064914306020b9c13f8135084509c60bd8a13041208444f289dd004209041388bc1125642d406990030c5e2f8a252c17b14260044007800d135640dc22a845d0e961b9409b89cd1916281c2aa80d113f605dc4f289dd0042308c13984f10e5e41cc2528feb1a222f043198be289e3322c503817b142609cc2aa8011001e00344d5874b0dca308c4f289dd00423e7c064920a84e7040413944a58192034c13e827b02564034139c6711a5904de0bd8a130022003c00689ab0e961b940178177026e025a097c17b14260044007800d13561d2c372802f02ee025c72b8a03025e04de1d5839d13ce274c8c68213143e40dc60b8f24825f322c503854d02f6284c3028011001e00344d5874b01a227ec372802f02ee025c4e6901f073e279c61184f104e61cbc09b810101fa04bc252820904fa09ec095900d0c8a3442097c12f012d04de0bd8a1302ee03444fd8011001e00344d5874b005e025c80f839f13ce18144e6827320e6322c50386e50e5e13c42a68c231a5a1e8482981cb026e04be404812ea0e70c1c108827aa0a7322c503817b14260044007800d13561d2c06889fb02ee27944ee8021027204f406980c9201a108c13d82e70412450a806c17b142627944ee8021060e0c0413b900d20a51e860e281ab084109ce2788c8b140e15340bd8a130022003c00689ab0e961b9461180d113f605dc120823d094a34b43d081c5035604f413984228f43090411e84a50a9a05ec509874b13ca27740108bc1228603242b990b50272117413881cb20e63052252c9e513ba008425244f19916281c2a6817b14260044007800d13561d2c3728c2313ca2774010859b1cd61cb408080fd04823e7c5e08455088225e438384f10f42138285ac17b142615342b984550e961b944f289dd004204ec09f810101fa072c7cf827d04fe08441808136a03f) (ReplayFast.packedGroup 6 0x425c4689233110248bc1a9810300c229cc541815b02aa0ebc1dc80c51b764112917d22f14fd48ce1328a9f19f21d0c54d8e55217a12245438d431abe2a2c84b88d1119a0b9c0d38a2b0132477c5e08cd921a328ac4f1810506b24342917c265245b225454f4cf989122a1c1328a9f1a8616340448cf9153639543af90bd1abe2a2c84b88cd0fda48b424b84430b0148b685e80f9014a028c0438741112a160453f84710206018400e8a731506098c1dc815aa12f2a6c0438085011221dc45a88b315262a8c2c0844b08e21c1c22287bf2087188c1e787ba9abf03e405280a30a9a116c6af4cf98912099454f8d43115a362c85e88cd0fda465c85e858d0152029c044886f154e35a455190430e321c6c23584970e8207f444a89a50b0a29fc0718cf8a087425c38c4eaf818a0d2a6afc573018a05549178a729a87350c54582651abd36360ae815b017a04926afc54d0b32395485e4c35889630d445d4d439a86122454380a9014e357c3138de50c92487454b8aa70cca22b46c987ed1b19357e6a18265153e163485e85990b3a21e46c988d11abe3abc11c859319b1357e05280a3010a0dbc657904314e6006c0ad88950249350e2448a8704ca2a7c6a1876d154e357c9168a8b243a1602916c54d245a16626afc44b1abe48dc545856f0c4e48ca91bcd5f1a86099454f876d154e1224543921d246742f42cc521d8c4e37943248a970cca35f26afc087010a02242a6855515162a4c6af8665217a192454b4d5f84ca2a7c6a1854d151611ac04280870112155454987110eda2a9c3b98489150e364c6b487ed15461edc90e90e70b0a2a5c3138d5ea43b29dc062921d14e6489e1cb8047027548760718e15856a26926a1c74309122a1c1328a9f1536395485e8d930fda11e42ce85991a5e21e443e8559151623441738d4314ee1de455387f11546160422584711ace2efa6a1c265153e39542c08a8708fa2a6c515809913c6112c385820912162f0473d8cd88913099454f8a2b0152028c4f184a11c2a2a6c72a90bd243a1d0c3bf877714ee2a9c6a1859d0b32364c23b887d0ab2155c3fc84cf0912112c4c8870b0412242a6a1c265153e385490e877f14ee029405180f9244e0dbc1cb8d42a44f03e454f8777154e1dfc53b87431caa42f454d8a2b015202940518099010e02144f18089246629cc0aa80c5112a29fc0838105244e112c79284cf08ee165c43c854d119a2a2c3fd87f901da2f0482281371215489e0628087010a02249138573151603b48229235842631b2919ca9f245f040c66c5227945602644f1887910fa155c466870b0ff61fe41048bc2a43b099470a8e55217a2a6c54f858d0152028c26a84d708ee110c23990430b2e167443c888101f2234490e8a731e9a336290ec0a50146021c042808902aa056c06280ed208a22541a38a7f04260fac53b83b9150542f605480a50cb2199436d8a96a087029c05280a3010e0214044836f195e29cc0ad815d017a049407689a504c2411414e838d14ed38561328a9f0152028c3b88c2709aa135c54584770896153405480a50b2e19643328a970db6189c2b742658b1a28ac05480a30132278c917922d217a09946e58a871c2a2a2c2a68d2f0b2e11dc24184851b7a1354225878b0f0615cc53b8aa720561fcc46688d310ee069c8214dcb945602a4053809913c61204651859d216e21e443e85590aae1fb43f987fd100e23443988aa71546069c3ee8f9f1b9621ba132d0bd1536489c1328627243a2a5a70ac7230b1a38543c1846d154e36f4918c7f3216d42f6462858d0152029404280890b6216dc2dd8a8b152e2a1c1328a9b217a1a946f286daa45f1c8c05480a301121d0c3a99221150d48b63328a97014a19640548d8b0db5489e54d8265152e199454d8265152e16dc9135229834e24ba132c2651a8d489e54d88c50b1a02140448a970d46489c8839228a457187c54952298e8e1b94515809913c61c1c38582c1115a34048938e7d0fae404463b880900d22f8c4d18bc1034e475473f85390d6d489e043808501122a2c2a685971b7a112c64c856f0c52489630d8a92a4470b9c8a1521d915a28ac04c89e31cfa38a4680901118ee1f643eb8809238a2f9290dc6651a6530e62d885bf151629cc61c921b14f64866076858498db1c2c43f8346987323ec74a8aa684cb486454180a9014a22b46c586db18da29fc44d8747115a404490c88c511fe487453d8a830dca28ac05480a50132278c36d865911a223341f283ef07da1fb43fe892512562a8c4a38265150e12042dd8e7f0e62431c89180f9047230e453b42658e46163405480a301120994910c4d522aa135a132c7470dca1c8c2c686f7145602a4051809913c602243c8885914ee0e4c82492212446133c2258bbf0e161c1c23987d70b0a247c06280ed14e644f42df8264a447127c22387b4a4431d1c3728209047a1c2c735844b1b79487690c921b867636ba90cc8fb2423449c5534e839cd612045438e830f222a9a906c32710d9480e3e087a28b2722042c94ff390f60d8c082810306be069c43b872f09023b6c8a1892b0412245c7f951ed919219f2672c87719c9473e43c91b78b8e349a8d0cbbf08e13f6645788790c7615bc7f380d71fb2230a8ccd199069d467e1ed83dd00e946761a7871b2333065416a80749ffb0b9c3328ffd0a9a)) (q (ReplayFast.packedGroup 6 0x1efc54f887510e21d0c6cf87ed09e2220a704c8ad01e607142a68a730b6602a40528fc1119a34ac3f98e089f831964454cd890dbd07160798a73212a071455588eb11f223d45578a83154e3f0453f90bd14f60fac1bd88bd0f7e1f3454d88a922823e5453b50bd86f60cbc92e4fc1838a222c55541c594e607141ca83831506476453f41c5a12a3f0432186310c8a03cc2a68a730b6642f40e28a7ea4ef1fec6d1c3f11e15071608184270b3634ac353809913c622f40e28a8311f6368c553912117f21f5489441c58132278c93b82bf00d22f8c4de92790cfa071493dc3e9084149e6515809907d641ec21052779456026420f83e707d60fa493acc6124d326f433e50bd81e629cc2d990950a9a49a444880f314e616cc8ec8a830a9a28ac04c8aaf24de42f487f8bc11e1649ce16e841ea17b158444d80f30b1a2abc1328601094229cc2d9854d24de476447f8a83217a42547e086430c8a28ac05480a70132021c04289e3011226245f188bd232e0afc3ec87cb0582107c54d8aa307da1e0c646892f10de2a7c3f692730eaa29dc8a089ff208949ce43f854d1456278c396872f090607e4936c461121e02c42b951d9913642547e086430c8a03cc2a68a730b6616342b08a2b0132278c47d88f3154e2abc1328c590c02128493691d90ff649bc938cbc121622f8a937c1010cf216628ecc6a7119a19e48588a2b0132278c0348be313462f048ec915f109549b605380a30e861d343b38d84a17b03cc53985b3212a153485e926998b247b64488aaea027143c80950bd81e629cc64f8a7b0832153484a88831136224455790bd11fd43fe515809907da0fbc5e050bd8ac2226c079858d04ca18046cf8a730b6642547e086430c8a153451580a9014e02644f188bd232e21bc3f68f0b0ec60fb44978bc117c61f643e58a9b15464504646871914ee2a7c2258755214a1bbc2b980c9121d42567e0863101e6153453985b30d4e22b455788f311d62a0c55583951a7e367643d8a2b013236727e0c0f30a9a29cc2d986a71456026480788bf10f622b455788f311d62a0c5558395112229fc6cec1031a5644845fc84270356323e64791ec9aef28ac04c90111782344e1f68ce190123c2a454ce4111521dbc85e8d9c82fb112c38c40f3951e357453980f3153605f41ca8a831a2633845574d1391e6309a670c17d072a2a0c6ca80a9014e029445688bd0f7e1f3455388fb0dbe3f04438417d8b962a3c5158099010e02140448d771a26338432c868b0d022abc54986310a9e15c40be88cc99c3172c6bb8d131b2a2a3c05480a5010e021404486db0bba2a1c3af845b24d22abc45e87d70fb243fc6708d1524da2a4c3189094a4db2a3c0528d9501521b6c2ee8a8708b61f5c3ec87c515461f34515809913c6187c30d84e924de23f42b986450aa2154c491926d121d49be353809913c6034c0348927134625748e18fcf042e49b60f7926b82ea2692670c87d0dd21bac6708572a4d323bc5e48aa69a27365454780a9014a021c042808910ee22c44568a93155e1a0447786db154e17743e68d12a4cf13a49284e15919a35a43f68aa30f6e13a470a50ff8b9628ac04c89e318ca22fc45e84570c8a43fa6bbcd95151e02a40528087010a02246bb40f39b2a2a3c05480a5010e021404480f31aef1b7c340924481e749ac539889b1b2a2a3c2b080a9014a021c042808924ce49a445e900f117e2a4c32286430d021b6c2ee8a8724da29ec6bb8aa711f6187c4498897186205d454f8a7f14ee0f1c0798753008e090c102827c9aef2a3c6ca883d0f862a8c30d84e908de1c6439088931aed49b62e58a2b0132278c87f8c64a4d349a4547526b951e465c934c8ad1c31499e5398383196d4996449888f153e2abc931c7f324c322b4466525f8a06143c423525d87d62fe2868c4e90c353fbe3fd8bc0887f15342cb8599145602644f188770dca10fc46688d10ff61fe40d38bc11ffe434407e8feea4b70c342125259879e1eda92bc94f03a9494e05480a524a61b6a92ac0d514e5494e3408265151d49460f789a498cb0e3c64f80d518c9493e15f841ea49b02a4051846d09a1492e0e284209c6737946ca85b70b6238ca924c45b150d491e31a88c2a48b403c5495243847a243a772c34b1cea3b92920c8ad232d48fe0c090cba19614e291ec9a10a7148ee0438085011218ec3188a970d0a2a4a91cc5bb1945489632c865b244948de31888baa46721ec5e4522f8c76370a86ccea3155d32763ad8c9ca12f05d4311504f9a7229da6d3c0a9014e1efc3e28da69b7720545514c398cde2a4a613ca8f0d1643621a9c0a5014602146c6426584ca2a7c1a985b10b6e16ec5458a97150e351c6138a9b1caa30e26a1ce0f117933e605380a304b60e9c14e4c278ee2309a1a9c26506a63822244c0a501460e740ad43af8662413a1a9c265153e33e41a9876d154e1dcc53b8d4301f212245438a2b014a028c04c89e30206041c0828a7302b6055406283af212e424c6af8dbb1785425e67c8265153e0d4c6a180f9014602940818a7302aa03143b68aa709122a1c85e8627243a344454543af87020eba6ddc3f10ff6234a1d7c087010a022419a823b19ba2a0c1d7904f2089357e8ef87f910f223321a9ccf90e86350c07c8489150e099454f80a50146021c04280891536395485e8d5f1516) (ReplayFast.packedGroup 6 0x28ac04c88cb0c36187c0ba8d4702060e0c93b8479178236f47648aa29b7b05d45158087010a278c04484e9134a07bc48583d5223a41126bbc4811d1d351e67c8a8311e62abc45688fb154e021c0448a7f1a96457c42487bf0f862a8c27489a5112a0ad46a34d4b9456026448a4d4790721eda6a0c0f3151633e454188f3155e23e455582650bda29cc36188fb154e22b45158099010e021404488cd11a2357c3fd8d41152615549378d2b1229350667c88f3155e23ec55388ad06a6187c30d919702ea385267ccd41154e02a405283530dbe33e43428aaf115a196405388cd0fda465c4384d41815202941a986df19f21a1455788ad0cb223343f98a9f1a822a0c0308cd89a8302a405283530dbe33e43428aaf115a03cc5458d470baa2a3c32c85ed14e616ac46883e50c0a17a454386a7014e02644f18d49085e0dbc45e87d30faa40d40c28183027e04e4023810314ee0e8453f4cf981e62a2c6a385d5015202941a986df0112021435285ed14e616ac54780871526155432c8d4086a703cc54586491bc9071605480a71ba503ce0e280f3015202940438085011215342a78a8f1b2a2a4c2f086810db507166de8e11038a2abc0798d770bc22a3c4568353150617dc5438c5919f2158404c89e31a96189c3228e1f154e3be47298a7f2162247c49983d5209a166c240922ca09b049c05280a300d603e40848153015603d26dece1101e635dc2fc8aab038a2abc2f08a8f115a36f47fac8d11f83069c2cc4e53915a3164515809913c6394a77cc8ad145602644f183a314fe394e73d927724e1387e1a98a831c2203cc6bb85f90bee2a1c0e28aaf0bc22a3c4568561015223ec77c86591ca5352e0e28d4a9aef0d4c54181c5155e021c04280891a8e23e455582651b2a35da708c353150607145578087010a02242d58d4711f22aac7198d77a4a62a4c6a6c6311a9133e60e28aaf115a190c45d864306a62a0c07987d309f62a9c47d8d470b5617846908a8e86a7071455788ad01e635342d585e10bee2a3c543854d1142115c1a948a18c8a22fa1a9c0f31a9a178454785ab0a9a07145578353155622b462c88a1024e1a9c515809913c6384470f891317c624ac4a990ff1aee07547858a9f0ff60b74553842307260df453b8a7f0ef233e270fc8ad1456026462c88bd12561f643e587d507da2a6c5518aa71e1632344048a9e9c2303cc6a685f7150e178454785ab038a2abc1a98aab114222b409386a70132278c48b894f133e247c0ea8e0907260df40248a7f245a22b43a98481117a12c43ea91c29c1322f46d6c2bf0849115e32184570add35360e28aaf06a62aac20c88ad01e602a4052806d00d609946ca86db0cb235340308dad14fd353632c8265151e158405280a302ba056c6a68e1086a7071455780f30ac202a40528e410bf21b6c32c8e09076e22244458352914303cc70f8aab0bf222244458d4711420d4a70fc1c5155e0fbc4568dbd11a138264568ddb075638426edc0a5014601ac0ae815b017a03d26dec1c5155e03cc0438085011219e433a8a8f1b2a2a4c2f09252838b07146e84d9d86fa0d924c7ca2b0132278c278c305131d0a3e3ea830b109107160e284f101e636f44758aab11de2a9c052828f0c4e02a491d86db0bee2a1c3b286310a9a23143538a2b13c61204651859b035236743968ddb0de21bbc2b984ab015a140c00592689bb712043b2872d10ee15342cd86430c8a28ac04c89e3089a224453f81051d422424858891e9b3b28ac04c90130fee49d2147c0f31b7a36742a6828f1ba136f654785e1184d367669084f1838a23ac55585ab0b62309a147c1c511d62aac079844b051e13c4613c0a9014a2a3c6ca868b0db513c605280a30b6236f4688859b018a03e40aa428f838a23ac55588ef154e1d340798a2b014a028c04c89e30b5617842fb8a8f150e120422685970b3615c407c81a9015a03140a98e1f18461cc47cf8bfd14ee0e9c53f41c581e6049c51580a5014602644f18d47184e16ac2fc85f70a9a2aac5438ddb038a2a9c3b28dfb0896116c2268a9b0ae203144468a9f0902328c2cd80f9035202b4448815314fe0a3c3f687331d42090c5fe89090a56245c826428f86de2aac5538659112229fc54f8a870eca28ac04c89e311ce0f9414787bf1176497c43d8de6851f1c64390828f0f3907166ed8c2701e6351c2fb8a870a9a16ac0e284f1153e1db46938a9a89e3376c0798d470bee2a1c2788d9c9bb702a4052862724761b7a6cec0a7015221c43df8e6915361f7455188af118113c60798d470bee2a1c6138481038a1d0c3f68da10e59071661380f31a8e17e455585f7150e02a40538ddb10e503ce0e280a9014a382432c86df1c8207142788aaf1c12196405480a50dbe189c6f2889114fe03cc2a68a730b6618143538aab0706367445f4e0989e22abc079854d14e616cc6a044f1838a351c079854d14e616cc2c68561145602a405380a5013222b47048aa709e21b7c32c88d1119a1fb4173887110e61efc3a18fc10c021ddc6cf87910f062a7c53b8a9b110631643848d6f24de34ac2cc8209010603f44944fc181e629cc2d985f50f021e3c3ba8a87153629dc7fa8a9e9ca7328c54f8e31117913c62b081c51a8e03cc2c68e410c023824553854d14e616cc31388ad145602a4053809913c615c42b78e291ca6))) (q (q (ReplayFast.packedGroup 6 0x2aac46d85ab0b8616dc2e88a8b151e29cc6ba81170911236e0798a971556354454f88c5083238443f687f3154e236c4048807049a0d4451580991b7a2a3c33282651ca63a0435b8e55024e180c2508539133e24ac1f7926f10f231da72ac0f3152e36f454786651556354454f8747049a0d44708880710121fcc55388c508321fb446d82651ca63a0435b86b30132278c5398e9b07de31dc43c859719461cac54385390be21e444d08a8b14ee39547dc4e9b945602644978c61128a268c8c3902c9d031d1c0798a97145602644f181cf03a20724497892b128a247c816872b09022a1c3c88a771cab0e4c8394e5381e62a5c515809920b207440e48a73125e25148168481150e17c4545854d1ed1388e0798a97010e021404486590cbe2a4c707861e891302940518087010a02240aa815b091203141d3904f2089385667c82349c2303cc54b8d011b1e0932707c4e918e93836372872e94470e1c5114dbd912e09326cfc63b117d363e44b8a8e9aa322541264d478f9a2a9c3ba8e0e99b318ac7214c278fa2247a3f5c6e50e963582126ca7f07d603cc20c88c50152029c4569241049a1f343f58aa6849b4904456824d14ee29fc1f58419184e2a8c66c8aa7119e231407980a9014e1fb43fe886f10e22a7c3ba890099b31fc47404c27810a021c04480f3152e29fc6138a93248222b41268a7719b22a9c8938e551d021fb46a987b709d231d403086590c3d33660798a7f248222b41f58419118a02a405387eb8fd621bc438889d12011fae3f688ce849b02a4053824d154e1fac3f68cd915561e3c920886e99f3029c051829f03fa0a7266cc0f3152e29fc1be83eb115a42d40304c75856a49aa613c65f18d11266223849891b703cc05480a7120221ca3f5c5a314fd09361368a7f049a168e1f58f0a849b0fac0798a97118a28ac04c8087010a02243f887f90ff61fcc5518a9f1caa221c4498aab151e1a8c1be85b723ca04cc2d18a9310f624bc30d861f19ba2594274817524a209322d1c3eb0cd6072463a43538ff6212a079c0f31516309c5438cf906a62aac4758e0b15362abc47a8aa7224e340a1a9c0f31516309c54385e906a6029405486db11b602240428aaf24a61a942d18cf90fd62a9c0798a8b184e2a1c2f483530152236c0448aaf24a6407454d80a3099e3c3426a844b09d61d0c6cf885910a61c1c3e28d508fd703cc5458c27150e17a41a980a501521b6c46d8089010a2abc92986a5203a2a6c4568659014601b441e91270fd62a7c2498f0d1ad223342758e0c91b702941a980a901e62a2c6138a870bd21b6c32c8cf90146021c042808911de23cc7088685154e2a0c5498cd9116215546a3847711b6165c2cf85bf01f229cc0aa80c501da41145e488bd06962a6c6a0c7bf17e9236e67c88ef154e02941a980a901e62a2c6138a870bd21b6c34288db0112112c23684671a81351e67c88ef154e02941a980a901e62a2c6138a870bd21b6c34288db014602242678f0d089611b46a0c4eb15363bc466d8aa299ab060c2104cb3818a33525f0cbe10621309e67c80f31516309c6598aaf11de23ac7088aa7155616ec3b28d410bda29cc448888d14fe2a7c0818d769a8332cc5578cf906a602a405288d70db533660798a8b014a028c1b78395071229cc53d85ed1b1d32ce0528353015203cc5458cb3155617ac36d8659115a309c4664cb3915a309c1a980f3151602a40528cb3151e175474d86da996733e44628d410832226c47f883d115a309c0798a8b0d4e28ac04c82650b7617b45398395119a3c2c3b186770cde0fb487f892b12f625c475188bf09fa191c031913d030a060c6428310984f33e46a38aa3184e2aac47588f51965309e6a38aa319b236f45478c27155e1ff47114dbd915e33e41328dbc99b3351c55188af19f233646decaaf11de3b245534cd99a8203cc54585ed14e616ac2ea8a8f1a8e2a8c45787fd100a200c54f8cd9145602641f58e7b1b7a2f026a3cd4719f223bc55788ad232e1fb472980f3151612848d08ef90baa38545474ef986a603cc2c08a8a9ca733e46a388f5155623bc55780f315161fb41a980890fba385454785d524a6293c2c04e1599f2351c4778aaf11ea2aac45680f315161fb46a08a2b013209942dd85ed14e60e5470a8a9f112a29fc1f58e7b020631146de836505ca2f0270accf911ea2aac2dd88ef155e09943618353010e02140448e1f1526186c5fd84e91c2a269270fc5550cde328a70accf911de2abc45682b51ba7465c3db4d479a8210645538d471ba62aba708c0f315162a3c2ea8c269ba7374c65c4de5830a40d26e9ccf911d62aac3b285bb1a820d4c0798a8b145602a4052809913c6223444888d7153e29fc36d87f509020df42f68a7302063d3473b847910fa22042ac87311bce06ac5fe4d47954e33e446287f31a0623fa6a0ccf906a602a40528a8311f223ec5558aa71a8216ac2dd86db1a8e2a3a6a0ccf9150623ec553835301e62a2c05480a51a822a3c2ea86db1a8f19649324d4199f22a0c47d8aa711e62abc47c8aab01e62a2c515809904ca17b45398d410cee19e46a38f0b0ff61fcc5e08a9f19b236f651589e302060e0c23c8361066a0cdc4854d4781e62a2c0428087011233e454188f3155e35043378a930cf219dc47c8aab04ca17b453986c311f62a9c3b288ad06a6) (ReplayFast.packedGroup 6 0x3cc54b83950fae1f640e8809913c6084c88f8d429a9707446a3c421084a0b6c1884d43884210945f182db12e60c42650c87b0112021c0428eb720890d5e54588ed154e0eb454f86e503a62abc1ab88e91b4e32443a1878d24921c1a648c1d3155e1bdc05480a710e620546484357951603cc54b863b0b8a23b455381d3155e02644f18aab12861f643eb8da711e22a0c4c78be313420d5c22d8d211971263e06988a110f215c24a1c0f3152e18ec46148ed81e620f40e98aaf128623b4442890491db1f34461894303a62abc4768aab075a2a7c37287cd0e8a1c1c22580f3152e189c31d8a8b0b1203144478d43070634fa4a1c3ad153e1b943e687450e0e112c0798a9703a62abc4a18aab131e2a0c6508dc50c4e18ec5458589018a223c6a1c0f3152e1744547889114fe040c09c86ab0d5e3c242ce88470e56164a4c7c3ad153e250c55580f3152e17443a286e50f9a1c1c0e8898f150e37141ca844b01e62a5c313863b1516422c1088a8e931f03cc54b87450f9a1b940e98aaf19d614d467a88470d6e1ae43fa8641131e34664478667151d342688e911f17ad333e382834a995f2a3c2a6849f88ee03cc54b8087010a0224547849f0b2e111c9124c6f865e0d8a4a1c1d31c2520466668fe08acf31d430f44a98dd607c43844489a31620421d6c1d319a509363ac8d1883a7021c042808909122aac6a3904503a61d0c3a38d851b7a2a7c53f8a73195e0cbc1a181d31b7a29cc6c28a7f09122aac3a38a9f0ec229dc3a180a70146081468482990472333c1d641d38112021c0428d47208a122455581d314e60e3c1268a77042612a42b38a9f0112021c0428d47208a093453b821309122aac0e98a73071e03cc54b8a2b0132278c4568e7d006246448958923128621fc199918d121e1f3490a8aa71ca22a1a4a1c9e3013212245558089010e02146a3904501e62a5c0e98a73071e00c44568e7d049a29dc8c889232256084c51583471106031c8ba45678ace022404380851a8e41141268a771ade084c2448aab206e13ec37281d314e60e3c0798a970ba228ac04c89e3115a39f401891272256220c48f8069066624244d18433242a1cb44038fab0a72071c33586b68acf022404380851a8e41141268a770426122455581d314e60e3c254c881068509360798a97115a09343348c89119a2a7c3fc8aa70ef2350a126c4891556022404380851a8e41140798a9703a629cc2e8838f006222b473e826d145602644f18e951d461f5c034892717c6268c4b3824d14fe225454f8fb5087e2f040e3866b0d6e234429c903b0952129c3858731041a092a21fc8091e160b8c706424d871e28ac04c832f238e2f0476d8da283a722b41268a830112021c0428d47208a38546ab843f151e352c545812709122aac0798a97145602644f18e4514fe0ddc76c8e53077229dc109834701ae033c2b388831ffe250c4a8810b03a644846378bc09ca712245558089010e02146a3904506ee38546ab843f151e352c05380a501464724102821314ee0a5411c836301f23adc0a94e45887e363a6a5c32f196d10fe5458489155603cc54b824d0cca153469788ad18ee233462c843f06b2069c1738d4a887f15340798a970cca022404380851a8e4114515809918ee233444186e50dce10fc7fe4d579c2a022404380851a8e41142448aab01e62a5c37b80a7014601b46ab85db0be22a3c54386651c8a0dbc1bb838d14fe29dc72a8e5303de1bac11a8cf1052a2a7c11c8cf29cab1564651922c9ca703cc54b8d570bb62a3c3328e150be22a1c8498a2b13c624240798a970132278c456912d216539160798a970112021c0428d47208a38546ab85db151e19942f88a8721263a047228e531caa29fa740c0f3152e1994515809913c621ec4408333066231dc4668c590b32243c17392289cab022404380851a8e41147408e551ab229da740c089010e021474c90449cab122455580a7014633c414f8295153e08e47414e539c8a022404380851a8e41142448aab014e0294051832f239208141098a77052a08e41b180f91966054a722c4891556022404380851a8e41141268a8307720e8c53b91cb14fd355e0448087010a351c82284891556093454180a5014609945478d571a9e29fc1978e0f0772472c53b4e158112021c0428d47208a1224555824d150603cc54b80a5014616ac2e185b71c662a2c5478d571a9e29fc1978e0f077229dc1099159068d383e05280a3196605726decd4709122aac1268a830dee01b43a1876114ee0ee470a8d089b0b1224555824d1506029c05187430ec21d1c6c2415f82be03cc54b8087010a022426c91711c1e2a4a244c8870911351e1268cde8913351c5438489151603cc54b8a9f11122a3c33285b5090236f42f98a7311163d3453f4e11865e3baa6decd470dee093454184891516222454780f3118a022404286a31c82021c4458a7f0b0211c4222861b152622d42aa8f5519f5351e2448a8b110e2a7c90888891c8912260798a9709122a7c6a38d50891312241268a83010e02140449127154e23dc6de836f07620e941dd83bd208a29fc53b8a73065e084c6b14dbd915a029c052842f1aeb0f944674489849a2a0c05480a70fda1fcc55388f710e221cc3df878d1cd22a1a126c24d111612226a8c63b1c51236e8a5915509a9122612680f3152e)) (q (ReplayFast.packedGroup 6 0x33f48228a5b14e60e3c6788ca1117933c60798a5b02722a6c8a7858908da226c6788584996719a46444a5b94b60eb409c8a9b196608844d280e31a0532ce0448087010a33f48228a5b075a029c0518d03018a038c4d28cb3052a094c53f8d91865e353e1bb834499670dbc1d38a7f065e32ca681c0f3152e127c54f81391536453c45e88c30b12161443c844b08da16ac2ed8a87151e1d4c24084ab0d52328a67ec3ad02722a6c1168cfd19ff03b41d9834e99fb04e454d83ad045a127c54f80f3152e29cc2e88cfd1a061c7c2c0878b0c4e2a1c67f88ba9a0704e454d80f3152e127c54f8a730ba211b454388bd19ff21e44568aaf1122223c53f8ddf151d33f607981391536226c67e846d19e333c43014cfd81e62a5c09c8a9b075a08b424f8a9f11361c7c3a187850f162a9c5438cfd0c05296e24f8a9f01e62a5c1d68139153601ac00d846b14b616346c88d950b02162484585db150e03c4116871f0f0a2a9c67ec535108e1fcc70c4a5b82722a6c235889b075a03cc8a785810b12296c11680ed0e3e1e2c3014a5b82722a6c235914f0b1216040798a97151e006c24f8a9f075a021c042806b011203c42f8814f150e12743a984811ef6136467e8785154e45dc5518a5b152622c431585550cb6181a67ec49f153e0eb405380a3053a08e46bc873091db03cc54b8087010a022432c86650cbe365491543ad82722a6c0798a97010e02140448a77075a1d0c4768a9f19fa2aac3b58767150e2a9c9268493191a123c55184ed115e22ec313862b1526186c4468f2e99fb29dc1d688ed1a0533960798a970cca341a65cc3eb1e7d23b609c8a9b0eaa1d5c5558e0b150d0eb653b83ad1556127c54f88ed14fe32e467288bc997323b453f8381048632e45478cf1911e436265cc47702722a6c0798a97145602a4051809913c6164c2408a8708da133c2f88a731e12040c333836306ca21fc19a833724461cba476c0f3152e04e454d889711222a3c55785b70cca372c6808a870fe61ff42368aa720d62a8a24fcea319a50f1e3f98d00875b221486c41d391ee3e1209cc1d3155e221409c4357a392411209cc35701e60f1c41e890508520224043808511da411407983c7107a1f341d68aab027229cc37b8a970152029c051809913c622f44618fe110ee21e443d86270c7618fc3208205042608543838a8b122629dc225893d053e0a5411c8cb9151e16dc67e8a7f19e21e5424f85f1099d33f61bb8363068a02b406d4cb9827229cc2ed8d4f1c1d23b61ab80f3078e20f41ea8904878f0d5c55581d3155e2a9c4788a8319fe04e45398cfd06ae2a9c65c8853078e1f1455188590f6e3c841d68087010a02246dd8a771b7a22c46d18a930eee13a415a8a9f18ea269407080c3021e29fc4768ce49b7b2aac1ab813914e632c41e387c5154632e479087d70fb2214c42c86f701e62a5c6de88bf0c4e18ec6d78a8b192246826dec13914e603cc54b8a2b0132021c04289e30112031407680e1151618ec45085712416247c7d99267152536ee09c8a7319fa0d5c55383c70f8a2a8c65c885310b21bdc3c891a11b4622fc6d7c0f3152e189c31d8a8b1b4f03b42c44da383a62abc55383c70f8a2a8c37b83571972214c42c91a1150e33f4555813914e622e48e78a8b01da300c2c44cfd86ae2a9c0e98aaf11e236ba65fc2b50f6d32e61e381d3155e02a405387bf0f8a36ec43743c783a62abc69f8aab075a074c557835711e22a0c09c8a7301e62a5c1be88bd118621dc43d86270c761c1c545844b078d0eb655581d3155e1d1c6e8435795560d5c3a1875907590d5e5558cbf07aa0d5c5414cb181e62a5c2d585c31c66486454548ed8486383428681d3155e28ac04c89e31fe632e21abc35703a62abc67e8a77072628ac04c8087010a278c04488bd10f622c454988ed14fe223454f82431c1a39ac1af87ed0a1a0f944738ff3196133f667e8cff86fa23b453f4cfd86ae22f409c8a73076603cc54b8357014e0294051887710f221ec3848205052a08e44768a7f06c603e40ad81530b5603140768cfd151532fe0798a9706ae04e453981d3155e28ac04c8087010a278c0449045197e33fc5418d8f14ee3f8445e88c3040a085443b887910f6189c31d863f0c82247c03489130e0e0d14545898d127a112c06280db0b06001c05685ab0bb6117c54784270b3644ec2408a7f153e0e9c6784cff83a62abc0448087010a411409c8a7319fe0ee453b83571b1f084c7f04d43a39229fa684cd8f14fd32462f8858491db074c8f643c7996616221d6cc91154d0d5e0e98aaf0f9a369c55342118f9a35ba09cc35703a62abc09c83ad153e1b944768aa7078e23c44748aab0e8e03cc54b8a830e160e54601821119710f1e0e98aaf1b4e3de4648413991da2a9c1d68a9f0dca074c55780f3152e28ac04c8087010a278c0448139150623c46d38c910e861c1c1e39045042608541068a770f1e1e445558a87071e33ac2278d08878f337c09cc20511da0eb454f812703a62abc0798a971456026420c81d1111e22444428a8f14fe31f41bd8103027233340628d4314f60d3c1e3826d084210946a382db07d225c46c2c92b1aaf12148a84d4381e62a5c0e98aaf111e22141d68a9f15561d1c4488a7f06f62a3c1ab86e51a86230c38386270421350e4768aa703a62abc6d388e91556) (q (ReplayFast.packedGroup 6 0x2a40538c75192621bc3b68a9f0902159c60183570e61159e63a8139153609940538ca10152324c437878514ee1db47258a9e86af099409c8a9b014e3284054886f0eda2a7c1ab80f3152e021c042808910fa1bb46518aa30cb2196c5df87b70ace2a4a649cde104c931d61328ca10152029c3a18753192621ba601c3a904ca328405480a7180621c471887ed1a19296e1f588ed84863cfa132cc97155e32840798a9702be2a0c55388ad17e22a8c13285cd0b9e16d45558d871b2a221c1f58cd311a109965538c9702722a6c1ab826508d62abc650808911da13ac6a98cd691db2a9c5f88aa307521f543e980f3192e04e454d835704ca11ac5578ca1152e14d466b87ed0f6e31d44768a5a99af325c5578cd7155649846728aae99af2a9c1d487d50fa6325c55780f3152e057c541853506ae112c04c89e30eca3c2c1f691ab14b6190489484aa84cb09945518bf1154d0996043808906ae325c5578ca1094211bc5df883901e6221c4498aab151e17f41324c979a62223454f8aa70eca03cc54b85cd0a6a0d5c225888f213e2a3a4d2c1c919ad057e650815f02722a6c05480a7134a1e0447b8874934b2a9c4d28aa317e31f0c1d449a586ae057c4d28bf10112021c64b88391c8203cc04488890f6e293c7978566992f221c0af4bf199420d5c4d2815f010e02245f888f7154e0ea43e18aa31bfa2efa5f8c0f3152e057c4f58aa70a6a04e454d835708d62a2c2e0844b110e2a7c3a784ab0902341a4f5c139153602a40538df4934b22140afc15f19f5071632f862b0d61057e5558139153602a405383a90f7e057c4d28aa711e2071443888751c621fb46d08785153e29dc3968c970902090c68449a587521efc0798a970b9a0d5c22580890a6a1f0c3b28aa3095626943f687b70f6a2efc2758c75111a2a7c2408a8f1b2a27aa4d2c76501e62a5c29a85cd06ae112c1d484ab09661f543e984190132278c5f88d7d0c8222e431d90b3124e244c5f1884b12ba25dc49e8919134a0c3c1c68fcf04ee34661a1834b191b0ccc06d4bf187521d943ea87d301e62a5c29a85cd10962fc473e864110f61ae40c08db506892fc63b280f3152e14d42e68357089612ac28584b3145602644f18927123e2f8c4ae8919134a346449549a58eca0c0c16c8049071e374409c8a2b13c611ec397887f0de20864484849f818e0d1a0afc0f3152e2aac1d485cd145602644f18aaf115a39f40af8aa70a6a1f4c3ea87651286296c48f866b12560d4e8af835282bf03cc54b8aab155e22b473e83a90f7e0d5c09c8a9b0152029c04380850112127c6468bf10fda34fc68088cd1be6352443a8e31151e365432c8a930c761c5441d861f1516225c30d815f02ea11ac134820313492fc65558aaf14ee0e341d487bf06ae04e454d80a9014e0224437876d153e2fc45478d951a861ff455187b70f6a2efc0af82b509d6269430f88970b4a29fc061832f1d6d350e45683a90f7e03cc54b8087010a02244668df30cb22a4c30d8e591c461eda69fc3a90f7e03cc54b813915361fb44298d01151e1c6c44b82051a8532360798a97155e22b41d487bf06ae04e454d80a9014e021c04280890f0a21bc3f68d01119a37cc6ca86591526186c30f84450e360884935449f915a0ea43df80f3152e04e454d8a2b0152029c04c89e30e861dac3a9886f14ee2a7c3f68c8d093e3c2c4668aa314fe0fc4334866b0f961f245f24d038712315a669c08701122abc41c8a7b8f6e388c3da49cb808e0e44140435786ae04e454d8ca10e311c4e3a7917686af04e454d874314f62a3c1ab8aab0f021dbc5538a9f1c2612040798a970b6a1994918435781e629ec54784a102722a6c44d83570ee61db455389cb0e26334c551888d155e09942fe8603243a369c5298cfd8e6e1eda669c0f3152e2a3c6698cb78cca35a24e5c13913962a6a1abc13915360d5c4e5cca10e410d5e53d8a8f0e862a7c4e581391536226c250879d045a08145f88aaf1a7e0224043808506ad272e53d8a8f153e12040798a970b6a1d0c09c8a9b107a1e146508a77196e29fc1c08bf10e4208141218a2b13c61cc4399887d10fe1bb437890131fd620348ad89ca996f29ec5478a9f0e862fc48f64c579cea22fa5f8c0f3152e16d409c8a9b0cca372a53dc1391536315c55387810f0a2aac53b8a7b070232da53dcc57154e328409c8a9b0f022aac3b68a9f01e62a5c2e6878514ee16346ca874317e229ec390820519fa225c53f824304fa223c5578d0310fe337466f4d0399de2a8c0798a970e5e1cc43f684a70f6e1ed47118daf0d6133f609c8a9b19421c841028a73008e09f41218cb697e32fc465b4cf9860e107a678c01901e12fc609c8a9b194216346ca832f19e22a2c3908bf10b1133c60798a970c76389a650c7bf0751325e3f68da10e5d315e6ae83a90f7e1f0c55187d50fa603cc54b85cd0a6a386441e858d1b2a03cc54b8087010a02244628a5b0cb2197c549861b1c4637bc3db4a5b81e62a5c4568943145602644f18e7d0d6e23345f191d51fdd250e3348c56826722b4099449f82722a6c05380a30ee6325a1d4c3a912862a2a1d6c0d506ea0d121d4ca5b155638dc09c8a9b14b62aac1d680870f12127c05380a319422abc1d4829d19f2222c1354ca194b634c21d4c3bb07522a0c53f8ce500c1296e04380850112) (ReplayFast.packedGroup 6 0x38c62c285890bd211c2713c06b0c9e01d2545c87b1515388e2da8ca29c330fac4694e15915a22c45ba4e13915a2e72707c37d1bcd382e035846d0e321c7c78882d300e937f612187570e61003e1dd88f7001d37d600e84e5056d37ce03580750c9605a430f4def84423d026f0c6dd10ba1b6a6efc18f03d1376e8078af09ba31f0c57e4dcb8b8e1d7c22d84aa9b7b0ab43db4dbb8e8e2bea6dac7fd15f92a9e3c88aa69b5f23ec9064dab8486091c10b4da799aa230a521c91f124624ac4ad8a432351183e0f386e0834b183c30381a522e5368e07280c29b431e4443a4d958472383208dc11b0115361e0dd80c291b7236c6bdc06b052201426b5c5110a8935760da81bb07a5354e086808a9a87449c57f4d3f85860ca2649cc930c4934f61688f409a6314647304d1f8cf223440d3859e9a1b01ac274816f02ea01d45f6808c9a131ff43f54d0791a2233430382e70a12326a682cf17117933ee240874918f533963c685f50999338e2d68d1e99bf0dc41c28ad08caf01cc32b4cd78a32111c2754cd38e921d145a04cb180d6004c7494a2394462d3a657c6e51c71288e57d8b791652288c5624ca195fe3c8c57d4c9d9d8e2d2c3188b6897b315441068bd8992f3264312861b1927063432b4c8b889638d2638c19103d53196106834298af15344414bf18b5a35125eec47309a52abe10289dc9557013c14f4aa7809e0a72551c2f9010f01ac043475d8f821d7254fc38f193d2a6e1bd925c952f1e7c79649dd8e8a277241ac06b031201d2419c833012a20d2547c0251fb12a2e43f900c950f172c6324633804e18ca541c03b228529fe4598f8294f700e47cf4a77813a416a539ca151f5128ae373920293d70e1490049e3916e3e8a4cac76b1e8d1e863768d048b4f1d2c82445678dce3272289c7fd1c5912662d88d1087ef02843d043a9916a44321abc03b224905f6442901682bf146424c411f8182047a09cc4d30a26135a079c06b002a004c00b89c0815301ac00a8013002e28ba053c0e30185028e0358c70810f005464540858b8618ec6d5856e80d701ac20c835702be2a1c09c8a9b01461d0c3c3878b0f061dc45558a771ec22a9c54f830d1942021c53f824304f60814390844b08da130c0424089803a08c2043d1ed02722a6c0af8a8701461e0c5538771153e022404388c507ed02160358089010e02141ab904514fe0dc455580f3152e2a2c2e1841914ee0f0c4f58ddb24a90296121827a814701ac0448087010a0d5c822813915360ea43df871b040a028c1328a7e81470ea43df8995151604e454d871b040a03cc54b863b0112021c0428357208a01ac4458d03155501b61c389fe80d701ac2b38aaa80d7057c5438139153601b453b878b00d62a2c650899481333abc2c4406b80da29dc54180f3152e170c09c8a9b02be2a1c3c58089010e02141ab9045014e029405183a90c761efc035809914fe0cbc0548a7307720a7c14e820504720d1c0628ec11d5502a60448087010a0d5c8228139153603546b18577040a112c38e40998112021c0428357208a04e454d815f150e1e2c05380a307420a7c1028c5680d703cc54b863b0112021c0428357208a01ac2b086570b8604e454d815f150e1e2c05480a701460dbc1bb838f053a29fc539825b1bb622fc2f28879195e2f742b7406d813203cc54b83a90f7e265454585c30112021c0428357208a0e34136815f150e04e454d80a9014a028c036806b0e361c64118844b003203d44f5817d01aa2a3c53985e509aa169c0aa499582be2a1c09c8c8115350266044808702be2a1c09c8a9b0f061dc45538a9f01322abc1fbc8390fe603cc54b83a917e2340445687bf1546365453d88cc813304e454d815f150e1e0c5538089010e02141ab9045071a1dc454f80f3152e224453f832f04860d8c1af81a7118a1d0c515809913c60ea43ea87d31d3e42946b0873310ee1bbc73e806912462f8c4ca915b12fe121c04083f698eb11b42c449eb8112021c0428357208a03cc54b8a2b0132278c2b98577110218e431e8ce3068d0d5e1ab8567155627ac53b83d507262a0a4f5c35706de057c54381391536029c051822d0f160a7a2b3c1391536057c5438787111205f4547435799be27ac547835714fe03cc54b856702722a6c0af8a8707521efc63a91410e3229dc225846d151618ec2b7888f1126220469e4c7587521efc4f58d95151e04e454d815f150e1e0c3b88aa717e22a8c4478cd324c927ae1ab8a7f01e62a5c09c8a9b02be2a1c1d481330f7e2abc4468a9f02fa1d0c3c5878314ee2a9c186824304f60814390844b08da2a2c474c63b1cd905f61d487bf02be2a1c09c8a9b0e3205f42368a8a8acf057c5438139153603cc54b85671556382c54585ad1a0d159e0798a970ba232c45394357911610640798a970152029c1d487bf1122225444b8aaf12022a7c5478d010fda1fcc4388aa682fb04e454d80f3152e0ea431d87bf02fa39b2132c3711af5057e1ab8aab04ca32844f588e9155e22b405380a902722a6c3c0886f0fda03cc54b815f150634044678d6b151d0d5e1ab8a8f111e159a601cda91525159e1ab8a8f02be2a0c079889b04ca328405480a7155e240445688710fda35ac4674357913603cc54b815f04ca328405480a706ae2abc4808e4910e10d5e0798a970b9a099465081391536)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4c3c5665321967e2b8c5c68b61261e2b1a98fc8bf0c762d447648b529cdf2e645a28b9d172639bc5c05311a6222e5a98ecba10d06005c0099095263716c451953198b7616c45995315a62a2d5a803d00716054c5e222846ea62b2d142d78b66a6272d145b38d4517254c465a18b7f172239bc5cd530f8902417a4f4d02313d14c365cc87c317394c2e5908b1d16521c4c596436782aa0d9c0ae53099656144c59453079cb211140474db59b6a2bea982cb1b06ee2c0a981c48118f54c0636086c310e14bfe2218496a5fb12fc2a252fb91a221e45f388b3167e2e347118b608dcf2e2c5cc86e725494be6009801ea5ef090c5ef4bb5976a2c641b88b2e976b2e9c5da52f5a24e2e6a979cb3f0b8e2d42978c4bf08e9499e93392e9002a4bbe96b92eaa5db1c5417b52eb879a488a761cb8f15ca2c5c5648ec316c54ba60df92e7836e187a972c30d164d0bde17b92e3855e080a970c4110826005296fc65925bb4a244688f30a5b72e0c2898b848ebb2e3c3ae8b8ca5b3234446792970fe64a6a96bc2fb05e61eda96acae9173e2c0c1c68ae917262fdc58d52d391f621c291dd23b16ad4b461118e4aa59f2eb45a18b650b6a2dfa679cb67172633cc5a252cd95f62bcc57e871315dd4b2e101889104d14b260ac815b031e03d2963cb530a9a2d8a962cb510dda2d3a961cb5119de2d3a93ed27d1699188634c8620a5832e6454b8b8aa57f396c95c52bd970a2d745c18b3b257712043d052b98e162a5c57e821315c54ade5cf8ae917322e2c58192b58f8a4632959d2b11ec24abe94492a7255e4ab40138a97154229847f78b2aa5632e5c2898b90a14f2cac5bd90a7158d4abe72d88cf0e164ab2813d027172d4ab65c287fd17054aae47786d8a5532d5c9418b80a54b4a9458152a7a512233a6b6cae11ada2e0a952cae91ada2e2a951c32925432404438529f96f247e45a7529d8f124a3a93fd27f16b94a6e5bc866516bd4a665748b8b172608445815297973a2d8c3328b7ca52b12045b05293973a2e3c6778b94a5232e3c2408b40a51f222c13482029cb7396c5c286ed17054a365c08b570b5a2d9a945d12715f14a1e9438b66a51322b44578b98a50b4a145cd5287970223a45ab5285972e2d549178b7ea50718ec2b7528196ca19945bf4ba397462e22820cb8120822e7a93fc66516ed49f631d8b76a4f32d345a88b5319b62d52938cb6516ba2d8c66d8b60a4df2d6c5a38b63245e2d82935cb07162e2c545898e6f161d49a61978bf6a4cf0f347bb5265879a187a92ec4f52069495632490dd0bd2150c47d90e71bbe1b6a929cbfd06bd49460b788971112187c34b85a50b42434c0098e9f002600f47308191032a41142c28155065e28cc54f8f6aa43f487c4dd41b585ee105a060c1b501820492926c63116d9183e47d860ea4931d1c706523b8b8616c45c092318d022d9a916c2412457200439752298d1a1a24892c015224948963e6870888070c6c201842e97b3305c7f3857717b215ba911cf771cb2188a90eceb70b114846438886b05d20b0c3c28328a343287c8d052039a4215bc2a78b5898e7150c63952018aaa196c2db8596a33f17a48cf51f58eca3df28f6c5db2431476e0e781d123e9476607691faa3870e4c7ca519f8ee2382a15bc3d3058e0ada8cecadd0ece2df208bc11723330e8c1b6518792ee351a8bbc1d11792351a8bac5871e2203c28b9c25706d91af636186bc882b0e9c20a46bd8d7a160220ac41522e3044c1b6516989d21ed28acc5cb0b8e2ae28a1c3a700aa055289ec40b002944c6889913081ef065407b513585da21c2898c1bf0a460bec892c013002e276a889c523037e0bec00a510d90e621ac1678328a1ff256c49150d9832207a284ac0170026005451b5073895e45a4259432d853a0a6c165832ca0d70e5c023827ca0b717b471385848dab01540ac81530daa17f26f9c6871be5416640c831d10dd414640291daa09f16c46ea504d8642392a824c3e107be392a819c2432063225c5885017832a392a806c0eb1c953ff630f8ff382de392a7f7c8ad083e108475188bf057e41ec0c190509fb30e540e884209e430e6c7904fab9f522adc1be8ab49f530e541c18b049f471b8c89a86d885630ac400a426184c2094c3ce4f9f90c61b727cdc3d91ef30f5c7254c5f8f16317a5f4cbe906bd3d1e240866f166d326e4678c45193508ee1bc833504763372797c8171032004a5f6cbed15be1d545c14bed8e8e1d84570406b80d62fb270bc06b1c2d3cb603591129e4701ac8984f2180d64662786c06b23390036035800c9d1701ac7454e5780d6395a60dc06b183530460358c10981f01ac6074beb80d62faa00ac06b0029004e0358012802f01ac00b4bd580d62f52523c06b148d287e0358a1e942701ac509405180d60142029c06b00a5281e0358a069df31ddc40e84910e813bae03580870026005c00a80430e813b0637287470e0d01d6035864d00e937762dd8ddc9a471b9c691423585a208d2755c38722393a7e03580172061397e03586990d36397a74dc90b17c60cc44f54e9380d608b48cc91409d072e741f58b2c9d0337f443f83628a8f151c3704e6180d6467a72ac93912a1394e35890912195394631d8e429c9701ac03a4e4580d6005c8194e41845a0d3a71cc897162538de76e8f9b0d6d38ce23f85290961) (ReplayFast.packedGroup 6 0x4db604893730c3e06f434380c326da4a8a9b9c16902e24db472553718fd6434a9b7d0a10f36204c3da536d9fba022a9b5c24726d3242485953658b261cc29accabd0b762ae299cc5730a9a2d7454b8b608b8b2dfc56585c516a94bb65d38bb515d549e626184bf0db149565888b151e923ca21e8d2190c360f4492a526b863e21c27afc6990d364caa776c64908e50f460498e5887972d440428b7a85270f2c1498eed07a222149aa4efb9df61fcc3f88b8c9df72e3c3fe8b949ddb0a4c1e583671ebe3bb438a876f20fe01d444293569ddb3d7c1e5829306ce112c3a184b708e611c403a84bf0ef64d5c20884131dda3bec0798013003e26ec90dc7cd0dca1c1a7afc3cb05263d7c38a907f00ea06dc442888b24360f5c20b521b85260f2c7af871520fe22142bf864925da49aa7afc3cb05260d9c313888523050d9e3c0878d08e10a4e14983d1036e11141e593551ebe0d9a1e8c4450f764b5c5df83d10c4a06fc99c50c9a4f249c4933933d172e43245cd4f5f88221a6400b4cc3855a1eea1b3c3cd0c490a4e1e5862707ca330c7af86490afe01d4149836726964d64236877326ae486c97683d709354bb604a92ed011a05d406185a51b81486e94492d924354d661e58f5f05260d9c9a584710efe01d43139357230536fe5c58dbf17393f665c08b9f16623f64566534b8f0a1e4423852d596c219945bd521b9732370c5ce436786ce0f2c7af90a787ae01d21b3c36705260f2c7af80750c92429c90d846d0f3a224c67e926b082e06de0df81b6a4d7025404892ed0d463704046521b87963d7c03a82930c4e0d9c3cb918319fb0ab467e5183a51244c2853cfaf08da22543ce436787963d7c03a83d706cd152e58d8b03065e4b521b3c3cb1ebe15fc2a5876d08da192414980750c9a330c313844b0e86240490d849b11324b3c02a83e5081a07ac1b3930f23060ab477d87bb0f6e139c7979095214e02a28c1d2cf25f64c84289929a8937225c24d9183082d486e04a92fd2269152e1e58f5f00ea0f5c2a5411f823e16a22a5c3cb08e21ddc25f84c5096e0a4c7af80750afe19343248cc30c4e112c3a18901226a398424d889907ca10340f583670a960ab477d87bb0f6e139c797909501524494853d12f1ed6486c4f34e2f8f761edc27387ed1e1644922a5d2b31e61126e44b8417037606fc2d4429387963d7c03a857f0c9a1924661862707ca10442078401082607ac9ac871508da39849b287730f0a152c447849b05263bec7768013015244bc65889e7007a4d2a149d0a700a60a4c966815724d62ed471750a7a59a49ac5da832f06c20d7c07c823902aa0f1414a82ff1b4a429a9b2cf5f26b211b49b2888d0f394d961e58f5f00ea4d7420783cb19863d7c209935908da015432484010c9a07ac2bf8e61078605744478f1f26c94d9e6d28b96a6cb1db4225874326420f2c9afc6271b494d661e58f5f0c921004326841303d601d42bf8cc30c4e112c23884c51cc24d62776c69910563bb29acc4130802103c20883e50e864d649af877f26c60ab477d87b71056004c054912f1962279c9a5c15526954d8e72d913126c33c5c457870717094d7e4468796a6b31d0c3bb8791078605749ac935d855a4d6e40a87b6a6b33c6495f8b1117062b7c9348af89ebf0f2c239846f0ee21e0c7af8f010c96392c9aa9357a5ae0ab43db87bb09ce20e29aac62726a74a2445f535187a218929a7c1bb19614b9e58a87c3162d3d7e1e5847308de1e0c3c58771097e330c3a18f5f1e02192c9738e4a9ebf189c7808685081e10041f28e6111b21b840e1934f1ebe10845958dc316594d3e5cb8ae717222e6c59787c3269b1fbc694533d8a9a4cf2661c57919854d2e7ec8f6aa6931eec9a3c2c71c954d161c08bf6a687192c725532f811a4cba966d2cd15fd4d06101808ca67f172c2d88abca67b16c42b7533b873a0d3a99cc523002d3bee1558efb00294cd6061808a9e333d8478c8b2ea26b0bec89a532b802e005400989d713764bbe3e28f28a5d723c441090fc836f024c0db8e590c49499e6908b4c8ebb2b843ae8b82a2633c5c45d43cb87ca499c97583cb25ae44c423592e925de4994992808f2656276a977c8e31ffa4b9e15688e10f6d44c697583cb25ae499c1f292ef25ce06fc992913108d24cd2898d2e7037e4bac96b92ef24ce0f9498b87b50a4644c400b932b915a4caa973d2ef25d60f2c96b926707ca43445fd861b25ce023c4ed93170ee21e0c079801f266f1fcc78552ef91c6104c200840f25d60f2c96b871524ce0f948688bfb0c36023c5178a2d262e223483f878b01e63a7c4d5837d17ee27360bd88e59cc241121e5c8e507964ba493292ef264a4bac93383e5139a119c99ac9db265322b499449cda142188c1e887ba91cb0f2c974926525de4c9497592670896237447286990d0a2efc3da92fd2142223426180f313761b944dd83e5139a161294cd29917394cce456806087974bac64c83cb0f754cc63c6877b10714cae009932aa65f004c74f801714661a543428a37263a285c89749cd802e44bc00987430e161c1c3e6801f10e21e4417f89ab0426411490c80ef139a392c85490fd01514cb62618584a5eb2e245cf92f517214cae4ed93298cb22342993cbfb260e186a992c0130a36425a991cb9716862e4495d8b64a61f2d145748b9316ce)) (q (ReplayFast.packedGroup 6 0x446e1978a9e84ef4a2441e81ef0896186c7fe8e5926fa0ae49e2809509fe144411c8269059a0f5c44b887112021a9c8e98f61279209dc4668db511a20b9c88d8b8d16c22cfc24085bb194621f4398511b91a233bc54e8a5d142a2d7c59e8b2927da22fc45e909307de1f244978a73121e061488d51d3972e2e7c6778b9084ef4a247b093c904ee2a845308b8d14322d8459f8b2b09023fbc465873284ef3d846778a9d14ba28545708afb16be2cf459493ed0cf222fc45e8fef07da1f244958a73133e3b940c1907304ee1092625d1d318961a6434288d728274bf49fe4c4b8c363ff472c82a9012a4b2a1e5d24319fa39841e5871518961e2c13091159ffa3f147f9862284c34a243a193c5047209841eb940528264a4c86f9114a8274a2497694131df6233c9f88c4d28332c541f58b2aa8274a245568a2514da2e4c5cc94131899312e94487150e861e742368c4b0cb23f14311816f1c960f5c9a694019df62332625c79d08961d0c30f816f1c964f1411c83d711fe4d3493c8efb253e3134a0043cba4861c5467e8e6108964eec448888f02e605bca0c861b0d321a14971801504a21e7426184c508da3ac45d092851c960f5c1e581eb078622bc0ae931f189550669dd816f111e22440f787150dee112c3a18e591c96025427f82b905524f14965823904da1e2c1eb9317275e501497692cd18de0cbc8e48345006e0d7c10c80c5034e255c2c285ab220a24ac1f382e7165231345955405972e4cd67658b9aa48733f47308743264e19647e290970c46274c4e089d702de4cd43c287831356275492193ef93b64dbe3fe8e4ea487279c3768999130a00cc32c86950d0a05ec51b8a0b1e0e22bc24088831c9639f42ac855705721cc4297924312454cd69938fc5212e275c67e89c10cb24cd400f89db0fde393a99ad32719fa112c9dd869b0d2a05d451b89e7003e27044eb8c2513aa11b499753338eee1de49b74d1b9406392a67ecd1b052633f439b8c0e99fb346c0688895111a3bcc1498cfd0cb24fbc30c83d3058e392c1ec8195266606f499a53338cb24494869933301514fbe84b87b513b61fb49304cfd9a3633f47fe4d1b9a3650149f75417972e2e1457e8ae323962c529f7cd1b244605d49f7922302de392c168873927894fbe22593ee84bf4b8c12f8014a7df279c4dd801f19b6275a68dc7150eda488c0b9817502de392c4468739278a023c993865925121ce497193ef003e346c4eb541597262d145b38b1b228e2b32a09d4131d922e72a09c7f111963fbc596541193b22802741ce83162d4fc659483eb16254c4659e8b1d19822c1a937c8af27e1285e5d0931127a249bc50b8b4f16a630945994a178ade285c9f09395184a2ce2a07d3a5161550365438ac49ef305bc7bc525b972a2cac92d8ae2a8170ad41e952db96222c9c1f592daa8130faca03cb270f8a2caaa02c77708e1500e31d8b50a8030f2c5cb53ffa55a23329fec01525c63d041758870a7f7005412e92e2a7f3279c046808f01164e329fbc43f17c934265af8ad916c2342458552b1965e4ac41f58b18a7eb05cc343861ca6732e245a68b5d0b624ce29f9cb8f169e2e349ca8dc2a7e33b245c7534d97262e745748b3117324c349a652e3a5c600529f7c9db25c644929f6cb3d0b762d7a955c68525554fae6ad808f27d31ed49c98838a75f4ebc58c4f27812a3c9a9f3c08d011e022c84348a585a22292989d31316ad4f963f98732914b22941a74ec39d862bfa9f1cacf1ac22baa6cbd39323e6365a9f0c63b16f94f7e59c8b5b16f23b845bd53dd8d02186a9edca7b0e614f665cc8b9315d22d1458d8b670dda4e9a9acc867085d3b362858ecca2134d6488485bf16694f5e2f69218a7ab060c21253d3a59e23349e887fd16be2d3c50b8b78a7a32d845bd8a1716a14f3e1e587fd169e02145bc53cd96ae4c547f88572a79713d47e74dd19ba22bfa9e4cb9917261bb467953c79fe24aa29e2c2c704054a069408b9e9fe33fc45ab4931926224ba361c6c30d824f0e90887b6a78303ac82d51f389ce47ca158c2b12681479e27391e6a77f2c0c1c48b309fbf3f7c59653bd89ce1a0c30d53418f6e2a8c9a08838a52b2e3459f8f8f252a12aa9ddc61f0c461a6472c53b980a60f1414a53b796be34ac56242bf90960afc4234c4b96962d6c57b8c4b15814ed699f8b6516aa16cc565533fa67e2d1c2df8abaa7672ca492d8ae0a763120439951d38d36024c8e9861f1cb220549b953af960e2c5c5898b15184a2c2a9d6c81511cd4eae7c589f0a7530f0c0a953a7890237f29d2cb0719462c4a9d1cb7b17be2de29d0cf7115294e7e5ad863b168d36c66d8861aa65f1a64997539d9cb24df434c88e6a73743fc10b53998ae606142b752e5a5ca2b7a9cbc105150502f605e803ea72b18ec5bc537fa6fe2d329c9c7b505ea1eea90fc377071e2ad2843c013243d36fe5c590871b7d487e0798015243e44929c8c2a7011a09441014d4f9622353c57c538f962e353c57f538d802603cc00a89bb2717007c9c4c7cd1d814e1e10e8202a70b27cc0ac83b903d54a0e0488838a19305c40454f299e2e112c64c861b0d0a2e84864927d0e0e3ca443e8b5125062dea9c1cb11224e2c5a9c0d12716594dfe5a99127169d4df628e8e58a6f71a1c3418014a6f3077c829537785621eda9bac2ab0f75) (ReplayFast.packedGroup 6 0x1114158862306ce0da40b788951c964a2436386d5a61a22f2363d2890cb20f5c46885a51ad23a0a1b4c36704be1114158865908961d0c6b6825f088a0ac41b388332512188c0b7905d0cb20a4c225846908d61e749e38e4b002e0c5c15282fd04ae501444c93dd279e39ba1b3c25f088a0ac482e862305260d9c1b4886510a6111431183cf20ba3e6c48086830d8e005a361cb1907d62cba261cb2700c22c421b4c16f05260f3c1b48e610e86112c432885305263e6c96092890cb224049fe86c30d06005c1b5c25705f90da643288530cb2007400d844b0e8611a42358785278e39847cd801701ea240417e86810472099c1b484c306d61b549da930f25864c8c6ff8cef28193cae2e38b389bff2cfc5a88b8d16c24bcc6a246e795f22a5c57e43cb8b762c821b3c36704be111482e862302de0a4c1e58017103e0f3c72582cd0d8f1ce417e43cb8a2a0b3472543679cc2097c222862320ba0ac41b392890cb2112c3a186c70796097c222862320ba0ac41b3816f0cb21d0c3cd86e70d46112c7cd88970d851b9e28a83231c95145628a852310e10f2e12f84450c46417415883672512196422587430d06005c1e586c78f224ff437343cb84be111415892890c4605bc149844b0e861e6c1e592c10d8e3e6c36146c7863a095c6e782fc8d874b0494492dd119a4fc43fe85a59656018458a43cb854a392a1b3d28902de1964218801b0526112c3a1846908d61db43c280551c964f1c15c8017054a0c6473083d701ea0d9c97e86a322ca21c444b85a10b4a05543f688cd07950d9e944868111320d9c5568a2514da2e7c5c98b0327922d9c9e68b5715d208f499e80d7019e45e21b3c0550cb223343f68db510e20bf498086c704720da41b5815b25864ed49918a87264233bc56242b1a0ba47cc9c9801684ef4c54989425f84ee097c158861b0c3e4c9c7fe8e59079e221c1688095253a11c43c9928e856309dc442827704be3f1431182b1110e0f3c32c844b0e861b0c1b38d6da512500496043678cb21d0c38a876f0f12080c11c8f9b06cd130e5818afb19de2bf21b3d2892526437c9a642b1910a3f141b38fc5212e112c3a189d7003e1f0c795909713b61d0c3b7878905610d9e3ba878f212e1d0c4eb89db056327044d5888b1f2228b212fc27709862fec30d861f1ffa05cc1e782d1110a0d9c2738d6d04be0ac26b6c36709ce02346b687b68987410c6ff82931cc2186464c90a11f36130c2c292b7832a45226ffc29304ee39843c39043262e18641e98f9b055a228c8a48195183535b641c93310ede428267ec73110fa388a361c36704ef09dc67e82931ada1b0c6ff844b256e474c8b393f89bff4d2c14982771ada4adc3618cfd1cc21e6c25f8dfea56f356c30c940a9bff112c6ff91671c5d490e1ec8e4a9bff410c30c83d3055a0acc3d98e4b07b20654717936d26491b0e6b6827719fa0a4c22587430d861e143c590430c32502c6ff91d3a0861864a05865907a60ab41598e4b032a474c9219324a3a7270400f926313b537fe34a868522ce28dc9678a0b1382007c6ff89d48d8735b413b829323a61e0c95b90430c324c5ca0590430c320f4c36182ad037a022c7259251832a030a361d0430c3247cc1e982ad05661ecc725932507b249440ca8bef0d86161295bd1f3102a1a143db92fd055a392c46b83d92785474e38a8d6d04ee33f4149844b0f3a130c25f846d23e6474c9f48619281647cc1e982ad0566392c1ec92510322065447f86e317de1a8c921c1bd0185474e34d916723a64cba8b3c69b02ea2fcc9924d6d84ee33f4225861b0c3e3ff42738d6d24864d2c156817317f60b449a0817322ce4e3474f52439ada398413b8ffd0c3e05cc30d84e719fa0a4c2258bfb05a238bc8e9cc0f1e820052717c9d31376270471a89aa9adb398413b8cfd0e861c546b687850f1609b430d84e70c3e05cc7fe82ad0f6e2a8c3f682b917f64e449c393411d3e03cc822803313aa223c4488a37145a16ec24091c91aee1cb408289069adb09dc30d84e70c3e05cc7fe82ad0f6e2a8c38a82b917f633f422583d7278a28bc4f38d6d08da1e0c5199341010a235493c8a0a9adb2704046899900661edc3f686f70f3e1e7441e881513b638bc1f688ad1a923a8c46681ab07d613f43ed8a2d137e225c4959011146d312e52e8b7916520e241f7892b14e625c40e78d4684ef490c9a58c4b04ee39846b68cfd0e86396c95b92890cb2112c9fe4d6da48633f462591d304ee396c730844b0e8611c47fe879105a20f5c94492b727fa35b411c93c4a7fb396c95c93fea5672e5c6528b889adb396c95b92b311961cbc6b68afaa7df4b6c54b941694ff153453f4c4ba3a609dc14993bb02e6490c625879121422f2c00a8823055e094418e82fc9897490c8e9827719fa39843a1879b097e312c9dd816f08963d7c411936107c64f4e18c88d710e14d8641188f124d5312e7fe82d11895490e13b8cfd0e86490a950cb97152e2e22921ce5b08964d8468251d399fa4c9c32c8fc5212e27044eb93ef04ee4c9c7e29097011a112c3a18f5e8797474c5cf427799fa1c5492183cb0f0a312c3c18e610e8609dc7e2862320ba3fcc16683d727a622649fd85150a461a0c95053d3a7ba1a4c97e890127f94f1e32c92890d261a0c96793d3278d4f3e9e788cca3a72c0c58d8b57159a))) (q (q (ReplayFast.packedGroup 6 0x2c0a96fcae9173e0e346c492a78b1203143908205069524c65c98ae91636090c5cf838114da2ab4581854b065e31bc8e081a7017224c238ac71525621e0c3c2825f254e398496f532f8b0216240768602a5bf4b7c5c88b9716ca391c5bf52df8e864b3c94492df153a297450a8ae1171a2bec94d8b5f16f20e3497d88cd100a24840d391c50b32189c440921ca5bf4b7c30d84d9265e2a8450c8b3f16c22b8c5bd8c770cca12048088e7f1946424c998c1a710fa15649ed532f8dda1ff43d187cb265d4b7e313807511760ae49978aa114c2286459f8b6116f631dc33292df238a4044859880912554cbe3fe87a119de144c3e493df25be23341718a8d140a39f489452a79cc24ac4944825f1b12187c953928904be415c6c48588a64324ac4b88312a54f176c6c485809f270b4403a441d808e0e5c5c68a5d153a2ca40e588bf083a41444d4864709f24f2a20ed2a7119a0fb420e8677125e25947c95313a72a22fa987c20703f70cc411e81faa5633e6c95852ef89c6023a975c2d11c953cae27180169ad335a42e18f2aa5bf34049ef44bfa73e12fa958c25f25621c5478052af9ec24aba38acf9b0e294b0e87e8e4aa583316453952b18e42187c0b7929d192d4abe98491790a262a7452e8a151fdd45e65508a6114323fba38ac71504be187c0b791790e424a761178e4aa2f31c5430f816f04be1c8464bc2d107c51df64e98a2d1382279c4d58739870249a238ac25f0c96392c149c2d10e41097e130888704c2223412f428b802e05cc312425f84be0a4c39c8075253a1ce412f828b00ea189c225877d0e861c523bec73904c2097c14588930c92189c225874326663cc444a8f9b25121df497784c48efb49fc26147398516325c12f4715998645e2145c25f05260a2c03a929d04be0a2c130846b00ea1db438a877d0c4e189466181750e724f14958428b84c21dc414552a1969e4cf45af52959046239a78ccf9b164d325e64c877d192e192c7258cc30c4e112c3a18d491e61151e451889d0a8d38be3318bfe90c701549d4426190c62214431826104be0a4c225888f1c5e3c0432592af1c9538be3138da5142f12dc5b0486384be385c149825f255e4d52373cad704862c22262cd4917310a2e98b825f0efa18940c68e4b19860a2a25fcb65151a29345028b47166a2bcc59085c7200512de5cb933d16a10a2e9448d8904bd0986145888504c10a2e12f80750c4e0a4c957935284c3097c313829308961d0c94a826125824d8a144c815177d0986149877d04c2097c94a84b7097e1114262807508ce1e6c1918579111e224431280c10afe189c2258743198605cc7cd801710460a9417e83db04720a2414592a10dce056497692551b4a31bc5b08103158d131641088e710c6149225fc2610526224412f8579252a223c32480750afe193422587431cc211c49a58f23098a12fc0ba861702e6030466192c303d6055478c8e2f05520b44a0b82030472285a961d36125d64caa94ac26104be1924313829308961d0c236888f259e4b0c96088bf1b4a4a545f352c384be11b4324829304c215e444792cf00ea15fc326862708961d0c3c288911e460154060861702e6330c7cd81eb02aa36949904e9d8dda1cc2130c25f0c4e0a4c74e82612582460a130ce9d04be01d431382930e2a11b42358e61255e09848a281752563007c6e189d6a55f4a746614e9d84be01d4313844b0e863a74961889725be11146618f9b1cc23cc495892ed255d4c2e59f85cd16f54abe92a8e2928124aba97ec7c5164d4b7e74e825f2586225c03a829308961d0c730934b1e46185c6618f311f364fba961ce9d04be192403a85790efa0a4c38a878508d6225c961862502ea05cc96e82a904063e6c1348901012a504a96ec043007e16a2961c6171e453a7612f80750c4e3a749a9844519853a7612f8e9d0c920a4c22587431cc24d2c9608f3125124ff495f927ea58301d415692c09d3b097c31382931d3a4d4c960c0750f764a7630b91449d3b11ac324807505520ab49448f2302ea270451b89d71416276c3328e9ca527451403a51799e2e38a479850df855a01d2737c2a907a51df612f829306cf1854791425f84be007422282b106ce4c9a3aec6930d2e005a1b3c367110a1d723bad30b16551d763ae825f088a1dd415883670cb21df2419cb0f0c762c223ccd40316f51df62258743110e1df473787871e611df694494008ebb097c22282b105260d9c44292890d021dd432c8f9b0f321d743c9877d280209da3aec44520ba1a0c00b88850c4605bc22587431066222c4438f310eba4b7c96d91271d0520ce00e876f111620cc1338e4b1adb0a9416682fc8f33112c3a1846b08ce1e643be8d6c8f33221c3cc477584be11141b3888b110a0ac43ba878108961d0c7cd92c10eea1e0432c874325b622b454b85a4a08716bc2d98ab886cf097c1b3801d21a24c9a7cfcf9f0db53ca65c88b4316aa28fc5b24d69966617345a54ccb89fa22f2363cb0919962aea1b4caf104262b5a1b3c25f088a0ac4311816f20ba1d0c1b386990d2a1a1400b92fd06d21b1c7948467111a1e52363c25f088a188c0b783670d0a417434c801725fa1b1a50bd2ef16ba2c445618af910cb040c63746c790464f4c7254369889611a42358e4b06d2223496793d1142e21e476492c686d3208c9e9436784be) (ReplayFast.packedGroup 6 0x163c9edcca51705163e30287fd19de1e8446682e30a1619640d593db2822163c44181f91b4a189c30d84d9180e2a6457c83331505502695792db194a50628acd1591576174c599540383ca392aa00c6870c3d4fa62f88bba9caf08b472b8720821f043c01f53db951a29348724de98dde1cb20c6c18d0c4935de2dd84811bd235da9a5c0ef269512be63089a3095d463e0d4918ea4630e341cb8ab2a1070904841518f834204f2257c4af096213cc29d51818c924f5a2a5c71104c10af63a182bd0f7e4f6c9f48e8b0fc205e4730854b1f3648c43c5918f17222e6c5cf8ae723022cba8c7cf611d462ab45128a6d17262ba45988b03173a230c45e8e3d061a470c27a887b109210944f582e70fea463a918c8970f7e06649188ea3173d48c63df924117262d145b385bb117a21e47fe86591945152e15e93e91d161f849ed871124621e2c0bc87bf0e8606647cd88c328022ab45128a6d15d22cc42a58b0316362e7418682651c7a0fa41f38849041e141427a8be4a46348c45c88b9b173e1fcc7cd8b9f115a1b0c46752319f361efc976914f28062e4c5a28b031636230c45e832f10f23ff432c921d16ae48ec31d8ca324622f9aa01c7bf229e50069f793fd8cb23ff29f7c8ad11a2233474187f327e14fa615e93db27bf0b543f353db857a1f749ecc7bf251222f2361c6c3173d4f4e31d8b80a79f01d430f532382de066430f52d589da425a511c16f07c512fe6ff92d514464b3c37384bf1b4a41bc9cf52d59bfe288c3768731097f12fc6d2848123cf2ccc31d8b389d3f4c945fd46219cc2097c39091e70f0a0af452982d10c4223c464b816f11b20f4a310c2310032294c96a8411081e10041e68e9f06521884410851110e14b560fe83d302de05cc64b9323002a1a6496a532390460c7c17e4e9f87ca10442098e9ea5df4bbc5e54e9fa1a603cc74f8e450e72411297dc54d228d4b5641088e6a3cf097c39091e705a24f4a8f3c2d1268544f6206913ca3a74bec94d851325a935d61e982fd02e6005215ec25f057a35d49ec93cf279a276c99191e723a64b5c0df9124a7b3356c15a93cb09ce1edc1128e4b107205bc96b940aa7a701d478053cf9aea0af49e791e727d2184c27491d325ae06fc0799325002a007c3f99362a3a7479c9f484e90c26474a9e7c25f057a35d43909323279e08949a0532382ea4f0c5fd862526ae4b5c2738e4b2646004a9e7c25f279a023c04688390f6e0ab49a053cd89d211243da852127d14f2e6ad82b50406139c3db82f9107135d66ba82bd0dab4a2436a4d759cc235d29a5c0750b1135d615e8efb25124f2c6ba934aa7974a2432c9400a6974d2c7f993c99e46187a9a5d34b04be08ac39053c78c4e136430d53c382ea2fec8a293a980ea4e469a18f00a6970af49a58efb251235d29a5d34b05a2294c1e9818b1c954e369a184c6978f2f1c047534b84be1c82263c6df098e1b7215ec25f0e861e143c182bd083a3ca49a5912517262d140b9938d0cb206fc343869728164b3c5c08b67090242dc71187ed1fe21edc53182ad0e424cbc118538d883a3ca48928173271a1c8411782270c3e18942748e4b1e464c8c4ed538d883a3ca48928173271a502c9b0538d87ca10342a553619f861c829a5d361057a1e1412f934b14ce1edc9b6c7ed26c71964930536184be4d82991c1bb26454d8639082d11ffa0b4470b535380263a7a9a5c721045e0f7472553419c2e3ff2991c19701854ac62a68ddca333005400b8013212a16ec4ea5015a6863ff2794c819233524c60b988039e02187a38ad1451c95107627388170f690af620e8783168a1e145748b9f17322e4c5128aad0e2a1964944825f0e86200c15e93d916ce4f249a984811cfe08e407c90b72126328c3ff855914f6067408081a7159a24c45988e3787261082498c3fb23310af62b08b930dda2ba45cf8a6d144a2ab432c883d0dee18142c686810d261a5c5c091250b9a0b5c73e852f112e2c6c1c082431bfa3134286847b0fda24c48ec8acd008e41ac71b827f0a4e0bfc15e887117c624044b984190625200e5cf8b930cb248ec4018b671fe2328a401cb570d02367c5c0441d8e2a1e0c3c2825f0e864ac440193230cb24a2480a93531e522b8459e8b5f083a3624997441d8cb223343f688d10ac2181435386490d061a1c9eb85810b1203cc5629301018a0e5c023831f244e40ec09f81030839405632c90150d061a1c9a08b3d171a2d3c9f68b5f01e6153416b8c5908ae23449a58d2e90074ac438a87830f0a1d0c991825f0e864a2432c880326a63ca454e8a5d142a2b8459e8b8d15f62d7c46688d105ce4d845bc892107de3e6c59453618cb223343f688d1071a158430286a70c921a0c34385810b1203cc2f69301018a2b1418f9227008e321c081903b08394d4e2d58bad266319242c04f29919a234464487fd1542286459f8b6115c6424c2408e7f2662328a401c8031e514d362d78ca290074d0446688d11bfe2cf45a793ed16be0b9c401854d1a5a115c9a5c1a7117e19148558a72a68323343fe8dfea5631c54944825f2562362496fc5a10b014ac63a187850f064a2438a86590d0240545c88ae7172e33bc1218897163140566b488cd11a24e8417392b10ffa297450a8b4f16f224849ca9014a5632d446cf8b7a8e2b4a243c2825f25621c5496f93339cc2)) (q (ReplayFast.packedGroup 6 0x12845788a4906d22a241c6918d23221c2c3df92b50fda232c7f78b1f11f643f480a4067857a03c43cd8b8315be02ec456874302c6509445690330de21bbc43e86050c1e38dc03350339012233c1f6942e9c6f404428790328c1f22b432c91d5035619e44678b5d0fda4c9471b8b2680cf150c35388ad169a296454c8a110cb21284872892f124a16c4104898b121e254c031806708c215cc0648ac303aa17dc3078b27072638220b1c8ad284a19642a1816307260e5c5938ac31ff317dc3074163915a18143a184a114222a6452c8b4d0d4e058c4678809188a19647fc8209057233e459388fb28053fe632c8b5d0bba43ec8184209915a2d3452c8a99142216c4a1b864324ce13ec45d4163915a232c0d590a50e5e1cb4120850b06ae43944c48ff90b622a0c241888301623444a148572817722b45a6874315f20824a1288ad0e86228437886ef10fe21f41c68a591532284432c84a10c0a50e446581ab288246941f8824105b6420c588873304f6225c1078b5d0b2a02ec48b891f0096190c65640bb929224240b180baa8834044819c50b16ba40cc3995439871a22b452c8a9914223fbc4678bf7164e1fb458888fb07f6291c1569403a8064e328d2c6f10dde21fc0d5892f234a243a104cb4d115a0824a12d27d117d0ce64c9943484130e344568a591532284432c879f0c0a1a9c19c8b270412233c62287ed10124c945ae86790b62153462b892f18c20cc4199899d284a243c033820f04e2503445f54258b6219e4456943700ca190c800532591f6150c2ee94250db21f7c9a14209919606ac397872d0482082219cc38d115a3fbc46583ed03561cb4104d3250a16120c87240f1857a1e6c41e87431cb603c419c8b8515c60824a1c9289171a23344048c891432298455084a10b4e359c9f48ac726622dec2e88e7d287a50fe31f87d7117550f60348be313462f0429c91d50d6d4cc62f493309acf1d0c2258d6704c150ee5f185390c82073c35a543995c62e345c28e5b16a24a2446888cd1012322450c8a611542169ca1983d1284f412459554239a5e315c0d38359122912de340942687a322844f7420986722e3415e8b8501e2396c3cd92890cb22b8c3a1820907a22dec3328b61096e0e04a0f44b78cb20f445bd866516c22b8c25b8ae30e86175c87d941f912e2c5287dc2430e620d9423b80f90b5112de32c8743119635843968b1508ee225c5b0941f0cca506c5bd4209887e169c50c8a6115422d44a19820907022c5425b8c45286e225c5b044b79432298455088cb112e1cb45b0850b286d08265a89433087e169c32c8a1914c22a8441e860528462cac25b8c45286e2d84a138b7b0cd640140418209047a25dc87d54378cf22f044508be2a84f23ec2a185a7284e17743df8e210db140163359004a8432fdc1218335284112de5a885a7114212daa11cb51286610fc2d38605114212dca115435801208f42438730a86711743eb8706a84731144508a1914c22a845f192d31781508639883650b2a06a4a1044b796a228645308aa111961cb4a11912908ba190c25b4339857a0ce49ed5431839e1ae219ccca5067150b604e809f084a2a0219cc2bd15be1ff445980f11cb61e6c3a1942d067150be8248b26a85b233432c92af112e49fc1e8c5e90c920f442c043398676128419c542b91f64ce60f38c7286732d3452c8a9914221ff44598e5b119a1e849168f91214a144c2858357035626247fc892f1106264c19c8b4d000e02c4243858d09324ce4a14c64308c14c96852872d0e5e2334467850b03560d5c53d8ff91e394b4e8ea84209d9b06b40c381e88b1f150c2ee86d883f70b7c3d640f18b1e106494482bd1cb61e6c250874303f615847668aa114322e145c68afd15c6505c8c68213071a1efc3ec87d704be4ae4139889716c24ad43f6941f01e22dec73e85b700d23c944c6845e81e323ec2a185e90c924de482992d321ba160c0f281e7063e4c94078541f8cb219945bd88fb278f192486e52b5919a1cb478583570866262422f4ecd9cb64ad49e383512512396c65287fd1532296456f88cd0f4248b4766851283f74a2472d941f1542298450c8b85171a2bf45718b51071a463410987bf0fb21f5c95c827308aa07ec5bd942716c2315c19883331dca2f5aa13c6050b1a50943f6942283f7170c31d8e7d1fce249c491896f121e0a8c0fd542591f6150c2ee868121fa4d0c36c5423919a1cb48528f0b0a1606aca10d00521c9507e72d941f256b2b8457d92b51705507e9e392891cb6225c65287fd14222a6456f8af9169a2d7462b854d0b6223341998c590cf233bc3d0848314f5507693e8da4a78f4f1c5708afb170650261098d22a78f396c3fe8ca5255f2b7c6b08b108b1f1d0c15e9289255e3d8472d879b0b1e4f1c5508a6114322e145c68b2b15fa2b8c26292b9087e0fbc89691910426189c225834b018a06142c18be30bae2f048088b60a78f163c3a182bd251250243cd93db0ffa1e844668477112e1964a0d927f180f390c9e38c06a83730dc2a185e90c9243747cf8859035a061c12f81e9099e051c2c1458f8e860af47b0941b251250249578e5b283a4f6c3fe88cd112e163c93f8d011ca22d1aa0ec2bd0e863d84a0d928928124abc72d86a70b1f225c2c7541b9cb62e1457e8ae316a2131495c9413842650362b6834a8b1f) (ReplayFast.packedGroup 6 0x34cc2e888cd0c8218fc4038809067250f2950c25f057a4cc43cd4dcf906a16120efcf9b057a1e6c07880671b9e1d0c5708b2906720e4c456865903be2de450a8a5d153a3fbc1f6942f2322398457d526b80ea3ff26e7c8ad057a1e6c07880670cb2077c3a18dcf15ba29d451a89ed24cf12dc19c843f285d373e7cd874324ce1b9478e8c2d057a1e6c07880670cb2077c6e78b251502169c25b94289fc7027404f84229b9f0af43a18dcf1cc20da26e7c3930e86499c3728f1d185a0af43cd80f100ce19640ef856109423fbc4658e610b4e12dc95a942f206e084c57b41df8bd2192461b90dd1f3e4ef4868885910a623ec0c381ad04be506c0f493770b06038c021406781e20af43cd80671b9e2b845c188ad169e285452e8a9d094220f43a192a11652077c5bc93950b8639f46a888cd11a23f8c3eb87d905ce50f20efd24111f6150c45681df0d0e1a0c46680f30fda49aa950c8ad0726398475188bf15f63ed41099213a81a1c2a904c0131c8943f61c98342a1f714043964ff98d661ac48ea892b133e14e422e84f70e0d3a2616683289b9f019c15e80f10f36373c5a688ad284a22b456f883d0d4e3a2459388fb0a86296454c88cd191223443f68809258643ec32581e50d02414c5ae85ab0a9a508c39385969d1322b452c8a990f3e0e4c46688071012228446883ef178224ac4be894f1cc23a8c45f8af90c861f6c1078dad069603540ea4dcf80ce0af4078879b094220f43a18dcf13da28d453a8ad7115a3a2456e85c31cfa12dc6a8843f19121f64a1e4e89915a2b5c3728e8915a629d451a88cd0fda201c40490fb11a21a04a118ad89d132b5c53a8a3513da22b4466880710120ce49504dcf9d124c4c4568dcf1d123e6c6cf8b249d13373c3728067057a1e6c250883d0e8630b478e92671c6e43f45a588ad067212dc64488d107de2f04495899f287538de9d08a890b862a526e7c6e500ce0af4078879b1b9e0dbc1c98381071a0e5c7448ff90d021a1c34188ad1c6e484c5404ff9a4123fe453c4e899d122c7a71bce37242723ec2a188cd11a21fb41f292c30c960794829842f0bee0c7c7b54e3794822c8405485b10a9a316416b8d2d110623440d38e36a4131b943a18f1d24ce22b446692090fda43ec58f5209919a322446887ed21f6183c5908d2f0a9a069c4418e37925e02dc4a281089b9f03c415e879b00ce12843a18dcf0d02482490988ad1c6e4c4e7cd8b1ea587287c9614e37a4ce1b9478e8c8911a2508c5908e3720922bca904c09b013e2a24546827f115a16c42a692091199484e93386e51e3a30b487e8b47115a12dc2d39011119a23443f683e507de2f045f18179143e392c1569213228943f645685a72625373e15e80f10f36019c87e9403286a2c7c4568dcf21f550d6456874324ce1b9478e88cd191223443f690fb286a508c590543599121d0c3728f1d0942163471b8e6115d943f63a190fd06d1500e3a192670dca3c746169403115a12dc2d388cd191223443f683e507de2f045f18179143e392c7ee9145055a05d45ed8a32a807169c3a188ad2627499c3728f1d185a3224950c8d1115312dc1e840bb89e63b02033c067057a03c43cd80bb15c22d3c45688a926253db67f58f0b05b60b8c13d48a98cb2077c59483931ed9077e2a188ad11f643ec40b881901e6077c4544f6d8d4e22b45a78a1514ba2a743cf84a1107a1d0c302841911420ce47b6858d112e2c4c9f88f0b188a500c03e8edb0cf621fc95089b4a80722b4872880b237e272443f92a1a8662f8a7b6c339169e22b44508a1514ba2a745af86770cf216c42a692a117c650dc4a8899106020fb42118f0b03aa0b9413f8135025a15cc7b6904ea5432d3c22e8643254102ee03382bd01e21e6c05d8ad7280647e456e540395ae50d43538a750cb21d0c30294030e8610fc25b86a7115a29d451a89ed0c0a0df419c8ad102c6225c622943715b150d63538a75146a27b432c883d0e861814802940395a623ec87d94030fda0ae40b18f0aa00b10fc25b88ad11420ce40b1892717c631144bb8bc10622068421143398fb23a8a05dc0bb00ce0af43cd874306720e04a2092670b4e4014050809d286951065a58b090cca50e644b8b46a00b12dc45686e51e3a30b430291f902c64014622943716b5508629c86b8a00b225c5874339a872169c25b88ad0e86499c3728f1d185a0ce4a148b4a8673169c25b88ad0e86499c3728f1d185a1284302833902c63114a109437161e225c5ad4339a4ce1b9478e8c2d0cca19a43359005067224baa1cc0a1013a2a24a1aca950b8618ec35c542f915a50a6334866b264b2f0473e8be281770af43cd806701e2398405d52678482202470651a589fa1c1a7fcc54321fa0e4c1cb8a811ff229c287ed03320922a0287dc54311f6500c3ef90fca067027c04e842499ab335445f44b78fae3b0427c8e2881771d0c1b487430dca3c7425b80ba9e3b00ec01c8730896f22b430286a70b4e058c46787ed188a1b94a19843f185a196425094371c6e2bcc9928f61284212da71bc6e52866169c616821311421c2c5f1891f124611544c894351f663c7448744b7887e22b461686e5096e3fbc307c8971609058e3729433087e30b446581ab1c1a1cb401c850b02c50da653c838d21a9058e456943721c902ee3a1843f115a30b42a186e50cb2)))) (q (q (q (ReplayFast.packedGroup 6 0x115a1abc79106ae2cec5a688ad0b8e233446887ed07ca303c6a28b5d189226ec27492410f690d5e3728791107a1d0c45692f31ad212dc616843f1e3a32244688e3706ae0da445684b70dca116c68a8ca9058250a4a20cd9f15ed0d5e1ab8b32a5e722b4372879104da20f43a186050d4e12dc21f8c8911a24bcc6168f1d28822a246358af1163e44b41c49443917e0fbc81a91878106060c8c35441985a12dc45686e50b8e116c68a8ca9220a0b0445494291f362bb2a14c8a1041a247c7d9888327ef0d042b952f396662a1452289fd115a44b44548ff99f362c721b4cc6b16960da458f4357a3ce3fe459c4163857a058c5c483571f4d42ae41a858886af058c1ab90ab16022aa45348a210cb249ac3ef941b07ae2cbc3618bb51fdd42ae32c83d906ad354631f87d71c510f661ed926a86af058c5aa804b0f222d0c15e8b8917222aa45348a210cb21d0c7308b0107b22dfc1ab885910b617063ef93b9143d0d5e1ab901487b31b942e094330c7622b4372912d07b12f6617188ce87b3116c5ec4357915a22fc6ca86270c762fec5bf89e71fba50d4429885502e61b7c0d8914482c70af402587910e8618141ec8e5b2512058c54c8b83255a2cec5c28cef0f42144c171850b06ae11ec4b58979198a42ac16f416382c60f6402592890f221d0c32c926b194a0f6c15c8aa114c228645c68b3f096e10fc6a894292875354657e8a1914c22a8415c85610c0a1a9c6a883d71655058e1ec9289057a012c3c887430c0a058c54c8a5917064ab459d8b85169a33bc3d08ee10a260b8c28581ab1b3e43920b1c3d900961e443a1816307b24a2497993f71b3e50ee6528b7aa7ef196480a4163907a058a979cca516a1058e15c928902c622fc31d864114024fda0b1d289057209b430283db117e058c7518a878f8a1f5c5508a19167e2d44979845b0c8a2a1c5f1943792322684024907282c72bec57e8af114f2058c28953f78cd219ac31d863f169e292454493f6a86b107428a5377945e02a440c9376a84713a42248d1d17d5503627482c887b349041ec53b9a6863cbe0c886de87b3196415e8d9507b222b445f862717f6187c30d8f2f137524e60cb8e4a87b319646ca804b0f221d0c1ec940d127222b445f862717f6187c30d89c11e5f05cc27385149273196493582ad1272196493583db06460ae46ca942302ea4f0c31283d705a2139c480854510e244d47978d87081a038c13593b8a847282c0198985133219a433588ad096e39f49fb540d8ac219646ca87910e8618143538649186e4ef45fd8ffd02e60ae41ed8515138200cc4c289d313aa26641eb8a2f1aa322b43728ea3071222fc3eb903519aa232c0d583ed0e5a306428590e487b31d0c02587910cb20f646a8938d9e023ff2996ca330c76282a950c3e507a5361e9e18d8700253656274841d1e520a2a6a8c65721a22fec6a88b3d169e4e546b7d1cf117d35461568d511fba4e1c3f68d949aa3282c8fc8a3287b3196402583d9202a22b41568bdb1b122fec4e08fdd270e3e6c3f6825327e23c2a1ecc65900961d0c73090150d4e1964136883d0c0a0ab45ed8f9b1b162fec1ec8939843a3f7410187ed0472492228acf2900290f664e98033130a26645178a3307124012025c04b1272012c28a88590f7e2b9c15e8b8917221e6c3ef8a1f07b24cb46b78b0087b30af43cd8b9117122b9c6a887431cc20f649508b009aa305bc3df8659279e2d549c68d5116fd4e360c8938c80cf268403345158096145449c52a397224dbc5cb4fa7994a2e5a49cc2bd256514567cd82bd0f36012c7308ae717122c041098fa704be24e4a06889728363c9c28a86a3037e05cc8a2807507c606542c445159202139c40b853f0a2a1ee416192a2a837506c9e19169102e20649a98173228a4f3a8b4cc0f22d2279aa0dc40d08164d4c273881726a21ee2a06c25f266131260ba93c318920f4c34b82b300253e9e73082bd00962e447d38f9b057a012c5738b8916022e443a192a1965e43142d38b550dca2aa45348a21286622b46448d0e9f4f2b9c5c48f9b16aa2c0410986e5155229a45108743165e431449c889716ca19dca1985a71a1f22b47f78c8d87da0f4249ccb2f04ca2c620efc06917c6268c0ef46b5900e121439641df978214e468740f1881a102c9a94067978214e40e486b48097490415e804b15be2e0c52c8a9900ce1584078879f107a4a844568b771cc22be41c68e7d03be23347cd8c8911a2202459383ef178222f46a4893912fa18fc3ed820f060e27ac1a58cf71919077e7cd82bd00962b7c7308af9071a019c9508b77115a296454c8a11164e3fbc45e8d4907da1aac31f8dad285d012e15e879b01e2019c41e874303be3e9c3df87df10b2216c50f8075281a4cb40258ae11b1e2bea025c2bd0f361d0c37283d91ace012a996c075269603bc996540d8bd24c960c886e29f4f019c12f8fa715c222b47308afb04260e346c480989f4f1d0c15e879b00ce077c12f92a1107a3e6c025c4a1115a012c4f68a3514ea2b7456992b515624fa47b088cd100e20247f784b706d30fbc19c9324809722b437284a11cc23d844668807101230b41b48f1d281a2c9457682131cfa4644896943d124e248c2e889771236012c7d3540d91a20fbc5e0892b133e12dc2d38be328762bdc45f940384264b0e0c2834aa56b) (ReplayFast.packedGroup 6 0x189c96f43f3973e2e042e68a6d144a2ab45ab863b1e7a116c8018d3322c6248c95485771276154c06c412f9e4e012c7ad86830d0e449418e8791168a2e7c3408b670b76196415e8b8b17261b943a183f307fa2d145c98b670902289455690b719e6424c2ce87ed047203e417e812f05662c6c5cc87ff17fd0fce793804b1eb61a0c3439125063a1e445a28b930d022d9c2408b9f0b76196415e8b8b0dca1d0c1f98e7f216e359c65187ed11023fc474b8b03277e487274bcb6727ae160456680532602040c3df8b1b07363a5a793cf9b057a1e6c250804b15d23d6c32c8b8b17261b945cf8a25155a20f43a18b310726359c2d38f271702473c8ae8acd27d217c4581821325470d0c1a5887b018a22fc8f5c6270b0545762e88d3303a218fc320915d0d6d473e32c86e5144a2ab45ab923b286618ec79e86b122bb2f8c4d085390a0a43ea793cb3126622e2c3728b9f107a1d0c5ab923b1cc22e2c5748b9f072629b45128aad16064a94a09900287e71a0c34391250c4e184c325934307e63c9a7fcc3df00e93ede2f892189d2f2e4c37287091d2e33ca7adcf9b00960af45c58b93194a2e645cf8f5b24d61f7c16882cd07b6365458193bf1f6e2e7c6528b9924d61f7c6ca86270c9222fc480887b068a0d0c062821315d21e447fc862509ce151443887ed103249248928d8704724f140454ff98c2e05d49ba89da9eb732945cc8b9f16ae3d6c7fc87bf10b2216c16a8a1f11864ee49e94ff9994a2e648688fb797f6276c41894349eb7189c45f8e6110f62c0c9df91cf06862d14109879115d11eae15087a50f561ffc26e4f27a5123ccc45d4edf8a9a2c224d7c543098e1b640d685f703d124ce00b912e87e7287c40c8f5a85bf3edc441426192c20b7a0b1c2df198904c67308afc8257028404e86b88097058c09592a30e860af441e804b0f22058c0958131257a0d5c944826d04c232241f985bb090239fc07c8037096e30b419c9445087e1e8463c88d121262ffc11c83e5034e2c541b6812f01062f041b78b2b12ee2f8c262875d8306351a1f9d36f16c109869b78b3e826304ac944816300961e4415e874302624ffc1308357994a2e32130c2bd25123fe446688d119121ff44048aa114c2286459f8b7b26160ce4859892b07e6507a098d28927fe4a2472d8131167a2e345a787c5195104c672d8605119a234464487fd10122a845308a19167e2d449798ca915fa1f644549426825704c409588ad06ae058c0258791057a233446887ed07ca14bc0ba93c31892451479380751d3e09840de80a70c061602297cc0f22d2279c3ef8a1f09d201d48ae413180961e440958b4317220af41ab86490e86058c5c482610c9222b43728c89155229a446688d10fda20242c08f9b165e1b0c1f78925135e1a9c45685610c0a33ac45f8ea30c8e1efc0bc941b23d6392a095c2bd126622b40b1874300961e4459d883d06ae04ac5bb85cd11a20f945c188cd10121fb452c8a99142236242978c890ac209b43028e6115f204c45ae8f9b1c462c9ca14888107123b7c7514131981e31243ae89ba825722b459d8b8314b22a6450886a71ff22d742dd84811cfe03e485b88d11912328c849880907ca069c257887d11021564492892f0e62243c4a3823917fe07c48168b11025604c41b6834707362be28f5c32326013fe632493dd2142511a6d1c4e92846312e0b7864d0c4524cea218e611ff20d5c0b182bd00961e44136883d0e8622b446688d10fda0f9417394492742362413091eb1f36368c50a8afb16be2de49f88b29225a14bc73e90b306a20e241f78be31266312c4b9850d22ee431a6d1c8ad119a1fb446883e52742303c1738561107a18143728c2d1e3a322425b8da3225a50a64569429216624ac1f781a71cfe2c82a14cb25071250a26d1c3e528962bcc0ba8e7f228a03e46d18e4aa3d722b446687ed11a20f946c48c0f189251344e0875d89d243448f5875ca89b22b446883e5189223343f68d892742303c173883d0e861b946168f1d191212dca25912d0b023e6c456856104da18142ed944d216624ac1f983ef0c1d51365608b25071e50a2a25c9d31b1213a48ae9422a893303c2e692cf1892282c27487bd05920acc3ae926aa8873fe41ab8163057a012c7309442a88f19242ea8580a8871e4432482610d4e1584136883d0c0a22b446688d105ce16042d585d50bda3e6ca218a9d14ba285457d8b5f158a2ca4896838f117e3a8c27e9035285232f44408c58a88722b446687ed0e8612dc6169445225a510aa22c0a101362a3424084b0a88722b435385610c0a3a8c45f87bf206a05e4a1ecdbd1c95098613090a122ba287a7fcc04b0f2222b459e835702c620f47308ff9167212dc8968e7d13fa2a1448f8b39115a291464488cd11a2202449583f3160e50f444b92ce9ff31e444568b3d0dca12dc6b3912d0c921a9c57788ad150a29144fe856104da20f43028c89119a234440485810bda2ae41c78ff9285322b4a2143578f3e058c15e804b0f221d0c3028357144229a45548b9117122d0c5aa88ad1912398458092f388b61b9460b9433225a2284106891f1246265c7d984e111060ccc487847b08810d5e3cf8163057a012c3c8883d0e8639841ab8a9d142a2cf45c18b4f0b8e22b489688a1119a23441738369123e271c405850d0a0a372a1b4cceb10fa)) (q (ReplayFast.packedGroup 6 0x4b7e95a8e4315fa2a845308a191656400c5a852b594222a6452c8b4d164e400c57c4e459c8a2d82954c8ef259e1d0c44892ed1b4a396c5c68b61167e2c549548481117e1cc443c835d1bb94aa672d8b8d16c24a9445f887918454a9672d8b85171a2bf45508a6114322cac5bd8b3f162a10846758f3f0492269293ccb83169a35145ae49af8fda208c07980150026005c84a89d5260626ea263c685098e187c0c389aea487223c5d04e4596562dec5638b151b2b074404b4d6983ca1b7a471c3b9085d237646e87df143e216c42c804b11c61a149dc48e38096237450f816f17e61f7c3df88e3271a1a6434d8f0122ce005c00a932d1185238e46e8a1f02de012c40a888f0fbe1efc73087430c9a49ac5e686230cb21a6c8b384e91416411400a88e313761e446c78e4494171044607808c91c744bc0799095002a22f447189d491bb3e6c46e8e61009620543a19243111e36543c88d6905622f346d886590d361a148b39435259e27549bb8999141535a640a864900ea35a41918870a487012c47788dd1cc220543a18d950f22490c32c86990d361a54a1a92cf274249e48b382b113aa4ddc505c9d31416270401989bb130a28dc2408e23071205ec01886e521261cc443c8559068607c49b452799b7a01d2921c8151b6336f49354d9591ba39840258f6124f201d47fe916705621a6ca1a89d313764a944d54d69883a1512471c8791c450ac627482b091bb36c43c8804b102a23744788327080221c447386990d0a151246ecdb10f2239840258815107a237444788e3181e239c34c869b0d0a3ca400b91990026490a471d35d11c64d0246ec815107a23bc6b4935d11ba303c78087b705663ff434c869b22ce005c92148dd91de20f4208841311ba50d46ca8f011d3e490e996899913a628cc5178033130a400a6d8cdb124f2490a6d8d27900964e44725816f1b614a960bd8d589b6320544478db1083a1edc794861f09d20ad419486590d361a148b388d710e244bc98e932d1f3949e69ae804aa4cf01cc9a5515d88264b8400b801314650446088803e992303ac64842d98fee383416c8848a1371fdc41f909b178140c64a0892b23c6092a802c19d03a93f6616a8e4a9eb71b9460a86330e0d247648e898c9bcf0df41f48de69e4f17442e58b4a9d2b2bdc2e88ab29b7f03ac8734da396520e2457d4cf38bee0ecc07481e312590af62a484ce80973e6c0254209859249aa025c20919e62e040258b9d057a2e2c3e68b930dca29b45128aad25ea1e5425087431cc22c0c9df8bd3042a36fc6b388bd118621e443d86270c7618fc320834516ae248c5f180c51316160c22f85ab0be2175c2198fd916ce165c63c82e3207133ce353804b04122e7415e8b8b0f9a2e4c97a87430c0a36fc4ee8e61160608547cd8cf2931f19144c74cf39606289455693bf117a230c43d834509f206142b69034985b449c5be42099f3608224f7c3d515fd1e5e1bb8cc687a30ad4101420980960af497a87950e8608241e88797170e2e0c59387f3115a23343f98b7714b22a64508828f1e160fb4a1788a98fa618fc71447978e861e5c5c78b2916f222a445687cd067238a4466894311a218fc32087fb07de29ca454cb79142a297454e87cd067238a4354863f108e1feca1747978e86449c4568aa5143a29945968b7d0f2e2bfc1c49267096e3fbc64483391cfa10fc4f74797a24e299450e8aa5115a1b94250874324ce4ad46b393e915910f4610482bd07a22ddc8fc8b4c87a30af402592f504120f445c78b83169e4e5435ac8ad1b350f463a183f3224e22b45528a1d14ca2df49338c891151082602588ff057a1e5410483d10cb21e5c35a9263170d1ad63728d6726610f4632492792661082602582bd25ea1d0c1e886590d021e5c35a8b87164e2d743f982088d6b1b941f9812f1e3a1ad445688a9985a23344688fdf0fe62024552833911510f4602582bd07a21e5e5c78e9517050f46730804b057a4bd41e8874314222a6452c8b87164e2be43f9838904123fbc5ae83eb20610f46730804b11fe0af497a87950e860fcc6c584c703861e5c09788ad0dca1ad43728f1d185a449c25b843f06722a945968aff07a20e2421047978e860af402586a725ea1e5c1368605112e4bb467993ee9adf0e245594cf38dca3c746169127154a40145964209915a2d342a685b118b20a3c4668f0b07da08223d5c3db1c950fce8938b52825f449c5b1404b9eb60af40258b8b17261b943a18f270f2204bc6b383f3173e2e2c5c986e5168a2e042e68d6f16ae19645368a25155a0f5458187ab16ce33cc7118e7f2126156411c887901f244b48598909048e2c6c624c3a107f60db23d5cb4517161b945cf8b810b9a33ac32c8a25155a18143498697224a0b5c1fe8c4925123ccc5cc8f31225a1c2422790b3041a25844cb87aa9893368c40c8c49181e276a6b7c63b1add3a5e05980da87e71d0c41e804b057a2e2c7ad86591e4e1e445a2812f173e2e042e68b930dca33ac59883f31202359c5368a25155a3a5c58193bf006245745b38cf31c46424c42288790ab24da28aecca517321a4c34b9125063a20648ae87bf143e22f432691cf90f648728aec54510e13a5e3a1883d171619643c88b450dca33ac59883f31d2e4cbc1ed80749d2f20f45c58659168a2e7c5c086e519d60fcc8ec8acd1a66) (ReplayFast.packedGroup 6 0xaf6021808f057949e677d87ef1731499632492438bd6160291fc01525f1479e87586d8a3b7116c5a24f3196ae2d1422d8f308adb004c2b651a591ea1e343c78055077a079c2fc815b0dc236340dd9358a1db43b456c516f88b64afa8b4cb670ffa2d82897ce5b183143f66da8b02a1572cfc3fe8b44a0074ab45c54ff996a21ff45ab495f92be085a7d3c51d09d93bde5b08bf9158d25d611689749b972cac1be8b149acf14b428586b099d713e48d24bf195f21b9457d4a6b8a421474224808e939320ac77b485983c61b6a310c62100ea42ac9e7462184563f422fec64d00ea3a2c7e882c50f6d14560d881bb02b512fe009801522de26ea033c04b00ce1e0c25f8b911686216432c86950d0a27245b292cf1a8a2d52263c823080e239a25fc0670f0a1e0c02a883d00961d0c42c86590d321a6c34a8685139217f4263862117aa22447308f9b0322065425f83c302b9131e3c187dd098e145400b9095225e004c0798a3317e227524e4c04b0d0a1a543c1854b0c421f8c5ea80751e221624075860290b3019c310932317a9214e20993c301151b1e3f18bd502de4f3a297c6850d2a20543ee87b714c64cbc533418d969e1b9c363406780ce012c0c68e5f2566131e7948a1f02de2fca1aace5f10461044297929322cd06360338b891722012c0c688f10802223c1aa8b64831b019c0258b911712063472e93c306aa216442991691f4d0636033804b17222e24372841108264d4c4108a6b13922d540c68b970f8a22bc3a187071176116c313863b1686131c5bf418d89ce16440c68bcc9393012c208841326a608245cb89c91711301e225908c8413139c1044ba39cc22c02535c8d90095272693286271c850d56372835491bb15643338bfc8b23287c20e43558e86239c3f6889118321cbc58c8b4304861e4457342738c4e188a033c04b0e86237472d806711e2223c139835517062e1453586851122476c3c8840119d50d560258067111e237472d85910d0a10044e488f111ce1fb43a18b8d16c20d5460c8ae30f222cfa2c8c067009610041399243111e23746528590939323c44e445918e8623c472d883d171a2a8450c8b5116c22dec3cc93d11b9650cc2a6857108b61e446118ae30b4e0d5432c86b3247e1ac21aac89111ce301c58a42738096019c478888f11ba396c3a182730b222e0c5ae8a6b0d0a4f1c59d85bb08020d52535cb5d153228444788743174610041aa8b3b0f222b7c675865914d622445884a6ba45a0e041218a6a99d7224447387ed255d0d5654c8a1111e23b8424087ed0ffe1cc447388910cb20d545884c078fda35824e4cc070fda239a2c8cca504e50d5673f909317fd09ce025806711e2223c46e8743170a2e345b082730d0a4f1c59f93030fda1642139c8dd0096019c4478b61170a158472d883d118a1d0c5bd85b706aa1e6c25083d5171a2b8c2d38a1915422bf495c838d0426463477282730fae2f8c03489c9131a117c21b84331846203439643558096019c47888dd1cb62e143a1888f16c22dec2db8d67171a1e4459f848126061cc43f68ceb0802239c32c88911cfe4aa41aa8b1499d73fe49974c05953a51145424a878c763692535c7310b2647042cc8335066e285a033ce6100cd285e0838a8280cf012c44788dd107a1d0c5358a170cb21a149218a8709421e4460280668adb005400b89ba80cf3d8471b8e5b170a2e3457e8a6114322cac5bd8b5115c62d841098f3d0a9a43f481b827318463da419984551a723a6c2b68066950f012c5358a170d0a490c32c888f11ba20f48f34a1794d6012c675888f11ba20f450b8a87098e189c6d28afd1542298450c8b2b16a22d842d89002950f29ac02588dd107a490c602883d154249e250bca6b0096223c46e8e5b107a1d0c3cd826d254a1a9c50b8ca51122476a50bce5b170a2bf45a88b3f1a2a116c10a8a17150e32a26e5cb85171a2dec5a88b3f16c237fc240845b1b961aa450b52a58e86012c675888f259e23749528a6b107a3012535c74325be1e4402588dd14d54b7e02588dd25e61a14324861b21424b7c57e8b2b0712224495a8b14a5e7012c44788dd1cb61d0c96792f30cb24c2c967865927424f6c4578f1d194a284459d8b2716ee2d7457c90930902328c1c488bd0e6215643e5884526d14c2e57e8b2b0712224495452f38e86012c675888f259e237495292df809622bc6528b2715f222fc45e83890c4e1efc448825f16224ad6197921ca54b2e145c68afd16562dec59f8b6126060e243f6803111ce22441f292a90cc64a92949c615252530164578c0524fa4ad293ccafd14c228645958b510f32400a8f3cdff25be479c6529278a5db2ff439852a9a742396c5c28b8d15fa298450c8b7b167e2c545b084810062424c651873110f215649b54ceb9cc233ac3c8804b11ba1d0c535c891282e3d8472d888f194a2e0c56f8b5d15f22c44457832f14d533ae7308ceaa3b72e0c59d8b4d16ba2c4424088af0a9a4ac4719c73106b6220a675c04b0e86224447788dd1cb6223c6758ca514222a6452c8b8316762c9c5bb8b5d15f22c444578c1923c622fc45e8e7d10021ffc495863f0f96247a675c79b04da23bc72d883d118a1d0c5c28b8d15fa2a8450c8b2b16f64c2c59f838919d600c49548b610c824c0c240891f17c61cc44e3897305ca351c40691db1c65))) (q (q (ReplayFast.packedGroup 6 0x38bc946c885170138be5f388cf07d6520a31cc8850c725234717848129522ba4a40875704861cca717d48d1ca6529ca47863b11862d143df8787123918e644286391606199446983eb251918e6729948d1c5e18e4442949c923b247438c549d8e9e524631d8d49117e2e749449497123b112c4744639910a52347299491293a18e40e8838701aa16b404b463984da1bdc6568639229a16b40e8838701aa04fc026891d122e002424186ef12821cd413a824aa9235234a488e529c5f5234a5188851c5d529629a94a49c5f52a44458b1b155a289424085ad1bd21ccc51f8e2f1d1d52a62d686651a89528e729948d29462214a48d491294f3404a405491a91e2d14474844b29215296278884aa9472214a4e8cad229a18e40e8838701aa09b42d686f71bd2247409f549d959a199470c949ca94322145984de9890637a2a4fc88b14f92476026891d08c152764458ab4a93724244c3944ea9331efc3e18b7b141627249548932a92f1e04834549587ce2a0aa49c16f07a552463c485fb1d6a013c48184d710ba1c62a47c6651c31523658f8b4b110a2d5c099888b161107360e686b2a917072435b5431a8622f8a67bccf715654dfe18288489ca7394c442937ea553104ca444bf3a55252242b68a0b941605d45f9548982e6502ca4352a988224b8420980172551521e048869b0516214aa42c411082602a2145c4e90515282e41682b3141613a43de50318e8a1b94396872f1f9612148188986a2bb10448ae4fcb8e8a1b9460c872d1f96120c22f537f985a52148fc937ea90b30b45ab8b8b173a18ec6e24e53910a394c5798af715da2c0c099928d91162baa729d28d110a394c8fc8a0d14aa2a5459293692907222c587547991a223341f287ed181d4da61f59368a51b221444594789ca720f45c98b31171652045ab8b810c764a347f88aad14da28945b38d111d52512c46191631ca61f5c48f8663125609241f38f3e9ca728fc35884f71ce2394aa40c88b163551fe45688d0a25f2d1c5a78b4d1ff22ccc3a4912ea8fb0cbc62b547b89d20ad40455479968e2d2c58f8b0902662d5aa3bc5f50f0e22aa097c12f16b94e5e0839396a8eb0fcc5ab53818bf23632796c8f50bea150c4558f2d24413c369c08b26986b18ec61a88e885d708b4786829f05360bac135547395a649e45824a2b94561f1c26e5173874e45caa38c3bb0f2622aaa37c5f50f0e51aa146c5f511ea1e344558543187a21d438d801505960a34118535d8f1e4d721e0c8ab11160f028a9c5f522a551b60289220a6070eec981546b82fa22aa877cb3121de2b3261ec8f50f1a150c61e545d863a5172a34c54510e547861de85fb23c1519e6568acca8c7004c00b9462a8cb004c00b801513a9518e00a8a32a8c31f7496b545f9fce3d6aa2ec78f10d9516e168871ca8b317dc0ee86dca8af192c7454eef8bee150c777544d923e248c484895b019e0d141a4838504314e162a185f72555394e0128e5292432014490515b8de2456a6bbc7531aed4bde0279384a5b3231496c52278ba6489a835c76b20d549e63a892f6a4a720f493c4a4386c2041c08292528e1f1c3c52141df9ee2077a729cf711ca5341e45a8d06991b22b46465177870e45da947c887251d427e2d7909e90231f6440851898b6e46226c3c1751b0d4e162f893849b1f1d846c7498f8b96263a83dc09f20f53a163878e84857b00f415e52bf8dee4afa6afc6771abd3aa62d6944c8d9b1b3475442d98e8a0b628d2d1a51dd94c8604f9320a10f005c8434d0d8f623432740c2431d0101ae15a806aa8ab1d1c21f4a278eae289a122c6f1048912fe00b84bea45b1bb49164c3f916a30fa8a1d14302ad4c3e3ac922499c718a46714dbf8bda36fa648c64d1921282e4168a0aa4f31c8c93c5167a2ce2fea201c6f1261d0e861d08402805b16d40164ce58a8633921d7c38d075d4d2e20c934a898f23c42634bb586762ed2884c89b221148a634592289beb02546fa5453888a13aa70bc2d51c2d51465f1891f178209144844aab87722aaaa27d09908c118f606b863d0931513606b863d1a21512e333944983921aca122c7f7048a1cbaa23c7f704ea1cbaa21c7f5178150a622085970cc61382a13c3ed1012234aa11c80104923132547c8bf151e340aa0fc7dd083901c623b8070a76f4edc589541b8a321352a09c8751dea15129ffd3ff0eae1d3c57253ff96821d4456a53d395460a72673c55919cd3c361138f0ca77317e49ae539189062c2a9bbc22d076a3c329b5c5f9076e22aa9b4c3711fdd41963ee87190e364c5c832535d877e22aa9acc61f0c4a4d0c98b87e30e314d2e97c837b15654d0647a85f50a8622ac37086d911b6078c9a18f8594262f54165887498e723d42fa88ab18e6236a776c8f90bf23e12754c6cf1dda135a64cc61b0c3e326406085f5009e3aa436b84d6a63b11dc29384cca6172bec5708ac500422cf2639c8f50a8631cc36c815122963bb626a84431dd9236e47a85430dc21b640c9934303d2024c04888db071721d443987df107500861c58020a6070c9c14e829f03fa08d297cc37106ea2ada616cb7716f230b45c043f387e62d32979c749152d4b7e3ab8adea5732be43e08afc9f4f006c7d386249a4f2d147f88d26a55f0dcc1c58ab4a553004c4dd4f319e622e2a952cb870fe62e2a941c0932505) (ReplayFast.packedGroup 6 0x3d40aa84c5261517069e582c511ea1b8443885f90f7e1704855912f25b639a498546c1858a01ac83281b51a8a0bd43a1909f0fda1b0444593cb1546205c855912f22de4b6a84fc2c500d641940da8d4505ea1d0c97d8e89213d4bf67a4941907d64bf29e5cb3117162c6c5818ae929420cbc6ac509f858a4f2c29385410ada4254a32946301e6116c84f53cb858a351447a88710b821fa63f4948ea6e3532c2fc86d8a5f701ac1628d4511164f0c17a817325f60b140b985f903ba3c8c7cf50439c2e21c26a2c6590d061a1c9e542f59cc206d4832806b058a23d46a283c111160bd420b809302e6187c9a186cb059a0e2a17ad3c31d120bd43f686c11546150477a8e17299535160da805500d60b1483288f50bf2222c4558d4507ca105c049817303ba06ec30f81550c964d0c07a8dc1143e0b3443687ed1e1605f26a2ce8927860bd43f686c11546150477a8e170db12a8e904856d26e203ca360c093051620ea17ad10d10da15049e4817302de482400b80150ada03cc89290d3143e1d2c7c889d6836b01ac16288f50f1e4ee402981b50cb21a0c3438aa3063a0bd41da88ab053a1b0417c887285eb01ac16288f511161e3c9dc81b50cb21a0c3438aa300a6419417a91e928ba1efc75194d285eb23d418e878f05ea5174a48914907a60acc3f44aa3a12a5194a3180f3208635120dac2c500d623d43c793b900a64f6418e81b5076a0a7c1149014836b01ac9ec831d01220b1447a878f2772014c4458aa323d206d4a2e829905a64052551c06b27b20b1447a878f2772014c18e878f05ea5174a4893c885eb024404a82f515460f4c14c816f192d4f6673082c500d623d43c793b911164f64a4185412996192c9a18323291e3bd2a67d48f10d952f65828a7d147a27d47f753d9858a01ac0b9809311ea1e3c30f8df30c4e0c8c1c586cb115635240bec17d160541fe5b38b1b20fe2c0a9acd3c325f704840e081d922914196162806b11164d64341868727b2419497d8e610d0e1e0447a83c10d8252f48f494c785da21ca832d3d9058a4d6434386830cb2222c035878111ea4dac83293cb297a47a4176887310da1aec5ea816f0c464c5c276801d1f2d52f6a63914907a6192c1578623262e3e5a9e5d09528ca518c2d793caa7b301ac162888b26b21a1c34188f50f024ee402982eb29065334a5e91e927b25172a5ec06b058a222c9ac88f50f024ee402982eb0d0e1a0ca4194cd297a05bc9ec94cea9a72d5c5b38b1b1a6e2b32a68cd37156d533e47a945d05ea0f4aa66c7dd1e51532e86c86dea6b30b140358e6126b153261528ffca5f74254a32946301e6434c97d8f6aa6b31e049ac94c782de531664b8a12a97b0c743c08bd51c9651741158aa30531520e0549095224a434c7b590bd20894f2ea31909528ca35140795381877a079c9c0406b9f3601aa8c1c2ad1d161eea13bcbc9171d01ae035865911164fbc13b507f9c222b3276fcedf161504be0978b5e875b0cbc1d64cd3958a2b248938ac280d73e6c0354a2f9e62392a3d1d0d117f64faca41861c80d70b148c1888b0f4652ec035928919a63bc4a60406b80d64d0c15694bd13b73c8c23ace170c2e1eea035cbfb0c364ef47fe8475002a01ac16893ca8f47460c44589db145e186c83f84d92512530477d93f11d06506437687c30f4528be3138a2f20ff2e4c5b38b45173a1c4c5cc4a2fa51253047418dc32831276e16289db082e4b5c3f0901493b70b149e18e612986276ca05816f1d16325c83f49db93a628b44c28033145e26649b489daa98713a486893431c2e330a778d3f11d060faca614475a7ce13a423a8ef114ae29ac24e4f0d9e1a2ca2a61d127164d530677d88cea97f3984a475183858a024c0b9861f0c4a189c9a18f23262e06c42a38f31230652f670b93569e631c7c169871899a72e4c7988cd3171552ee58d938316250a2e14581732786502c045428b8122024c14554b982e65002a5bd145268650026a1cafb1606350c57c4ff99ff22d3aa5aca1914c22a845f254b39422296454c8be4a9630dd46b154af863a52b612b829c85df21d443582ef065142ae59d8b3d21562b543f58b06a9571f1457e54a9863a0a722d2c5a527e223422d2d36f0b49529e5ea8718898b144c26245498a921352175c789076a0baa162c88905894ffe9ff8b8f15c21da459e54a396fa3b2c5bd54a186e20de456752b9a5722bfa663c371198d03de07b80c2a93b102c196549182de523e16a83e2a91b0b4411b4d979b2e520c311548989ce188a162cf9b0589520e0b78e8aa9034a34a439094a8eb2a2c4915377866e243a94fd2db17154a36505801525c25222928d475169d481634d88529f7b1d446944fb180e61f9a759c073045e284a162ce610589394e3c493769c5f1e1c7594c358e42097c38d42c5910a0b145b38931a73e352231cc74f24090b161628885253e2e4a162ce530c7230d494687ed0fe63ef43fe8b7d16f61f74a0f871b1e521ed43db8933058a05cca3d8e4b126206f49284c359ca618e4a468e2f110a1bdc59888ad1f6230d2717c8851c5d462e7b886b10a0a40e68c5880c9d531fdc81988c3108220fc3ea87d3083e1ac45f190cf207138bea468e530c7252443fb87f50fe62c0c31d8aad14da28942d6944b11862f043ea87d31d522f8a31cc639164a3404a5046398c72)) (q (ReplayFast.packedGroup 6 0x48c5fd857b018504862098173024137be6238d8c9b2f16048ba9293278535d68aa85489a8b1a6434d801699bf2ff46374c99818a189c2c24bc7978e282c8228c838d3220ac1044c738026005c01e4c4783d6063c0c98584978f024ca4349d38dca37f2476ca0b240a274c822817511d92f160098017003d2a8e37293a6944742843de49dba7761622476c699188d236e9d3848110fa39da433c46f1f2d216e5518b1e906320a43de480382e61a6c40147e990363baa3d1ce1710dd1d6e5ce8b8b0eb62d1236bcb63258e165a364c8870521170657c8b5d1622384456141ed96ae519c5b341c1855a1f7c3db4121824207b40e04495892a2f121e7c2251c950d9e57c832f16210a46442829085f323d43c793b885eb146426642c5809e0efc9644291911201aa146cd7507a60b3451140f791f217d4a388eed28d901ae7cd82c500d617d407b88f50f1a150c455888b05220a34796936b0d06236a148c3cf0d0e06c4370428d85ea0b1403585f501ee1e3447a88ab0a860a34639868324420d9c3c682910fd221d2146c78d11ea4d043418687051a1f8c5ea93430322454a17ac2c500d603dc3c688f51116150c17c82f518e61a1c1e7d1e9298e105a17ac78d26821a1c17a42f9858a01ac2fa80f70f1a23d444588ab0a860be417a8c730d0648841e78367878205441b39152879f1e3475a82912906206443942f5a83e1f7414642698d0e3ff207bce6100d60b1407b83e5111617041e782f50d9209a494c46c9858a01ac07b888b079e0bd42e09299115a4fbc36488bd0f7e4b5a366d36915fd1b2632c9299082e024c41c88310c4e4d0c1568e290f7e1eda1e7c5c1111603dc1f283cf20fd170644580f707ca0b1436486cb115a1704a6046cb97262cc458d8b0311da2ba22e0c3e50b824b5c3f0934327fa51fa364c2c500d6222c07b83e505ea1b2494494c120fd1b2616280f707ca222c03582f50d924b5c3f08e8b268605bc30f865928fe534a364c2c501ee222c2e0c4170b821f846f945c1a6ae37ca17ac5f5009e0efc28a8417012a0bd21d6c017002a004c00f8ecb13ad09a677d8f0a81ef03dc445826924a252ec1e78b03075a2b321e7c12f2976334c7788e1115fe4a2c57d426984d2024404a888b01ee01ac16294bb05ea4a6477888ad27de1964a6082b313b64f0c868808d0d923d0460742f58bea1e4c02793b9077e488436b8d8c84d30b140358269111603dc2fa82f50b82421c341853d25123c5c86c86db0c4e22ea17ac2c501ee0be4843868309ce4f0c17a93e7281652446ad42f5858a1a0ca614269911603dc03582c529760bd413492991de222b4a6082f9210e1a0c9e183cf056a1b2410143cf8d06530c9f342f5858a1e4c02793b9077e1b341968c9926f609aa07bc2c500d617d43c382f501ee01441e083cf012a488436786c517f6216a1e7c0f705ea0b140358787079e222c13485c129061a0c9e186ca879f0bd4162888b079d03de17a82c500d61e1c44587a30122048c4338bc702ea03da5e3c091012a2f1c046825104424b8a5e3c4690e323cc43f34aa39642534458249e5a4de2e32433c2b310ce27945dc808c93cb13a423493cd28ae365a433cdef181d1e8e03582c511160bd43c383cf0b82520c34193c30f461b0673386c08f473ec4a4746c1978e11a404745c18d0e05cc9ac43cf85f2520c34187a285f31a1c14542f5858a01ac3c383cf0b821b0404a82f910b6006c0ba914507a64d0c27682f490b7219c15783d30d9205bca47871a85f3025415982f305f2216c5dc88679f2e11a4046485b8d924b8a360c7871116170413486c10d064f0c36586c10d06139c9de94c31c2e4f0c9f547a389ce1e8c325918326851b2e365871f0e323ec464b46cb88d2023c364871b278a1f9a364ca532926325a360d045224a03cc86992090152337c1f592688b8305cca5b43cf91161e1c16285f5009e4ee41df83cf0122363436493c3024a4b221e7c32d04d608844f2829e81eb320c07a8b3a85eb0f3c311426796ba2cec5c18b11274e2b7a035cf9b00d506d647a878f26064ee4029406b9cc201aa07ad2df170501ae17a81b500d6419407a87ed10324a2444593cb21564b6c4678d0919f64fc207ac2f5036a419407a826707ca102c99493ca898b006c96a42f38566291a133c0f50cb20bd40da806b20ca099c944888b0b4a4f2a133c2b30f6e524c50f40f585ea06d403582c520ca23d407a874304ce0f9420582f3279622b42e0885b098a1edc89792db1d461b2c3ec87c50fae52847f18c451432298468745c188164f2c920913484cf03d417a8095093a06d403582c520ca4f0c360886725e2170444593cb1b160254a6482fd04ce0074276861a8d972ca45698b2b1f222c12360c09111ea4dc49a18319208503d617a81b500aa01ac162906511ea222c9e580f505da490443644c5960a2bac66f94bc81eb0b14262888b012223d49e181250d82192c36886cb01ea05541e046c18c3e05bc7258319299d17066078a570119131604888f510e60c649a1937085eb3984162806b1a8a0bd447a86c1098a215444584170362228c37044c58d820b140359065036a351417a888b082e06c4262917d0b820b349a144c5836a419403582c51a8a0bd444593cb0d82105c0d881bb01260f9402a885b2972189c32593430d9636f46e0912f25b6) (q (ReplayFast.packedGroup 6 0x519407990951332261405c8bf59122434a24ec0f50d321a143ba8815111a22140338de50d2a4b3c24e869b0cb2295c9978bf49bcb193403a8613143e15143dc82c310dd2fd6505928d1266004ca3280f3212a02a4822817b13322614019875309020e241a18ca310f221f445e8731058207c48324775910a03d43ba89c19416397a3bac775110a1a5434292cf0d361a6432c80f5111a282c9468d451266004ca3280f3212a007c3a984810a6a35f43138ec5265d1dd644286850d2a4b3c44680f50d0a1a6c34c86950cb2282c9468d451266004ca3280f3212a02a48228999130a00cc00f8753090239fc1c4817b068a14d46be80ad030a18fc85b859721261fd435b887910fa07245fa40b98ea6120473f9093194612ac85b80b9020e21f428292ec81eb223c07a414d8bda43c207ac14d01ea27043ba4d258e9a1d4c5a049c191e6192430d8c37080205d49ce85810b1217b41ea8f388eeb03d40a6888d110a1dd45a18b9717222d9438989c11735337e1f48bfc97eb42c4a28477581ea05344e0877507b603d40a68ff3186d270661b81730c92186c47789c10a8213b47958411252927064778c370c924aac3d1c6df0bda3b323bac885029a22445d4888d275e1dd45c68a1915422d8459f8b9515fa2cac2dd832f068a03148f190e70bda3bdc5638d7702063aac3fa847919bd1dd644280f5029a30dc448816f0d4e22342b0860507c60ae44578ba9275e1dd496688bd117e3b2c19787c920664e3c50e8de4829b223c0a688850f46189c9b347a3829a2214446913500ce2e5c45780f50c36187c0b78f791ef63ec445e414d911e05321e6c32304520a7a0a7c5271a4905360a6807507ae39840a6814f110a4b3c03a862701ea223446283cd107a019c4e0840f17ea1b1c235854b0f463e9e0ba8dc11f4e18942888db3859a21ba4e0c88d110a019c41e80f5118a4f0c4488bf50d8e11ac2a587a39b4a275a1e6c88d110a15843d183e50822104c20783cc8f4722340a68885120a053c03a862701ea4f0c47387ed0f461c4423589c1118608946d9414f910a4b3c0a680750c4e3f1c0a75039971a390c5c14fc7911a221403388911cc220f44628f3117eb396c3d19251135e30145fa8b2b194a2c9a5facba91e3a22fc43c887b115e2d8457e8b1523c6308c76d90388f4749446d28b61167e33ec5c2414f829a189c446814f0ee90f363ba8ba90f464ebc01c94a3259a3f8c4f28421065e331c1d68249068a3c0c0c081c9015a13fc7e3414f911a398496688c31a061efc5fa8f16829b223c4468885079a019c07a861f0c3605bc0b98f79029a23c420088e7145e053a7bcd0a1264e3ff45ea854b844a1c6a0a6c0f50c3e05bc4468885079a019c9979205110a0f3499780f50a96187c0b9888d029e05324d7c7470ea62cea0a7c821135d053644280f50c36187c0b98f2b02de2fec44680670b12160482b814f029a3d3c28892ef1c960aa47c789dba91a4b2a1e6c88f01ea187c7bc888d110a24142a580f50c36187c5fd81731e56270400a851d079a239a3d1d3af1e7e4b322a5c0f50a963de430f454b911e152c446888500ce03d430d80951cb2187c9978823012a05bc8f4454b911e221407a861b012a3964446932f112244c49d740f58d3203d42a58885111a1a6c03389db0f464d4a4edc54b111a221403386850d3203d403a8695259e1a6c32c89db11e20c947af946901e64254a3287ed0ea642e24edc54b111a2214033868501ea01d415c86270d2a4b3c3d186850d361a6434a86591a8a03cc84a801328ca005449980a90ea612044eb89850066266445790b721661ffc400944b12551e8e342869910461e8a07ac88501ea4acc442854b111a019c4ed4f7b8b12160430180eb294d3d7e41188f1063e51a207ac54b111a221403389db01e93d3e00a8f4e93b7237c46b854b0d0a1a642a2886b17aa05bc133c19513b503d62a586990d0a2234442806711ae237ca3488910d2a1a6c133844b01ea0c7407994650ea63d7a133c8910a96223444280670d2a1a1434d86990b121604301814f01d6053484b40f581ea396c1338ca51ef649528f4c54523d2392a934cca7170949469ed8b8ca40b2f5464b871ca3d30c648be49af904626bc2b6874701e545f6a47886ea12f425c8b7cb15194a2c4284bc5451c96425c5f6832327a63e3a84bc5451cb626bc7c78267194a3dea7c7c323053e0b4c4374f7b971a2d8459f93a715c5152e2a5861500ea1a647bd92e11cdd3dee44686950d3212747c7854b0c263dec34d89c1146f41fc00949d587663a4a2a5cf8f0d2a2234442913522de152c7e2846b2446425c0b78e4b138208941eb94bf0e3527064eb801f146e275438989c0a2df221444686950d0a4cbc448917ca2632ea495a92cc9f1f221434a8685259e19648b7862722622f9c35888af1f1d45be442888d174a396c34a8685112247a4225916ea3d34cbc89a917da75e4b341978377243945be78b92710e0e2e0c5c38b3b0e262e1289acb4316ca2e5c5cd8713172144be72d870717062e1c5ef8b8482e305c468547a790ee1e9a388c71104bd42ae3e08846a13f3694a0b4495892a005a83fc4112525419667390b2a087390ca0b4fb1972e1f145c44f978ebe1d8456a47a380ea0c642a287a29e5b123c2664ef184b21d02734c1d11585214e00d817510a6) (ReplayFast.packedGroup 6 0xbd66e0817505ea18920abc25d028e02e44428407054a17c426488910c9a189c0ab461582e6104c79141578be207ac3ca853f09ae013c30a888f0786031409281568c2b185482187e48f2b005c7a744c98c36187c0b98f2b09da0bd629f82f486af07ac2f88bae85fb17c488b42a5828e0e0c03a83190c9a189c12e84c71046221405c8407111a104444882a505fa08e47988e17192e21bc1ab83c51b2e132414f909e86af17c42c380c506ae18567d888c286af270402784d30fca11dc1ab438384ba0e0a262c2590983013c14c44078eee019a12ec6990d360974009907f0d32131412ece6104b90abe5ea8df684bb1a6c34c814701722214203844b08da097472f932b0ada1d0c3a387e901e5097605c840708ce023412e80750c2a0aba14bc3190f22094410e8296855f1044737425d828e208c20380b908da221412e888d11e20c7c0338ebd10d90976203825d2446415c0a38823017205bca4783e306320a367a8858484bb101c91180b908ce023405c85f1028e208c34d86990d2a2214208816f055e523c1f19165051a097c18c825d04a221bc1e184c11b19101e34d86990d2a19640a380b9110a1e5472f8d45126600544eb8f07008631cc652856d0f06134429384ed0d62189c2038622976b0e9c02794ae975f4bdc1e181568f2b41fc3ca43579cd60d5a4e0d417194a1f961b38d4e86d729e486a8a7484cf0c741b54147828e099c3249167028e099c34280b9217e19245e690d1141622143f2844b2552005444693f88fcb099c99880b884cf051c1338a0b052510f6027922087b31d845724267828e320c0a392a90172099c442846d111a119c225814714164a345f980f327164d4a133ce610fca051c133829399064aa4009426781720a4c8ba85ab0bae22140a38267087a22343f280750572189c641928d25523dac5e39353126603cc00b8bf5212a0e3c19789850066007c4cc81030e9a447c5fc8c6f22420f948e2824313820f647a987ed12e2212c8d5830e85271f9405c85f1028e02e4641928d25520a4a3f2ca0b028d164e1e28296887b3984133838393b602e215ecbb517522c02133c69b0d321a5432c8147017222145058bf5251a397c6a28013212a24cc783801f1332261444682670c4e193403a8613057a460c2f88bf31ed6366c43c8f0884cf051c50580f3251a2fd405c8267178e3edc0e383831ed5099e0a38a0b01e62fd405c8377038f16042c485f1018a3dac7848f4d012e156421e8593090a071c5fe41478172099c32486850bd230dc85f861b0fca2ebc72c825f012614f428c86d90db61354479818703d2051c8734baf81724cc41334a378ee23cc24fbc3b91dfd099e73082668f531c8410283468527005c15e426784ce1ea405c846d13b601d44fb87bf0525214e05c85d70be2006442949f78172099c3d4846d229e276e30f8bfb080f05bc20349c191ce0f5c48247a98f523c5c8a748df9f362caa3d4c2670c3e05bc30d8bfb01722214203844b264e3ff472c82a9012a22345d28f1713b64e1c11c912e875b07441bd809684cf2214a0282670d361a6483f83ac84cf1ea41ea82670d2a2ebc05c901d0be211b42c480c511223eac7228fab1d962df45b18ac9165a365458b47a984ce02e4236901d0be2224446f8afd0f522c5246fcecb15fe2c5c3d4d21f25691e9e3d387a88f2b1e5405c426791be099a3cac5810b1217c479c426784ce1a6434d8a3704ce189c34d86990f2a351400a856d003e275c4578d9a8f2b099c30a84111e451df627c84f30d611dd6247844884cf1a6c34c82671a8a004c00a856d003e275c3e0869b0d3200540098d45194e275a133ce611f3622144468f17082202e43ba826722911dd65d2817502de392c15282cd05fa08e4203844b225d101e2c089f70b1103d6203882d11cd02e605c80f5110a282c6418209a5524d4a05cc0b901ea0824310c815093b070493542099cc2221405c820901ea127432490d1179a30dc446926b1416459c0b9928d17ea0ab43f080f328ca26644c283510f6e223c69287ed212a466424090b71d1e1ccc6f48d7717fe1df42818ec50c41127607a82090c922f349548e61110a22343ca820901ea02e432490d1179a49ac5059167251a23b45f9808701e631cc25f801f0dca08445e99209040a0b3414c4209893a0822297d0d10c3e05a450f9372893b2234442806701ea02e440a926b19061f7c2a28db287b3040c1c191211b09082610480b907b1082605c926b07ae03d46f2888d110a24141048d25093a1fb4415928d25522f1c00b8bf5002602a40bd8033111e519449992cf180a425462190bb1bd235dc3318e0e893b03d405c926b00e6523c6d8420981ea2234104882b255203ca104c0f5017222344738413041203ca05cc8850172270407a40b981ea127444286950d0a4b3c446869b0d3219643ba881500ce23c44488f5f28d2434c6a2801328ca00540799095064e26644c287530902482405c8243089631e4297856c8eeb221434a8685259e223434d86990cb21dd46928c051bca3514499801328ca005484a90bb130a007c44884811cfe328c84987f521a621f42ac810725d9379650580f48eeb223434d869901ea282c079449d910a03d43ba835501ea1a643428775102a223444280671bca1a54967849d08961a6c34c86950cb2282c9468e9f1a8a))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x257ea4c88bc91db2de45c7922f1719214e2c68ba11e2e2e940e388530f32230a429d22f1ca22e1a3f4c799172a37145c241c7838e2df23e0c10d0822282c2c6888d01722e8416b8b4b169e2d4496288af06ae1a6403384c711222c7c17a875515ae4f240b7869b942608ac72542f596122a24500869b15e20bd44418335066e1df454187958b360d6c398477d8cce46f217acb0906fa2a24500855726ca1b9c17a89d5090a454455d469b917a43d48e4469996a222bc98f456786fa2eca10bc959042d071e72d8b7716f6159c0e342a58cce31845e0898d289e4cf435482bf1f7109365a78b5116a61fbc5aa8bb108322d2c5248a89169a0a9412687c121c208348188ec08d2b120c24282f517fe1662086c0b90d921a6c34c810d002a351400989330d2a425405c86591cbe22349968bf50d8f03cc05c9463002a004c0218999130a00cc01e87950d8e007c033877c8f8f0ddc1ea90448efb16b42a68a3f0ade51942258f9d09a11b1e2d6854d0e9a35f42b78f250efa3444697906f1a5640ac3598107090a060453b86c7048a3dba3cac0f30b5a0054009804313322614019854d007a15c44748d2f147e41bc8158f3d0d62512c2258f250efa5194242852709a21d0c033801f0d8e3dbc23082451f311b1e08284850906041c5fe874d0b5a15343728f6904161fdc706410d9416043231ec0371c9918862a688830de241bc9cb8d2e821b3e6c086428d989e48bc146410d910a02e40868615972e2dfc5438b54821b02e434a810d0b832d849cf8da4821b39840864539994a5072149d3952071043605c8659052620f434a8ba1111a13242a6810d09420b5c627906f1a5e433c71b85c10c7623a435886b30efa140429c819d179d17062a68b7916f62bdc5f38483117a470445087cb0f920ccc1988bd6899328045448a4916962d449628b1f169e2bc41c488af117a1f2c3e48e7d1226249c48f893d12ee1324441859706660cc42418908899322042ac8ce706860d141038d4b01b512f65bc875316710e0e4d78b3d04bb1d7c5c1410d911a1a5432c80b904ba04345b28b91147e2d0a086c0b90cb21a54446825d1bfe2a1c086425d97422d545008a8916962d1c5a892c5163e2d3c5998753090242dc3988e2321261ffc17a825c86af2d446528b4c852702e43648e6105250d569cf8dc285eb1564440837d19be290a105c483020e0414a288a830fa2082c38442a596962d4458f8b53169e2d343e0824d19b61fbc5ef8fcb1a522124254898d0616257a149d405111a0a4c5ca8aff171e0a941978891162d0a9634a80b9258e4702149c88d05261d344f2429381721a544468ba10cb238dc1498af115fa27c46508afb15e637a485b8c4d090a34bc5ff829791222baa149c0b90cb21a545d0888d05ae3b2c5a88b7b16c22cac5c6863d07122d442a68b7b14c228643cc86b128963aa41478f52851b2de49d1848509062ffc4488b0e84bb224458441c78a9a336c22a87c716f22f9c6008c23145642ac5e88536828f1dfc77841219a4a2cf43b28b8e821b2de45a58b39147e2d6a05cc0b9028e048434288ef278d029e08680a6824304840e38621028d071e44280b9028e101c09088150cb21a5434c869b04ba23c41468e5f1a8a004c4998015212a26144cc8f07038e193403a8a1f064a21b20e3c147110a02e4203828d102a23940a3889121a6221405c84071dd603cc47881c7089611b42b686e50e8e3b0438587bf0426483490441c786ee3bac07981c701710a360a388f10172205418f828d10e619340ca8589097a161212ec69b0d321a5432c88850172051c2038121102a09741498e5f1a8a3bac0098cb1126600540548c731e6e3c1c14b8f6b01da17c46238154852f00546398eeb01e60e540e886b70a4e1344910844b08da15b476087bf1ea20bfc212429394160482146ca1f1c960c64436425d81720974233846d08961a6c34c86950cb222140a38407024220543cf860506aa282c946829317e623b47838bf51dd624cc84a80f30152261401989990dca05ec5d38ec1068a47243eb87d9212240ac106891f132e242467384832851097634d86990d2a196444280b9028e101c090835514164a341498d45126602a46398f070086134426985270be232ec7b541219cc23e6c0904157809e27ca090c0b90242119c236825d028e055c9be8823104218946e081731e9d055e05c812108da112c442814704ba101c44881570c4e193403a857f0c2a0a341ab888f18fa0a5c1f2888d054a4d9a14bc891110a0f1405c861500ea189c233846d028e101c9e191450c2e0a5c3ca853f0a4a12e47c7909e852f0f140468297213d0a364488147111e0494a478fa682af097444880b9024211b42258885028e101c30d861f1cb21464446817302de14fc44780c102ae415c14642a59cb62ea42e092510e8e495454b870b15fa39141a08ef6851b3ff40a380b905aa0b3414641578be20d5c26a80c5009e4acc5f692bf0fc9048612e80b902ae048485389da82af22140a380b9080e1b1c4ed8f930e390486152825d110a02e40a3840702ae0e0c3268891111e0bd4264882102421e52264c8850172051c203825d0706224417a82a50c2a132217ac1470172214c17a44c980ea193431384070f2a14fc84f832322f9055e152825d110a02e40a384070be2132417a861502ad) (ReplayFast.packedGroup 6 0x24c8d488c30c4e19143218e9f25de1f0434c81ef235a0a4c1f4810506ba2a0c39847c19542298450c891f296a041c89d479581722d445b080cd11de2e543a688f316562a845308a19216212fc24c869d91222c5225fc7d30d39126645085b10a9a248c25f8a8b10fe120c3ca4451819a23bc457845109323b245b14499819a23bc05c85b10931114606688ef08a23b2c5b14451911a03344778ecb171e1bb450e8a65154a02e4353865709fe11442a688af0126082c462860518ae22849af8e9f25de07bc6d28643194a22f43e58923123e262c4d986d70902120c93646d78dae166c0d4867c8f331f4c8b546c783aa108a32bc0cd11e623bc05c820b0d0a1a9c302888d1752058ea3190950026005c00a8bf5015203cc2d8801f1332261401989d70dda1d343f788af0e5a42c40b145398a822084439886b059e4052264c0cd0d0a2ea20b1c6ed0e5e120c242854d28461a540b1887b1c1e0fa4647416391062a2c4b6899b02c5082e0668685041610444738823280a3e6c10580cd0d0a104447388231122223c05c888d09922d4c5ca8b1716c614e41ed901489930334342841111ce208c3f68891111e223405c86571d962d4450c8a6115422c545958b611b961a643df8f17099230d234cc74d1bd23a84147854d0b6222f442388c310ee21ec8da86451846383c1f481308caf3b2c5c64615866208641a5420b911e22441058b97019a23bc99a45c1865e2e8a105c8d5041514e64f2854d115e470445e832f1ba1082e29c820b16c232945ae420b8a72082c8b74539819a23bc29c93df186914e6066868509930b4480a44bf8a9a16c462b86ef0de204c403f8de6841702e406688ef11e6223424c8f17174a24744ec92691cb615342d882d7286612fc11c8d051186329443d864515422e546e58b8d1cd60d8c611820a897f104406686851ada405224ccb5108a33b2c5a9435583b6238a066c0b90d920332146c1731a15098e3f1886e819b223c06642019e4e2aec2e18ac0825723c49d6410d8402098a066c12b051a043405c80cd06aa0822066c12b051a043405c8891019a52041aac4e719262f2a066c12b021a0334470835509ce4d443de4355819a104c20083e501720a34095888d174245748698013002e005449980f3290a153499686c7130a00cc4cc835506fa198c3e0874d267a46cc8d68ea90cad0d5620980b922ba1004a4288e908960df41f291b30a9a15c40098015002e26640198985107a019c28e835520d22fca066c12b019a0bd64e48e171799033608693c302560a2c05c828d111a2e84a3190d3002e005449980f3130a00cc99689990d8e11443f68815003e0bd437b80cd054b3e6c05440cd8e9a3a846f48499267a0df414782a5236603346bb949a854b1d346f490990cc6199ca52865707ce0a92228ca47055a4e3217ac4bf118507f60fe826a838f05cc9e4412b9f3604aa098c923123e243c4ed8105224104ae05c8615112202e42e080b91742071c446845105ea04ac5928a87165504ae2a68a2b099218ec2b8812b150e04c428ec63b151d13265bd8e61175d09361268b7a85eb019c05c810d169e2c7c584837d0a3a0bd43aa875315ae2ccc34c853907ca1b045a888af163e2d2c19d90b509911b067308af08a734f0c29c86c085eb02e45a792c516a22c7c5849423115e0bd45a5469981720a3440194628a3b02e41ab445191be2d4a1aac54d1ed2458c22a8913124624f4545836117f2041406c424d994a2dda0e3c0b9111a071c41e874d11da2ec20e3c0b9038e0d545b041c781722e84446883d120a18140e3824d11da2474627869915422dec3cc8b2b162a372c9e889c12896112c28e83e5236646b432b87f7125e52d42288a8b1c1d195e6f4909928ea383a28ec0b90f320a3408693c311ce20dc28e8a6b0c36195c3f38721040a089c6818afc8d3348bc5f3895e849b1a645a541c7974220f40e3824d245e1fa2126c24d16a11cd639a835f09062a2a4e0c48513812ebe5bc8be7161e2bdc376947c975305cc20993c8849b20f45d28b4f163e2c245a6824d0fde092470641c7838e2d2a515c03b006e375452649db9256242408284269383198c837491d807600dc8278a4c8f83104c9708bc487b31f045cd83d9170d1f0678d90f915cd131e5a1845b17110a3605c86c9051a02e4505888f0b810a3608680b9111a0a345bf8b55141610449428067098e14e448e44c7972e39445c44293a09e1cac1b1428d8b1a223405c8ba1012a043450584110f820a340338293098e14e438c8e59192514e65ea816f2791131e04a861f0c3605bc22ece59145d0a4e50580b908ba0a4c3a3927d1b4a2e1222eca0b1cb60434263883d0a9a163416b80b905263c74611853915422dec9e88799170a2cac22d845d2896458c63094b51346073ca104539817214e2146c0b9111a282c3e0828d27e61d3446fc9db1729214e5bc874d16f90a3630280b9111a282c3e088530dee16345d082d71456270446f88ed13b615343768c230fde30946c18de9051928ae05c888d14161f042c68ba111da15348678c4f0c0a043420888530dee0b5c20c890511ce22443f68de9138228ac5508799172a2c5445f887718463064397872d054a1a52515c8ed1bd215343768ee118461cb414689dba7c23692146c54d219e313c86d82a5051a16624e0cbe716fa)) (q (ReplayFast.packedGroup 6 0x13542a18f0725ba225c4478bca858b16ac00a80170026010c01e874313ce03cc16293530e8e1d4c3a68c00858b279c07987430b56005400b8013008600f46588c27003e1d143a787510ada51944d584d3111611b41758a33058a3dac2d988892129309e4448c2728ca16ac00a80170026010c01e874318862f744f380f313761d2c4d5888b001e13542a18933212a07f42dc8f6a9887309ca3285ab002a005c00980430e8600f426a85431266134c4f38cb108da22141488a330d4216b42d49094984f279c0798017002a004c3ab89ab111242542da85bd12660be47b549e7802a005c0098c27110e279a613c013002a005c02185ab0e86224c84a803d23322ffc2d884d3003e28cc3ac846d0ad930061ae856d28ca134c26a846d0a8628cc2e1893297ff005400b8013008600f48cc8f070a861ddc26a4bf39dda23e482b83b11155252e3b887408c13005c0098015145a2a4c45a88cd0fda225407987f306ba1f7452540b58d621acc8c58bc10a66252c4bc80b509be1822252c017002a004c3ac84a506b92f7e3f08dbc97af0f9452382ad1c96019c89283e502de4d8c9e44bd186ba195c24e8f04979f31dc44b9094979b22545164bcba24a434c32c88ad00c20a925e3c3eb1c3a233c46980f910ee196439684770b5121a63f681c083fb17cc0278eb5077e37bc0498091244221a455381fd053d2f1670a928900ea204c0e04bb3820a2ffc39987310fee3efa5d8c1990ca92ebe31d8b568a8f22244458eed03ce46949c080930a8d07a691080931eae1b64370819303d12ea648f913b07ce0cbc19a8365047e4e6a5d1c8f90bea51c25cace17033211149a44ac191ee17cc1de888923c2221c455800f16ce2d145c9878115d212044e98b8a95172a440338aac94d722c45354a878cca196c535cb1b00ce2c3252bc71124c9290e0de815a941717ac87349e59e66019c4de49db80e6194a20cc5550831275e5ad862b16b10c06180842293932d6c2a68b4a93833fc4033896d92da1b5c5a349bd96d61f145b7499b9e262d624c7cb0d07d62c8a4b6c6d71d21257e70b8588927b18c458f48ed812a0ca2474c68b0db1238e121847f11c31fd439948df8d0614f436c48d5960635fc58d483794ae3474a0647cf8f9e309a410c8871725200e06a85c90ae51fa61218c6e8fcf11ec23f8bc2839b18b40e644bb897601523e0d1850de61f6a37ac6f511051e560de869e8d47123c23484d08d3f1a7c03386a283c30784496404b80ce012a36bc54f0a9a2d6218dc31b29591a7612c831b05391a1631480718cb601c2097c12f16cd18ce10f82530535170600d8124893f0e3c199849e80e316c473692010d62112c03845178a2e148c37045398f0e13262f78e0a82bb03bc1db85f303220572263c87d274d12661da817c88331a9c2c68f5d1a550d6e319857285eb18c4656420b833e06741b04209964216c458f40cd96ae476c5c540b9898e2d52033c0b90d92019c17a80cc81eb0dec56540cd819a019c5058208819b019c17a806706b610640668685041603d4200812a81eb033434280f525520d72228c7df1e1e21b2105c067019a1a14448820b102a070480a441980ce20f44488f9b04150d6e03382f506b50f5e29e8ea486b722441ad435d802e48fa1adc0cd11e623bc105806685271dcc8a0420b8172282c446928d2552518c00b801301e602a48698999130a00cc00f874d06fa223c84a854d0b62060443b887b18460a4c3e687d32376511c1ad83e507d2082c5e087ed131230643f3435b9486107c4208de885271d342a685b1030221dc611887b06fa033435391a905260f941f4820b12561fb44cf8847183246d429b42939b4e0d7c8d68361048e041c0828bc12002190c5f1420b819a1a1480a82ad148d0606858849880cf019c05c8b551cba15344488b19111a2e445cb85c12381058e1158a1280cf223c0b1806706b62caa033c16308a2082c2648657111a2e345b08891162a0df40338b9503021f5414990b083032e345ca874d01722d445b085b106fa106427f854d1542298450c83d7093221dc43d835d0fa622e429c8571288e0fa40c094b48a7346cc1af82490f8112663a6837d097e12621ebcb8d172a1d3405c8b5106fa2a845308a191e2e396c5c28293286612621adc3d7019a1a1480a416382c61144765888d06b6019c7cd8b2c86b7082c26480b9111a518c84a854d01e62fd48e0832f11c9058e10580b908a23b2c44680cd1122132435388c50c0a058c27f806706b62d4a033c0cd0d0a019c29c4187830e392a1adcaa514ca28745b192c7171e2c5c2d891c10dda0df43ca8a8b09061b5c2cd89bd020e0d6463088010d39058e20c88af019a1a9c05c860501e64254a318bf5002e004c00a81630dda15342d88999130a00cc62b832f066e22843ca893b1516120c2cd810306b63dac06c87311a221d4c313938528c91e5645788a1117a1cd63e487cb12451a762d8854d15161cd4241835b0b35114644784508caf005c009801513ad114606688f30416195c4468451171a1a744488dca8d3b02e45a88b610b6203344778b950e9a15344798b2b09fe1e5443b887b06ba3c5c3ea87d3117215c4a2381810f821a723f3cde908c10606062898f1fb606045638afd24b61a661d98e4086bb2d8434e829390f621dc05c8b510e9a2a845308a1909fe) (ReplayFast.packedGroup 6 0x2f2e5e8917b0a260d745e580f297a322b47cd80a904da005c00a8013133226140198cb1010e0f941f783ed07d628b41b6836f074e225c44a8f6b212a03cc7518ecb20221f243e5892b123e25c45e7c1cb1a8d2f2e00a80170026010c043839f0ef2195c3a087ed1c5927ce7cd89f305d64d4c05488ad1796232c5e790d306fa42d25e5c8ad0fda1a9c0548017002a004c4cc8985006601844688a2d07de225c44a869f01e622fc49087f317a24cb24f9cf9b24c2279e0548665212a225c2d190d293a7150c3c884d49357223407948f798421d342aa8ca3090237743388bb290cf0c9c3c88e8c873f1de41cf42eb910a449443380a91116434c1f580150026005c175801f115a221c61780f291d70d8c1b28337066a5252433c88511d60eac49988f9111242544338eed11563dac1b783bb074a0ec490490d3208a040c44387e901e5219e44380f3224a0eac4998889212a0054009801705d6007c43387c7134e295c9f3486781e6222484a80150026005c1758867003d23ae4429125110e222484a8015002e004c1d589330bd60bac00f80f310cf0a4454987c7916a19bc6b243ab910a0eaa3bdc2131ae10eae00a8013002e0bac00f9125110e03cc3f98889212a340489242eb85d602a444590d3110a449400b8015002626644c280331cc20eaa35fc78d110e07f2350c6290add179e318856e88e3081413242eb910a021c00b8015002600f423882eb11c911c63c78c3285d7449417586c9152611c42f390950cde4254a328015002e004c5198a3f0ef5179e2389465002a005c00982eb1466482419d803d19621a844dd80211ed60ef42f392c88d43005400b878110cd11c617586c91526005400b80131466010c01e82c523c224cc3508f6b0c5232b484a85e325b90bae9048015002e004c021803d110e2224079909505d651943c685ef09a614e42258e3513750bae44590d311ee120446d8f6b077a17cc45589d30f0215b2162c5f508e10296175888b05d60b14052888522490b1635f8f6b058a0d740098015002e0bac4449095007a47849c094650b6a24ca3bdc88701e5029686982eb014a1afc7b583b7208a0cbc1df920906de02a41f5888717ee03ca052c0a921a61afc0528f6a8d7f0b141ae8013002a005c2d582eb11124254021803d0b7a16e4a3284711265029605285ab002e00540098999007a26140198cb102b203b41d5d36920890b16162946505d6005c00a8013007a222c44388851112434c0799125212a1fcc2da85bd12663dac9c085a301510c968c18e4a858b20f417580a5110e14e44429086814b0bac2d58015002e004c01e8cb114660c9484a85ad0b6624cc7b580a502b6079c44588870152434c148888515261aec89240a5802a004c00b803d008616ac1758a33064a42542d689330b5e5194238801f0b663dac162836f077a0eac1db83bf0152434c8229209061a1afc3c3877b137603cc10980a48d7f0bac00a8017002628cc19290950b663dac1d590d3076e41141de80a9007a010c2d585ad126616bca328bdd110e0a4454986bb224a23aca3746bb8cde31a2238c78d22ad0c9644482eb802a004c00b82eb003e16ac19292dd11261964079888f224a20e43f98017002a004c46688b51166269c32b8bd711a50c969a98325002a004c00b82eb003e0b142d58043007a32c484a91991e0e16c42df8a331ed61f1c82286bb08e2079c904815b13e60e8c06280eb21a61afc19784d3068e08141098e4b0ada1dc47e880f324f2195a3e3c017002a004c7db918101da189c5498587116211b46cd89ba8d771aec86980a926a642542df8f6b002a005c00985b114663c1c8cc832505d6007c2d5803d19620cbc3e389bb1d6e05540e1842117920fac458912500ce269a35dc0a926a642542df8f6b002a005c00985b114663c1c8cc82eb0b56010c01e86bb074e0e7490490450f8e26ec1098faf09a6112c81b889501e51f1e80e90bf0c4e300a35fc44b08da48d44dd46bba6a642542df8f6b002a005c00983250b5600f4658808702b60db40e183e508410c962d58015002e004c01e8cb106de0c94054837d07120e5451690451ed6225c0ac909501da4c6a192c015002e004c19289ab08e2225c3e390d288e316ac00b8015002600f465890951e0e16fc63f8f6a864b0dbc2d58015002e004c01e8cb1072e0e047b58a2d02b6225c0f38f0685d74d4c2d58015002e004c021803d05d60c9451985c30b8e24cca32878308e611c2192d3530b560c944498bfe864b0bac9a985ab002e0054009804b064a3c1c96e888f0d410c962d58015002e004c021803d064a11c4a3291990ba6225c7b590d323b247ec82280c51b2111c62a184ce864b2a4c07982c50b56005400b80130896514c1928f6b0b7e174c84a946525ba225c3c187910cb248a486989bb241222d412188cd19de1fb432b87b50f7e3b02192ca9301e6378ca29844b152616ac00b801500264864822832523321e0c3c889bb1c6a4822192c5ab002a005c00992dd0cb248a445a858501d623343f687fd17d6195a175d3530b56005400b8013007a32c417594652332171c2e685d325ba224c51989331ed61a2c44b832508e21aec2c280eb1c960b4450946bb8d7e386a192c5810b0e1af435f8e270d76056c1c58323064a35ca238c01708e10bae9a985ab002a005c0098043007a))) (q (q (ReplayFast.packedGroup 6 0x2c6c58188d518de031407c810302a62b325e5c19b0126204c5568a6d144a1ed47258179112639847e68df316ce2c0c5c58b751c2a13ac2aa832f117e44b489584310c6a04c2519c813146621ac2a18b450b76292e4498b66946716ac50f886103b21b84371800d037a389c0cb8153267d285e3bc881310da21cc2a08543142e004c3ef87bf1be628b670a88bc942f09641cf8893092e111c1598c0893ff37cc66b49e783ce17dc4fb49d396ae18c45ba49cd903e207400949cb95d62b3c1218e6a937722b43b08bc118c22f8c4e887d7096e202c45d84f589ea38f24d5c06716b1008655e8ad9166a2d1c0108b5c934f49845cf45938982164a195c2c3065526662df8db6930b17a480e496b8c563692499c5f7009e274a472c7831c15234e03a8fb6914b2cc40338b228caf00dc01c8c6f1479182646682e711a1173e1dc8c54897f16dc35943c98f1632021d8c54f0cde4d321aec3b1054b23e44554177a6d64f5c07688a51c4d03ce04a84168087234c46888b50fe62dc201ec7cd1d4d00ce4e58fe51f9d00560e885cf0d71004e0099125007a26aa009c03d01e605dc90482eb26a6005400b80131332261401982a50726010c7f742dd8ec2502215dc7cb1d450a8632180a98f9238a2052c4bf17c5010e1f58bcc807b007c8928f9b015223941f683ef002e005400989990066010c5168897212a029433b8bc112f225ac46482eb26a605dc9048755007a27ec6f490a505ba195c3768cc505420aec75142dd85d64d4c00b8013002a010c51688e51f3602a400f9125112e42544c2803302ee48243aa803d214a37a41f683ef1332029433b8bc1121615644be89e71266232432c89fb134e1c8c3cf8bd7202a20f415c8e61208a352445e82dd09fa3d943ed40a5807a007c9309124807b005c0098015008628b44728f9b0152007c8928897212a0fb41f782eb26a602944cc8033100e1ff446388cb1782195c4bc803d152618248e6855513761b9444180b7096e2f7201ec087002e004c00a8043145a23941f28cb11f36007c89287fd0cae1fb43f9835d0382291c0bb8e89112e0db4175803d1c9605bc73092b71e464f2431183c903221a7c3d8930102a9239600f88e52249042e02384ae80870bac9a9817724123e6c05483930eaa029400f9125002a005c0098043133226140198cb104860fac11d836519ba21ec43f8881066e01842b688cf0e6219642ca81a9101242545e089250b52242c4a3847b0866042ca3285d70bba28cc499856f21520c1c7dc456d9912201c285873285bb21fc1988333121e29ec49788090e5d007e0338a93003e15545e5401f802e0054009801f13761b940338a9311622734441417b8fde3ef205ac8b71f05007e00a80170026007c51980672489007e0338a93118a05dc90482eb26a6029400b8015002626644c2803317ea05ec16e88f111e6007c4998f0524f22f2c9008dc70aaa30844f981070cb6120c3fb80b485bb02a40bb920905d64d4c5fa80a500ce2a4c4588017002a004c4cc8985006622fc45e86351e0a18dc44788ef212a007c61089f30faa470c3fb9139123d05ee175935300ce2a4c458817724121d5400b8015002626644c2803317ea0e0412182dd02f6007c5e5855513e61fb43fb856d07ca4d141b2887f066a0cdc50b8e3293e7090c1c087550e5e21fc1b1835f034e1bbc39990a51aee040c0828a8312124334841456d85ba2fd4052856100ce2a4c473888f17be196434f90951c4e15546518d2b28ca444480e417b80ce005c0bd42dd82ee48245fa824305d64d4c3aa86570dda508c62687310a1a02940338a931162005c00a80131332261401988bf117a18d431b87cb111e2f8c84a8bc10aaa19c48de417b8fba2054525417793e6449444680f313e644940bd817717e905ee4f98bcb224905de16e89ff1f3602a479f824913e6449400b8015002605dc0338a93014a266401991e3184224ac0bd42dd802a005c0098bcf14660b742b689f3224a019c54982eb26a641141168bff21a622344478cff01e642547b585550206377462f946497ff27cc448912482ef27cc8928f9b01520bac9a98017002a004c0bb42dd93e644947cd80a905d64d4c00b801500260b740bbc37d02ed0b764f9912500ce2a4c16e84a5916222f216ecf9b015227fc175935313e644940338a93116233540098015002e09b44cc89850fae493c3e287cd17c6195c4b9888d094a03cc372841f062209d416e872e979f27cc8928067152618c44f9912500ce300a4ffc9f3224a27fc5e5c88f212927fe7cd80a913e644945fa83e707d23e6c05482eb26a627cc8928bf506fa02940338a93002a005c0098999006622340798c211256004c00a801713e644940338a9302f641144588999130a22fc45e86370c6a1efc48f90b10fb20d74618856c82f722c44cc8985117e05ec45e86370c6a0d0c160891e93e73e6c054826d014a005c00a8013133226140198cb1010e27cc4568bcb0cae23941f283ef07da0fac516836d06de0e9c1cd8897112a3dac822909501e622fc7519011223a13f44958bc112e225e45eb883d17ba26a40318bce935326a427e891f0c8e0b044ff4bdd8aaa19bc0bf85970876137a5ebc0f3118a005c00a8013003e20e46b287f317ae30e2472c2eb26a63e6c0548015002e004c4cc8985006623945e8c3891fdd) (ReplayFast.packedGroup 6 0x502c8898c0a8f631ec41e98dd587ca51fa2d0cdc11d1605bc3f080750c463ddc3d883d3032a06fc60d85a10d3d37069918e8a9b7b15342d88c589b6f190c687892b1b5a253c4d481d49b6717c47054db188d23cb2648c8811487170c2b846cd8b1a1a9c32d86cd252d0f7e1c089f31d0237f4083887d10fe456c8098edb125d0d26442888707be0a445b88b5306922d045c78c9107622e721efc88b162e0f7c57f8f9b165a290c5b88d9780ce2e745528a65143a4da2521ca431b2b22145ce4c9191122d8a555c5550169290e7cd888b165a2c5c1f58889179d27be1688c34920703ac32685848a8f22241de81e72702290c2a348d39162384c366c06716e10f7e1a4815d0be633fc1148a331c95057607683b700aa0574975834e86933614366890316e2019c44382911922384c29c8b8707be2bfc5c786e50ac22e742fd8aa5143a0cbc441877b15ca2e8c3c9888916fa2d8c73e8559225a234c1a48d5112450d2657f81271276036c1a448d3840a4134555477b865e1b941b9874b0ef50f7e1ef88d292071b341de8887171e222c58b8903065e22145ce88b513de38bc4448b8716c61b942aa888293df1b3447c8b7d0c5622146ec8b9c920727bc366cd850d9a2dc41a8888711122d8c4428b9d0cde4fba366cd951d6a2cb44438aa514ca28740338291173a240c8c086cc9b2b22145728887171e222c58b8243165a3a0c79f8e6115fd361e1bc8fee8b1703ac2c5407d80fa01fc4054d8591162c5a6bcc0750b02161441a9222835f03b40d74d739af22de26a7cd4f0f1e1b242f588f511561b241df83b51ae535e67fd8b809ae7282c93286491ad935c61da85f301da48647c9834e9adb415c9114d69a1423964288804f2835353e78b8d1d1179352e4e68740998b331455a8aeb070e2c126a2caed07d62c0a543cb0f150e2c2a00dc01b0c4a4c1c8ba4171a0ae4ada00dc01b012605c2692cb3117022ba47be8b449a3b3cd403392889a23104c00949118e462bb458190091221334e6698acc9a171f548bf4cdf905620b40094cc5a6964be45764c93a74e2bca401cab108b6200a647c87d0aaa2cdc56d8b0d274e2db2641cb0b0aaa2c3263fcb670aaa2dd2010c02115e531ce0498091107531a65718ad525762b6262fc0c3011504668058af8807f046401f4c5596be19bc5b64c4fa2022daa623cae30f8a2b7a621cf9b1ec130e60f385f70dc530ce378888303f21cc2613caf31ec61994604c067160503a6074903e980706fc34f44b5896a11ba348c68f0d2130063ee8f888d231a440094bff874e45c25fdc5eb11ea51aa5fac92b17df25c46a3441996ea16e420c40dd827a04fc05680dc97c3205c40c801297af1d143fa90fb108d02968d688a101492f3e8f28b6281e7024c07944539216114c5f14bcd8f22164a5e5c5970b36196c7894bb9881647da519c0eb03321612516d207166100ce18687691c7a1efc0194a1796822cec8938b3c93ff104c2088012802b2e045988b9d0a6a0052430c5eb1c96161480c885f81ca022a42ec32f296120c68688bfb01151b4e75892b68b8b507c3ee94cd03821ed43db80131c9651ec5fd81971b0d14be47d8d688a3b1bbc7d04497891e119c26643dd959216fc5b142a7a2122d9456585bd16850a1e94e871a850b03bc141c64f0b09080610085c484e745645658b550b922d0a0b4c1bd1b19029e3188b58811b0ffc009408b81160232047d1e51e26166a046c08f011a004a006cf9b014e003444a8b1b04da2cc40b487bf17021f745c58b9f06fa287c0bc883d155a28947308b03065e230c0188eb90c7e2f820b4c0a7143e1efc0068813112a2c6c5cf8b3106fa05a43bc828510e609cc6b582831cc20964143427397023a9c5ba816f04e50a160538a1f0f7e00345c0889516362e7c598837d1d4e2dd40b7831d050609ce13988c28507204c50f87bf0f620a0c27384e902de004c461841f0c4e0f9430f8c0f17721a5c5f7428397023a9c5ba40a790261de40b4886d0646392c44a8b1b173e4834598837d063a0bfc435800d170220f45568a6d0f6e1ed42888d6b0026224c0b3904107ba06540cc8425160623540e8851d159a2d5c2f880a70b0651eca2942699af21c1a0b4c00d1f362402020c1690c4500365cf800d0ef2204c4498b6700821b3c36286d310ba15042a187b70f6a2d142dd82690a5e187c0b78013054e392a134cb7528a641a42c08b57019a18c49014041973e00340208779102621bc3df87df050a0a0c1348a2c850700345cf804110261de443788fb1662225458d837d11260a0c0098259073e0acc41884471cc2125c143cb030b260cbc74c42838fbe1efc14293bd1459010647d885f0646392c191889516362cc41be88130082024c0b387b5050608e47308df316062dd470a9453065e3cfc1f28f23117e48743188b56850727fc1cf4041863a004c7798e1516ea225420b8813181e1ed466b84e5073e0104141816b1cc23f3479192b71c6207669078b56801b1de44098a17064e0c8c18e8e4b001a004c2a0886b0f7e0a140ec86df0d0628b20ecc1e321b1003650b8323102600341cf89ff0f6a1efc0ec82858c4e4d0c70a88ba83b34fd4516400d912a285c193831d06461de412a828505060a1c5cf8b1b16620df411c8a3317961efc50f886103b20f745e688c316ce189c00686de979b)) (q (ReplayFast.packedGroup 6 0x475428988971b96108212ecff51f36501c4f28fb11c0a4a247998ef1094240fc12e8e5b1ec63c7405b858d20623f9402b88bf0c6e190487288970b4902de70292891e663bdc250903f13ca3ec412e8f9b280e3fd472d893520623ebc2dd8481219e220c80894451866426c95e87a11cf237747698bc1016e25e448584e1089e1102702cef7094240fc4f28fb104ba3e6ca038ff51cb640c478b80671e6a26f48218fd111de223c7d785bb0902220ca228c191846426c6ee8ca31c0a1fb471980b70ce2239c7f2863d07ca072c1ca8420a13f3cd4615509b8e620b943964ef7a1363bda78dc3ef25a53bc64048ef09def21e4250903f13ca3ec412e8f9b280e3fd472d89351e2e20f47d785bb090215542ab8559137a019ca228f1d18321cc479982e520063d8c73c87d91e3629ec49784af123622fc02483951ded426e44b909b111e3cca84dcf9b280e27947d884a1207e09747a4837d110221e47fa8e5b20624bf47b18cc1237e468c66a924f296927964f288891f5d42662e4856e84bf097c93249e589423e6c4458f4913ca26f40338f3325fa3e6ca0380671e6640fc1488d1d026623447e8865924ca1924850861a93cb222c7a48ff5090240fc72d89e51bfa311a4f2c9e51fa215544458f491fea120478b82f91cee3e624f2cff50902402c332865b13c9425e73e8fe4a12b038c0ac4e058cb23fd4033868b137a38147d74da191f60c9c6d050918f964dbc28991290f413f1e81f8e5b1fea3c7449a90311fca3f1c9168b84a10f05e4725507f9c4e43726d0c5431b413fd681f8ff4a0cb389c0a6503fa07e221c7d8503fa07e2234799503f9f36501c44a8f4906fa22b497e8cd5207d414e1888422a07f3e6ca0388951e924bf4785837d24e622547cd9407115a4bf462290311fca39e481f504d9e66410e0338f35185626f281fc8931f5d40e673e8fd0990f060c64350318fae1f245c2500b8b6a3b427ffd00f1f793ff62068012935f07740ad40a3939a028c3a0425d935e09727fdc6970d26004a7facb830f8a2e327f9c89b11163ec47f988851e653fce5c18fb11fe60a444de8fbd1e2e3fd48f08fb9076222245ae4ff5a55a4bf47854ff39e2e221c44588851e663fcc79392da9fe722247d78887110a400c7998d011fa13fc64458f488deb0cd437a4fd19fa22dda7f2cfe5170a1f64a5a4fe58f961f14a594f3b88963cea7e8c7c516f53f2e2fb90529f8f1f143ec8aa117ca2e327dfc6791fe93ebe5b087c516b93e867d08c471f5e3e727decb510f8a2d327dccb3f0f8a2cea7d7c373071a3e9e7a4888b1f613e868248c471f4e3e845934fa7988e1f145958fa1870a39847ced4ab15f13e6656387c515853e2634888e69efb1ddc29f886a9ef70c8c6d049a58d621acc27b89a4907f1fd441f943121353de6644880723dd3bdea2a8ef69eef1dfc0254ca988b61d7c2e3887d0e1632a41098215041a3ecc48b891f09fa13dc2bb84b301aa01227b5c77300953da61bb832f237d3d8e4038c289ebf0cbc1bb8ed59daa22fa7a8c3eb17a13d3e33a83ef11a1173e0f388fb0b9d1bf637e9192874b069c46842a5874a0a9279cc71b050e08bc1138de49e5b19aca454f2b8f0e32020e9c5f303a53c9e2f5800f23c201542a34f1b867219948598e7912551ca643f872906c53c3e10682df22552f1e3f98bc68efb1df443c8ed89e0f191406985709e0b190c99e84fb1c513bfe45082a1123e323482888ce9def461c5f24bef83062fba5f2c4b728aa2f923e8c7d1042a44dc5e94e7987de39e2779c7fb1de30fb44674eeb8cd647543594ec98666033c1a342df90f221f444082de88a73ffc3848707041a114a75ece8b050d3ade2eb8e0a82cb11842ba403f807e059462f4eb58bda161480c80e28f570a143d54bb3820e2eca310c5b10c4123de2dd88f69a4f4c54693449b80ce126a0fed1e103f91f0646293ee8007000c3e04ea990fe456a6f3c58d1bcd3a962dc86b697af1b945eb46bf85f21afa74fc72325e510660998418875b173463341758b720eb2035c06700d5039e033923a8117039c045416b82d6022a0b2c1650115047608e808a81bf037c04540e381c6022a070c0e1011504960ba808a817f02fc04540ab8156022a00cc01902493a6656d863115ad3a4649e8b229d1f172c8604e818c525122317c54f0c5e13cc2b74e6f81d6193c2368582977b013c5de4e5f820e34ba72ec8b1169139364448e8b1c9a394632785eb1405393606187dd110a39345be8b6916f22d6c3e38b809c9b1f7406188850f7e3a9c5b88b7516da0f1c5ac44c98f121322564c349159139167cd8b229c830dcc5fb4e379c2a233a71acd4515d538760568c6e83b307645ba4e1b910a030c70a91969c27031407c81589bdf059ca054de7a76e4e942cc8ca302062ae26f2c64f10c137063378b0b07d62c826dfd24d169d2f3e44487e1979e2dc22d0cbaf170105b60b6808a8247140439940e58a9a16c42cb40c39d16398406186c90b4236fc50580e51e71030e6e086591cc23a2c0b780670fc2379434093430d0e1a0c00982b30c4613a43d78a47177206540518def173e2c0c5b38b1b1c26022c06180f9024634bc6f38b569c274b8c6ffc205239137be6e08de51d1605bc3f093430c4619643d84de78bda439a6f2c0670b421efc6f1c8bd1d46230c5d78be69bb3) (ReplayFast.packedGroup 6 0x23d43c68889110e07a42fa88ab0a8622142338f7b058a052c0a88a0b20b61b84161838b812a024435242c3a21a145c275838b1076214416187ba9ef7455404a8521221907a62a188f50f1a17d40288887111207a26a6cb471a9a2d627a6c6c91c293d262258893250d3c767658b6e99932e746648b809787040407e8bc29e2f0d745814efb9312118277bc8871df536564438d949b9718ac5914d959b2a3bdc77d8dca9def22149294d959df636526e5c8851725361e5948a5d153a285458993f11b0d005600a8b449b2f204c3db4d858dee226c7a18747001a2e4a128c09504a24b8a6bdd0ad226d20161f68805119d35161f7924a9a673d3c4959051220533e65968d971b09306e1a7822f183523ae32d8665114917160338b30880f22d43fc9102860312042de8f4c8477120458e4129911e2bca07dcacf1b962c0411d8afb0eaa2bac1218ab315da528453c89f1147203ec57a8067160638d46bd88ad1f2224442b68ef11b6a335467c83650fda018407f86591376171457c40fb95da2c041218a7913e203ec57985bf020615542cd8c3711d503ee4588aed160203ec32c8d3300c22c0a07dcb011a8a03fc07d80f911622bb43aa824314f227c451c840719aa0d7c43f83350e62358423b850d0b5216ac0948af10baa2bdc4478c3f160504a667c86312416400409483009a8b090c1b28407911e351211dcab31b962c0411d8aeb080e3b5a699c6590d162bdc3158d32880f16fc08191cd111a2c0a11dcdcb15d62bb4a508acf15ea3b5c5758ab302062c042df8067160635ec3f68aed1c6a29e44f88a39153608ec1b2887b11020cdc11c82e518b239ec2cd8bc108ee242c3a0847915de101c7ca8afe9daf224c5794dcb910e372a702c8b51221372e5678aeb15f6090c5598aed294222144448e3523722bca6bdc8c51c6a3c2a488c8c51221324e6498b0515a22c4c58a92e702f5324ea6093f107d651cca0c4c4797162e4c066921a92232bec4888aea97eb1fdca214bef961a18c458449e585f64d3a4decaeb15de324c567493591ea17ac45548e99a022c3a35fcd1d088322f412ec25d016f3ec47f8825d1f6226f42208f33207e23a47cc8ff30f8a2a8453080b71f723e6ca0389351e2e0d441f58d87188e222435f49bd9f36501c2208f33207e09747d88291137a27941f5888923ca3eba4f2c25d1f4d23a612e8fb1111209747d88f17110a279447a8fd11f36501c79988e91f5d279612e8fb11e2e02dc7dc88851e66049c7cd9407207e1efc44488751f5e3f44474c88b02663d2243ac78d0a8617d443a88ab0c6735ec0f4444184ba22147d8425d84ba3ccc03389bd1ffe18cc12e8f33088216fc5fa44418c66110412e8f3300ce26f405b8fb91fea40c478b89e51fa2150c47785e917de189c36c88e90d223ebc16b8c211fca30de2aa867102021662319c25d1e66019c4de80b71f723e648078fbd0be23e6ca0386331f42097479980671e6a02dc7dc8f170f7e30dc7e8854311de22fc31386d90dc61a440e188231b9610925f7c25d1e66019c5f74dcb85fe21c261bc25d20992fd64478fae8c6709747998067137a18cc84f8fd097df3cd445f49e584ba3ccc03389bd0c563e6ca038d330cc209747998067137a18ac2208f9b280e02dc49a90311e2e20f41ca81d11a6619747f280790d7236b486546339e2e02dc7dc879104ba3ccc03389bd1e6a1efc2a188ef1cca3dec348907f241e3ef2220c25d1e66019c4de8f35143506be1d981ae84bb3e6ca03889b016e3ee47fa903f1cb63c5c456825d0e86012c3c88f79137a311c7a78a1b1f8d097605b8fb91e2e18cc7e88543115a3e6ca038ff5207e396c3df825d188e3e845f684411ef23f1c1f791d51e16108c3f69216888340fc12e8bed1f4202dc7dc8f170c663f442a188ad1f36501c7fa8e5b0f7e228445f8fbd0c4e18dc0c185e9137a109417f886f0fda2334396865908ee186c9be84cc84bb18cc7e88f9b280e09741ca84411f3118ce7fa8f9b280e22b477890311966425c270c3ef1dad09767fa8f9b280e22b4778903f1cb624d481884e10e8e2e1454c92ad0f96144c9b783ef04ba247c7f2912912c207ee28381fb18b9097605b8fb91e2e3e6ca039031126a3fd42708747170a1f2c52c8a99115a3bc49b7942f1fa2150c32c88a1117e3ef431386370bd21b6c4de8c3704ba3b32270c26d1fea3e6ca0388ad1de240fc72d90311e2e20f478e8f790c660fbc2708fe51f32018c02b81cb17e918ce7fa8f9b280e22b4778893520623c5c41e8fe319aa493c5f18fe512e6475482944e189c209b43198f9d1f36501c456903f1cb63fd47bc8ef1016e3ee48188f1725fa0fbc07090391fc918ce7cd9407115a40fc72d8ff51ef23c74778893520623c5c41e88bf20662f441f78fe51256018c5f744e19f36501c7fa83a71e924bf46609178891b12342394441816e3ee47cd94071e2e0dbc1be83891e923e74070c04f0c66150c2fb8eef09ae110c070810f02b10f36198821884bb02dc7dc8f170a862e1402784d708ce097422083a7079a03ac0718e4b04a60c8c55344419f363e7454c8a59280e24d49b48f48879b3c5c05b8fb91dde013c2a188c51f363fd481f892d03c6144c72592fd1f1e2ed4290883a84bb03b41d983cd20b502de05b8e0525123ccc4f28fb11f36501c7fa825d07de)))) (q (q (q (ReplayFast.packedGroup 6 0x3c92172c459173d03365cf8b810b5617442e19041159a2d5c0668b8b05ca112c22cc759179221dc38342e5a3b22c0c9df8bc910f60d1406291eb11850336236901d23f6476431380c516064efc7318344806700545ce87cd17161efc5a28b31173e00cc2d080cd186a0814681933283431dc402540cd8b4220ea019c7cd17161efc6fc8c810096324a00acb31173e2e740668b8b002a1efc3e987d5261a177c58184590faa1f0c3e987bf170217343b2853516622ab45128a6d040a08b41178ae907260c34516803304f61fb41728acd047219844ea85a11afa1ae441f81a10a1e1222330c7d50f861f4c5c085cd155a28945368b751e8a35f441f86610cba12224eac0ed09421ed403a84e70b1247b497f844b0e222d9c255874109022e4a2efcb9f170212845568a2507121164102834b068609947728d03018a0ccc58d89230c4e168431d893b01b6161444b81270c05116661a8c92802b03345c58b9f17022e747538b75002a2c0c9df8ecb117a39d45cc820504d3030c61a4015819a2e2c5cf8b81173a1d942508d251d4e2dd47b589d5019a2e2c5cf8b810b9a2e743b284a11a4a08b47538b751ed633d417f8b31155a28945368053159a0a6414f81d1002a08e41cd85df0c8218fc58d925f09e206a40d58d9c819b2e7c5c085cd173a1d942508b310dee00f43e68b7519ea332469291f5061609a422580cd089e11646a6887710f221ec9878dc11b324a226e0c30b0f9a47d429a85cd0eca2ab45128a6d0712230c1a2820d0c4e1904062891f1246160c484891b223a02b456680490bb612c45b3850d0b32199c2784d99840a12845988b81155a28945818cff159a074400a85df0c4e190432c939b03de20c26a6cbc9173909a63e6876504d1349e3308e80886b1f346c741a59226248c4a6890f086a0692649ce151e8a22fa020c199032a01042748c5e98ff1924a5c4c67803a1eea627c7c92121311e168901690b708841158e4b02da4f3a1a6cb21069a216a61ec8cd08d2233a5fdcc4f224e3152560c5f506b9288e5648b5316e20bd45b142a59f36222c73087870d92288c70d82a4944738540ae8ef7110e324c74188ce941f370c5b044699b82263a152c71b0e32294c23487ba82bb283c0ae82a50a721da62d08768941f39845818f9b1662222c3bd48e197723ff23bdcb8b15d2084c1328b1a8ed33d3445f4419807a2dd20e9cacd16ce2c6c5988419170105764438ae9168a0574566888911c10576574888b1636283c0ae8b030ed2074c1098ac104ca2cc20e9c2a5141e1da42f98b8b0f02074c68e919708e31c6c38c846b117e189c7a2922312060f3c09241d3941e1da45c5878103a62cc44458b1b02ba2c0c2388c008ed30a944458b1b141e05745818ae906e617cc4448b81168a2d9c2da8b9d0daa1da429a8f9b110e2e4c12184810ef62e2c70d8a231d8a1c82511cae916620c343b4820504f5283e4448b45054a281e5c0888716ce2e4c148802d16e9238e0768c1a8bbf2e046338b9c898f07441c8813c854b2ba41528b450bbe221c5c988e3111605745668889098d238e1528b4515d21b2c5ce85df110e2e4c3ab8b0317f61e044448b670902222c6cc45df910e177c5ab86cb173a23d4152829116ea18c44718b031112281c5c5878128d5281e6938b5691c722243658b9d11ea222c1528b4515d22e4c3ab8b67098e1204566936b0f0236622efc2a5168a2ba42ef85f9159a221c470cb931116131a41dce15117d208607185848d97222c1528b4510762e2c4108887172622245b38481107a1b5470d8ae90ed201545568a2514da2c6c12184c7159a05746fe86ef0de2238459886cb07ca0fa41f388e30e662f043f6890b0f6a1edc60780ab055a111450749119bca392a470c5eb0a8d131e58d8b67098e2442410c889111627041528b4511c22b34410891196ce451c58d48e1854a01542fc88891116221c2a38b4516ce2e4c2408b1b15d21da45568a2514da2cc46fe887f06f2090c7548bf707d20f9c470892e90771bdc41d8887054a2d145748769107a311c932888918fe4a64152888b02ba505241dc44b0f9a221c6578b9290731bdc5a282b314461fb44148cfb17250a964438b9310720a9447a883b26650a96152933290a30ad450342a5854a1e3441c8887172620ee5748b9d04222e2a152c887172617d40f4835d1dda0a9441d8b02907317d43c3883928de3c5c0f44839910e23d441c86d490772b3458d8ae90e4620ec3c688f517f651bc5ab91d7171520ee19d86d5253220e670d878719020a4470a81d88f771edc7c687ba8fc3221470a434d8cde2c8a0f4c5f51116221c455814b110a07a41488539141652ec0be8f0d115a0d341e0891106922f2454c8a5914224da2275cf41107107a62fa88ab110a07a40bece6102f907a60a588851112222c0f48e830fc107a6444888b110e07a43f982c396da4fc48f28b5e83d3221470a888b03d2263c46741e9910a052c444888703d214e44fd812e83d327ec6a641518bea221c444922082970b0c0a581e90bea1e3447a88ab0a8613ac8a986d902a207740f18f57058a004c2218c3d17aa11ca275c14b110e0a445d842c399ca23d42a185f50f1a22ac0f4914b02a21b8428f86e302962214443888905221a940df81b91e45052e0f485f50f1a23d445585430586161c0a5914a8587) (ReplayFast.packedGroup 6 0x1db43b88aa9150a22544498a7d151a0e042dd8aa5013e026c0508fed096608142258e870e410c3e8af830e83fb36143ac8b9c83db043c62f41d9a19250020e9c22f0e35068627482b119864d0a0bec0c3034232020bac8bf0c6e18d4493415d83a605740be817517462cc40ec888b16360dc419d85f503da385487380c511a907b60be815d03fa13246a68b8a83b305f40ba85f516061eac0ba815d02fa1e4c2fa8b03076a22ac47a8e5317162e743e68b570d923d3491b8b7482fb05f40e9cf4d0d9207620bec17502ba074c0fe8b9d03da1f840be889d04d20bae5e48b8a84d31c6c110822b122105f60ba81fd0daa07b45ce85eb168a0574444888702fa2d9c5c988ab0e9e1e245c586e518321fb43da87b7214216041638e2683fb05d42f5815d11ea12620f6c88703da1bdc3ad81ed17261b943df81750e0e112c70b924283db2e2c0f68e1b0da907b60ae878903fa05d20e9c17502ba074c5c5878903da030c36a81fd82fa24d20f6c15d02ea192461a8221045621820e9c17524ca19240ae86f71a9e42849de905d27ba0bac41c8b6682eb221c3b481750daa2e745c0815d172622245b381d317161e2472684c90e322d14225874f1c01074e0ba8b9d170210640ba8b9d0f9a2e4c3a286e50ed207b41348e3b0b0105d63b4815d03da1e3c0ba92891732074c443888917262d9c44581fd168a12041ba82690b02112c74f88bd17161efc238437596ce2e045ba8f5d20150c0690c8d710601074e0ba81ed06ea074c1ed8d7886eb07b40ba8c9304d216046b6858482eb05d464943019466194a0e9c15d03da003c444888b03a505d60f682690b0a2e040ba8acd1206287c15891f31e52038c1d582b502e64ba41e9417584d2222c58d81ed0b0a03140ae800f16622e04444817516cd07b644381ed0be63984581888b060107b60f6933286032e4c5668b1b0b562e045128aad0ac217bc2ec8b450902040c1ba8c6f1cee11e41808d5711b907b60f68889140e2d120f6c5ef0bc617ec2d081ec91c32f543f193c090b71444a2948118ba63f3a001c027124e270c48f82071f66033c441800320350536324814c823b047462f46fb969a18c45b546a98dca2d72292c4430a4919863c2920c8abf146ca298720816703142b0921d0166112c236858501b62cdc2d581270c0616342af8009144e086232ec2c121fe174224cc78f093222aa141c5eb0f020a0c50946178f9a2132309c7792419174637d90f68a5b11b42f4858688cb10dc7f4437b80e61952134c06704d202143138b8b1b8a2e72134c6c9110e1934134888b00ea1924033815d0bde003c5988b810f1e2c6c4448b6703fa2b34081837b03a20f6c581842107ca452482b858708ce049410e93c5047231ba134c067010a2e2c5c986e500ea189c5a288890e922d9c7218b9903821fb460c4085810a222c0338b9f010a189c13480331b1221e494494cd283e449420681730516502c32c861325263fec073879516ae2d9c943857101ca112c06284770892317a134c067010a4d540b1c64b2686460c156861709ce23841e940858cba0214033804b0a5a0572042c08500ce19740b1846505221b54134807488cb019c3138033268608ac2e88c3482c7019c313815d00664d0c2e889ee810b019c32e862702c62e7c2328b031d664d0c03a8b8116ae174438c844b0109058e033815d02c60a42232cf9b00ce0cec41e865d08ca189c3028a8b0cc22d5c1488b9f0d522e043258067163637fc509466180ce2c6c32681631426057410291c9173d197603384650c4e18145458f9b110e2e7c32e8b81002a20f433086a916ae2f1445f46a996062cc453688d50b862a3a32ec06716363e6c4438b9f1662119437b8627144a29b43028a8b2686192432e82b916ae2c0c3548ae910222d144498a3716ce112c99e4811865e171c45f8345239221e406b820708ae37ec226944c8d53019c3248b57110e2e7c9a186270ee6019c798844b267a292a0b1c0750c9a058a330c0670cba189c019876d1d6601d42e88f490e31174603385d08cbb189c0339343045e174461a45df81a2004a2e8c7bf01864a2445d4269845609a2296c7890095119670b80671cc22c0c2968c35045601d43648b9f1ed6119438c452d82ba2ba41c68b9e88cb1c4444d806706760e349828ae908ca2d5c03a864d0c9208ac509803288cb112c3138067112e4cf45b344598a5a197435842e59e22392a0bdc85b1869033682e869f0c3500ce7cd8015973a2cc400a8b45006603341728b8b08ca05ec23685a116ae22ec43c856e82f72e2c5cf8b811d4e2dd40d085d11606116431385a1211616249f4926716ce031456681750e3e3af458d8895045a2e645c9817b15d117461c485d088cb2e7c225846516064efc2e8c8c3117a378c31391ce88cb2d145c58b8108963a9c5ba81a1155a289422c85a10c76190431f926708ca263475e8069251242c222ccea711762dd494481a101861c62172cb9d002a2d1401980cd173e0b94461844b16622d145c08aad144a29b431385a10c76190431f845916064efc21a8bc90fa221e443d8923068a246c49d898b018a013422f8583000e175c06d8b6703a23c0c7398425207613c222cc63f0c8218ec313844b0eb22d145568a2527d22b348458589072a07445b380c5102204fc491891b1316013422f8e3d0d52)) (q (ReplayFast.packedGroup 6 0x5342d08a8c829b0dac540837d02990dae8248a7906ee29f40e38a9511222ab41b5866520ed0dae0e38a95209229e41bb8a7d1ee208a62db9076838f071c53e837706fa12620e3c1c714e20e3c1ca8498838f071c1b7809f14ea08a453c83891502079c1d58aa50732436c3f6836b155a23cc20283a11f110dae3f9836a87570dbc0e3822914f20e24540809f14ea0fec2e742dd8f163a4a114c09f14ea225c08b822905ba2a64749809f14ea1d0c3b98c048453027c53a81170452031444b8a8d1512153403d807900ee016c02b8059075615cc22584190f221dfc5528a7321b61fcc259c8911559106602c805b00ee01e403d8057013e29d420c94b301c217ec55244198f1608b4790871c8757027c53a874301c22a941ccc74d06d7225454e4229813e29d403d807900ee016c02b805912ea52cc16e822926750b765448a850ebe116c8824229845233cc725411781da045a0e3c09f14ea3e6c540839506fa0e245388a7d14f2225c54685b107562a2408bccff0452416a04fc2dd155212cca16811714e201dc03c805900f6015c02d81c714e6027c04d82dd15521d5413f824314fa3fb410284c9151a16fc30b80c506d60e641a7436b883201dc03c805900f6015c02d81c714e60b745548755151a027c04d827f0ca61cac08b8a710b7e3b4c5488617180a1ff4550826d14f20dac06a817d1511132603b807900b201ec02b805b038e29cc04f809b05ba2aa43aa827f0486053644b8a7c822f01dc03c805900f6015c02d81c714e6027c04d82dd15521d5413f824314fa41dc20c82dd1552132403b807900b201ec02b805b038e29cc3aa88ad022e234432c809d013e108c540858d0cde1994548814d1529045e03b807900b201ec02b805b038e29cc04f809b05ba2aa43aa8419099209fc329872b048629f411c83e5119640cc08b8a81151a0e8c072836d151203e42cf859d1cfe15542db8a8515222a542a1864911f630e2329c07700f2016403d805700b6071c53982dd15521d5420c84c9115a233432c86530b1a34043378a9515221b2453890331502053647d814d26724c6460246c980ee01e402c807b00ae016c0e38a7305ba2aa43aa84190992194c6f488ad119a027c04d827f047a20f4514809d13c216fc30b813d015a1654484872d0f4226fc37287db1179194e03b807900b201ec02b805b038e29cc16e8aa90eaa027c04d827f048641dc53e4117822e50b2264c41900ee01e402c807b00ae016c0e38a7305ba2aa43aa8aa509271fcc86d4419955a0b74554849307021062249caad00ee01e402c807b00ae016c0e38a7305ba2aa43aa809f013609fc1218419912229f216ec2dd154a01dc03c805900f6015c02d81c714e61d4404f80a110961fcc1bac88515590b7616e8a8100ee01e402c807b00ae016c0e38a7306ea29e420c8493150a1d5c4448c04892701dc03c805900f6015c02d81c714e64784444888b14e24abc5468a7d08e3040c3f4441994f201dc03c805900f6015c02d81c714e6222c53e8373048610648f0888914e22194546441991162a1420c8a7d00ee01e402c807b00ae016c0e38a7311b616bc2da8a7115123c9c54a437585ba2a04136888b09262a1402a83750b5611c44448547151a16f4538437585ba2a042498a8500ee01e402c807b00ae016c0e38a730eae0dd2249c09d01421e3456091e11112221454a8a71151a2ab43328ea486eb2224a2242dda0660de4a4f427988ce16020e3c05900b601dc03c807b00ae071ca59888715521d8416e820506ea348ca5a41c78bc6071c542876b05ba08142598fec838f0b74102805900f6016c03c805700ee0dd4a5a809f0136124c26488871552223444a8893155a29f454688b3070209e411c894b0fda273446688cf13f619641f281c71521168633286b68993178c5528771112a29f41c084c88927016403d805b00f2015c03b8375296a09b404f80a10ca62a9424986c915521d9c2d0884a8d93221415244938ca6124c546805900f6016c03c805700ee0dd4a5a8aa5111a467c5568cb71529194e2498a8d091e124423b877105ba0dd42768887111a1cec5548aad0ca603945448db3233e31f49d046538cb219bc3328a91152a186c2a193430596098a16ec05900f6016c03c805700ee0dd4a5a8e6114f2221c55482dd1532016403d805b00f2015c03b8375296a221c5548653154a3f343df837500b201ec02d807900ae01dc65394b48ca7027c05087670f8621322d0c7f10b41185e04d809d072e04fa2fdc09f0142185a264c09f01421d9c26482051d0e1c6a2d0c88d15590dd67308a790ca62a9402c805b00ee01e403d805706ea52cc10985a086eb194c55285fb06ea027c05088870e362aa43df87671099194e2fd8a7900f601e403b805b00ae01647e994b30426221c44a8aa9239229f22fdc26d291a09b4529820514f2176455285a18b42178e4438aa88bb31f746cb45a1871a13263b38fec89670e4c1c684999502412453c4471952a16d420cc88915190eae2df85b108310dd602c805b00ee01e403d805706ea52cc3a1809f0142221c44a873711262aa453e8a8d07562a143bb86171549106654480ed14e10eae1c0805900b601dc03c807b00ae52cc136809b014216ec1b584b30896116c54483ab0b12385c0cc943c8757027406280ed012e29c21bac7430ede) (ReplayFast.packedGroup 6 0x47840f445a191160dec583878d110e0a445848b0d0c62222c4448b0b110a0574586866f20ea27ec9b787ed162a525c1df844b1cda2c3a259c057006a22b4808866f13f64dbc3048f4f18c2267483786e50cde18c44568725090650cc26f860686f7222c4448b0b110a05744438291161a19bc5848a3f20e90aa63ab8c188113222c4448b0b0fda22140ae88e90bd6161480c92b7017e20d415482251e824a3a01bc8f50f020f042568889110a022428b86a5006d022636881931f0a392a01bc8f50f021b8442787190e3600dc1bd808908dd12b62fc8055111222140ee84ad096616822dcc64900d51686442815d11ea362c36e459f9b0e2b82264caed183a2b4a259c8990bf201542a381dd037e06f40dc92b702a912b60ee88f50bf20edc9b5815b10aa06f437044999f2e3e9456f41ff83fe319a249c057006a16ec24083de8657389c8b042e985d20caa215cad90ece2d8a20cc8ad14d50eae2a7862914850e8631886b4827706fc352403b8d121a34009403983ce3f2a01bc2d11c4d00d620c803714d200d451e837d1cc204ea01ac035112a297201bc035110e297201ac0350742412451c4035807629a45208035149a00e401b83ab147a36741f5888f14d90e8601d8a69006a29342158377074110ae01a8a4d112e195a1d5c035112e29321d0c897147900ee01a8889149900d601a842b110a29b201ac42b14da0eac01a8a510aaa00dc01d8a690e9a1d4c3a38a65148a296424983a10fc6433c2cf92010b62196452a907f1491124e01d88ef240229521d0c3ab0e8e29643a98a450742124c6408a48892716342d88a2a885700d45288555006e00ec337859e87f722ac3198872877f23d470d949710d6150452743ab806a29442aa803700760efc53483ab0b3d0efe2c6891d14920efc2dd8a450b560e8401c803b18f2382c52c43bf877e00d601b803b00ce29b401a8a6907f629542db86650b3910667cd8a4087f700d453480370076106452283fb209e292220cc039006e00ec3a9873110fa37721fdc03514d200e401d90bf1cd6296201ac06714da0e84391803900760a441fd85eb0c9200d453287f30e661d143a78a59203a291201ac2910c9224d41b7888b006a4f5c09dc657147100d6148893506de282c062858d006a00dc5188405148a16f409d440591ea0a443248a0b0bd6150c8a988df031e03dc7d143fb80ce29b452a86650e460a4401b803b0b3e167443c85b50b722914518888b147a0fec8f08a650a72449c52c43fb94da018452043a1807200ec3a183a108090eae337888502b90e861d08a690e861e043c38a6507f60eac52a43fb874229a43c08a650f121d0c01c803b110a4f9436543ab948a16d47b943a18e8600e401d840507f616fc51885b1149216ec52285ab0f061e2c23683a10755101663c8a5887f71c8c44d804b077f29442aa90ce87571c8c44d804b14a2155401b83ab0f16377452243ab94ca1c8c44d804b14a215543a1879d08da433c2d585b70b7e29545188e6f0e4200ec7458d8314c10e863a1820507422eec51c43a1946a00e401a838d04f90dd619a937686bb17a471385850dc6392c0758dde86b32c242d88b0a8603015c69781051b7a2344304835921d10a7e0b68c5e846b4c6459a85c7168d076e43b88b10e5a2db20b3cb5d15863344588414d90ee1cba050cc2715ed027e3a187191749027615681671c95026e0ed8d5313ed01ee215829d053e095411a40799cc22bd203bc6431ecd016e081836306ca22040d58d2a80b3015c011909d0099015e02c805700b601dc03c807b013e29d404e8aa9074229cc1ae8a9115160a440a685eb01362a143c990bf077e0eaa04dc35d1522027455483a105220534932844b06020fec546807700f2016403d805700b629cc04d80a1090216f4256414d86020fec5468a95029a16e49d0435d91620d746158a9486bb01dc03c805900f6015c02d83a114e60fec546809d15522214556866f06ba17ac2fa8a89147e2a121aec09d15522214556837507f62a3403b807900b201ec02b805b074229cc1ae863115120efc3e38aa4877f0274554809f080a29d21aec09d155222145568375013e29d41ae8a89077e2a94202c00f126a2a0444583b508310efe04e8aa9110a2ab41fd8a8d00ee01e402c807b00ae016c1d087c714e50dd604e8aa9013e29d43a1878f09310d7604e8aa9293e0c041fd8a8d013a2aa44428aad195a479453c83eb06ba2a02180c07700f2016403d805700b60e8453983fb151a0274554809f14ea29c4180829115220dd4556866f077e2a5417c926315490efe1fd8a8d013a2aa41d08a7106020a445488a890142338a1bac09d110a2aa2180c09d15520dd404e8aa90be6027c53a83bf080a2a9400788f51502222c180841994fa106453c440580ee01e402c807b00ae016c1d08a73013a2aa4893840515321d3c24943bf813a2aa42f9809f14ea0efc455935d0e8612662028aa4892714e4542441986e240ca202c07700f2016403d805700b60e842498a7287f702744448aa8875752cc8938aa4874302742f143998bae11b47884355809e0ee40f389e71b1a06f40dd906506420d521b5c78b1c1508a60b58e4a838f403482d409d9f362a0404e9032829b196c3328a8a813b071c54a836b15020df453e822906d62a041be8a7d0966071c54a809d0142))) (q (q (ReplayFast.packedGroup 6 0x15c4dd48df806a015c4f948dd80ae00d447b448980ae00d424448a380ae00d45e8489f80ae00d45ee489d80ae00d45d94875806a015c5d44865806a015c8b6435b80ae00d41ad486180ae26a2085c03500ae042a310c0570c41215602b939a8d2b015c34a4131806a015c098484f806a015c7fb4839806a015c93a473580ae1cd20c0c057006a060231ec0570c7920d601a8ce68fe300d402b944c8fd300d47b747e180ae3aea3d8c057006a4da2278c03500ae13c23d5c057006a3d6a3c9c03500ae383a3c3c03526411dbe01a80571a1d077e01a81de8ed3015c01a90e48eb700d402b8c8c8e8b015c01a942e895f015c01a84ae8e77015c01a8c9a8e4b015c01a8fee8e1f00d48c246d5806a015c82846d180ae00d438746cb806a015c68346c980ae00d474d417f806a015c0bf46b5806a2432352c057006a448a344c03520f50fde01a83f68caf00d4754465380ae00d489d463380ae42ca30cc0571505185e02b91288bf700d47d945f380ae40d22f7c03514ed178e01a8057200116e601a8f52801700d400545b5806a242a2d9c035121d164601a8908895b00d402b8bc0880b00d402b892e87c3015c01a892a86f700d402b8c60853f00d402b8924810700d402b80828523015c489425f80ae249a034c05700d1089e02b89228447015c5f141e980ae247a0ecc05714f5062601a890681df015c01a8920817f015c5fe406b9112221c03580ef0b7249942f581d9244602fc16a8dce817f2224443806b01de49942dc81d9244634742f58a0b110a0574445825f17e602fc6a781e90296428430d86590b4902fe0c490191c96152c05f41e983b2221c442815d11164a7c0f48e611a85076607781d9110e22242dc93bd00d617ac5058885044e0a147ec82b10116392c11184eb1fb9089e0778887111201ac50581951fb2221c44485b9277a01ac63f801305660764505888505624b5c7cd87b7256e311c27580be83b32224443806b0bd616e411380c314ae406460082691e72294c0ec42279112221c03585eb044e0be43c78935080a0ed452f42279112221c03585eb24ca089c48185ad095a4682113c889110e01ac93285b9277a45542f58051058a297c850828520ba2f845f541e9915a2f2467c417b84ba22ea0b6cb2511d62c82077c0ef05aa03bc4f781e881df03bc444888700d601d488a81e91112221c03580750b1216044518c470e3d03be0f48889110e01ac0618c35052201d415891f31c9605ec0778227053e05b43ca93ce82f72224443806b03d2030c148807523e603341588c3502f6392c118926b02de300ca05429183d2030c4f741e983d20a441f087df198607a4148837b17c21fb4442815d0f6605cc20ec3d307ca3c2a1f0c1e905220dec5f08889110e01ac03a905d202e16421bdc29103d22224443806b093a07045318e4b02de188c0ca8590852309744428ea302b907a64438885185a2224097888502ba1994443888b1f364fba044c88b06f62c3c0448b0d0c56074e4428d4902b90226445888502ba0dec5878889161639241f080890d7e1edc9a3888b03d20a4458b80890d7e0f843da84e90f6e074c1bd8889083916462c485850bde428220ec49d056a1e5442f829e87c3074c445808903d20a4458b86bf110a05741bd8889150e287c32680cd02de1ec20e9c88b03d20a4458b80890d7e074c2c884e71895074e4458291162e022435f8817110a05741bd8b0f161a18ac0e987b50f7e38a20e9c88b06f62c3c586862b1112320c442815d150e22b426c86068113222c444837b161e0a4458b81e9110a057458590750a722c1c2da85b3162a386c044841d0bc5022644585b3162a386c1488b1703d214e4583878106f62c3c4448b0b20ea22140ae85450be60224729828703a603bc32683e105de227c2c245f38b6a178e70f8b0c8113222c0f48291162e16cc58a8c011f26222c0f48291162e16cc58a949708d6386c600837b111203340bd8a530f6e2f847cd92e9011105ee0bd822b04421e5430c8e4b10be317a2d9c88b06f62c3c4448b0b20ea2214723815c86f7222c1488b1703d217ac1bd85b30b4316845ea45b386f6222c1488b1703d217ac35f85a1143d0dee4458291162e23d40f48889110e0dec2d98f2b0a8616b443a86bf10d6205c07b45b386f607a42d985cf8e3617ac1688e271a35076644488870f761edc2dc8be103b2152c6f945b391162c1c1bd8291162e23d40f486bf1ca216cc2288e4a8b6741d44458b110e92222458584810fda31ea2d0c64f14050dee4458291162e07a44448b0b20ea22140ae878f0f021e3412f86bf160e2c34641837b095a07049e084b2895b222c44384ad17c112ce8d081c11c4e490a1bdc66f1f5a2ad2143c78117aa0a1a148c1e9111622245859075110a057441e9383078e2c3c2f5829115d60a14725822f0f8e2c3416a8c34852307a4445888502ba22245859075107a4e0c1e38b0f0bd61fcc456888706760a4458685b91416295c80c88cd0cb2187c5f980bf106a0624a47854a8523222c442815d11122c2c3e3907483d322140ae888b11122c2c83a888705222c3433781e924c62c5a0f4c057006a222c444888502ba221c148837b160e2c2c586866f161225b445690750b422c440f4901111a218242598fbf122916b617c91e1029507a63c685ad0b662c3c55a88f505f2) (ReplayFast.packedGroup 6 0x2e0a134cb6d02ba2d3c5af8dbf195a2b1477683bd050616bc59e8f87002209a2141cb4f16be36fc6568ac504da3bb41de8dbf169e05745b688f912da482c2b780c50896102425d805519ca51dc134ca2307422e0a0e9d147157d03ce00c888b01e505de1ea80188277221c0078b4f00322224035896d0112222c02a81d301e717e42a34019801e0224442815d0032280458f83eb0d820dc439240198032003c0358089110a0574444888b110e03cc1f5846916423a447308aed195a2adc2d687c081e703cc00c85f500d622140ae8889110e04ec3f687f3179e23d43c685430b5a0fea09dcf0b02b900de2c881e880332224035888502ba222c44382c300322224044888502ba04ec0bb8243006e2cd458e8ab907d60c020bbc889011201ac442817702b900de4448089001e01ac4b680190276074c442815d0eae09a45ac8abd16420fac01b8b630c620a0c5ae845b21310a0e444806b16b222140ae808916420fac45a8781119e1fb41df916884d3451c55b86bb157d074e55d8b47228e2cca09dc019111201ac007888502ba222c09d834d011222140ae83eb00d6074c8f28abe83a70224442815d07d63844044806b110a057435d8078832f116c60b87070582215209dc019111201ac0078089110a05745a38abd16422cd42e4813b16ba394c495413b96b22d1c4b6845b0bcd006600c82f906922214079806b01122224445819705f20d24442815d0fe601ac71b40f3911201ac442815d1116221c16140198bf2003c0358089110a0574444888b110e00641db813b11ea22ac161806b011222140ae8889111603cc1f5846916422c7451f8b1e81e72224442815d00d603cc59091e5164503ce444888502ba01ac07987810e8638544678809100e074c5028b59168e2d7437285a728663d3c25688a10445074e0448889110a057403580f30f0247945b58aa3166d052e1f081e882770d249ff82c30fe604ec1f5803682772c845698b1d04864ec201bc7f3006e2d6445a88ce806f00dc3f982430e663d1c70c401980d60224442815d1112222c44380190692052c161832f02ba065c09d8e4115a5065e0ae83eb131e1f1c590414b9c0a2bd209dca5b01e72b6401bd1e515b50066444806b001e0224442815d1116221c70a80190b3e00dc09d80f3134a2bca09dc6fb1a9103ce197896d1ec900de1f58b21164e2b4c5518b1c803301540078781003230345098c010e36078c2fc800f00d62214444888b006e05540cb86d31bc203cc09d4037803a222444585c101223b8c6ae4019806e311c52985f900aa22244458bd50fc6078c11881551aba006201bc781001e1c64237801d1f85003e035888b110e17ac1ba88f5029614e43c081d3001e09a417c88e1038e1c6438d854b08d60b2c071886d006e1612134c00f03a60dd40a5878111ea17ac1e085a104d1003e2f58375001e0a1c445828503a6052c29c888905062bf437689bc850717ac1ba800f11163c9c142814b0f0224d41b78539011222241418b35157211c456a42838bd60dd40078089050e222c793828502961e0449a836f0a7201ac4448887076a2af456c804704861d5c13e82050506065450943b5991e12041da88db1bfa1bb456343b5890239dc558428786ea052c3c08e1b0b9d0a16442806b1c2a02240ae8889110e31547cd80611651074e0a583750bd60a14143414b80d622140ae88891116221c0a58b5f16da074c9f891e483a741240e9414b86ea074c1da904902950ed63c783b51269052e0358089110a0574444814b02ef2b4c56c86bb15b5052e1ba814b11ea074c0bb8089111212cc5ae84c9158512ce044837502962214035815d09662a8c58e86bb166d12ce44383750296222c0e985eb050a0224442815d11121fac68487ed096526ee5779147156526a64d48ab915862a8c55849a9865e3d9456f84c991b62cea0a8c78d0a860b14746852102a1074e264862703a526968f28af4929724ac59044c991162224442815d011201ac1ba8e150bd61614062894b134a0be479384c9164d26964458889110a0574044806b1c2a17ac2c280c512963e6c5768cc51afe02224a5c92b00c219bc50487b115e924ae50287b115e50dd6035888502ba222444588871f360dd41b293ee86eb3e6c035888502ba22244458e1506ea1e241348e1b1b2a30f21bacf9b110a01ac70a815d1112222c443837516be26a45b14375910e3e6c442806b1c2a0574444888b134a0dd44d4834886eb14e444393ff110a01ac70a808902ba2224445894b12560dd24d4c7f3187926969f891e516d9252e56c8adb15c21f1c572492f95c2449c56f492b991e249e3378f47166e16f673b8abe86eb14e4442815d1112221c46687f3143a2d8c5648b41252216f43524365825e19bc5fd8b708603040c1bf8364806b00d41ba4175806a0c0202bc05702e9000e01a80570005197602b865c924b015c4e241a5806a015c0d24923806a015c6544921806a015c7a8491f80ae497248ec03500ae2f0a48dc057189d20fe02b8035107d245601a80571f91244e01a80571349244601a80571a65243e01a805717e9243602b80351b6d114e02b803508a5242e01a80571229242602b803517c90f7e01a805707bd241e01a80571dfd1f3e02b87ce91ef00d402b945e814b015c05248eb80ae00d480d47e7806a015c3f348e9806a)) (q (ReplayFast.packedGroup 6 0x2d840be89db0e4207fc11844699d16283a18bce6114dd06461c9889b18fa2e8406280ed1a7229ba00dcbad03221e2c3c8801b16ba2d6c5b1803d16b106460c8889b174231f45d685ab08e20c5a0c8c89b18fa2eb45d085ab01d606442344317809e0e9c2378317002511c644d8c7d175a013c1d38ba10b561454089889517fe05645af8e0b0472094c5ae80e308ce47fc269401b913631f45d6804f074e2e842d589031eee0c5c237801b0026044c5de446f809e0e9c725813908ce0c6c129810f21290c6e14d82cb05390c5e12b829d062e392a00dc89b175a3ddc2d58ba118fa240c02783a70036004c18d81ea8037226c00d8ba083673d5c3ca869f0366056a234c3a71259114e4498b6c885f39e4450854d0b62316445f88a31d460fb448643fb87260e341fd8b2281c31e4407043b79c2a3cd41db842d85e63e22204c3d516450ffe320814a87f70f5457a43f38ff212b21e0c87b06890efe1f890d6877b21dc60c43bb84ca2bd21dbce151e6a104c2088013105613fc458840f161a100459183e5141222bc456887b10ee003c446888f11b22dcc5b68b5906fa4d1456d83b716d60ef446983bb1cba16c41b0835f0f2646b48d98105020e091c1248483109e20e407243bd8fba1e143da851110d50eee458887710f622b44578a0907ca38542008b23081e2c342098411002613fc0078b73111a2db44478b59076e2dac9a28adb06fa0d841af91ad1336041c123824905de12b457a895904320d0a1dbc37d0e8e0d841af8793020a041c1248de9095a0dec4ac89d1101a1f345e991ad1b4e114c6d543b5812a024434f43b1880a259412543a183ba354c0aa42c79c960b1c3dd438186fe2fda1bac99308090dce034898c86cb304c2c2434d932e07a21a4cb370cb62ce2180c7211faa1c7a045c08b0b090be641387bc85eb1b345b142ef81da1a62174c2ef282623b42a242dd966a1d5c5af42d180e6098c1658a12858b03b41ce85db18350b0e3c2839b1d250ac66318718854b1e0c810428d8fe6457c424428787360b72135c20f239106ee56285bf16bd06de56185bf16b9006e00d801509d2417403a806b85aa330a00dc0672512006c00a801d02e6024415b81bf0c3e189c0bd404182e602448a282b700820f8a00ac173050e187c00d93cf00ce45140db82ad05a2385c1f2806b0f6e1fb400a820304721cf47858b9f171649245c94015836e05cc14393cf055a187c033914507fe385c3db87ed081a01ac00d83db059a0b4463f81bb07ca024462f857b01c60054449849b04d64a0c5e680fb1e161dec598401580ce22646cb8f0b00290a1e0db81bf037a0a1a0dbc093051a06fc94984ed20b9006e0b9809300d6006c0db914500ea4f3c82e81bd09da0a1e0b991452816010472541b7836e030c5ed90df056106de00e806b003605cc04882b6803705cc0df93cf003606dc798804b037e05cc9e7801b036e3cc47b58587081a0ffc30f8e61037606c463f8893146e218c14341b782e606fc9e781bb0e2206dc23580c30a96317a143c579146e180a00dc173081a0ffc0df861f279e39842bd857f1e62012c3b8801b1ed601541e18514803705cc9e7861f0afe3cc42bd864d19e2006c39b85fc850b1fdc9bf40bf847202fc1e880aa8507487c1a14269824a188a08dc11b18bd074e3e587c903d106d65bf8b652502196c0338b72831b0ce445081e882ef21fc1c088df0cae3b6c20241339c66166a044cc3117aa0664797400f910a2224035800f1eba38547cd815d011206340358f9b0266372c442883a826705dc4428089026605720c6c061164905de444888500d638547cd8b21001e3d740ae8061011105462d984048277403c5a740f796da328c59b40f395e6155457a40199d7e2d3a008c6a916bd003e444806b001e25b4044817704d206d4136813b0022015407980f702a21d5c00c863103a62d620a8cb35166e0bd455c40f793762bca00cc88711162224442808900d605dc13481b5002209b402a80f302ba003c70a813b01ee0064121896d02a22af455c89a909020ed43c087330fda0efa0a8c88900d625b406a8cad166a17242b840199c2a00640ae40f792da249c5ac8b3515e62af431885c9195500661368d651d850046035801911f2003c0088eed01ee132c5d88c3881ef006400891e103ce0ef42fa81b504da05dc47c800f1112222c9c084090a2a3ac421782e907a5004609d8089036a09b400c800f00d622140ae8889110e014400882a506ca04bc69b8cd2802317d447c878d0a860044162815101ee147c21686e0827706d4136826902ee221400c88f91112003c044815d1116221c5a38af102760cbc1b9818d077a478471783f2836b00640078c6b04d205dc00c888900d6003c4b68089110a05741418b5915b62e8c59b8481036a1e2477685bc836b2e8c57a8b6b036a449c511428382ee006447c800f00d622140ae8889110e0a0c5d18acf15b23a646568ab1077a4784717892f14450a0e1348177110a22240ae828315e60ec4577428382ee006447c88851112221c1418ad907760a143c488ab1dda16ac55e80d524150a160da812e85070064442815d110e0a0c56a8631195a2ae477682f90f12285a141c88502ba19bc51f826982ee22140358e150032003c444888716be2d3c6df8afb195a2b14776826915c20be43c48a231b36) (q (ReplayFast.packedGroup 6 0x2104281890e8a2b2dac56d800f16e6171c2b48b370f16450457a86150689140e28a841e89eb0a3c397822703e247c2244c00f16e628243f68825105a20ac6df80130e9a1cb40cd88471092140427844559c2a3cd44778815076d10e65a486450c862824441865d11790f060078b73169203541c7834b001e2dcc5a485cb01aa15c43228a090c860e3c1e090b1044e256c2b9844b040a1224004844d08aa10cc232843904322cdc5b5832f0ece22f45f787bf11221c745ba87711c0e36fa244c0d50b9615c43228643071e0f0485881e9068a44740f98590814f029c5a3419f84863672011c393061a107c1c9830d27aa1d9c27a80231d8e3274313848920f244fc69481e90446149c45c8951134210940e1819f03aa140c466853913a618c42e585370a0214ac8378b3716b21a2c2ee86da8a6f14dc1f0450393420fdc281853785c6143429b453987260c343b393d5091234a4212819f09ea008c83c822312a23b1c0ea8127038622e40f4913f119a274c29c896d168e4cfc2cb85990a0204b41f082e31a6914e62938c9d0c4e1a2c36d888d0bba36fc599852b008e420c1f044898ece0e4c27a830d0046122428ac19f084913d63e984f48047008c013828089130b9c1c9830d0ece3b1c28a8083053e0dec1f0898312a6268c0f487d51c7a3b2c75184250a6e12241fc81d50486143228ac7f50ff236fc44689d28a230754212450d872e3f5a269c37d065e0d148fe87971e06089c056906689970df41f591af00c10e16264826d17da2e0c10983850c4e132c5a791372425132e89b834b180e1c2a264c00f172112fe32d84be898f020c4bb44bb8f0611b42f485430966135c1158050896717a4713901c88e311bc5da801286cb05c41b2446984564082054c63f0151111e89681e8886b22b46a488bd064218dc0e9437396121b9c65c43219e9e0ea41f043178616342a17ec0ad06c10be615992a085eb1edc69f887085e30774089815a859300a401285748417082c93d42ab86e61182126c65f11a21824659860b0346242a057c0af1bad08ce4018ad483ff3d3c30484ac83d7094c1e841b1836207520f0c70f0e1506c614f8952835f14dc03489a2835b05ac62f410d85e204320c8c047098d05f6222871882730a7c7ba412f85ea2df206bc72f051e36aa066c4f1084900de06780d7006d006e075801a818340244fd401191362e845d680110b6e03045bb85ab17ce362480e40c181820054730889b019a29ba060c89b002216dc0608b7d002a09b47308a6f0426467443f9224818303043138e63002a226c7308a6f002216dc5d08bad0b5603344728b76819b0e346ac40c18182226c63e8ba101d6031400a8e6114de00442db8bad019a2c3c19780e9055e2dda074c38d1a75033644d8e6114de005400885b717422eb42d5889516f240742c08c8b16ed030644d8e6114de00541c680110b6e2e845d685ab0b0611b45bb8213226e005444d8e6114de00442db8ba1175a16ac2c1846d16ee084c3b0844b0e15006e1dc81e0802b226c63e8ba1002a392c07585ab0199005600885b715ba16ac5d6889b1742006c00a901d0499005600885b717ce16ac5d6889b1742006c80e8b77002a1e445e48b7c802b005444d8c7d175a013c5d085ab0182335c17e885b09a903062d58bad11362e8463e804f0182119c83687df198503062d58bad113631f40278ba1002216dc00d80c1025e038c074412f80e608749ba82c9143e0b3c83685491aea1cfc14c40e98b56226c5d080cd80361612060d01d009e04e4233882100e60aac9ba82c905f2287c4158c2c802b006c44d8c7d175a013c5d085ab1eee030400a8f571df900562d58bad11362e8463e801b1eee03040339041203a398453780110b6e033427480e9185a1f7c2c280e3002a50d2074c89b1eee16dc02785ab0b0a2834071821d04aa225414c8b0f06421ec459240c1a03a030406684ed1cb2111c17e40c1809e04e47ab8d690c35006e00885b70c4e2f9c45f4011913631f45d08bad0b56006c00883168137013c1d980e9035d0046585832f06ee05f45ae801123962b62008c011046501d65ae8b63025e00f44d5401196160cbc1bb817d16ba07fc0088b630896161404d938916bd00463c8844b16160cbc1bb817d16ba049c0608b5f00221d1c38582050322161431381ad047213041918074835b0ddc3a3832f0e6249241af8c6f1db614340d3908902af251420240c18b0a026e313809b00eb01d46d48b5881371dfc0278b0b00e6026c18d83b916422c2c0d6815701f2030466383e5228906b603981eb036206b48a2409b88ce0cbc1bb823904aa31bc07c92f701362c844468cdd16cd10ae248853f09a908ce2c381ff818a06466c88b0a82fb11b480e85871e22189c0628e0b0f062d8c23487a88037226c5d08c7d175a16ac00d823314de05f44728ad916ba084c3b0838d046105f65b1801b15b207fc590889b175a2e8463e82330b5610ac2c38f110b020644313817d16b910ae5b1801b15b2226c5d68ba118fa08cc537846d086a2d72119c5ab243244cc47180ed267608cc0cc92d083ff226c0ff904914dd07fe0ff8b5d1136006c2158ba10b5611c224dc7cd1fc111c656c838d0747084c118d2a30896443a0ffc89b18fa0e8c5b1801b17422eb42d5846d203a238c788862702fb11a4313846d1b86) (ReplayFast.packedGroup 6 0x2dcc504889716b225b42d885a116e2038459b845b0ebe4cf49cc864311222dd419c8223286d0fee0078b7315b60e4c204409b801e2dcc04d83fb15b50c2e44a8b0c8137003c5b9809b193a0c2c1be85a316190c2e1858b228137003c10d8b73013603b6586837d0811026e04d8b37001e2dcc0768b710eca126c2548abe8937086c1778cff16d6081424d40ed8436003c5b9809b166e0b0c5b5875f112a2db4372830b16460e5455f80ed19fe0814385844b0b12189c2d1c5a3117d026e10d800f16e6026c238c471157d026e82485f101363eda254c21b001e2dcc238c39508110c2e1ea821b84362bd216cc5f10f2211c210dc00f16e60e2472242179bee2cda108c88f16e9035e0828618814f003c5b9837d0eb21f342f580d70dca002412383351d823a8463c835f07d2243c4c48dc5014e33ac10885610946117a108c7cd001e2dcc3ac8e3d15b630540f984a90dca084457a8205224e2dd44488b0d06fa0d8c0538cff111e266a108c7cd041a2f4a06bc00f16e61d643e685eb0dca48cc5e480d71c7a2134185821119d63712108c7590f9a305416c837d1b8a082c10d8211042d035e06b8dc489e70fa425640d78f9a003c5b987590bd63b042798bc92466305416c86e506fa082c10d895912f6084406b80a71086158421293d50d5e191a108c7590f9a2f5c1be82110fa20d140c286d08bd72db45e4888d1c29179e254833506bd032e3a68bc681770c3456d8305001e2dcc3a68205141206242ac80ad0196031c6ee8abf166e17c405d84c18dca07c61b58b6a81770c3456d804f05fe003c5b9874d14121cbc3968239090a130414a878b074e2dac586820b0ca613c43e780bb108d06266f481890e5e1cb40f886190b6a478c45345db92e20c422e7cb6b242a2cdc374870b08662d642ab85ab0bd217c45b48bcb1e4a22447ae45c9912a2db22e0c89116e916f637885b28b5b225c58644fb8c864cf427d88c28b47224470a45a18f9a15844618ea31122274a2cfd01324be39c44234599801e2dcc1be8561045a0d3c06285710ae6029c2258df116d9161e5c9806716d9160e5b58067171515fe08383610afb06ac69740d98ae64e6406c457b915a3164782814a8af30cbc45691a3110635ec45083611c4a2af4782859b0c2e34ba2a3c77108da1c7c6408c4712bd14e68f28af2898b204c43742998a861ddc40985e9092e07043db82b504fb161442f8e4a83f3013c14c84c504aa004c0e6c0e30741040608081cd0bd22c54587806712d62c320e6c067161a040458a88b7118a16ac0078b19160e073435385ed0baa2ad45858c8304fa20f429c8c370a8e15e48098083139e203c3a9848103f21cc22bcc8010af1151e376857883f3220c0fc810b076114e60e685d516162c1c0808b15001e2c642bc83098ea63b8213ecb17160e07342ea8b0b02022c543898578839b003c6e685ab039904062d581010bda17c40e6c5db04f9040608081ad80ce15a45864101801e2c642f48b0702021d4c2bc41018af2175458585e9160e120455a800f163216ac0e68f9b1f52019c6418b0d0832377407c8101186630841808b111cc22bac45f88bd0c4e1efc0d692a68607081404c41ad8afa11ac3dd82ad056a06b472543018dca31e484d83b0839b16ac0078b190a722c440e688150fba1edc6fb8b070ed62234589888f161612041808ab50c06011c47784b10a4e3e6c9084301911e2c2c29c8b11039a1f744468b131bee2c1c0338b0d0bda00b458741cd8a722c440338b0d0b562c5c0e683030f7e3a9c58785ed0baa2ad45858c83111a003c58c8c37160e011c3b3826d13ea2c4c2408c211bba417c25880fd08960c04102906b132a07644218de88607019c586853916222c5c0e68b07001e2c643b3826d0b560c0c2f685d5156a2c2c4468b130f3a120438c844b20bd0c0e0338b0d0a722c4458b81cd0b56223c13eca870a8d07360078b190ece09b42d589f50be211b42f485d7156a3d2c5878b0b150e30dc6e39201039a03f42ba8df90e422c4c1028c210906076413d827d06060c2409685b90d6d15d63df8ea68a7314e458b800f16321d840338b0d0b5627d420c8d9b0f9a18ac58785ed0bd2175455a8b071616320c0238ce90aea15e64468b128aeb12046108ddd05b230cc48e453980ce2c3429c85d50ad114e60338b0d0a7217a42b4cb0f083230aa29cc067190616ac2b48ab50bda2a1c29c4569960e2c2c41e800f16321d840338b0d0b56049c30186a7186e151c336888d16261b94240909b0215151e0338c830a732234a0742ab95b6019c5744001800e0004155451589f62492124c24907ce0d7a142c2850c6a18c45008222850b28245a486430445029e011800f16e61d341428b490c8a190c5048ec7117a3a8c43c887b1c2a082c10d8223051e0c2c3fa842507c220e44a781d50b9634ac44780a684371c8c48784ad108e14040ed4023801e2dcc0118adb169219143218a090f7e22e43ea87cd043614e4111822716d636fc4b1895b0a2a14dc2a28af5045a1c842258547161a0604053888f0b462dd22a3c975018a15cc44b896c8a8b1d348e48343226e0cc4a23824b0e5d14e610d87cd16d61efc0078b7300462b6c3b9914115ea472444a8bee84372d243228a090c861f54113895b0f9a22e40078b730046086c32e821906620d142b288828a6f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2cdc5a4818d15ea09f455f81f1117e072c0c2827884fb17b41ce88e284f3174c64241f1917e003c5b98009166e3e6c59186a7141222f427e801f0be6191c1f78dad060e0b040f8418d801e2dcc0048b37025a2dac7cd8b230d4e28246a48ea30e4a1efc27e83ed07de06342f98647041e36b418381f1936226544aa81d4831b003c5b9876b14124f540c2834506960ebc43f8333040a09bc7e68b6d0fce1cc2096c12d1f362c8c0078b730136002459b875f067222b43538a0916da1b9425b8f6328aa449c45f801f0be60fbc0c284ad07c225ec4b883111a722bd41ed800f16e61a9c5b688ad141222fc19c84b7210e17ca096c30b011f22b40078b731f362c8c1f5837d0d4e282445f801f803e493c45e401f99aa332c2f9400996923e6c591800f16e6023c5b68009161a0df400f8b7108aa04b45ba898f1b123e6c06b85430bd22c8c8ee86da825b035c47790dd0c4e115445f401f9f362c342f480cb16ea06343f687ef16de04b42098411003e14f409684131f362c8c46c835d17be029c5b5412d8bd2303c52382ad1c4e04b20c6cb75001e2dcc2f48a09031a130456d88df022d06360078b730e9a358456d8f9b164617a405381f0822f223c5ac40cb801e2dcc5918b0d06fa1d344c787f3185e386443b887b0e5a0d84065859516b100260478009022e2dac5b68b71224e1702096c27904f9045e5a4811705aa12cc5a44117896611b47cd8b23001e2dcc0458adb07261c842f48205045e2bd4757907c81171e2c2344009811e2db45a485e90a8600245b5878308da135c045834f15b640740278e2709761f8c810408b8f0611b48348b6f0dda150c2f484cd08ee035c39687a10fda2dd447785a3069a0b3c83f400981ae2d2422a809b001e2dcc7cd883d06a2023c5b685e909422c8c3538a090e8e1b9420488bd117e1f643eb86270be6437466a818327aa23bc16d8b751ef20fbc2028083131625dc6a38009042609bc57a8e0d0116232ca3c400984621c2c22f8007001224a4232408f912a2d242a38b6b0e46023c3bb85eb16e1023e5a48117011e2d241f28547111a2dd40c68f0b0f7e09743f682990382389a047c00f16e63e6c5918b0d06fa2d242a38b6b11262d6439186a71412023c56d834f014e2dc42a18455111a2dd44c78e7b119e0ce466a8c450fda06343df87d70f8a21bc148873b05fe254c7f590af084607540968874831b3a8c5ba408f811e150c08bcb710a8e2dac39185ea811f2c342a38b6b1f362c8c0538b71011e2dd4477881b1cca3e22047cf9b1646151c5b58b0d014e2dc422a800f11262d645b98a09131e24844678af50fda045c55f899b0b7e2a6c6ce888104723ab404740d79f362c8c32c85f901ae2dd422a818d0c2a2db21c5c00f16e62d6450486d70b620fea0c6c39b0bf211547cd8b2301ae2dd4291838b16b212a432c8e7926de32243048b6f0c4209b4744818d16d61e0c3ee85f4831b003c5b986590bf211547cd8b2301ae2dd42918c8916b239e430486210eaa12a4277936f16de303c1f0839b0136282425b818d169217a445f862701160e8c57a408b84f2022a310c37b1362020c4bb807915b60e6c2fc845501363e6c591800f16e6035c5ba883d0a462d643538a09085e2d242f481f1062322fc25b83390c8e0c449ea439b8bf2115404d800f16e63e6c59180d716ea148c5ac865914122cdc2dd80611cf21824849839b15ea18845b680f70ea61204644887d0ab21cc40ec8653908a0ec2310c0d716ea19647cd8b230bf2115430a439b81ae2dd432c8f9b164617e422a852316b201845868e7909de22541cd461580c20c2a1cdcb37001e2dcc2dd909314122db407b8e7f0ea61204644887d0ab203e4398823903b20db41cd8ada81af003c5b98e6115ea3e6c5918891161a0df42fc86a71412115406b82650bfb35fc45f88bd030a13f416085f281af003c2fc845516e62244586869105ae148c5ac8659141203946978107111a2db4310833501ad17e62fe85f90b8117f62fc8b751412003c5b986590a462d645b88b0d0bfa2cdc3b285bb08e2182e8498481216e16743fa889c8bfb3e6c5918b71161a029c5b584a90bfa17a480e86271c4e370c5ef8b6e8bfb2c345a4800f16e628245b88f9b164617e45ba84a90a462d6444688d716da0edc0c040ed81da2bd22fcc8ad1f362dc432c88d1119a263c3f985c88beb21b4362886e8a471a2c5ba8f9b0cb251fc44b898e89df13bc20885228b47150c3c188728a4719646ea8b7489df0f9432c869116ea385446844dda3862b6a254d36d16ea1a44411882d1e3a2dc2229c00f16e61d34229449b8ab2220a17dc2fb037e148c00943fd865e468a1a6c5430f0621aa170c755245a1bb47bc8f910a264dbc0d5890a84530b841a6409d85660ab404e80131bea08a21a6c7a50f4e1bcc2778507069a1372046c3fd011911c64468b6c881332945b743fb914215ea1a7c00f16e61dac3aa8761166e2db42a38b6a850f1f5c111421b8522254a070c1830be5026e10d809b01c22d2420480ed801e2dcc1c9839515b6045c55f40e18ac2086c1b7800f16e60fec0708b6b045a0f541a78b23018a0df45868897050e2d644b68235166e3a4c3c287730ae62dc45b6844b184a395c5b740e18436003c5b984710436003c5b980ed024e086c04d83fb04da1584353836f001e) (ReplayFast.packedGroup 6 0x2dd44468b6d194a2dac313808f1d961bb42b08389019602cc1a1834b0666036c0e88f031a8e48b41fc807f0356069c0c881de816728240018b69001e2dcc7cd8b231cfa22f439a895b127622fc31f87cb04463b2c5b881d30f7e189c6528b6b0dda03241c4820501660cc419982190b2248b41528b3708f61cb474e87ff04de140c25640b396d603247cd8b23001e2dcc1c48003110602cc1a240cb96d603247cd8b23001e2dcc1c48003065e47246bf80b31105032600180bf993a22fa053c0a70cd212b205dc2131ed9029e07788cc813f1cbc39986ef090d025e171890a811f000c5b4800f16e61734008908f166d016e299908080870f245b5403587e23382011c7f30086364c46683e501f221dc65a836c803b0b9c1144009804600740048b6d00b600d2044c003001e2dcc447801080b7026c0078b7307ca21ec2078401161a2c8c9a2835f15b608e41e88205043e0eea01ac023003a0ad4970882b1ba5008e00e83e516ea0ad478587ed24821eda00ec00916da008c5b58035001e2dcc0118b6b00122db43a386e5003a2824447889116b22c3460787ed19be2054706872d1bd2066c5b88485155e02fa01acb751c2a003c5b9800316d232cc504912d1cfa2424335947880470074a05818b1d160b1a004c88d00062dd400483e51c2a23444498f5c80132dd444a8b0d00062da450488ad181e51e476c87ed102619a44678b711d4622fc1f887d30faa0ffa001c009111e000c58688970011000e5ba8023001e2dcc7cd8b230006398457a83890012163441e86a706a20cbc1f58361006a2db40658249008630bc2ee81a910ee2cdc7b18768806b224c00440238012114c00140098046003c5b9800916b216c436b8f9b1646000c2b086a71412026c8d991ad01122c3401a8af5198e13ec1e084210436401201ac00f16e6000c7cd8b23004613740078b730012000c504809b1f362c8c5ac85b101122c3402d803516d6008c36b859907662afc5fc887b030211c2044c89100b7000c011809b1f362c8c0048b59235a2dd470a8e791de60e2a011c00300123e6c591802316d600d62d080a71619008e01a8003107a003c7cd88ff16e6008c3a684708047003c5b9800916b23e6c5918003006a016c41e88ff00460f9c076405b834e15f2011c05b000600d441e800f1f3623fc462800916e62c8c5ac809b0b621b5c2b086a71412008c321859f07c220e409c894f1e121914278851080b720bc0018035107a003c7cd88ff16e62c8c0048b5901364cf4225805b15ea22345b68721040a08b456d830d04f6090c076405b91863504681404d8fe60ef40c64035813600240078b731f362c8c0018b590b621b5c41e86a714123b2c5b78035267a22fc461844b10ee385445683b70f7e224444687ed19be027c5868b6d0e5a066c1f3872f184620e434a4035800600247658b6f1f362c8c2b080230c8a190c45e88771c2a12241db400380062c342e08b7108aa026c7cd800f00122c8c3538b73141200d45ac842f00f100d600185ac803f15cc1a0870a80073e6c5918b7100062bd400f83eb001e2dcc1be80090ac2115445084211d46107c45f924f050a1a2200fc01f16ea00d459b804d0a4e016c1088b5880b711540078b7300122824238854d09024ac43a983df186639dc25584b1020a113402485b51231013601a8b3716ea1154477800f16e6002400f80d7141208444468b590dae2db46ee84810ea60f7c7198adb0dca02245b5403596ea11544778009003e150c1088b590dae22345b68d890942003c5b98f9b16460df4004835101ae1a9c50486d90dbe17dc0e18abf1e26025c69b80c90b36109c09e84830e52315c19a80350b6a26dc48c867d009a090c02d401f801e2dcc00485b116b2084422a8009001e2dcc2e38b370b622d647cd8b230b962afc1be86a707d601844498b6d1de224548ea81a90846067c6ce82ff15b608e41d98aa680072dc422a8f9b16460cbc0078b7306fa00242b088bf117a19143218d7f04ca1594160800308710026353800f16e628245a4808f003e2dd47308af500122dc422a8891161a17f48e440099692023c00f8b75111e2d64238800f16e6002459b85bb1f362c8c7308af51692023c3b2812d161a0cbc1058d7f2392007c3538a090c16092441c852b0fea212c14780ba825b2d24047801f0b8103b64488b0c811f3e6c591800f16e60e24076401f918a38540478b0d112a007c5b687f3119a233c00f8b6d0fe60b3c0078b7300122cdc3b290a51f362c8c1f783ed107a09b43ce8b49025a2dac0478b0d0d4e282489f8d290a5614c41fb87bf0ed226242dd82a9090237a443e887f0b6a118c38d8ddd015a417c1028abf068e09f457a42cf803e023c5868f9b164622545b68c2f07de003c5b98f9b16463bcc0048b370eca023c586818d112e2d620c6c7f3234e120460c87330de20ec200fcf9b1646003c5b9808f161a06340048b370d4e282400f889716b216ec73c872507da22545b68753202212040f8c3e1221612ba00fcf9b16462dc40968b6b011e2c340c68adb05862bd40078b7300122cdc3538a090ba622fc45e801f09fa0fb41f781f110c217cc32383e11b5a0b044d68c1f0696262c44a813516da0a663a98edc83e3018c0e5806f197a351c198897312b208620c6cb71025a2dac0478b0d1f362c8c0078b730012)) (q (ReplayFast.packedGroup 6 0x1ac3de8a47197e3434273808d227a105a035c01701ce049415a8475001e019c00b817317c2234c30280e7024a22b4042806b0066068443b93bd00263d04102930e810b05cc0b78085018647cc7258d3d00250686456804281cf003c033801702e605bc302887703be01ac456804303fa06f45f088d3006606843e680e70e0e161c2258829092906f6a068e4a81cf1efc1088e4a80d722b42c14017802e019c03588ad008613a43118c3b0cb221e41e9929305662e540738ffb0892380c5b3401780ce01ac456804309d2188c3138c3b10f20bec0df87bd14c60acc0738b57002e3cec2b7406b9cc2019c03588ad1f36010c58181bd10a2087c0cc84191bfe085a0dec06b1f36086c418948904522ee400981bf037a0102114d4891062019c4568b03166210641148e4b032a317c07c81bd00260acc1e983e5198d08a615682d50f6d086e03388ad160601ac7cd8229008621ec04d8e1704360ab48a280c50f720f9462f84e701f235740098bb90f2e1062114c067115a010c7308f9b277d087e605940b09ce44f210bc06728160bdc62d861e80d7003c43d806b09ce1ecc3d783d325ae0f9404689e51cc2004c20682bd042e317c06288ad0437019c1a28b02842f019c00782bd10f622b420c8b0317d239d2035c62500d637649d48268842321dc383844b106d077e0b784e90649076e159840b04cd064e02783a700ce150c2fb869105e21b8436c819305b219520cfcb311fbe3c2a0c8c067000505767348b26822f0b7456c40f784c23172076c25d1d45032658f8629164902c65df82e4813706641f14089846e0f4203cc3a903fd010e0ae8b9e8007000c03c4009844648f2001c0091c2a223405880030086327431380091f362c8c04d887b16d202241a280c510f221dc5b680ed184603245ac85050a1e1adc0e89085157d03b60078b730ea61d1c59b8c7516d503265b680b10006010c64e86270012026c43d8089068a031443c88771846076c5ac847f166e175c2c240b18012026c7cd8b231c2a21ec05880c901ee109421082db07c2082c07640f79412000c5b480430c7e190405880f7044e24ec064863b00123e6c591809b10f60d1470a81c903a20f8406d8275015a31bc07640f78006010c64e862700123e6c591809b10f62da40448345018a39d470a8879006233345b581d118ea2afc8428b59111a03da064c00316d2010c31f86410c76327431380091f362c8c04d887b01120d140628e75141224dc0f48ccd03a22afc06d908520562d62058c00316d2010c31f8641013600247cd8b231cea385443d8a090d5622442128421199a2c3475c83e90295010e0078b73013600240018b691f362c8c0448e751c2a22bc456887b10ee282446182c1019202c459b811700862244586820b08e21d4c124829f010626e44e7867f183220343e9883e808702240648f9b1646000c5b4809b0012230c0588b37022e39d4160887b1c2a22b450489130086092407641178012000c5b48e150a521ac4447866316b103267cd8b230012026c0078b7300062da40448e7511860b0470a8f35115a21dc50487ed104a205466f8b6d16e2066c3e6874d0fa6511c0ed872f108a359c1f0829f12ae07a44c082192362090c1fc40b19f362c8c004809b00062da40448e7511860b043df887b068a385450480c9022e0f942078413084246c420f8f03161a2a4c0e48eb91e7e02c427f88450bc60f847c041178012385408b80091e6a3e6c591800f16e6000c5b4809b0112230c3df8cbf06761edc3da809d1cea0b0443d82051c2a21e4504944b111a22448a48b6d161a05e412481810cb2198c47383e1120a07a427d87d716920a945b541818d62165c2808912819300248cd8f34811300240448e14801322fc0078b731f362c8c7308af5071206045b780c916d600240018b691412190431f84cb161a1c9419c84e107da07a43a283e1119a201c2e4418d81a207043da832905ea21b43bb8d6a8303398457a8f9b1646003c5b9800900062da450480a7871222fc45e86410c7e1f2c392822309c20fb405340c99f3600240018b69019234045ac8897131e3c2a064ce6115ea032400488c50006003c7cd890116e62c8c1c48a090fda04f45b887f316da22544c78724827b1f743db8df70f6a35ac908412d8c320ccc24d40d78d4a40b2058c0b105f90026004807881671d9c140408f9df612b203fc87d232900267cd8b23001e2dcc0018b6907122dd4504807f001222fc45e86410c7e010c3a9808f21622f2429a82270446259429b913f0a8a197427a408f801e2dcc004875300062da47cd8b230b9a22fc31f8641117a28244488b0d04ca0b04113806903d22494447899d0dca083438280d716b1010e2388b74801303245b78009166e22f43df808f08e2000c5b4800f16e63e6c59180c9166e39f450488bf0c7e2dac8968069133a097c4bb8227131607a41c48bc9117a1efc02186e5016645dc6a38abf0d5a17c4118820d0e0a045c06bc83504e2220c065c3330b6502ce5b58b370ac2003c5b98f9b16460e2410990370462117c2eb85ce811f0cec23683c926c1010e0078b73069e1d1c0218ada80ff2dd44468b6d194a2dac064800f16e622f476587bf16e201fc3a9821680ff000c5b48f9b1646003c5b988bf0c7e282473e88bd0f96097c4bb873512b624ec0e989690192) (ReplayFast.packedGroup 6 0xbd20a9d3ed0991043e9df804281e73d0c02140c998a60bd204acbab058d021e5db827080e3110c25a406798860bea025c9d905e9008e15e8f6115da0e3c55b8015112e2c8412b85f7009e096c1b78891277e008c1b680f9209e2c7c1b58f0c80470f94176829d009647940014015857a00541c48023112a2ca2011c0150712008c1458b20804701c400a8389164a008c58e8753005a42ec0338003100e1712033c071002a0e245928023163a1d4c1c782bd06a2120473f802d1c46000c43c887d0ab2019c84d93bf074a18f2038c01507120af444b816c80832c943a98b2102da39fc85d9061075a1fdc3fa819d0bdd008e391801507123d8415e836f112e0044590816d00821d0c0258791165a008c0a640419ec20af400a8389071e2adc44b836f012a08e412b804101f2044c658816d164200443918b2501e6043c6e388a48083025411c801507123d8415e838f156e225c0b68b21009e2c941b78041012641c42f88b1f010e043c5988067000603240384087808200547b082bd0a7e0e241c78ab7112e2c84027836f012641c42f88b1f0a9a05b4008906f08ee13442258573018a31c40a94041812a3d8415e82570082021a0a6c8911661043e596874d0e463f7c0a640419ec20af404a8253002a0e24592840d002e01040de4095802a0e247b082bd071e2adc1b78095176a043c1b68ffd002a0e241c78ab706de0af47b0810f009e024c83885f1163e2c9444891f9277d043e04a8bb5112e004439180f9022632c4079c53f02da2c84696810f0be22c7a04ac04f06360a7444b816d1642004419691d1012a45cc07c8d2d0b3a2c7c23b85f10a9100567b082bd06de2bb41ca8ab30516004457980a1036603cc577804f02c64efc44a8da3002a2bfc5db90091b26008c07c8365293a0db2079c28b15e606cc079428b912e0af2079caf7057a0dbc2c680a101e6225457d425b912a0af2079c58d1cfe03e41b68e2307ca21e40798c77181106ce57b858d01423d8415e823904b6368c0d98aef0ea6120467e41b39ec20af412d8da304722bb41ca8ab30b1a028400a8aff176e058c9df9009029b05346b241878c4a000a0abc753090242dc86388071012055a087c04f0f2204ac26a809308ee36e48384015830e01ac9df80150bee17c457b80c3a3f22bc200ac18700d64efc57680171ec2013c3c8826d057a0dbc0618af7112e005457981b3184e47e46808c7715e21fb420d86b30436127400140c3830e01ac9df82bd1ec21e445da804f06de225c17885431dde030c57990451f1e122c28f810f07ca47940acd0150005043e15e836f181e043c0ac80e30da5030e061816391220af2061c7ed057a061c44b8af3002e4efc46788cd13f60f9432c8003051641145f084e71a86030c0b18d5b1061061e15e8897030e0af41cd889121f9061e033818707164efa1cdcaf3057a000c4fd88911605064e3c88bb511de064a1c5cdd11d45061e57e8aed072a2acc6d18f61057a0dbc03393bf21fa225c579838b030e0c2457741878096013c77785430bee488434185190a423e3c9a1861d030e1b6a1c5caf31c8e2bda1bec74d0e5d003e0079026857b003c15e437b801e0f620dac00f03690d960078f768067003c0194361801e418a1aec00f0b250036007800c869f003c4d342a7801e0a9a139c00f04e5080600782008173003c05c40f1801e03c2025c00f00950d2600786c28683003c97a4329801e4ed2192c00f259d0c4600790c48617003c81242ff801e3c7a17ec00f11fd0bee0078ae685ef003c5bf42f5801e2882172c00f165d0b7600785fe85b3003c5cb42d5801e0f12167c00f07850b1e0078b18856b003c5cd42a9801e2402147c00f16850a260078602850b003c5b24281801e2e8213ec00f16a909c60078b0084df003c5654269801e2262133c00f0f3909860078b88846f003c3cd422d801e2e92114c00f16fe2d5410fc0171b3d06b6270860907c102760148a01267a2812035c09d00d6223444781df00ce3c54001862b16f2275c2aa80170dca220c0338003112206b41978e61043718ac57b41cf839e1aca046c483011a37a210bc7bf0423005c45e41bd9b9622fa0d0c0670006052600b8c2a828b1554099c0171105023684d880c80d72054046806a82631ba43758130811b02344ff412b8f2210f207ac791009e17dc91040df8b76120409940bf801e3eac58c80f5165d023600780bf102a23bc447809d01261a3c2a080df0db21b7c095808d0c02377c2c48e3121421492046c81503c605140a48c11143e2fac04684e518bd04ae04980e78bee436206fc8150382389c0cc80670ca902fe20080be813b04ac04e88ef102a1f740d092110a82037ca308d1081bf027405fc81500d5027640a87dd197e027483487210f0a39847e1409d825602fc00b81a1102a1f7465f87b5013a019c14482c701be223462f80f9117e06f4447801100ce000c64e89d701ce15546e4865b069237745bc41df802e22fa095c8150fba32fc3da8067080223c433083d502563f0c2af40bf802e019c05f800f102a1f7444780671bee04f430188d91cc20d920dec8150fba1ed426c888f001e019c0018b650aaa06d400b8f590c0d06863ee935a81cf1f746fb40179a3a005c4588002811b1edc04e87b4810b0dec4e8406b91de10b200bc067002e05cc0738125056a))) (q (q (ReplayFast.packedGroup 6 0x211c6c184a319b5037e37682752455033637687ff185101160228365055d011625d84b30fc60a92016cafb005a01ac57e86ed1122011457587bf0f921f2c0668af100d622445758afd0dda064445b8271111e2bcc6fb855515de1d4c06f40cd84e206440358afd116e153c318888f15e616c462b933d0ae20cdc19a88a1034901160c8802d00d62bf445b8afb04e201143a98aef1176189c318821b130a2bc2022c06b11222bac1388afd0dda064445b88bb0c4e18c410d8af1111e2bcc4c2855501be2bba016c045005a2bdc57f808715f606444488aeb1bb60644094827113e237a446f88dd159e2bbc059c5e906d502867cd8162808b005c0228aff15f61fdc3fa8f9b15da27c40c8888f15e619c42568891057a22f442087d50fa6088c9ea88be808b04a4022802d15ee02842fb85e915662bc469b82968143011465087ed042e1edc0508af104e216c40c880b3089618c469040b38e321c843c58a52814311b41b58a66808b2bec57782710322223c5798555247100b60c8804515de2bec0168128808b3e6c13886a7002a2bb457f808715f627c40c880cd008a04fc0ce8acf061a223c57980110142155413f80b32402371c120872b227e34a41608181083e18b40d385b8833b064410e8f9b0d4e2bb4027878b156606740e8888f0d4e09c457980a124024c7435b413f819a01140c882711f362bb435380150b560b4c0278ab303a204fc062888f15e60b7425f862718e903360c882711f362bb457f821d0d4e00544f8825b0b560b4c3c582f10bca175c5598af103a218a41d58d2708b21ae4069853301990bc62d586a704e22bcc05092010d0a11dc57884d10be2149c65d8ab285a709c47cd8aed15fe128437b8afb03222b3c18682d315e6480424182f10be233da178caf30aaa1a9c05082710b562bc416e86290756338c2b78f3d0c5e049c815893e85a73e6c5768aff159e0c342f28cf684b7223c0c88271043a1a9c57980110142480423b84cf0a4e086c358421d84e2112c2368af10a9e170c35041778dde2372083c10702ed07e62b382c706f20bea0c9c84909ee212a011c9330922013c2a18497064607e4169821d10de038c1d089cc801701ac2204005857a415400a82bd1ec2096c5948aed071e2adc005802306de16340028b1d0f22013c49985f70a864884290848b1e6e3e3c0c98b3105e20c541ec8e2710b10c562c681bd20de2c7a178cab70a8617dc3378e4b0477078c20786da800b0054576838f156e002c15e8ba70622096c5948f61004616ec3a9883d0d4e2244598800510f221f47bc909b03e2053633c83a51cfd00162dd8753194637748ef81a9000a21dc0f8880917b21cca002c73121360ec4002863c804711dc44b893304762c82005c25b16520af40058b1d0046120482a4023857a415457682bd174e3d84188838f04b62ca40058b1d029a0b5c596874d004648e46ee81a911220134598414d965a1d3444b8b210b76008c91c8ddd029a004c178867718422292178c1a9156e0bc460c873310ee1bc411c83b1082a0b8c4678b30829b06a427f82f118321ccc43b86f107620b8c467814c85e31fcc0a6402390fa155439681910fe62cc2005caed071e2adc7b082bd04b600541b7800b004641542fb804f05e2004c2c6846508960c54231846d037a2c7c8278e130ae50c562c68b29165a1d3443c887d1102155418a819108da2cc45938fdf18f5119629e84d70f16118e0a68b29164e28ec5964455881610aa005c01515da0e3c55b85f71ec2096c23b800b2232058c22a400b84b62ca4005846d164e112c5968caf0f9a2cb2005c25b16520af47b0801515da0e3c55b8477112e2c8424185f7009e2cb43a681bd163e153400586e50e4e1bc4593878b2232135422585270ade15cc42382bf09fa00da005cb2d057a002c44b80170629002e12d8b29057a2bb444b81bd16422c7c2a68483094227e41998331067a0cfc00585710ae6263427c89dd08c111567868b30862b2c8462b8b1e826321f4098430f861e0c5202bc8b100ad114e1988c64839f19040e7444990fe1bf2221c10f11a910f63f2826088731f0c751442f80e6460a216c6050ca9000e31180028857186c00144298c3e000a092c1250005108e271800288371934001416f82de000a0b9c1730005106634b8002882f1a1c00144138d06000a208c6810005103e325800288171924001440989ce000a200c69300050ffe274800287fb005c5e443fb802e39f21f4c02709e904c643f813086ef22d444f41a5804a0692053c8af014d0d561bb83fc83ff22d40ff41b78be20d520b3c1b702cd01ee214807a87bf21dc6bd43db9166244203cc8b500f10c8645a832087b317c423743d7870e35121eac5cb1e0d0f164e58270837706ec9db409d813a0bd2140c89705010f0e3c2869a872f1dac2864279872e09e201bc025006d0f063b5881080bb017448e43bd916a3d3a1ddc02711d50ede01488648767009c42a43af8bee0f5a1d6c38906890e7601487e8803717c400d439b8eee10aa1b8c3711afd0946013865c81230244128438b903a3df21b2c5f11cdd0d663b88db0865b1dc435141b7836e098218dd02f05e906ee0dd84c885db0d64163428b858217420fec1fd00850036035800c84af12f417b420990a60bda0dec20905c906ce6d184c8833b3a54138416da822) (ReplayFast.packedGroup 6 0x8cc89680770042084c0f48fbf18b23db41f0452b802e220c294c3d506620ccc1db4525a1da084c16f452384de0cbc64f827c8a332de405a8b7a800300041ce450f9a620daa286cabb071e2bc2282c8b515fe2df458b801116c611bc2aa84f30efa31643918355010905a629a81688a03067422244f78c4e10a2222c445085205cc00944f596222bac55a8b0701aa194208fc42b0852057c08f41bb96be15540dd4067a462019a1cbc2e3072d13ce58b8aff1eaa2e3a278caf10a9a2bca277c54f1dd10d7e2aa81031bb908fe111825f07ce12b44ae835f047e0862274c1610c2112f625e834289cf220c00fc333076e007a271c51d0b7a220a26ec03700fe0d1a26cc03f0d3d135658485c3161d13465768af7184e018457544cd964a2c847238b28898f358c06a870283932dec9b78b7880531fec3fc81ad07c2231c0e48e2b1e59009e0148025004e31b44f844c1863627c2025c04b140912fe58f85c316490d6e06a8eab06b60d2a25ec0cb044d12ee3c8848d809e24cc24684d6896b36ec57c448f809e24cc26b848f08e512ce0b98417085112c67418b1715ca1ce45c740978356025a0d7c1d51b59064e0c981ae895315344678fbf28fa025a251c88327ee305a0bac54d02e9099e1368266893b2ee4009449b882e004a0d7c1af10950cd633c8e5e832f21fc197833519d6065a042c0851015032e19880ca892b004470f8b5a890f0834385445987fe1162003c007087605fa1dac48716410ade09283b5056d12265928061161d10be217817317c1121e0308b0a8407094c10144858ef209543a0428982de108c2c4858101d60a221cac005072a35ba060cb0301822bca1c4c389000911fe20890a3085511f671a8538832b150c9928fa2831706540c584230b1111d621484230d7907ce0f983b288e3101c5a28b6708fa19b4768446f93f6233432f8b5a8847000c7e28428861f108c1874469987e47945ad446785121612007c00f19f61322232cf331179118e0d58fc087cf0f9c2794399871246c4269408b87322f540458e4a88b3119c3ba4445881210aa217c16f085a3044092442d87fe1ed203dc8930efe013c03d41658a9e14740b2441f874a10ac98b871888330efc46683f7119d0f46110825507a110569c98013082e10aa1bcc409085e0de2200c0810cf50fce3fd83f28723209c1c843ab8382392a03dc07b036d0e9606e8e670629053e466814f0d610e86027878b0a7a17dc4968f571d9d0e4620487b486ff1f4c1114379858a0dd6204830f882610aa15fce4b01d60caa0b4c66b0cd22324465884b057e457c263830e82b7056c0b486dc86df3e6c15e436b82de000a19dc555116a16dc4fd86091f7e4624809837486171d443a682fa85ff102c4c242f186760e3403342e9850a0e3c55e42758f1636ca0fdc78b1d6d04fe2418590816f04fc13a8897016d05f6376850b03f5039e3c2831d10d902fe95b8c5e816f0bc4021830b016e196417f40b786160b6405f8f9b05d202dc26482e501ce23bc021800f02fa0bec1b7836b04f90dbe1428045051e12043ab8d8086d70bd426487cb0f920a14021820100860d9600b9010869b005c450417d80861efc3c282851cce0d340be89fb08550d361b2828481cf0c2c3df80bf04ea3e6c17480b7050a13244488043001e0dac240828f0a860d3436f86d918e6039a1b5c28505b236043a189fb085610a40c5836b1c960b3477a84ec86d71114a2d8e4a86cb27ec18a43378b5620841534315824a10a2185c89504e90bfe16c936f09910bc6448827485df01cc21642e98c4e0b766d282d885a71b3c43642c5881e392a161c4d50a42488213fc04706fe09fa157c54108261b7a152c3f107c10a5e3d882939f360b9213ace6105b23e6c00b82e504e208bc0218191058e0cbc447888d050a13242aa8f82845f0b1c17a87b0817f0b6405f8043032225ac17b421da01e09f20d2c88d008502fe7cd80bf05b222cc46288950692224c17b8c77050901c63b9881f04b20c743a0886f00e21c620c0c7851ccd058e1918262817f060405f82d904fa13240b182f7034a07e644b82c6834b1f243e588b305ea2284111851319663b641f884ac82c729fc14240bf9f3602fa06ec46b0e3102fe172816304c21584462818105ee0b6417a87bf027e0aa40ef86270c8207e409381d1034a08bc138821d017e1324289834905860bec06e8df7051d08be09382e5118a0b641c3822f018a16142c4846d05120d0c1028fcd0992144c44b8348845f0b941c3834483f30b9416c826105ee09bc0fc8271045e09d4264422f85ca0bd43d8822e84eb144c9b783eb061507e66fb828f118a0aa417282d905de087417d84c9001e1d5c3768c19050a0b14163834903f22fda06ec7cb0f92089c49d804701b902fe09382e5017e0e4416182fa843b151c1498fcd0eda087212dc897050908be44a82c684031d6c2894181840222441008897050a0bdc100804305b2391c0c0421d845e0ba2100c2c7065e398413841a7865e224416341a58b56080480e82fe833b106420080128303225426441638dee02da09fc2d90f860ad2094c88d005b00b457c812900d60ff457f412984e22bec0168af90e8e064457e88b702522bbc12e88bb0c4e18c410d8af1152e17a4883412983222bf445b802d00162bf41388afb15f21d1c57f8ca12572)) (q (ReplayFast.packedGroup 6 0x20f456180d52416034c31382c5117605ec2bb82b90f3e1452069c4110bba150c2c786db085223ec7664065802e12845c18a110a9a16c445080650dde1bc40698ac302223c141ef8069006e2634230857281a7005c450854d071e3a3c782800187be0002032c0170a9a16c47df8b832022284403280891de22024254872e8113005c2a6888306660cc4a3e812d0c7a413a032c0170b6215344418333066251f47df88a11706404406a8d551d1e3c149058627073a10c42198f251bd2426c3988659255a52cc11c83b1062a0ae41368088805f20f4353802100b200bc1c180650dca08dc1c1805f0586034c2e38b45002e2284896838300be1b947bc89091ed2225c58342c3802e3c3c155c89706dd019600b8a15167a171c22d806510fa1bac3748d1706d244b401b40658b8e3454109820d00ce220449185fb00ca245c4cf9073153e012211bc383046a08dc37280170706228402f80d3225615344918b34846f005c5af8a15167a153422d88a1236e345c32180cf00ce1c3c22341318dca019e00b84a2805f00840338131005e1d1c3b08236805f008402c8067026204440178b930dca005c5128f0f286644b445081e90bf60a5e441832f112e2c6a017c01702220084787805f225a228401782370dca12dca2a8f7904be24244b38f69049639ac23b8933112e2b4211bc5f70a8612ec570413180b2019c08885f70a860084098874317da079e02789330256135c2458472822304441c44131802e04c45128b9316ce1b942d881e19e1e034a098c0170bee150c787805f225a00bc09886e5096e3de4069876f0b6206f456c88fb03ce219c28b812a8263005c2fb854315c22d7c3c8804f1e0a36f4161876f10ce2ca2088c2f10072385c6d0406780b20084088889706de019c3a38ac522362c4a033c01700ce28945c98acd16361b9419788830aa6154416f8f0f0b660854a198cbd044d019e00b813100be44b44508f6900ce172c56281978dca3de44844131802e3c3c02f912d114200bc03385cb158a2ac43728f79096e515480f876f12ce2adc1258ced10cd04461948111144a2e4c5668747071e019a088c017065204443a38ac516be0e3c2a684c7229a44b42944111802e228402f912d00ce0e3c1748ac50a9a40447df890880cf005c89688a11e1e034c43e887f0dca01dc37c80671589034e00b912d114250cc0f485fb09cd016600b80210d4e2be45818bf1096a2bec098858d00b22bbc22d86bf1d821efc3eb945501a617848078411112e0dbc575811104da065c71a88a1122a07848df4197802e23ec0f38d890db904461e293e308ee1fb42d48cbf085a0442069cafb15de12d45f88f6315f2116c76087bf1a2a0b044f88ab3112e0dbc575823704da065c44091c71212191406988fc832f005c8db888307aa065a11bcab315de2bec25a8bf101f62b3c9f1823711f63dfc1e0405995f22c0c0108afb0262225c02c86bf201e07ce00b85dd0a862c0c208942b047638d446787ed0755016600b8021096a2fc41b78afb1ef22be425b8aeb094204c44f88ab30b961afc0f9826d052e2bb40308339114201648c78908852f49046d041f3804212d42ee854315f62fc457c8051078a4f8c23b87ed099e112c76087bf177e11ca0f0c70b1d820b040f94131802e27c457984f10b6240444508fbf225a2422010c88d0041036600b8c5680430084021827105ea225414b82c6804322340108b5715e202ee500889518d62c244908b1e8043224c01085b101b204dc35f8813046a2d745b38a05005e2b6444a886712960bb2017c0170ec2084c787912d1142464476481e9076e0782010c893002e036409b889500422e2c5ae8b111e0a51f419a8dbd11420f7c1aa94b28043005c44a802101b204dc35f8813098244b4450802f16ce270458d8077065e51f42bf8130805f005c450912d02ea23ec01791970c2500be00b88a1225a12642928f0f00ee02ec0f28ad9166a084c0179215006d079600b8fbf0af502ee00b835501762b42010c0d90d7e225401082ab14222e2c588900f03ca0d6e4908b268043150c01085f70eee123a155c017026e130480781e5225a22840ba81fd16ce2cc458d82ab2322478c1cf417582ea0abe590823392422c2a0bac0170a9a3c146de8fbf04461dbc2568355160903661198af90d7e0084449801713e2049c581900f15e613c44508fbf00ee22541b78aeb02ea19641578aef08b60ce400b8227026224ec82580d8855f204c2fb854304760eaa119c5b11dad04de44a836e80432234449802080ff0ffc18a406780ce07a2010c89506de00841388523058d008644a823300422d5c55d8b47161242f49894021846622541b783290042284409b8b8a804308cc44a86bf00422b340068ae923ae2c6a010c0170466225435f836f06521304450912d055e0354010835b065e21744a5807f18ad0d6e00b88a1160a3b7c1ad42af802e2af455a8f05055d0e7e098947c8043005c47d832906de44b445084c11026482c0f280210c261efc32888bb09ea2cd432182afa8fa3da409841e591f6204c3bb85431d1a114418f8e4b058a079429782af093508ce44a86bf06522acc57984f115d6040c2cd84771f3603ec5768e35073e08e46ce413795862d74588854d020615e2033c0d5026e17ec2b984490a55008600b83290932228403389e90a4a) (q (ReplayFast.packedGroup 6 0x2f242d8889316c502060008aff0f9a01de7518b0280cf005c040915f0325008600b81968033224c5ae4001803200041144019802e00645788b4d00022d2c1fd912d14020d5c0358b571aa2028200cc0010032403c0108582806300c4033802700ed019e43f8066804347e45bb4019800200641b782811122005c000801906de008444a809d17022e4c06a86e5112e2704441409d80320dbc44b801700320004010836f112a02e406a863b013a03f43a388a11dd623dc3ec8cb3121103f600b863b16be153437c40d58c760cfc64840b9941a2de444b86e5139201745ad4019802e00640008b4b169a2bc4500835700d62d5c0188d5107f602861118c6b163e248427088a316120fb444a8745095a32245a74019802e0004a128017000200847cd80190b8602840178b808143170c50684bf05021ec426a4019802e002c00b80010042028445e8031003209749d5806700ee1d1c0fe91f916f1028600b80011f36008445e803104ba224c02580a100ce01dc62b893103f9028600b889300962284018887f00ee07f444a817480ef005c0f04019802e2284018887f11020cc41998019076e1d1c9ca856e80cf21f437586e900ee1372010c01728810006000827d00ce02841b78021051e16bc12d40218a8602841b780670b56000401082711f360b94188838705f609bc3c880d48143019c000826100421324372827d04e2028414785af050a0b0c05c40a18042019c000826109921b9413e80a1017309c41a280170ac6220a050c00100421324130806701721d2c17d874304e20cbc16385430b56028406ac89703cd02e600b8271017222f413e856b199d02e613884c90dca0cbc16380b90e161324372820504260bec3c8804f12660e9c14d84771c7d02e619782c70143225c19440678002098401084c90dca09f413880a1051e02e403380d506de0ba409940ed84de0e1c14940d589921d2437282f501aa154c2a880ed182e08342d980fd042a0bb4321822681fb19142bb40ed81aa15443a486e50e0e005c3ec87d71e1e00da06ac7490261019e3a486e504fa220403340a180020984010827d04e203b4050806b034e02dc0c886310a9e150c2648fdb05be035407e826f0e861d2c2fb82fb009e37b426b42dfa416064207ec4c9019e1eaa076c0210002132413e827104c203b41b780fd05be0ba62a6825a81fb150c26486e504fa22041988333067a0cfc07e87430e960bec17487d90e1a112c7cd82e5070e09bc2fb8897075e04aa174c4c90dca0ba437f857285d3005c4608645076e1c3207ec33d06660cc4372827d0e160d341db87d90f5503b607680010042098413e80fd09921d2c17d80430dca09f413882f505d204cc2a782f105ca07e63d881f885e3104447d8da10b1e1efc71042e9802e13243728c57050903b600b800104c244b40008271065e0b1c01084c904c209f407e874b0e86225c13e834d06660cc444082fb04c209f41db85730a8609f406a80ed04dd03f602184c904c203f417442ed8aa60edc2bb42e98672005c372943304e20d3417a82df0aa615441138f0f0b650b7e00b8f6481fb098413880fd04e20b0e19781f881fb0a142a684c90dca006200fc7a119de144c17186188033005c7878883225a228400f4001804200045a6801901fa0b0c5a78af105d208d400b874714020b7a174c017107a1a9c5008af1169e2ccc0248b470e8e0b7e6528b511ef244b40f589091ed204420ecc0170e8e220c895833303b107ae00b81791436287c20888bf085e13da0ecc06903d2268c2c8853b089e11ec2554049802e1d1ca2a8f79225a120402e85570ab231e4440814d12120f8425781d901a6245c1c78048829b005c0a640fd80022bc4010801901fa2d345a781eb05872d5c035835683d7005c3a38a01096e44b47bc81eb1102034c0f489091ed22c24a1c823788a620d20f5c0170e8e3de40f58883065e0ccc5848897002e1d1c8958a0128aa44b425b8b47065205fc45f801714021a9c31385f3030a00e469c8b1f1cf21864180417f802e44aca2a912d096e19bc50d91e503d224240bf85910876347a0f5c01709421d1c50084b7225a3de40f5888101a624247b48b09287201be2ab855900dd07ae00b8a01110601741978b470223225c58440fd95e2044428640d3802e3b52037c06903d226342c8845f090d017600b874728aa3de4896888322563efc19783330c3224242cd83010c7a084c1c6806e8003000402cc017005f483c0c84001804201640178a111716000402e88971622248478c406582de287c217405d802e0e0c59d85c7170628445ae854d090240447df8457186601740328f9b164e0e241ef876e80cb426c044405d802e171c2a6845725621204450838f1d1e03f4226859100ba07a41ef909a800300bc5c5802100b2150c032874317da00042ee80d30b96123456140d3800217740108059005e2e2c0328bed0e86150c24680d28003008402c802f171601945f687430a8612845c1800101db17dc0f3400196ba1534561838f07aa3c148a680ed0dde1bc400040ed802e2b0c5ae914d0b62153406a85710c62189c782947d11062c441988333073a10c42198f250b36196407c831504a631240768b2703d608140364065942201945ae82c30b9608dc56142c39422034c11bd00f0822225ca15835b1621034e00b88a11422) (ReplayFast.packedGroup 6 0x197c6be889316ba11bc3fd87f9000d006e00b87591b8a00e43158637141a42c41118895005e2c3a003c017187e197c2aa80072401006600b80230036286c8588039003201ee00b8bc90045006659d8019002e155433785bb0c1201ea01cc0170fa618d445d4027907a341200dc02307fa006c01c4025802e19bc50d90b1117a469c1bf81fe8037008c1fe80250efe006c56188951622224c5ae866f1331009600b8023080e286c85883fd1f364b9445f8b270a0618d477994b28047005c08c8023173a00945c080ab168a0fec0138017171644b43af8a2515d2084c8c89215097902ae00b8023173a1284055800d088102ae00b8023004a2e045128b8b173a0464000856115d203cc109912d07f64644113898b1d0a3e6c0a74025802e008c5c58b9d004a00042058ca51732465c05540239f36008c0f0801716fa2cb445f84cb112a2c5a0f0c0170002009420588bd1a0a1efc0e2c4b3015f0e442ef4023815e3e6c01280010ef2008c15481c50d7e204c10b8197832e21aa0e2c01711261afc8cb845910260e2c1d59259197e106c214885f0f2a317a0c6cb25161e0fac39240238ef2000420584b3139a008c35f80ab1126287c1b5840921c6004c05182f281a30f2c58e40238002102c25989cd0ef2008c2f4854301a2104c0098259063a051c64a889505aa0a7425c86bc81a3102c36d8ecd085102be00b8f9b004a00040688b87117a02bc0a7c2a90319034600b8025023200042b0814f06f6287457282131b1e22fc3df825d0fb21f5c31392c301a208c489b83431eda17cc11385010b561c2c06587451e4a2d8a0a7cf9b004a053c1548211031b1efc12e8813031905060a08f9e829f084400080af88161efc12e80ab90260e4421680d1197e126c18a407b802e3efc62c94b280634b0c2f94025804a2e2c018803991262d743378017112a130a018c031004a2e1c5c58723015e224c5bb896b0071009600b8031004a2e74013c00d08c9006e00083b90036279c027807b0d3a044c1ec8012804b005c0188119029e009c3bc80250552129422087bf112a204c4358527112602aa0cbcd6b0f6902ae00b846f002211a446581c50911009e50e8b2d0e4a2254741402591260004013875f004a27f444a8192804b005c45e87c5112a02ac01289f906e227d2013c7230002009c65280ab112a03560c980d5055d064e58e8921160d02ae00b8779225a286c2a185e9092e22f4391825d0fae225412f8291139e2534055866f0466430a055c017119a18241da947900fa202c2aa80ab0a1213a20a7c0310326053c5be889519b2224c282414f864e1de40c987231126005c237801108d2232c0a78ca5010a2d6a0a7c0171d4e18ac3df814e83273294057889511261c8c0008b6301aa02145a0807b07b902be00b80af1179021600b85550cde27ec62c8fbf0c120212057c7790f7e09744098dae800f001c19d4031823202bc5c580311d45036e031820f060e27ac1a584250666075472a80da81fb16ec2aa80fd08c6479201cc01716ba19bc2aa8b77002218ac77586ca80632844000803900622c9a01cc017007205d66158b76807309743cf87bf170e1c8c01c8b3b01aa0062057c0170232000405780f3117a005c574912d144a464450d8227042608c40ef8fb5068618ac38580cb1702113c2f48b44815f02bc1084131877a0f6c36a83ed1e1502be08c8f9b015e1d8456989ed0f62225456840af802e1f5c3ec87231436009c12f822303d225dc4a8894902621c940ef83bd12420fb431584ad0ce6233428480af15a2351c0ea911d02c2225c308855515b102be00b82131a720d0c05788810c2104c656980170fb2286c3eb825f12ee259c10991c904263db4189827b08a6093a01cc8fb0eee00e42a190291c4d046600b8af9179204c4136889515d62c0c57c800115fe05d47cd8e3502321d7c5778193002e224c26841938ef2102c2a185e9092e064a011c5e90ef2008c0e34193802e2bb403088cf0cb21fb418a842b085212140b78c111a61046600b8aed15fe2bac57c89f119aa0ce403088cf188a19643f681931176179c313842902de046467583b30e1105d657f8895032e05d45814197842204c43bc87bf04ba204c6d7814915ed04c600b8af91792005c57c889515d62c0c4f88aff02623e6c5768e35067201844678c4519aa19640c988bc8233046450f925883271fb4000872304ba1f143eb81e9138e202c16b83ab08361112098c895160604c40bac89308f904c600b88bd002e2be458180010f8a22fc57f87230c4e086c01c8aef01aa3b5a07ec0d50daa27ea01cc7770bd200e49bc8051139a0e6c746831f0025035600b85bb0aaa47944fd8fbf23be0b9c04240b9802e0d840d388828143005c78d402f865e46fc1df8017095a0fcc60f90f28003005c017826100022f2415a409d802e153c27140598c72027a017c017000200bc5a68bc916a500be00b80011f3600bc5088af9170e2c9c1c48059045a2e0c45f86430c6219140c885830e4a24849528ef1062e1d6c1118f79183e15b44b180818de244fc1254059802e0164907858280b32c9c508803192422254588402f80023e6c0178059002e08b46a1838900be2f2400b912d165a2e745c784b70dca3de43b7402f802e00bc0008f9b010200c43ac8b2d143a2e7444a8921162d00c600b83890062))))) (q (q (q (ReplayFast.packedGroup 6 0x89c148822312a600743538023164e22f429b803116ba15546f480cb11060d0c27182511d560c3428185108063223c00c40238032224400b8019032200240038b8300162e1c00e888f16ba15544798a11216200e450d822700022c441b388830a3a138c32b88dd020a2b7c59d8729036e059a00ec017001200640ba81908033005c0048af9000e2e0c0058b87216208b450880010ac22e2c9528439119a2e1432c801916ee3e6c59388bf1de63a8c31387d3004e11542f9844508520ffc9ea92c3024a4b9410280908033005c61788cd035642c45088cb31a020fec02d94b3044e457c171899300b1002e00b800b0d7e1e7c004801d16ba3e6c59380190d4e2e2c41e800717062be450880010ac2008600b81df1d4613f445190111cf23bc425683e112f225ec4be894f0fb6018c6d682c10c8e075424f85bf06ed007635f879f00123e6c5938b8b107a2be450881df1d4613f444b8b11087a09940c282c1124900660048b770292005c0048f9b164e2ddc5c5883d000e2be4508801d002249fc5ae80a7117e22f40e78d01003218fc26587bf124a0b043f68b111b5a0d2c65f842d00ca057406281ec803b2c9c5bb8b8b0d7e005c0ef86270996015c5884019802e2e2c5c18cb307f628448018b8502f6097446688cf01520aec335801d2965002600c8021001206841fe8b7c80430064004819100d60974753943a8013005c003800904ee006400480071a8600042b08017006608b4372805f185a12dc89683fb00423da4a5d889700ea004402e814d00dd002600c80071f3600245bc8afb17262ca4011801703be3a8c313862b0996097402b8b128013005c7cd8019000e00042b0874700be00245818b8116620fec05581df08ca189c3158065000610a41ff8409006206740098795037e502c05f403197720acc58d83d307ca134a004c0170e8e002457b8aed0036138473e80208013005c3a386e51ef220f400d84b7009200848ea8061002200c433584e10d6e2c840a6800880c320f4024856100c1012600b83fb164a22fca01804880c31d1c00d802100c22c941f788a280c3005c3a386e5003612dc034899d04be25bc113893b00423da40f4843f1ef219ac27088cd11a24dbc5958b050fda0f940d182a328f201dc030807d15a601940ed91450136140203bc017160a220c03b80cb00ca10c495b811c811b005c4418c23011a032a055c017287d01f600b855b0c56137c3064061910203a40308e9680ef005c315824c80c3084c2019037093e10dc2c840318dca1d1c0088b5b0062017444080d280af14040328bb88047005c50a8b79253600445af8e7d1aa244b430481e9046e005c7df92c08033006444780190046001c0c883fd16c615544488017179213ca011c01900d61afa00cc007003209b4011822d00be01841fe8b9d00923e6c7864031802e12dc372912d004207a411382371106347c24180ca8047005c00c86a7000e00042b08f9b00621d1c02f801b00462c0c23288bd03be1f5c313805700ca17cc25984291ebe2f842098b1b03b6004a02bc0170e8e22f43eb86e5003609b450d8057044e259c03b8b670baa08c410686b5052d01ee5f081da80ef005c3a386e50aaa44ac441832f0196120c735909b0495008e00b883d04da008c2058049194a2cac25980650852196420988d105f2004a024c01700363c6c00b87470dca3de421f8021010625dc3ae88be8047005c3a386e51ef210fc25b801b004e2bb40118a1b164224247b4860e80633e6c0038b93002e001c50a86a700021584652912d1d4635245c687d70c4e00c42f984b302f22f841d54031800e2bec5948ea3142a20f4000804916be17540188701112e09945894031802e44b450a8ea30fae286c148894d00ae273c11382231f6a3294118820d11461ad405083ed110629cc19980cb0ce600c2024c017225a3a8c3eb8a1b0522253402b89cf044e088c7da8ca50cde15544418333019600c600b88cd00fa05840ff84db0c21006e00b912c8033005c00d800717da1a9c000856100be44b400c8b9315d21b94109919113ba077c1188343258616ac2ea85e9110217cc5b38b451842076200cc0170036001c8968bed00be006435380010ac201240309127087e12dc57282131f363c346a48027006101861fe8b8e8093005c003912d17da017c0008f9b00c2012403b8ad303d6028401040778baa0e8a024c017096e1b947bc843f107a44b4353856100ee084c1d185ab0bda3b94010804916420f5c55e40498dca0124037805c80ef005c8968ad915a639e46a4890907c2176c9ea406196522b841c28d488047005c372855511060ccc0bf401b8032001c5f680011a8627c45818bf115f62b3c25b85a728aa006c57985d51f362bb40118027081611fa013c0170642286c0f44023802e2bb45818f7928aa2b3c2d389f10f3e225c5758e3501f64f8c0308cd503e619d4474401b802e2c0c7bc8acf0b4e27c47cd8aed1cf224240bc8cd5143e22fc1f28637085e1c5200cc0070032097472d918d194a2b8a00cc25d00ed001e446801700460bac01180070036006403d801716ee42c4013402f802e0d4a013c3fb1286005c5bb80270c1222fc45e863f0f7e52cc0cd80ae804f224c93f401b8002001c011840b0032005c2599197015d006600b8026800f005c01181190e46006400d8b770c56) (ReplayFast.packedGroup 6 0x28345928add14b61d540ef8b0f0c86191431882111a26028448d8b7b124a026410783df16b601b408e80888133019404c4097812e2d2a03bc0030452000c03b80d7970202fe5d781de80ef09b40018f9b01522de457b8b4b141a2c9405f81df0422190c322818d1146248468980a101ae35cc5bd81c90dda0aec0e980770c2e25042838c5d001607dc12540d796962bdc0ef86310c8a190c3138211141a002437b883d0f3e01944928bb901320f7c160844516b6272406c8ec90cb2165c1988618817f2c9450682810f622c3a054c83d0012000c7cd86f7043e025a04ccbb91e02140204bcaf114022d3c58f81df04220fec08280a71a2602ac31f83e1124a24dc0b082c103a23462015c5fb048e3172001c009000609c402182f70992025c17d8f9b05ca0aa452d82c7112e0a1404c828505ee1f746fb813d051e0c9440b8819090203c401580652816066204bc4c905ee010c7cd82a9012e0a1401fc03f0133391c16c403f8fba0f2401f8268812f0aa40fd81db0f0a1f7406e811a81170fec05480968007002441e80031f36022c5c98b81144a2c0c574875503be189c320863f04221efc04c8b67017e2e6491681d301ae2d1424080cd1d3a0f8411e8667106a388a06bc46d0f060c0c81040bf84221efc51282a90dee20f43cf813d124a37dc3f683df18322d1204ccb3104222e4c574875503be189c51286f7211e225c5a28b1b065e0994135820b040e2494066823e81173e6c001856100121bdc41e808b01322de457b8a0d16b62c9456e8d13013600843aa86ed0ffa1e84852812c813300440cb8099015607f405f81051a261d5414f894702d6474c1f581bf14322cfc5b084810cca035a0feca1515f6029c5c641bf9c8e2bcc50280a6832f0aa40cb408b9f36022c50688970319022e7cd80090552065c0df889700c213040f59311011602a437687fd0a261d4c3968c4d07f60aec171861683d72bf4a0c88a3165506fe3c18eb6832f04f43f6881924c23c2c32c865f07ca11140328f22817f2b8c7238ad881170fec5c68b13057602a401181e8800700247cd82a90116000c5818af715e634043f6813d1b69000e0458f9b00121e140cb8b8103be0844313862b0f7e0e9473380dd024a000c28d869f0f2a06fc05f419783fa022c7cd800904d20aa43c2826d06a200fc8e981eb07ca352410886270c561efc1d28e6701ba0ada01fc7850fba1c6c0cb8e6701ba08ac5f08e4b10be00fa0fec00902d708443df8df681331334595408b9f360aa4004878501162c0c57b8afb15da225c575816b198241a457e408b80123e6c04585610dee20f444b809917262e045128b4516362cc43a9832f2392034c0ef8211058218fc1118399124a03341f3409980123e6c1548897013205ac0f6ca0d031905ae045846b023605ac3df8bd51d4e06e20b5c08b08d6046c3c294130646392c0dc865f00c1046e3c287dd032e0f0c7338be102d6217c08d40998f0a41a418d818d00c2196432f809917aa05bc20d842881331c74102822b013107ae5bc8d730392095c5bd8b39164a38b462681ab019a037c32941b982de106c21140b98e321c7c3df8bd5040a3a9c20d908d1881026604c841b1c95025e15d81e880f3144c9b7809719dd0026003800900d609c40c8888f050a155405c403d86921c92004c00704c207ac7cd800705ca010c13882f503b222540038f9b05ca010c13882f503b2001c0218f9b05ea098417281fd03da0a14264803d000207fc337821103be18dc0048078832b00040ca840d022607748a192b70372496442b86da832b2f843da83ab2142162a095c5430f22013c09583d91eae216203dc28503fe1554021866f0992065403d85ed0bd2083413741959c4e21a41a7407b850a07fc2aa866f099201ec1378195041b3eb4147407b841a085403d8212842b103408981dd22861b740dc92b684272f8400985410dc61b640f1851b17d508362a1893321ba147c09541ff881607ca0fec00703b507ce259806506ea12720f6c00704e23e6c44b82e5045e010a0ecc7b1058d00f600382f704c207640c881ed007a0ad20f6c00703b2064417b862b00d60b720ecc00704c207640f5c3fd0569066603292b7228a392c0cc844500060ffc20484d883cf1fb478541e18c4e077a0eccf9b000e0b9402182f704c20bd40ec81b500361324142804305ee007444a834883b3001c17b8f9b1126001c13084c903b2076e05b821083b30b9402182f50036196432f80651b1610a200dc0ab020a509c256801b1aa20fec11140ef865e04ca011c02301de498478586690549005e00b84e2839f005c2684165802e05920dbc017083105f600b817c835b005c25441a3802e286a0d0c017035904b600b812c833b005c1aa417f802e1bd20bdc017234d05d600b82e082cf005c1464161802e38220aec0171ed1053e00b8914823b005c7bc4105802e32ca079c0171f7d03a600b88048157005c27040a5802e3d7a04dc0171cf1024600b8ef280fb005c6de4077802e241a03ac0170a3901be00b80a480d3005c2b64063802e51f2030c0170b49017e00b8cd480bb005c96c4059802e250a02bc01722bd012600b90b08063005c3194023802e3b6200ec01718ed006600b8c1e8017005c3d640098fb20a1a003c017000e00245088af91706002c5c3822d216200640c880391436)) (q (ReplayFast.packedGroup 6 0x18d41f08027130e267c0b082c10a760d2c09a8edc815300242ea878503be084431387bf20321614733885f078501c6004889700e201dc32783c2812f002c0018009008a025c6ed40a7a01e0dcc58f403b9402068c0ef82111a260c8431386350f7e074c0f48b511b5a41640e1803b0db5025e004800300163e6c04b40a5a01e028e58f8a0115ae077c31a8d13077a036c0134097808a023e44b807080fb28545948079a7e21c92038d00f00cb2c7c50089211611018e0858047048242bc399405386ca120c04740518b76387a005c0090016000c05280630eda273402880530816103c1628bd5014e025c009405380a2014c4e68f9b0eda0194009807d112a0b54038808900f2062c0544079885210ac0b7845c80e30964a5440658eda1504209842902de0b447254051939a3e6c3b6854300a20b14131831906463a22028c543139a1db40328051065a02241688e4b02de0dac03c842880cb151c4e68065002601c40a387dd0a1e2f52032cef908260c3c12a831480c73e6c3b6806300ca105c0b980a30966061c20793172409028e0ee8173082e024c3b685430bee0d6411d86db17aa0b1416684c509da061a032c0630eda273403280a7002601f420782c517aa025e18c886d0d9e21ba03ec9cd0eda004c44a807d1f36224c04b80a902de0dac8718741014604341e940a98eda2f542fa831907c5029e3b685410826025c16882c4812f10a4215816f262e28ba03ec9cd11261db403e801304b201c46a58bd521c6103c1b5407d8eda1504209807d02c60b1203ec76d083e10a40b78bd480cb27340318f9b0eda150c2fb835900ca0b4404482c51c9608ec1b58079882613b2032c5f70a861db444a8933009e124426b801304b201c418e871706b9018e20585ed11c216147e68eb501d60f3a01ec07d0edd002e001800900160bd413880431f360b943d882c703b6008e3ee806506f23ca40788013228a0b14259400b8046000c35380090dee002c5c98b57144a2c0c7cd8b31007a2d9c4e084fb0b62077c10886270c8a01e45cc86ed0f961cd40e991c100c625144ad89b306620ccc065848301ca166c0d481090cfa01b46118755043101e63df86f7107a1e7c1bc84151e5224941ff80130572493c20b8e4b07ca37bc18a403d800610440ef8627085201945cc889716062c6c221832f0aca4702005c0230006002c4f88af115f600f457984f10b620d340798f9b15da344c2bd82b9058a08443e5924f15fa07cc71a403d8016000c7cd803d00c336d478588971c69002e011800300123e6c04b800b00c228545c68b29169e2d7c78282110f9601f43ad88a280c31a9c37b883d00f2029c025834d0422077c68980a109fa01843fe82bb26de074c100896102f901865b0892500c201f40b081270361029e4fc8b21037a2cac78286ed0ffa0d9406c833106660d3415d81ad03d204fc62e40798d4e20f45008b1f168e2d4400fc21103be0aec1b28d13013613f404185f312ee06140c183451a8e0cc41998755003d002e7cd800b165228544908e3880c32b1c49282c100d900ae58e8b2b0ea6033403c400b8006008c7cd8097014e16343538897069a018401582111a260284628814f0ed207ac46585070a161bb415d81d301ee002a015c061069a27e45828b2b26120cbc0ce82a10576470430b802b03d1029e58f8ff91e160fac08840a583be189c2594097800600243ee8f2906f2004c20b81df0c4e1112045c54301e900f603284110852103c16283ab055a1fb420e402380060024011803d03b5008e7cd8003001201142b086a701162e4c5128b0316622d143a981df042213f4011803d16ce2e642dd80df019a1f2c2f980d3014a017c44084630271022e7cd800300120114011803d04d2022c57d8af315de36d41848afc811700f402280a70046102c25985610d4e1bdc41e808b054e27a405c8097015202ee3aa875315a9025e08b809681732cf45c68ac515c20aec0ef821109fa17cc0c28c86815331a405c8241047a02a437687fd02ea1e843b1812c812f0a9c4f48b2116be2cd45b08ad9157a45a468980a10f423aac85287e681170d4402285610d4e1bdc41e81270bda238475a858503de03140e3854b044a1d0c9fd93c509fe08e4628834511020ccc045809701e602e459e8b8d165203a4256863d08f216d205cccef01530084595409796be33bc5b0408b81a2054c677802116c100f604b80238816011444b85d522c210440458023085600f415f815f0a9605042d440a78816029c054818b17a902a63c2840b09660e940c080dd0cb2104c0929261002611d43f680e6814f011420580770116025e0ff82688117102c44b85d50822047a03bc8e103023ad201ecbd5031e3782011c40b0baa104475a811e8007008c02182f500063e6c17288950079008e0118b811f36000c50688950319008e0a48077004602fa03bc0a90012000c3b6808900462c0c44a8b1b239201dc04b40238012000c05480891f3602ec44a84c1039e07ac053808b00462c12054c0a9017e02a405c80028177224c00140b98186087c05d40a98012000c1e180a9001a08443df81b91bd502a600480030786106c2a38f9b1126065c144409983a6491c0f44097840a284a044c5d914a63f4a03bc76d037202e2001c0030452000c06b8f9b00ee000c00486f7107a025c0548b7915ee) (ReplayFast.packedGroup 6 0x6c005800306de00241388f9b06220bec00080350bda010c03d81e12482065200dc00300363e6c1ca401b80362c0c0058af315f60024353800306de0d4441e81271f3600147b083930076013c57784810ea616ec0a6800d0cee344c0f8403b80063e6c00283931ec2049c00d8b0300162bcc57d80090d4e0dbc1a8883d00022be425a803515de12042dd814d001a19dca2a81f0806b17b4045879107b2193c095400d8b76003200dc0031f360e22004c00b00120a1417b84c9008609c4001801b1f360c4415482fb007e08a200dc00b0012132413081b505ee010c17a8f9b00360b92006c14d02ad002e15580028013000c7cd80148007000c4468009000601ac16c8129034e064426486ed00c60514142400980062234001819100d604a40318009001613bc8078b51169e0034584400980ca000c0c881291f36018c0048045007620f403586a7112200d437b84c1034601540ef82110c4e18d43df87cb00e601445af8b13037615548f1832f04ca19b40bf823e80e71e140c080dd0e3608141158e4b04ca217c080858480ab2ca45908b050dda1554077403b80ca00240228063000623bc7cd812900d60644462800b038e0ae403983c3007617b403b8055059e13040d1809912d201e40ef82110c4e1cd475a858502b607bc06281c30d6a0dc421084251616118c16d83f880f32ca45908b05163a124c569407781a2025419783ad1932077a032c003111a000c094806b0322018c4488569065e077c3158b5b0aaa1462031c88f0005014e41981de80a30a9c37680bb00a2155461180b51bce0cbc3388ab5160e2b44240806280a30a9c05d89e9166a2c2c55e8ad9019a0cbca118243016a0e0402389e320d6157481d820702a100ee5c68a1916c22c5459f849315c500d65c68b61162a2cfc1af8ac6801b0cbc05a400b9122000e005800300e23e6c029803b00160034142834923c900367cd80530006002c807806515e1000e01d8009006a1db4391800b000620f42a38f9b00a6003404482cf00a201dc0bc94c480ef03ec03c804316ce2d1458d8ae9159a2e640ef8103065e489c31a89e30506031c1dd40518a8e0154028400d80a63e6c00480350a8e00ec391800b00061bdc41e83c302f2193c03b82a7098201e40218b0316622d9c58d8acd001a077c2aa8103065e2e6431a821102fe082c14187cb084e08fa03cc07904e20b941378285217a0b1a03cc4c108fa064c06a82bb013204c407e8b2080a301443b689cd0bda36340f18bd51426392c2a582cb05a20b4c75a4053912a00d2028c5ed0a8e1db402a88e1038e03742a581cc8077224c01ac00b0006002401a8271008613247cd82e503b600ec10e82f505ca09c402182850f620b1c33787dd008a0a3c0288053054e387a029c40d0bda07740899143256e49643f6834e80a30a14022828f0fba3ca40548be10026389c65f87b509ca0cdc70f403b85ea07e201ac00b00061a9c00486f7107a3e6c01a805300a201e411a803b03be18c409d807d16ad01465818afb15de014457940798dee20f403c8b93144a2cc45b38b450aaa1d4c24085bb03be084431a86371842328c3388085080a12b404183e10446273c0e983df0119021606f909b07be249203cc83d00f228545af8b3d02a6077c1088637010a03f40e9407980c2158435386f7107a01f4153812700f101f60ef821100f218d431b90230752344c1908435130e267c0f480210a760b046d68b35069604d414c40798346077c1088c51077a344c1908635129e06bc0f4406196522c840288b1c80a700d47cd800b0006002437b84a1008a01845818afb15da2bc457986310cde3c148f2933d01ca0fb41f7805280c301140388045027620f402286a70dee403c01d8b47140227ec3fe8020809f1e0c2a1808b1266013c1d385211f1e392c0f183a08077403c58f40359f36002c0018079001600d46ed80351f36023c00540359f36000c00485d5112e00d457d8e350a263c2c57e87ed0fba32fc0e080b0806b225c7cd807d000601842ea8897001200ec7cd800b0dee20f404982cf03460ea401a81df0422344c62886270c6a10d44908585124a2b44062820f069500d605d805503362c745828ad304d6090c01a878718de09fc07c89af156d024e00180610baa00ec346809300121e140ef82110c4e1efc80c858503020ac405e85a88077002c0018009008a04ec0018009008a002c6ed8003001201143c1854300c23e6c00580970076225c053403b8bba01143c1854303be18c401d40978bba1a3449e8b1f0a9e355455b81dd022a1b6c2d482ef012e12e44178718812f24e40aa40619f36002c001806100f3077c313863116ae175444b8585018a110a038d00f16ad01867cd800b00e2376c0018009017e0182038cf9b00f201c404b8f9b0016000c00480bb0d4e20f405281a3075202e413989e9201e2b5c0518b1f1666077c68983bd021618d475584ad08f61b2205cc0bf0172344c62884350e4a225ca0c40b981720d4401540bf8baa1f745f080a9197e02c61958e4b0162217a052c6a7024e029415f82b9112e02a405c81df0c6a3144689802681732c745698b0516561d4c7c840a997c20702038cf9b00e201e650a8b29112e01e2038c0971f36002c00186a700121bdc41e8071015209cc1d489e9201e2aec58f8b3303be0f5c1088d130ea6))) (q (q (ReplayFast.packedGroup 6 0xc50e8010801b00047cd82bd0036001c004800305fa2cb45828fdf24c201cc32c840b05fe479c22a40018012000c7cd8001021e2c0c5c98b9d144a2cc400383fd0e9a077c313804904221efc98687d3000a00345ab86310c8a0de4113841507fe004c5b38de9006e032c85287f0802710440338501062a2f7c1128f40801b3e6c0878003173a28945988b030e9a077c02482110fa6001444b8b67001a034c9ea92c306660c341828188801b3e6c5988b0300062e743a6810f144a077c02482110fa600146f48561000e1a9c11385f3019615541d68017018a02b42968ddd1689001677385370306088a000c00d00063e6c00082ab03660e240028af313e2021c57f900915e20c5c1b287990eb63c2a000c00d06a2225c00a801900121a9c7cd8049000228545948b4f16be1e6401e400180921fcc3a6933724c200040ef82111a26314427e8021069a013c3b783f70025000699b874d00021bdc7cd89f9163e01141a6803a8033002435380031f362e3c50e8b2d16a62d8c1b28f0503be0844322876f0136344c0b082c107c201b492b401580063e6c4f8808715f62bb457f900915e20c5c99b83ed0f320d343ad82270032047403489650101004e08e913f04a244da006c003001a2bfc57d843915fa40247cd8009266e49841f28659112e0304205845506ea004c21483ff05e605bc18a8c9709d500362b0835100121a9c7cd8389112e0054006801f0092077c1088c5109fa00845af93b3004a0382010c0a101221fcc3a68027005e17cc18693d4803f3e6c1c480070dee000c5c78a1d16c600843fe8e4f0cde007a006c0031f36225c1c480070dee00243538b29165a003402282fe802b225c7cd8389000e1bdc2b0835100121a9c001826d0166048400681df04220284628862709fa1c941f283ed002a0a9c0148049005600bc59e8b5f1abe12b4539895901a60f34772402f804e17cc069887f06620df408e83b080571fcc1f98ee7158a072c111402998a22e3c5b1802116821ff418440159f36000c1d385ed1d6a094c110820306da277c14a81430b0900360018f9b06a200245948b2d1642018458e802b266e05ec205814d07ca00fc009400980063e6c019800905ea09c417281d9000600cc00484c9112e000c15a87f305ee34041424009800600cc7cd8015001207b400180331f360054004801b0052014c017826d09820044490800d165100a600180331f360054004802f00520134260818d0cca4fba017c00300663e6c00a8009003612c402481d727de06341fd866b00b249dc0488b048053000c0198f9b002a002400d800703f6048426093ef031a064c008866b0a6a00bc032401b9f36000c57d8e35266e2bfa008cf9b00063a0c3928b2c8013000c01988970012004403d40098006225c01980091f360054003800300ba0f940ef81710c4e31d4233400da66e498c0d5804907f6006c048806480130d440018033024e225c014800909420034008c00300123e6c00a8011009a084402480831abe05b43e98b250ede2d2a014c5611f3600540018011024e00cc0268057001a010403e8049005228345bc8b251f761254186913f03be4f5448f402980063e6c680866501923f7c014803080af3e6c00a800700ae077a004c003009a020c0048b4a810734048fc903c80f7000c5be91f916a50136001807b16c501060018033001a000c0908f9b0022012403d817b00fa010450a8b2916f24a6c0d0803080833e6c0a680410122013203ecb39078e2cf203dcf9b00922d6c5028b2107f602440558058801b000c5c7812f168200345b14077832215d41e440678822056202bc627208d011e2df8049008e077c0c1818504f1011e0bd804700ee019c11183f3095a3c2c02b839680cf19e4033407980920792039c32f01a601240eb807280ef1f4c29888c309f20f02039d27702ba018a035c6310a9e101c164804f24ee05742564067a07651fa032c04907f6016602c84ad1152088a031c4070072052a02dc24311be04cc3fa810706c501560bb8144809747241288210808b068c3a6803900921fcc99b87c7080e49840d58a050446097c4bf84ad12ba49dc12282e3008a0df410c913680771fcc93081ab009200ec0278223168e1f4c1b28167121500ee3f99261035625fc02583f505c64ec4033403784be089c4ae80cb01b21bc401b8219068d00d619782230e9a00d401d405180920152005d3370e9a1fcc93081ab00921e641a68051065e0fc47c587690016090c0344055865e3e2c005405193ea012c027c0490f320d34111404b835625fc4da840107e901163a687f3266e498433a83f5005e09040339083094e1cca005c74d0fe649dc005401389660dd4009403f85ae0bcc48581e68077097c113895d0432127c2d94035848e3a841b180ff121d006e3a687f3266e006c02d83f10015008e8e482c10421006e02c874d0fe6498c02d8d010cd605a4111890b13220b8c04f400f8c623f9c04e400b84461f840db884a8013000c008804b069a3eec5ad8b7d04122724024806703c9000e001836f112a000c1b78891003609c400180ed0036010c138800900060dbc7cd831105f6002c0078023016e3a8a011c27d201e008a007c1db0f0a1f7406e81810e36038c115905a8017006c13880031f360c4417d800b050a010c004836f0002098401a828f001e) (ReplayFast.packedGroup 5 0x223400040099f360e240008003165a012400480d313f2064444a8b31160a49dc0ae8893164205ec2568013044500267cd8001065e22545824005912a000600081910016087400584c900060ad40008005045a1d3c185828f016601dc17b40058016000401680091f360b9400182b509920b1c0c8800d050a0ff413082f5057a012410881df03461efc3e9822712b6003c14780050de20994102821904ce1c6a002c0051831003e00580010322000c0ef862b05ee0ad41fe82610c4e2612005c0110002064409d8001005a003c0088f9b00120af400386f70322002c3a6803903be18c431b8a0116120124108826506e20cbc002801700ea0eec1218e1c8017004400081910006002a008c001005a002400a8b13065e00440078f9b057a001c0c880030072077c8e483ad01a6189c3158205018a2de410891610a5a1efc5af81450e36099c025401580220004016800f1f36002415e80070dee06443a6803903be18ac31b80490422075c1118227000a2544006801500ea0d0c00b830d077610942818eab03a9005e12883e8802b21fc19780cb27221cb2008c001005a000c0048b17065e28745c7800f1f360af400386f70322077c1d680d30c4e18ac31a80c516fa08440119161124a2aac5b1400f9f36002415e80070dee0004016819100062ca459689f9160a0cbc01c80d30092089c4c58011163e24f4007809d0b8e033c0b240118002223c000802d1f36000c5968009057a2ca40248b05065e034c0c88075007227e400386f71642155402a805b163a2b4c01a8275156d003644780008017403c5a94009912200067cd800105ea09c4172804303b20004004827d112e00047cd82e50992000c15a8043050a1fcc17a804f01221d8c0bd84ac801300040218003056a13243f9834100123e6c17e8897050a000c7cd926113f6196420582ff085610a487587a30db100060018f9b00020af400386f700162c0c5c98b9d144a2cc458d874d065e082c0ef91c901a6012410882490fa6001411382231d42256c25682190486048c89f400b9f36000415e80090d4e000c00d800d0022005459489f9160a3f7c58f800b11be3c141a68050802b0044000801b00121a9c00b8f9b057a1fcc3a68317266e005493081df07d60fb4321864513ea089c11186170422256c1fb872d227e0a2c89b400b9f360af45948b05163e01ac005400d8002006c00486a70ac2004400c801f1f360004004800316522c845828fdf033e00342f48d771639007e00885610002006c00486a70baa003400cc015002f28544908b12802b3e6c15e874d062e4cdc0ef83eb13ea0084009c7d3042100460008f9b057a)) (q (ReplayFast.packedGroup 3 0x389c03f4007800222340018f9b04221efc0ef8627001a001c002800105fa00cc5ab807116364c3419780af072243bc20b81dd082a516487586de800f0004446800f001a002c7cd8389000e00042a38561000a002437b8003144a00cc5a28b6716361a9c2dd832f03be034c8e4820b009208443e985f3028a11c40fa823e801f0044006c00f000a00247cd83890002077c006862704223b2c0eb80a101221efc0f58065038a0632008c001000622345ce400f918a00140048f9b0712000c50e8e830e4900360048f9b0712077c31b804918a2028404880628017224c00040099f360e240018b2d0012001458280731662) (q (ReplayFast.packedGroup 2 0xc340058af3013605ec14f8953001a151c0028aef1c6a011c02f801d0d8d0036003800b15e6000c57f812916063e6c576809113e22bc4278834d0b6201e2004c003000e2bfc0948b031f362bb40488001023227c40058af3013605ec25680051c6a073c23e8f0b28fe01bc3f690070cb22bc45ef83d108aa) (ReplayFast.packedGroup 1 0xe61000600040d2800500063e6c172822f04e1000e0008137000e00040018f9b025204645818aff15da27c40488009159e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2398580 : (runProg 6 (evenMask 217) (s2398580,get4 s2398580 0) p2398580).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1719 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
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
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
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
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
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
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h58 h62 h64 h93 h94 h102 h123 h188
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u29 := (R u93 Z1428 93)
  have u30 := (R u94 Z1481 94)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u126 := (R u62 Z3158 62)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2398580 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2819,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z830 65),Z3917,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u93 Z1564 93),Z2273⟩,⟨⟨(R u7 Z297 7),(R u57 Z2928 57),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z977 u148 148),Z3989,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1754,Z2409⟩,⟨⟨Z481,(R Z3313 u126 126),Z481,Z481⟩,⟨Z1168,Z4060,Z1168,Z1168⟩,(R u7 Z1965 7),Z2554⟩,⟨⟨(R u6 Z644 6),Z3610,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1384,Z4146,Z1384,Z1384⟩,(R (R Z2164 u105 105) u122 122),Z2684⟩⟩,⟨⟨⟨Z35,Z2840,Z35,Z35⟩,⟨Z875,Z3933,Z875,Z875⟩,(R (R (R Z1610 u30 30) u64 64) u160 160),(R Z2326 u125 125)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u123 Z3085 123),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R (R Z1025 u5 5) u29 29),Z4005,(R (R Z1025 u5 5) u29 29),(R (R Z1025 u5 5) u29 29)⟩,Z1799,Z2432⟩,⟨⟨Z524,Z3373,Z524,Z524⟩,⟨Z1200,Z4092,Z1200,Z1200⟩,(R u71 Z2003 71),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u7 Z695 7),Z3690,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1406,(R u123 Z2202 123),Z2703⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2863,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z905,Z3953,Z905,Z905⟩,(R Z1661 u161 161),(R u62 Z2345 62)⟩,⟨⟨(R u65 Z405 65),(R (R u62 (R (R Z3183 u30 30) u58 58) 62) u190 190),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1076 6),Z4024,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1838,Z2466⟩,⟨⟨Z554,Z3422,Z554,Z554⟩,⟨Z1277,Z4109,Z1277,Z1277⟩,Z2045,(R Z2643 u113 113)⟩,⟨⟨Z735,Z3811,Z735,Z735⟩,Z1422,Z2234,Z2754⟩⟩,⟨⟨⟨(R u6 Z260 6),Z2901,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z939,Z3969,Z939,Z939⟩,Z1716,Z2386⟩,⟨⟨Z450,(R u123 Z3255 123),Z450,Z450⟩,⟨(R u7 Z1124 7),Z4042,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1876 u5 5),Z2486⟩,⟨⟨(R (R Z601 u5 5) u29 29),Z3498,(R (R Z601 u5 5) u29 29),(R (R Z601 u5 5) u29 29)⟩,⟨(R (R Z1345 u59 59) u155 155),Z4127,(R (R Z1345 u59 59) u155 155),(R (R Z1345 u59 59) u155 155)⟩,Z2117,Z2662⟩,⟨⟨Z777,Z3899,Z777,Z777⟩,(R u94 Z1519 94),Z2256,Z2786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2824,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z849,Z3921,Z849,Z849⟩,Z1570,(R Z2298 u173 173)⟩,⟨⟨(R u71 Z303 71),(R u123 (R u121 Z3028 121) 123),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z986,Z3993,Z986,Z986⟩,Z1769,Z2413⟩,⟨⟨Z495,Z3318,Z495,Z495⟩,⟨Z1176,Z4066,Z1176,Z1176⟩,(R u7 Z1974 7),(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u70 Z664 70),Z3633,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1388,Z4150,Z1388,Z1388⟩,(R (R Z2168 u105 105) u122 122),Z2688⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2845,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z882,Z3939,Z882,Z882⟩,(R u94 Z1626 94),Z2330⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3095,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u93 Z1035 93),Z4009,(R u93 Z1035 93),(R u93 Z1035 93)⟩,Z1812,Z2437⟩,⟨⟨Z528,Z3380,Z528,Z528⟩,⟨Z1210,Z4096,Z1210,Z1210⟩,Z2016,Z2610⟩,⟨⟨(R u7 Z704 7),Z3742,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1410,(R Z2218 u105 105),(R Z2724 u181 181)⟩⟩,⟨⟨⟨Z162,(R (R Z2881 u64 64) u184 184),Z162,Z162⟩,⟨Z916,Z3957,Z916,Z916⟩,(R (R Z1687 u105 105) u113 113),Z2356⟩,⟨⟨Z425,Z3227,Z425,Z425⟩,⟨(R u70 Z1093 70),Z4028,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1843,Z2471⟩,⟨⟨Z566,Z3441,Z566,Z566⟩,⟨(R (R (R Z1294 u30 30) u58 58) u154 154),Z4114,(R (R (R Z1294 u30 30) u58 58) u154 154),(R (R (R Z1294 u30 30) u58 58) u154 154)⟩,(R Z2061 u102 102),Z2650⟩,⟨⟨Z749,Z3820,Z749,Z749⟩,Z1427,Z2238,(R u62 Z2761 62)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2905,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z949,Z3973,Z949,Z949⟩,Z1722,Z2390⟩,⟨⟨Z459,Z3295,Z459,Z459⟩,⟨(R u71 Z1139 71),Z4047,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1895,(R u57 Z2496 57)⟩,⟨⟨Z610,Z3517,Z610,Z610⟩,⟨(R u123 Z1357 123),Z4132,(R u123 Z1357 123),(R u123 Z1357 123)⟩,Z2130,Z2666⟩,⟨⟨Z786,Z3903,Z786,Z786⟩,Z1540,Z2260,(R (R Z2804 u102 102) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2832,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z858,Z3925,Z858,Z858⟩,(R u93 Z1575 93),(R Z2302 u173 173)⟩,⟨⟨(R u71 Z311 71),(R u123 (R u121 Z3038 121) 123),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z994,Z3997,Z994,Z994⟩,Z1778,Z2418⟩,⟨⟨Z504,Z3324,Z504,Z504⟩,⟨Z1186,Z4070,Z1186,Z1186⟩,(R u71 Z1988 71),Z2579⟩,⟨⟨(R u94 (R u70 Z673 70) 94),Z3644,(R u94 (R u70 Z673 70) 94),(R u94 (R u70 Z673 70) 94)⟩,⟨Z1392,Z4155,Z1392,Z1392⟩,Z2183,Z2692⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2850,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z892,Z3943,Z892,Z892⟩,Z1640,(R u62 Z2335 62)⟩,⟨⟨(R u1 Z376 1),(R u62 (R u57 Z3111 57) 62),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1043,Z4015,Z1043,Z1043⟩,(R Z1824 u164 164),(R (R Z2456 u64 64) u176 176)⟩,⟨⟨Z535,Z3386,Z535,Z535⟩,⟨(R u57 Z1225 57),Z4101,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z2023,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R u71 Z720 71),Z3749,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1414,Z2226,Z2736⟩⟩,⟨⟨⟨Z188,Z2889,Z188,Z188⟩,⟨Z925,Z3961,Z925,Z925⟩,Z1698,(R Z2377 u102 102)⟩,⟨⟨Z433,(R (R (R Z3234 u59 59) u64 64) u191 191),Z433,Z433⟩,⟨(R u94 (R u70 Z1100 70) 94),Z4033,(R u94 (R u70 Z1100 70) 94),(R u94 (R u70 Z1100 70) 94)⟩,Z1848,Z2476⟩,⟨⟨Z570,Z3470,Z570,Z570⟩,⟨Z1322,Z4118,Z1322,Z1322⟩,(R u57 Z2072 57),Z2654⟩,⟨⟨Z758,Z3825,Z758,Z758⟩,(R u93 Z1468 93),Z2242,Z2766⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2909,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z954,Z3979,Z954,Z954⟩,(R Z1742 u102 102),Z2395⟩,⟨⟨Z468,Z3299,Z468,Z468⟩,⟨(R u71 Z1148 71),Z4052,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u6 Z1915 6),(R u57 Z2503 57)⟩,⟨⟨Z619,Z3545,Z619,Z619⟩,⟨Z1376,Z4136,Z1376,Z1376⟩,(R (R Z2140 u58 58) u170 170),Z2676⟩,⟨⟨(R u1 Z795 1),Z3907,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1552,Z2264,Z2808⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2836,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z868,Z3929,Z868,Z868⟩,Z1587,Z2317⟩,⟨⟨Z315,(R u123 Z3050 123),Z315,Z315⟩,⟨Z1000,Z4001,Z1000,Z1000⟩,Z1795,Z2422⟩,⟨⟨Z512,Z3352,Z512,Z512⟩,⟨Z1193,Z4074,Z1193,Z1193⟩,(R u71 Z1997 71),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u94 (R u70 Z679 70) 94),Z3663,(R u94 (R u70 Z679 70) 94),(R u94 (R u70 Z679 70) 94)⟩,⟨Z1402,Z4161,Z1402,Z1402⟩,(R (R Z2193 u59 59) u171 171),Z2696⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2857,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z898,Z3947,Z898,Z898⟩,(R u1 Z1650 1),Z2340⟩,⟨⟨(R u1 Z383 1),(R u62 Z3166 62),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1057,Z4020,Z1057,Z1057⟩,Z1829,(R (R Z2461 u64 64) u176 176)⟩,⟨⟨(R Z550 u140 140),Z3413,(R Z550 u140 140),(R Z550 u140 140)⟩,⟨(R Z1237 u29 29),Z4105,(R Z1237 u29 29),(R Z1237 u29 29)⟩,Z2034,(R u123 Z2629 123)⟩,⟨⟨(R u71 Z727 71),Z3754,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1418,Z2230,(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2896,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z931,Z3965,Z931,Z931⟩,Z1705,Z2382⟩,⟨⟨Z442,(R u123 Z3244 123),Z442,Z442⟩,⟨(R u7 Z1116 7),Z4038,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1852,Z2482⟩,⟨⟨Z577,Z3489,Z577,Z577⟩,⟨Z1334,Z4123,Z1334,Z1334⟩,(R u57 Z2080 57),Z2658⟩,⟨⟨Z769,Z3895,Z769,Z769⟩,(R u94 (R u93 Z1510 93) 94),Z2252,(R u62 Z2771 62)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u57 Z2924 57),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z972 u148 148),Z3983,(R Z972 u148 148),(R Z972 u148 148)⟩,Z1748,Z2401⟩,⟨⟨Z474,Z3309,Z474,Z474⟩,⟨(R u71 Z1155 71),Z4056,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u6 Z1923 6),Z2547⟩,⟨⟨Z633,Z3555,Z633,Z633⟩,⟨Z1380,Z4141,Z1380,Z1380⟩,Z2154,Z2680⟩,⟨⟨(R u1 Z806 1),Z3913,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1560 u29 29),Z2268,Z2814⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2820,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z840 u89 89) u113 113),Z3918,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1565,Z2274⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z978,Z3990,Z978,Z978⟩,Z1760,Z2410⟩,⟨⟨Z484,(R Z3314 u126 126),Z484,Z484⟩,⟨Z1170,Z4062,Z1170,Z1170⟩,(R u7 Z1967 7),Z2557⟩,⟨⟨(R u6 Z648 6),Z3611,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1385,Z4147,Z1385,Z1385⟩,(R Z2165 u105 105),Z2685⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2841,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z876,Z3934,Z876,Z876⟩,(R (R Z1612 u64 64) u160 160),(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u123 Z3086 123),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R (R Z1028 u5 5) u29 29),Z4006,(R (R Z1028 u5 5) u29 29),(R (R Z1028 u5 5) u29 29)⟩,Z1800,Z2433⟩,⟨⟨Z525,Z3375,Z525,Z525⟩,⟨Z1202,Z4093,Z1202,Z1202⟩,(R u71 Z2004 71),Z2594⟩,⟨⟨(R u7 Z700 7),Z3696,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1407,(R u123 Z2213 123),(R Z2721 u181 181)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2869,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z907,Z3954,Z907,Z907⟩,(R u65 Z1670 65),(R u62 Z2346 62)⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R (R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64) u190 190),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u70 Z1086 70),Z4025,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1839,Z2467⟩,⟨⟨Z555,Z3424,Z555,Z555⟩,⟨(R (R (R Z1291 u30 30) u58 58) u154 154),Z4110,(R (R (R Z1291 u30 30) u58 58) u154 154),(R (R (R Z1291 u30 30) u58 58) u154 154)⟩,Z2054,Z2647⟩,⟨⟨Z739,Z3816,Z739,Z739⟩,Z1423,Z2235,(R u62 Z2755 62)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2902,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z945,Z3970,Z945,Z945⟩,Z1718,Z2387⟩,⟨⟨Z451,(R u123 Z3256 123),Z451,Z451⟩,⟨(R u7 Z1127 7),Z4043,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1889,Z2487⟩,⟨⟨(R (R Z604 u5 5) u29 29),Z3500,(R (R Z604 u5 5) u29 29),(R (R Z604 u5 5) u29 29)⟩,⟨(R (R Z1346 u59 59) u155 155),Z4128,(R (R Z1346 u59 59) u155 155),(R (R Z1346 u59 59) u155 155)⟩,Z2121,Z2663⟩,⟨⟨Z778,Z3900,Z778,Z778⟩,(R (R u94 Z1533 94) u126 126),Z2257,Z2792⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2829,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z852,Z3922,Z852,Z852⟩,(R u93 Z1571 93),(R Z2299 u173 173)⟩,⟨⟨(R u71 Z308 71),(R u123 (R u121 Z3029 121) 123),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z987,Z3994,Z987,Z987⟩,Z1773,Z2414⟩,⟨⟨Z496,Z3319,Z496,Z496⟩,⟨Z1178,Z4067,Z1178,Z1178⟩,(R u7 Z1976 7),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u94 (R u70 Z667 70) 94),Z3635,(R u94 (R u70 Z667 70) 94),(R u94 (R u70 Z667 70) 94)⟩,⟨Z1389,Z4152,Z1389,Z1389⟩,(R Z2169 u122 122),Z2689⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2846,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z884,Z3940,Z884,Z884⟩,(R u94 Z1628 94),(R u62 Z2332 62)⟩,⟨⟨Z368,(R Z3104 u122 122),Z368,Z368⟩,⟨Z1037,Z4010,Z1037,Z1037⟩,(R Z1820 u164 164),Z2439⟩,⟨⟨Z529,Z3382,Z529,Z529⟩,⟨Z1212,Z4097,Z1212,Z1212⟩,Z2017,Z2613⟩,⟨⟨(R u7 Z706 7),Z3743,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1411,Z2223,(R Z2725 u181 181)⟩⟩,⟨⟨⟨Z163,(R (R Z2884 u64 64) u184 184),Z163,Z163⟩,⟨Z919,Z3958,Z919,Z919⟩,Z1693,Z2359⟩,⟨⟨Z427,Z3231,Z427,Z427⟩,⟨(R u70 Z1095 70),Z4029,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1844,Z2472⟩,⟨⟨Z567,Z3443,Z567,Z567⟩,⟨(R (R (R Z1295 u30 30) u58 58) u154 154),Z4115,(R (R (R Z1295 u30 30) u58 58) u154 154),(R (R (R Z1295 u30 30) u58 58) u154 154)⟩,(R Z2063 u102 102),Z2651⟩,⟨⟨Z751,Z3821,Z751,Z751⟩,(R u94 (R u93 Z1456 93) 94),Z2239,(R u62 Z2762 62)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2906,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z950,Z3974,Z950,Z950⟩,Z1727,Z2392⟩,⟨⟨Z460,Z3296,Z460,Z460⟩,⟨(R u71 Z1142 71),Z4048,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R (R Z1900 u69 69) u102 102),(R u57 Z2497 57)⟩,⟨⟨(R u93 Z612 93),Z3519,(R u93 Z612 93),(R u93 Z612 93)⟩,⟨(R u123 Z1368 123),Z4133,(R u123 Z1368 123),(R u123 Z1368 123)⟩,Z2132,Z2667⟩,⟨⟨Z789,Z3904,Z789,Z789⟩,Z1541,Z2261,(R (R Z2805 u102 102) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2833,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z860,Z3926,Z860,Z860⟩,(R u93 Z1576 93),Z2304⟩,⟨⟨(R u71 Z312 71),(R u123 (R u121 Z3039 121) 123),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z997,Z3998,Z997,Z997⟩,Z1780,Z2419⟩,⟨⟨Z506,Z3327,Z506,Z506⟩,⟨Z1187,Z4071,Z1187,Z1187⟩,(R u71 Z1991 71),Z2580⟩,⟨⟨(R u70 Z674 70),Z3645,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1393,Z4157,Z1393,Z1393⟩,Z2185,Z2693⟩⟩,⟨⟨⟨Z88,Z2853,Z88,Z88⟩,⟨Z894,Z3944,Z894,Z894⟩,(R u1 Z1644 1),Z2336⟩,⟨⟨(R u1 Z377 1),(R u57 Z3116 57),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u93 Z1045 93),Z4016,(R u93 Z1045 93),(R u93 Z1045 93)⟩,(R Z1825 u164 164),(R (R Z2458 u64 64) u176 176)⟩,⟨⟨Z537,Z3388,Z537,Z537⟩,⟨(R u57 Z1226 57),Z4102,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z2025,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R u71 Z721 71),Z3750,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1415,Z2227,Z2742⟩⟩,⟨⟨⟨Z189,Z2890,Z189,Z189⟩,⟨Z926,Z3962,Z926,Z926⟩,Z1699,(R (R Z2379 u102 102) u126 126)⟩,⟨⟨Z434,(R (R (R Z3236 u59 59) u64 64) u191 191),Z434,Z434⟩,⟨(R u70 Z1102 70),Z4035,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1849,Z2478⟩,⟨⟨Z574,Z3472,Z574,Z574⟩,⟨Z1328,Z4119,Z1328,Z1328⟩,(R u57 Z2074 57),Z2655⟩,⟨⟨Z760,Z3854,Z760,Z760⟩,(R (R u93 (R Z1480 u89 89) 93) u125 125),Z2243,(R u62 Z2767 62)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2910,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z957,Z3980,Z957,Z957⟩,(R Z1744 u102 102),Z2396⟩,⟨⟨Z469,Z3300,Z469,Z469⟩,⟨(R u71 Z1150 71),Z4053,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u6 Z1918 6),(R u57 Z2505 57)⟩,⟨⟨(R u93 Z622 93),Z3546,(R u93 Z622 93),(R u93 Z622 93)⟩,⟨Z1377,Z4137,Z1377,Z1377⟩,(R (R Z2141 u58 58) u170 170),Z2677⟩,⟨⟨(R u1 Z800 1),Z3908,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1553,Z2265,Z2811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2837,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z871,Z3930,Z871,Z871⟩,Z1593,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3052,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1001,Z4002,Z1001,Z1001⟩,Z1796,Z2424⟩,⟨⟨Z513,Z3353,Z513,Z513⟩,⟨Z1194,Z4076,Z1194,Z1194⟩,(R u71 Z1999 71),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z686,Z3665,Z686,Z686⟩,⟨Z1403,Z4162,Z1403,Z1403⟩,(R (R Z2194 u59 59) u171 171),Z2697⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2858,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z900,Z3948,Z900,Z900⟩,(R u1 Z1653 1),(R u62 Z2341 62)⟩,⟨⟨(R Z391 u137 137),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R u6 Z1067 6),Z4021,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1835,Z2463⟩,⟨⟨(R Z551 u140 140),Z3415,(R Z551 u140 140),(R Z551 u140 140)⟩,⟨Z1269,Z4106,Z1269,Z1269⟩,Z2035,(R u123 Z2637 123)⟩,⟨⟨(R u71 Z729 71),Z3756,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1419,Z2231,(R (R Z2751 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2897,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z933,Z3966,Z933,Z933⟩,Z1707,Z2383⟩,⟨⟨Z443,Z3245,Z443,Z443⟩,⟨(R u7 Z1118 7),Z4039,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1863,Z2483⟩,⟨⟨Z578,Z3491,Z578,Z578⟩,⟨Z1336,Z4124,Z1336,Z1336⟩,(R u57 Z2081 57),Z2659⟩,⟨⟨Z771,Z3896,Z771,Z771⟩,(R u94 (R u93 Z1512 93) 94),Z2253,Z2776⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u57 Z2925 57),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z973 u148 148),Z3984,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1749,Z2404⟩,⟨⟨Z477,Z3310,Z477,Z477⟩,⟨(R u71 Z1156 71),Z4057,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u6 Z1924 6),Z2548⟩,⟨⟨(R u6 Z635 6),Z3560,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1381,Z4142,Z1381,Z1381⟩,Z2156,Z2681⟩,⟨⟨(R Z814 u145 145),Z3914,(R Z814 u145 145),(R Z814 u145 145)⟩,(R u93 Z1561 93),Z2269,Z2815⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2821,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z845,Z3919,Z845,Z845⟩,Z1567,Z2276⟩,⟨⟨(R u71 Z301 71),(R u123 (R u121 Z3026 121) 123),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z982,Z3991,Z982,Z982⟩,Z1763,Z2411⟩,⟨⟨Z490,(R Z3316 u126 126),Z490,Z490⟩,⟨Z1172,Z4064,Z1172,Z1172⟩,(R u7 Z1968 7),Z2560⟩,⟨⟨(R u6 Z651 6),Z3613,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1386,Z4148,Z1386,Z1386⟩,(R (R Z2166 u105 105) u122 122),Z2686⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2843,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z878,Z3937,Z878,Z878⟩,(R (R (R Z1613 u30 30) u64 64) u160 160),(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u123 Z3087 123),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u93 Z1032 93),Z4007,(R u93 Z1032 93),(R u93 Z1032 93)⟩,Z1803,Z2434⟩,⟨⟨Z526,Z3376,Z526,Z526⟩,⟨Z1204,Z4094,Z1204,Z1204⟩,Z2005,Z2600⟩,⟨⟨(R u7 Z701 7),Z3697,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1408,(R u123 Z2215 123),(R Z2722 u181 181)⟩⟩,⟨⟨⟨Z141,Z2875,Z141,Z141⟩,⟨Z911,Z3955,Z911,Z911⟩,(R u65 Z1673 65),(R u62 Z2348 62)⟩,⟨⟨Z421,Z3211,Z421,Z421⟩,⟨(R u70 Z1089 70),Z4026,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1841,Z2469⟩,⟨⟨Z560,Z3425,Z560,Z560⟩,⟨(R (R (R Z1292 u30 30) u58 58) u154 154),Z4112,(R (R (R Z1292 u30 30) u58 58) u154 154),(R (R (R Z1292 u30 30) u58 58) u154 154)⟩,(R Z2059 u102 102),Z2648⟩,⟨⟨Z745,Z3817,Z745,Z745⟩,Z1424,Z2236,(R u62 Z2758 62)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2903,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z947,Z3971,Z947,Z947⟩,Z1719,Z2388⟩,⟨⟨Z454,Z3257,Z454,Z454⟩,⟨(R u7 Z1129 7),Z4044,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1890,(R u57 Z2490 57)⟩,⟨⟨Z607,Z3501,Z607,Z607⟩,⟨(R (R Z1347 u59 59) u155 155),Z4129,(R (R Z1347 u59 59) u155 155),(R (R Z1347 u59 59) u155 155)⟩,Z2124,Z2664⟩,⟨⟨Z781,Z3901,Z781,Z781⟩,Z1534,Z2258,(R (R Z2800 u102 102) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2830,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z854,Z3923,Z854,Z854⟩,(R u93 Z1572 93),(R Z2300 u173 173)⟩,⟨⟨(R u71 Z309 71),(R u123 (R u121 Z3036 121) 123),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z988,Z3995,Z988,Z988⟩,Z1774,Z2415⟩,⟨⟨Z501,Z3320,Z501,Z501⟩,⟨Z1181,Z4068,Z1181,Z1181⟩,(R u7 Z1977 7),(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R u70 Z668 70),Z3641,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1390,Z4153,Z1390,Z1390⟩,Z2170,Z2690⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2847,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z886,Z3941,Z886,Z886⟩,Z1630,Z2333⟩,⟨⟨(R u1 Z370 1),(R u62 (R u57 Z3106 57) 62),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u93 Z1039 93),Z4013,(R u93 Z1039 93),(R u93 Z1039 93)⟩,(R Z1821 u164 164),Z2448⟩,⟨⟨Z532,Z3384,Z532,Z532⟩,⟨Z1213,Z4098,Z1213,Z1213⟩,Z2019,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R u71 Z714 71),Z3745,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1412,Z2224,(R Z2726 u181 181)⟩⟩,⟨⟨⟨Z164,(R (R Z2885 u64 64) u184 184),Z164,Z164⟩,⟨Z921,Z3959,Z921,Z921⟩,Z1695,Z2362⟩,⟨⟨Z428,(R (R (R Z3232 u59 59) u64 64) u191 191),Z428,Z428⟩,⟨(R u94 (R u70 Z1097 70) 94),Z4031,(R u94 (R u70 Z1097 70) 94),(R u94 (R u70 Z1097 70) 94)⟩,Z1846,Z2473⟩,⟨⟨Z568,Z3446,Z568,Z568⟩,⟨(R u94 Z1307 94),Z4116,(R u94 Z1307 94),(R u94 Z1307 94)⟩,(R u57 Z2067 57),Z2652⟩,⟨⟨Z752,Z3823,Z752,Z752⟩,(R u94 (R u93 Z1457 93) 94),Z2240,(R u62 Z2764 62)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2907,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z951,Z3977,Z951,Z951⟩,Z1733,Z2393⟩,⟨⟨Z463,Z3297,Z463,Z463⟩,⟨(R u71 Z1144 71),Z4050,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R (R Z1901 u69 69) u102 102),(R u57 Z2499 57)⟩,⟨⟨Z613,Z3521,Z613,Z613⟩,⟨(R Z1369 u89 89),Z4134,(R Z1369 u89 89),(R Z1369 u89 89)⟩,Z2135,Z2674⟩,⟨⟨Z791,Z3905,Z791,Z791⟩,Z1543,Z2262,Z2806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2834,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z863,Z3927,Z863,Z863⟩,Z1579,Z2306⟩,⟨⟨(R u71 Z313 71),(R u123 (R u121 Z3040 121) 123),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z998,Z3999,Z998,Z998⟩,Z1784,Z2420⟩,⟨⟨Z507,Z3328,Z507,Z507⟩,⟨Z1189,Z4072,Z1189,Z1189⟩,(R u71 Z1993 71),Z2583⟩,⟨⟨(R u94 (R u70 Z676 70) 94),Z3651,(R u94 (R u70 Z676 70) 94),(R u94 (R u70 Z676 70) 94)⟩,⟨Z1394,Z4158,Z1394,Z1394⟩,Z2188,Z2694⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2854,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z896,Z3945,Z896,Z896⟩,(R u1 Z1647 1),(R u62 Z2337 62)⟩,⟨⟨(R u1 Z379 1),(R u57 Z3117 57),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u93 Z1048 93),Z4017,(R u93 Z1048 93),(R u93 Z1048 93)⟩,Z1826,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z538,Z3390,Z538,Z538⟩,⟨(R u57 Z1231 57),Z4103,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z2028,(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R u71 Z723 71),Z3752,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1416,Z2228,(R (R Z2747 u113 113) u125 125)⟩⟩,⟨⟨⟨Z190,Z2891,Z190,Z190⟩,⟨Z928,Z3963,Z928,Z928⟩,Z1701,(R (R Z2380 u102 102) u126 126)⟩,⟨⟨Z437,(R u123 Z3242 123),Z437,Z437⟩,⟨(R u94 (R u70 Z1103 70) 94),Z4036,(R u94 (R u70 Z1103 70) 94),(R u94 (R u70 Z1103 70) 94)⟩,Z1850,Z2480⟩,⟨⟨Z575,Z3475,Z575,Z575⟩,⟨Z1330,Z4120,Z1330,Z1330⟩,(R u57 Z2076 57),Z2656⟩,⟨⟨Z761,Z3866,Z761,Z761⟩,(R u94 (R u93 Z1508 93) 94),Z2250,(R u62 Z2768 62)⟩⟩,⟨⟨⟨(R (R u70 (R Z280 u69 69) 70) u102 102),Z2911,(R (R u70 (R Z280 u69 69) 70) u102 102),(R (R u70 (R Z280 u69 69) 70) u102 102)⟩,⟨Z958,Z3981,Z958,Z958⟩,(R Z1745 u102 102),Z2398⟩,⟨⟨Z472,Z3307,Z472,Z472⟩,⟨(R u71 Z1152 71),Z4054,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u6 Z1920 6),(R u57 Z2506 57)⟩,⟨⟨(R u93 Z625 93),Z3547,(R u93 Z625 93),(R u93 Z625 93)⟩,⟨Z1378,Z4139,Z1378,Z1378⟩,(R (R Z2142 u58 58) u170 170),Z2678⟩,⟨⟨(R u1 Z802 1),Z3909,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1555 u29 29),Z2266,Z2812⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2838,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z872,Z3931,Z872,Z872⟩,Z1595,(R Z2324 u105 105)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u123 Z3083 123),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1002,Z4003,Z1002,Z1002⟩,Z1797,Z2427⟩,⟨⟨Z516,Z3359,Z516,Z516⟩,⟨Z1196,Z4090,Z1196,Z1196⟩,(R u71 Z2000 71),(R Z2590 u113 113)⟩,⟨⟨(R u7 Z691 7),Z3670,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1404,Z4164,Z1404,Z1404⟩,(R (R Z2195 u59 59) u171 171),Z2698⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2859,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z902,Z3949,Z902,Z902⟩,(R u1 Z1655 1),Z2342⟩,⟨⟨(R u65 Z396 65),(R (R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64) u190 190),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1069 6),Z4022,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1836,Z2464⟩,⟨⟨(R Z552 u140 140),Z3417,(R Z552 u140 140),(R Z552 u140 140)⟩,⟨Z1271,Z4107,Z1271,Z1271⟩,Z2042,(R u123 Z2638 123)⟩,⟨⟨(R u71 Z730 71),Z3757,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1420,Z2232,(R (R Z2752 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z2899,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z935,Z3967,Z935,Z935⟩,Z1710,Z2384⟩,⟨⟨Z446,Z3247,Z446,Z446⟩,⟨(R u7 Z1120 7),Z4040,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1874 u5 5),Z2484⟩,⟨⟨Z579,Z3495,Z579,Z579⟩,⟨Z1339,Z4125,Z1339,Z1339⟩,(R u57 Z2083 57),Z2660⟩,⟨⟨Z772,Z3897,Z772,Z772⟩,(R u94 (R u93 Z1513 93) 94),Z2254,Z2780⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u57 Z2926 57),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z975 u148 148),Z3985,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1751,Z2406⟩,⟨⟨Z478,(R Z3311 u126 126),Z478,Z478⟩,⟨Z1158,Z4058,Z1158,Z1158⟩,(R u6 Z1925 6),Z2551⟩,⟨⟨(R u6 Z638 6),Z3606,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1382,Z4143,Z1382,Z1382⟩,Z2158,Z2682⟩,⟨⟨(R u65 Z821 65),Z3915,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u93 Z1562 93),Z2270,Z2817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2823,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z847,Z3920,Z847,Z847⟩,Z1569,(R Z2297 u173 173)⟩,⟨⟨(R u71 Z302 71),(R u123 (R u121 Z3027 121) 123),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z983,Z3992,Z983,Z983⟩,Z1768,Z2412⟩,⟨⟨Z493,Z3317,Z493,Z493⟩,⟨Z1174,Z4065,Z1174,Z1174⟩,(R u7 Z1973 7),(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R u70 Z661 70),Z3632,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1387,Z4149,Z1387,Z1387⟩,(R (R Z2167 u105 105) u122 122),Z2687⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2844,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z880,Z3938,Z880,Z880⟩,(R u94 Z1614 94),Z2329⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u123 Z3088 123),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1034,Z4008,Z1034,Z1034⟩,Z1806,Z2435⟩,⟨⟨Z527,Z3378,Z527,Z527⟩,⟨Z1207,Z4095,Z1207,Z1207⟩,Z2011,Z2606⟩,⟨⟨(R u7 Z703 7),Z3701,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1409,(R u123 Z2216 123),(R Z2723 u181 181)⟩⟩,⟨⟨⟨Z161,(R (R Z2880 u64 64) u184 184),Z161,Z161⟩,⟨Z913,Z3956,Z913,Z913⟩,(R u65 Z1679 65),Z2351⟩,⟨⟨Z424,Z3226,Z424,Z424⟩,⟨(R u94 (R u70 Z1091 70) 94),Z4027,(R u94 (R u70 Z1091 70) 94),(R u94 (R u70 Z1091 70) 94)⟩,Z1842,Z2470⟩,⟨⟨Z564,Z3427,Z564,Z564⟩,⟨(R (R Z1293 u58 58) u154 154),Z4113,(R (R Z1293 u58 58) u154 154),(R (R Z1293 u58 58) u154 154)⟩,(R Z2060 u102 102),Z2649⟩,⟨⟨Z746,Z3818,Z746,Z746⟩,Z1426,Z2237,Z2759⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2904,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z948,Z3972,Z948,Z948⟩,Z1721,Z2389⟩,⟨⟨Z457,(R Z3261 u125 125),Z457,Z457⟩,⟨(R u7 Z1130 7),Z4045,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1892,(R u57 Z2493 57)⟩,⟨⟨(R u93 Z609 93),Z3505,(R u93 Z609 93),(R u93 Z609 93)⟩,⟨Z1354,Z4131,Z1354,Z1354⟩,Z2126,Z2665⟩,⟨⟨Z784,Z3902,Z784,Z784⟩,Z1539,Z2259,(R (R Z2803 u102 102) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2831,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z856,Z3924,Z856,Z856⟩,(R u93 Z1573 93),(R Z2301 u173 173)⟩,⟨⟨(R u71 Z310 71),(R u123 (R u121 Z3037 121) 123),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z992,Z3996,Z992,Z992⟩,Z1775,Z2416⟩,⟨⟨Z503,Z3321,Z503,Z503⟩,⟨Z1184,Z4069,Z1184,Z1184⟩,(R u7 Z1978 7),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u70 Z670 70),Z3642,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1391,Z4154,Z1391,Z1391⟩,Z2181,Z2691⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2849,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z889,Z3942,Z889,Z889⟩,Z1638,Z2334⟩,⟨⟨(R u1 Z373 1),(R u62 (R u57 Z3110 57) 62),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u93 Z1041 93),Z4014,(R u93 Z1041 93),(R u93 Z1041 93)⟩,(R Z1823 u164 164),Z2450⟩,⟨⟨Z534,Z3385,Z534,Z534⟩,⟨(R u57 Z1220 57),Z4099,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z2022,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R u71 Z717 71),Z3746,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1413,Z2225,Z2729⟩⟩,⟨⟨⟨Z187,Z2888,Z187,Z187⟩,⟨Z924,Z3960,Z924,Z924⟩,Z1696,Z2368⟩,⟨⟨Z431,(R (R (R Z3233 u59 59) u64 64) u191 191),Z431,Z431⟩,⟨(R u70 Z1099 70),Z4032,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1847,Z2475⟩,⟨⟨Z569,Z3469,Z569,Z569⟩,⟨(R (R Z1319 u89 89) u122 122),Z4117,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u57 Z2070 57),Z2653⟩,⟨⟨Z755,Z3824,Z755,Z755⟩,(R u94 (R u93 Z1462 93) 94),Z2241,Z2765⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2908,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z952,Z3978,Z952,Z952⟩,(R Z1741 u102 102),Z2394⟩,⟨⟨Z466,Z3298,Z466,Z466⟩,⟨(R u71 Z1146 71),Z4051,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u6 Z1914 6),(R u57 Z2502 57)⟩,⟨⟨(R u93 Z616 93),Z3524,(R u93 Z616 93),(R u93 Z616 93)⟩,⟨Z1375,Z4135,Z1375,Z1375⟩,(R (R Z2138 u58 58) u170 170),Z2675⟩,⟨⟨Z792,Z3906,Z792,Z792⟩,Z1544,Z2263,Z2807⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2835,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z866,Z3928,Z866,Z866⟩,Z1585,Z2311⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u123 (R u121 Z3041 121) 123),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z999,Z4000,Z999,Z999⟩,Z1794,Z2421⟩,⟨⟨Z510,Z3351,Z510,Z510⟩,⟨Z1190,Z4073,Z1190,Z1190⟩,(R u71 Z1994 71),Z2586⟩,⟨⟨(R u70 Z677 70),Z3661,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1395,Z4159,Z1395,Z1395⟩,(R (R Z2191 u59 59) u171 171),Z2695⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2855,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z897,Z3946,Z897,Z897⟩,(R u1 Z1649 1),(R u62 Z2339 62)⟩,⟨⟨(R u1 Z382 1),(R u57 Z3122 57),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R Z1053 u69 69),Z4019,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1828,(R (R Z2460 u64 64) u176 176)⟩,⟨⟨Z540,Z3412,Z540,Z540⟩,⟨(R u57 Z1232 57),Z4104,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z2033,(R u123 Z2625 123)⟩,⟨⟨(R u71 Z726 71),Z3753,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1417,Z2229,(R (R Z2748 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2893,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z929,Z3964,Z929,Z929⟩,Z1704,(R (R Z2381 u102 102) u126 126)⟩,⟨⟨Z440,(R u123 Z3243 123),Z440,Z440⟩,⟨Z1110,Z4037,Z1110,Z1110⟩,Z1851,Z2481⟩,⟨⟨Z576,Z3488,Z576,Z576⟩,⟨Z1333,Z4122,Z1333,Z1333⟩,(R u57 Z2078 57),Z2657⟩,⟨⟨Z763,Z3868,Z763,Z763⟩,(R u94 (R u93 Z1509 93) 94),Z2251,(R u62 Z2770 62)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u57 Z2923 57),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z963,Z3982,Z963,Z963⟩,Z1746,Z2399⟩,⟨⟨Z473,Z3308,Z473,Z473⟩,⟨(R u71 Z1153 71),Z4055,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u6 Z1921 6),Z2541⟩,⟨⟨(R Z628 u69 69),Z3550,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1379,Z4140,Z1379,Z1379⟩,(R (R Z2143 u58 58) u170 170),Z2679⟩,⟨⟨(R u1 Z804 1),Z3910,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1558 u29 29),Z2267,Z2813⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2839,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z873,Z3932,Z873,Z873⟩,(R (R (R Z1609 u30 30) u64 64) u160 160),(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u123 Z3084 123),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1003,Z4004,Z1003,Z1003⟩,Z1798,Z2430⟩,⟨⟨Z521,Z3372,Z521,Z521⟩,⟨Z1198,Z4091,Z1198,Z1198⟩,(R u71 Z2002 71),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u7 Z694 7),Z3689,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1405,Z4166,Z1405,Z1405⟩,(R (R Z2196 u59 59) u171 171),Z2700⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2862,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z903,Z3950,Z903,Z903⟩,(R u1 Z1656 1),(R u62 Z2343 62)⟩,⟨⟨(R u65 Z399 65),(R (R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64) u190 190),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1073 6),Z4023,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1837,Z2465⟩,⟨⟨(R Z553 u140 140),Z3420,(R Z553 u140 140),(R Z553 u140 140)⟩,⟨Z1272,Z4108,Z1272,Z1272⟩,Z2043,Z2639⟩,⟨⟨(R u71 Z732 71),Z3810,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1421,Z2233,Z2753⟩⟩,⟨⟨⟨(R u6 Z259 6),Z2900,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z937,Z3968,Z937,Z937⟩,Z1715,Z2385⟩,⟨⟨Z448,(R u123 Z3254 123),Z448,Z448⟩,⟨(R u7 Z1122 7),Z4041,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1875 u5 5),Z2485⟩,⟨⟨Z580,Z3496,Z580,Z580⟩,⟨(R (R Z1344 u59 59) u155 155),Z4126,(R (R Z1344 u59 59) u155 155),(R (R Z1344 u59 59) u155 155)⟩,Z2086,Z2661⟩,⟨⟨Z775,Z3898,Z775,Z775⟩,(R u94 Z1518 94),Z2255,Z2783⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u57 Z2927 57),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z976 u148 148),Z3986,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1752,Z2408⟩,⟨⟨Z480,(R Z3312 u126 126),Z480,Z480⟩,⟨Z1163,Z4059,Z1163,Z1163⟩,Z1958,Z2553⟩,⟨⟨(R u6 Z642 6),Z3608,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1383,Z4144,Z1383,Z1383⟩,Z2161,Z2683⟩,⟨⟨(R u65 Z824 65),Z3916,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u93 Z1563 93),Z2272,Z2818⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2398580 ok2398580)
