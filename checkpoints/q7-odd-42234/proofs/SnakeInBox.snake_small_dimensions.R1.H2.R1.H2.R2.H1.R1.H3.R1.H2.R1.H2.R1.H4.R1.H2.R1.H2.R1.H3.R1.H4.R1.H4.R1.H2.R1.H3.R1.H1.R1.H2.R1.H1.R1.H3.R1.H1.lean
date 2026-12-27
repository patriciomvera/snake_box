import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2474030 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 140754468700348) (lf 155653) (lf 155653)) (node (lf 783718705347707014) (lf 10201653272) (lf 783718705347707014) (lf 783718705347707014)) (lf 141300197744825) (lf 53332555767885)) (node (node (lf 139273) (lf 3227907) (lf 139273) (lf 139273)) (node (lf 4228243495) (lf 116558433779736) (lf 4228243495) (lf 4228243495)) (lf 14430101703) (lf 106390194929471084095471648)) (node (node (lf 119307280507029) (lf 3440955) (lf 119307280507029) (lf 119307280507029)) (node (lf 11437260579666835849238) (lf 109964048269376) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 16040730831) (lf 1925227)) (node (node (lf 14966841503) (lf 3449251) (lf 14966841503) (lf 14966841503)) (node (lf 68723570860077) (lf 139654620758136) (lf 68723570860077) (lf 68723570860077)) (lf 122610110881943) (lf 16175194319))) (node (node (node (lf 172037) (lf 2105473) (lf 172037) (lf 172037)) (node (lf 828759099802173604) (lf 15033491552) (lf 828759099802173604) (lf 828759099802173604)) (lf 1450199766641705027) (lf 123709890928845)) (node (node (lf 12013723795) (lf 3162383) (lf 12013723795) (lf 12013723795)) (node (lf 62126769446959) (lf 117659019165736) (lf 62126769446959) (lf 62126769446959)) (lf 119311039013061) (lf 8302034753247350751392)) (node (node (lf 7969822190145161560200) (lf 3490121) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 66524279119913) (lf 128656283091016) (lf 66524279119913) (lf 66524279119913)) (lf 114912858317001) (lf 1062978719843958954)) (node (node (lf 123708011454623) (lf 3441023) (lf 123708011454623) (lf 123708011454623)) (lf 139100906021045) (lf 48934106505241) (lf 111225898279995991999184944))) (node (node (node (lf 1122313) (lf 70926621089889) (lf 1122313) (lf 1122313)) (node (lf 129204361715875) (lf 1187894) (lf 129204361715875) (lf 129204361715875)) (lf 46734412161093) (lf 53332690001951)) (node (node (lf 99516339626131) (lf 3162395) (lf 99516339626131) (lf 99516339626131)) (node (lf 7084346957107568115856) (lf 123157382692916) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 129207314800843) (lf 1603340847951945764)) (node (node (lf 1286173) (lf 3375457) (lf 1286173) (lf 1286173)) (node (lf 136901614182553) (lf 125358687682646) (lf 136901614182553) (lf 136901614182553)) (lf 14430134467) (lf 132507057873125)) (node (node (lf 15235113123) (lf 12080685108) (lf 15235113123) (lf 15235113123)) (lf 1564735) (lf 136904298930391) (lf 1728691))) (node (node (node (lf 1679517) (lf 141304224751809) (lf 1679517) (lf 1679517)) (node (lf 11611234469) (lf 15302008932) (lf 11611234469) (lf 11611234469)) (lf 8412634141899923931268) (lf 140202699612367)) (node (node (lf 87421443301523) (lf 3309867) (lf 87421443301523) (lf 87421443301523)) (node (lf 103916265447603) (lf 16107044918) (lf 103916265447603) (lf 103916265447603)) (lf 14027432133) (lf 16040648871)) (node (node (lf 1302559) (lf 3457387) (lf 1302559) (lf 1302559)) (node (lf 105015911276699) (lf 136354475212896) (lf 105015911276699) (lf 105015911276699)) (lf 121510599237829) (lf 9298240007368016167116)) (node (node (lf 125905692565667) (lf 15033475168) (lf 125905692565667) (lf 125905692565667)) (lf 864796144299262110) (lf 122610379350219) (lf 16711876792)))) (node (node (node (node (lf 1204357) (lf 8523735135) (lf 1204357) (lf 1204357)) (node (lf 26940786647049) (lf 1105974) (lf 26940786647049) (lf 26940786647049)) (lf 106115557171377) (lf 68725987057693)) (node (node (lf 1187977) (lf 3482023) (lf 1187977) (lf 1187977)) (node (lf 12819243183) (lf 125354526933016) (lf 12819243183) (lf 12819243183)) (lf 44535120437257) (lf 141302345490653)) (node (node (lf 119309428007063) (lf 3408193) (lf 119309428007063) (lf 119309428007063)) (node (lf 31339772813337) (lf 123158187999296) (lf 31339772813337) (lf 31339772813337)) (lf 14966972615) (lf 1630362445917274154)) (node (node (lf 53328528793625) (lf 3187075) (lf 53328528793625) (lf 53328528793625)) (lf 68723839311925) (lf 122609976533143) (lf 17114718443))) (node (node (node (lf 1220741) (lf 70927023841345) (lf 1220741) (lf 1220741)) (node (lf 828759099802157192) (lf 16107233392) (lf 828759099802157192) (lf 828759099802157192)) (lf 15235326147) (lf 139103322218653)) (node (node (lf 1220629) (lf 3293455) (lf 1220629) (lf 1220629)) (node (lf 62126769446953) (lf 128654135607336) (lf 62126769446953) (lf 62126769446953)) (lf 936859236700815496) (lf 1876195)) (node (node (lf 87421711769747) (lf 3342667) (lf 87421711769747) (lf 87421711769747)) (node (lf 66524816023577) (lf 139651399532616) (lf 66524816023577) (lf 66524816023577)) (lf 132506252353741) (lf 68727060930667)) (node (node (lf 7084274890716363292816) (lf 57349) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 106115557138589) (lf 66526426865737) (lf 141303419363565))) (node (node (node (lf 6198790635083801870468) (lf 141304359002361) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1053937981860438178) (lf 12886089792) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 97926090784102505085681668) (lf 123710025195735)) (node (node (lf 117108525703317) (lf 3244321) (lf 117108525703317) (lf 117108525703317)) (node (lf 12550840499) (lf 136351522422836) (lf 12550840499) (lf 12550840499)) (lf 1053962173398221003) (lf 130307497681093)) (node (node (lf 6241624093) (lf 3490145) (lf 6241624093) (lf 6241624093)) (node (lf 1116998273120665752) (lf 138552827412566) (lf 1116998273120665752) (lf 1116998273120665752)) (lf 8043744303020015894674) (lf 139104127639781)) (node (node (lf 55528088969251) (lf 12483338298) (lf 55528088969251) (lf 55528088969251)) (lf 35738356211759) (lf 136903762043033) (lf 991287))) (node (node (node (lf 9961593105864873607174) (lf 141303956250849) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 12685025453) (lf 16107315312) (lf 12685025453) (lf 12685025453)) (lf 1630279) (lf 9371954918371161194702)) (node (node (lf 711652314142883974) (lf 3391797) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 99517816152213) (lf 105565599039546) (lf 99517816152213) (lf 99517816152213)) (lf 15906480325) (lf 15973531814)) (node (node (lf 6375596059) (lf 3342701) (lf 6375596059) (lf 6375596059)) (node (lf 855787295844221082) (lf 131956697071716) (lf 855787295844221082) (lf 855787295844221082)) (lf 990910679573217476) (lf 9298226494919463764140)) (node (node (lf 125906229469349) (lf 16107044869) (lf 125906229469349) (lf 125906229469349)) (lf 1144019321196232862) (lf 121510733373595) (lf 1711438235534458972)))) (node (node (node (node (lf 1335431) (lf 141304358887615) (lf 1335431) (lf 1335431)) (node (lf 89464347826477860678565896) (lf 12886007872) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 7121298999747529801888) (lf 123709890977997)) (node (node (lf 1204243) (lf 3211529) (lf 1204243) (lf 1204243)) (node (lf 16040452267) (lf 138548666662936) (lf 16040452267) (lf 16040452267)) (lf 99135754527523827993837576) (lf 141302345490641)) (node (node (lf 101715094446217) (lf 3522881) (lf 101715094446217) (lf 101715094446217)) (node (lf 66524816023607) (lf 136352327729216) (lf 66524816023607) (lf 66524816023607)) (lf 1712209) (lf 130307900137643)) (node (node (lf 53330676293661) (lf 3416479) (lf 53330676293661) (lf 53330676293661)) (lf 68723570810909) (lf 999917878962077846) (lf 140203773485231))) (node (node (node (lf 73735) (lf 70927023743041) (lf 73735) (lf 73735)) (node (lf 58827831861283) (lf 17046683655) (lf 58827831861283) (lf 58827831861283)) (lf 14161633475) (lf 8265136760400524181660)) (node (node (lf 29139004497941) (lf 3211543) (lf 29139004497941) (lf 29139004497941)) (node (lf 132503030849709) (lf 139649252048936) (lf 132503030849709) (lf 132503030849709)) (lf 1663051) (lf 1925347)) (node (node (lf 120409073885339) (lf 3424597) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115288703129) (lf 125358553464916) (lf 106115288703129) (lf 106115288703129)) (lf 8855446076609906966672) (lf 68726792478765)) (node (node (lf 2885984291) (lf 139269) (lf 2885984291) (lf 2885984291)) (lf 139100905971885) (lf 53332287234073) (lf 1153054011731837136))) (node (node (node (lf 9887797121271134814212) (lf 141304358969585) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 3020251173) (lf 14228267092) (lf 3020251173) (lf 3020251173)) (lf 125907571876035) (lf 123710025162959)) (node (node (lf 7822122132367603810436) (lf 3309861) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12550824083) (lf 12885426230) (lf 12550824083) (lf 12550824083)) (lf 6241787981) (lf 129757741859012)) (node (node (lf 14832345243) (lf 3391845) (lf 14832345243) (lf 14832345243)) (node (lf 1414163272302936090) (lf 15705260138) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 1531274456747122708) (lf 139104127639725)) (node (node (lf 55528894308389) (lf 13422862408) (lf 55528894308389) (lf 55528894308389)) (lf 69823216705591) (lf 136903762026649) (lf 2039929))) (node (node (node (lf 1302663) (lf 9482770506747171700960) (lf 1302663) (lf 1302663)) (node (lf 15906349229) (lf 17046683665) (lf 15906349229) (lf 15906349229)) (lf 113812943986883) (lf 9371954918370892693662)) (node (node (lf 1253401) (lf 3522869) (lf 1253401) (lf 1253401)) (node (lf 103915996881045) (lf 14631256122) (lf 103915996881045) (lf 103915996881045)) (lf 6376005711) (lf 62129454227497)) (node (node (lf 10805829783) (lf 3441009) (lf 10805829783) (lf 10805829783)) (node (lf 1548349) (lf 131957099724906) (lf 1548349) (lf 1548349)) (lf 990910679573102740) (lf 62129856929871)) (node (node (lf 8412526037914533249156) (lf 16912449541) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 96718788228421268288241696) (lf 120410684874907) (lf 1711436585126035516)))) (node (node (node (node (lf 1597603) (lf 140754603065534) (lf 1597603) (lf 1597603)) (node (lf 101716168335497) (lf 14362001415) (lf 101716168335497) (lf 101716168335497)) (lf 9445602264933327044768) (lf 139103053766869)) (node (node (lf 10403094675) (lf 3244301) (lf 10403094675) (lf 10403094675)) (node (lf 8781505959783715651750) (lf 102265856147496) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 119310502125765) (lf 123709890961569)) (node (node (lf 7969714099905612644488) (lf 3342663) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 35737953542185) (lf 117661166649416) (lf 35737953542185) (lf 35737953542185)) (lf 53331750395977) (lf 129207851638955)) (node (node (lf 106113677910173) (lf 3539325) (lf 106113677910173) (lf 106113677910173)) (lf 106115557187741) (lf 48934106603593) (lf 1974385))) (node (node (node (lf 1122439) (lf 70926889590849) (lf 1122439) (lf 1122439)) (node (lf 102815948431523) (lf 11274616849) (lf 102815948431523) (lf 102815948431523)) (lf 46734143692867) (lf 9298167940976408625308)) (node (node (lf 83418980732527781374738436) (lf 3424537) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 106114751766697) (lf 109963242962996) (lf 106114751766697) (lf 106114751766697)) (lf 120410282221763) (lf 15772442787)) (node (node (lf 120409073868947) (lf 3424599) (lf 120409073868947) (lf 120409073868947)) (node (lf 136901614280857) (lf 138552693194836) (lf 136901614280857) (lf 136901614280857)) (lf 14698586323) (lf 68727060930605)) (node (node (lf 15235063971) (lf 10200743941) (lf 15235063971) (lf 15235063971)) (lf 9298023808194401697948) (lf 119311441764553) (lf 1153054011731607728))) (node (node (node (lf 1286277) (lf 141304358904001) (lf 1286277) (lf 1286277)) (node (lf 7315267629) (lf 1786001) (lf 7315267629) (lf 7315267629)) (lf 125907840344261) (lf 140202833862815)) (node (node (lf 30238247673875) (lf 3457321) (lf 30238247673875) (lf 30238247673875)) (node (lf 1387141674337476628) (lf 1785910) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 14027432139) (lf 129757741613220)) (node (node (lf 12684861589) (lf 3539301) (lf 12684861589) (lf 12684861589)) (node (lf 103916399648939) (lf 17047437438) (lf 103916399648939) (lf 103916399648939)) (lf 119311307530437) (lf 139104396091597)) (node (node (lf 95119098552483) (lf 14362386518) (lf 95119098552483) (lf 95119098552483)) (lf 140200686117039) (lf 136903761928345) (lf 141303956054201))) (node (node (node (lf 1695903) (lf 3162371) (lf 1695903) (lf 1695903)) (node (lf 3288719399) (lf 10200989720) (lf 3288719399) (lf 3288719399)) (lf 13893181639) (lf 70925010313297)) (node (node (lf 84628054252196339615170568) (lf 3473719) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 846776247694688404) (lf 131953878499386) (lf 846776247694688404) (lf 846776247694688404)) (lf 100949364644900102929465414) (lf 66528037642313)) (node (node (lf 12819095707) (lf 3539313) (lf 12819095707) (lf 12819095707)) (node (lf 68723839311931) (lf 136355548954736) (lf 68723839311931) (lf 68723839311931)) (lf 12617996333166656798742) (lf 140203907735787)) (node (node (lf 96218610196643) (lf 1187847) (lf 96218610196643) (lf 96218610196643)) (lf 106115691421881) (lf 999920078253801626) (lf 141304224522429))))) (node (node (node (node (node (lf 286739) (lf 139104060407996) (lf 286739) (lf 286739)) (node (lf 1384489) (lf 11275395112) (lf 1384489) (lf 1384489)) (lf 106115691323553) (lf 68725987057749)) (node (node (lf 270353) (lf 3350935) (lf 270353) (lf 270353)) (node (lf 7449600047) (lf 117657945423896) (lf 7449600047) (lf 7449600047)) (lf 7896134315035445444742) (lf 106390194929471083827036192)) (node (node (lf 101715631349911) (lf 3522875) (lf 101715631349911) (lf 101715631349911)) (node (lf 1515577) (lf 116561118134336) (lf 1515577) (lf 1515577)) (lf 13893198023) (lf 1630363545496281162)) (node (node (lf 8191210140627843104918) (lf 3473785) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 68723570860061) (lf 139654889193596) (lf 68723570860061) (lf 68723570860061)) (lf 119311441649815) (lf 16175194287))) (node (node (node (lf 303109) (lf 70927023841401) (lf 303109) (lf 303109)) (node (lf 792726454291169416) (lf 15301640199) (lf 792726454291169416) (lf 792726454291169416)) (lf 13356277955) (lf 139103322218709)) (node (node (lf 14161207443) (lf 3211535) (lf 14161207443) (lf 14161207443)) (node (lf 35737416605737) (lf 14631108648) (lf 35737416605737) (lf 35737416605737)) (lf 119310502109321) (lf 9445746397716005191840)) (node (node (lf 1269787) (lf 3539273) (lf 1269787) (lf 1269787)) (node (lf 66524279119897) (lf 131954818023496) (lf 66524279119897) (lf 66524279119897)) (lf 123709085573321) (lf 1071985919098699946)) (node (node (lf 106113677893785) (lf 3473791) (lf 106113677893785) (lf 106113677893785)) (lf 139100906021037) (lf 53332287332425) (lf 111225898279995991998988336))) (node (node (node (lf 40134926082057) (lf 70926621089857) (lf 40134926082057) (lf 40134926082057)) (node (lf 129205167055019) (lf 12482723857) (lf 129205167055019) (lf 129205167055019)) (lf 55530505183301) (lf 69825498701903)) (node (node (lf 117108525670547) (lf 3195163) (lf 117108525670547) (lf 117108525670547)) (node (lf 8855234388183685070992) (lf 125356405981236) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 129207314768067) (lf 1603338648727093284)) (node (node (lf 6241361947) (lf 3408225) (lf 6241361947) (lf 6241361947)) (node (lf 864792845361676440) (lf 128657222615126) (lf 864792845361676440) (lf 864792845361676440)) (lf 14430134419) (lf 139104396091627)) (node (node (lf 8338730055520019054755) (lf 442373) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 35738356244535) (lf 123709622509721) (lf 15168323762))) (node (node (node (lf 1679533) (lf 141304224686305) (lf 1679533) (lf 1679533)) (node (lf 12684992683) (lf 15704342545) (lf 12684992683) (lf 12684992683)) (lf 8412670170696942895236) (lf 140202699612319)) (node (node (lf 118207768879251) (lf 3178801) (lf 118207768879251) (lf 118207768879251)) (node (lf 101716973740197) (lf 16643981366) (lf 101716973740197) (lf 101716973740197)) (lf 14832771277) (lf 15973761222)) (node (node (lf 2214846491) (lf 3506539) (lf 2214846491) (lf 2214846491)) (node (lf 105015911211163) (lf 138553498501216) (lf 105015911211163) (lf 105015911211163)) (lf 121510599237781) (lf 9298240007368016167084)) (node (node (lf 125906229436579) (lf 15301640197) (lf 125906229436579) (lf 125906229436579)) (lf 1144019871287689390) (lf 122610379350171) (lf 140754200232120)))) (node (node (node (node (lf 1335429) (lf 69826438225983) (lf 1335429) (lf 1335429)) (node (lf 89464347826477860678582308) (lf 12482723847) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 141300197728441) (lf 12839366271999003951132)) (node (node (lf 1319057) (lf 3514795) (lf 1319057) (lf 1319057)) (node (lf 16040468655) (lf 128653061865496) (lf 16040468655) (lf 16040468655)) (lf 57729796874249) (lf 123710025179345)) (node (node (lf 88520954912905) (lf 3440961) (lf 88520954912905) (lf 88520954912905)) (node (lf 66524279136309) (lf 125357211287616) (lf 66524279136309) (lf 66524279136309)) (lf 16040714439) (lf 131407546245323)) (node (node (lf 53330676293663) (lf 3219847) (lf 53330676293663) (lf 53330676293663)) (lf 68723839311917) (lf 999917878962176198) (lf 16040943823))) (node (node (node (lf 1351813) (lf 70927023808625) (lf 1351813) (lf 1351813)) (node (lf 1400875) (lf 16643981319) (lf 1400875) (lf 1400875)) (lf 13624729795) (lf 139103053717709)) (node (node (lf 29138736029715) (lf 3326223) (lf 29138736029715) (lf 29138736029715)) (node (lf 91880723694654925561987088) (lf 131952670539816) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 972888033719779464) (lf 15772459235)) (node (node (lf 102815008792731) (lf 3440975) (lf 102815008792731) (lf 102815008792731)) (node (lf 66524279021593) (lf 117661971955796) (lf 66524279021593) (lf 66524279021593)) (lf 132506252353737) (lf 62129722712141)) (node (node (lf 8264866511433774596240) (lf 1105925) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 139101174472885) (lf 48933972287513) (lf 132507192107217))) (node (node (node (lf 7379382255801213173892) (lf 141304359002353) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1053944579064422562) (lf 13422362641) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 97926681079912863791333380) (lf 123710025195727)) (node (node (lf 117110136316053) (lf 3277089) (lf 117110136316053) (lf 117110136316053)) (node (lf 12148170915) (lf 138550545711156) (lf 12148170915) (lf 12148170915)) (lf 1053962173398212802) (lf 130307497681061)) (node (node (lf 10805813403) (lf 3514795) (lf 10805813403) (lf 10805813403)) (node (lf 1531963) (lf 139652339056726) (lf 1531963) (lf 1531963)) (lf 1744981) (lf 130307900350669)) (node (node (lf 55528894275619) (lf 12885426181) (lf 55528894275619) (lf 55528894275619)) (lf 35738356211743) (lf 136904298930389) (lf 1040471))) (node (node (node (lf 1302673) (lf 141303956250817) (lf 1302673) (lf 1302673)) (node (lf 15906250925) (lf 16643981329) (lf 15906250925) (lf 15906250925)) (lf 47833655337027) (lf 8265145767599913156766)) (node (node (lf 963853893275631750) (lf 3424565) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 103916265447589) (lf 109963645616186) (lf 103916265447589) (lf 103916265447589)) (lf 15906611405) (lf 130857051930790)) (node (node (lf 6375596055) (lf 3285391) (lf 6375596055) (lf 6375596055)) (node (lf 855787295844155546) (lf 136354743648356) (lf 855787295844155546) (lf 855787295844155546)) (lf 990910679573217428) (lf 9298240007367613317292)) (node (node (lf 125906229502117) (lf 16107217008) (lf 125906229502117) (lf 125906229502117)) (lf 1581121) (lf 122610245066955) (lf 1711438235534458940)))) (node (node (node (node (lf 1597575) (lf 141304358756543) (lf 1597575) (lf 1597575)) (node (lf 97318121824421) (lf 13422362631) (lf 97318121824421) (lf 97318121824421)) (lf 9445602264933595545776) (lf 139103322218715)) (node (node (lf 1543675923) (lf 3227913) (lf 1543675923) (lf 1543675923)) (node (lf 12819226791) (lf 139648178307096) (lf 12819226791) (lf 12819226791)) (lf 99135754527527676485877768) (lf 141302345490593)) (node (node (lf 119307280490633) (lf 3547567) (lf 119307280490633) (lf 119307280490633)) (node (lf 31339772715033) (lf 138551351017536) (lf 31339772715033) (lf 31339772715033)) (lf 53331750412365) (lf 131407411962059)) (node (node (lf 53330676293657) (lf 3441021) (lf 53330676293657) (lf 53330676293657)) (lf 95509714816837451367415836) (lf 999917328870719638) (lf 17114718415))) (node (node (node (lf 188423) (lf 70927023611969) (lf 188423) (lf 188423)) (node (lf 10994520702001000833058) (lf 17046757502) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 15235375299) (lf 9298167940976811344028)) (node (node (lf 46731190542357) (lf 3277079) (lf 46731190542357) (lf 46731190542357)) (node (lf 106114751783081) (lf 12080037940) (lf 106114751783081) (lf 106114751783081)) (lf 58829174317131) (lf 1859779)) (node (node (lf 102815008776339) (lf 3473749) (lf 102815008776339) (lf 102815008776339)) (node (lf 136902151184565) (lf 128657088397396) (lf 136902151184565) (lf 136902151184565)) (lf 8855446076609906933904) (lf 68727060930661)) (node (node (lf 11208532131) (lf 1187845) (lf 11208532131) (lf 11208532131)) (lf 139100905971869) (lf 66526963769369) (lf 1153054011731837104))) (node (node (node (lf 1286289) (lf 141304358969569) (lf 1286289) (lf 1286289)) (node (lf 7315234859) (lf 14362001425) (lf 7315234859) (lf 7315234859)) (lf 117111747289283) (lf 140202833862871)) (node (node (lf 7822230220957683957892) (lf 3162407) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 837768498751226002) (lf 13422362678) (lf 837768498751226002) (lf 837768498751226002)) (lf 6241755205) (lf 129757741858980)) (node (node (lf 10805813397) (lf 3424613) (lf 10805813397) (lf 10805813397)) (node (lf 105016045559987) (lf 16107913328) (lf 105016045559987) (lf 105016045559987)) (lf 1531272257522401300) (lf 139104396091621)) (node (node (lf 55528894341157) (lf 14227767301) (lf 55528894341157) (lf 55528894341157)) (lf 106115691405487) (lf 136904298930377) (lf 8121032793))) (node (node (node (lf 1433735) (lf 9482770506747171569856) (lf 1433735) (lf 1433735)) (node (lf 8707709976289488486564) (lf 17046839422) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 118210990497987) (lf 9371950412022486253726)) (node (node (lf 31338296188951) (lf 3359031) (lf 31338296188951) (lf 31338296188951)) (node (lf 846777897163571364) (lf 123157785346106) (lf 846777897163571364) (lf 846777897163571364)) (lf 6375989323) (lf 66527500738633)) (node (node (lf 12819112095) (lf 3457393) (lf 12819112095) (lf 12819112095)) (node (lf 35738222026805) (lf 136355146301546) (lf 35738222026805) (lf 35738222026805)) (lf 1761367) (lf 62129856929839)) (node (node (lf 8412526040113556504708) (lf 16912523388) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 96718788228421268288176160) (lf 999920078253867210) (lf 14020102025498287898684)))) (node (node (node (node (lf 873787397950718084) (lf 140754602934462) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 101716705222821) (lf 14362402902) (lf 101716705222821) (lf 101716705222821)) (lf 9445602263833815416992) (lf 121510733455517)) (node (node (lf 12013707411) (lf 3260685) (lf 12013707411) (lf 12013707411)) (node (lf 1450033) (lf 105564391079976) (lf 1450033) (lf 1450033)) (lf 110514274869385) (lf 141302345474257)) (node (node (lf 7969822190145161576596) (lf 3408201) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 35737953542169) (lf 14631370824) (lf 35737953542169) (lf 35737953542169)) (lf 62127843418185) (lf 1071986469458690250)) (node (node (lf 123705863954589) (lf 3359103) (lf 123705863954589) (lf 123705863954589)) (lf 139101174472891) (lf 48934106603545) (lf 62129856913489))) (node (node (node (lf 1237127) (lf 70926889525345) (lf 1237127) (lf 1237127)) (node (lf 129204227498147) (lf 11275477032) (lf 129204227498147) (lf 129204227498147)) (lf 55530236715075) (lf 1826911)) (node (node (lf 83418980840616371454885892) (lf 3473689) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 132503030833321) (lf 116560312827956) (lf 132503030833321) (lf 132503030833321)) (lf 129206375243971) (lf 1876069)) (node (node (lf 837756402579759250) (lf 3277149) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 106115288604825) (lf 139652204838996) (lf 106115288604825) (lf 106115288604825)) (lf 14295916739) (lf 68726792429645)) (node (node (lf 11476983971) (lf 10201636888) (lf 11476983971) (lf 11476983971)) (lf 9298023808194401632412) (lf 136903762043093) (lf 1153054011597390000))) (node (node (node (lf 1417349) (lf 141304358772929) (lf 1417349) (lf 1417349)) (node (lf 4094009381) (lf 15033171985) (lf 4094009381) (lf 4094009381)) (lf 125908377215173) (lf 122610245099727)) (node (node (lf 47832447000599) (lf 3506473) (lf 47832447000599) (lf 47832447000599)) (node (lf 1387139475112755220) (lf 15033172022) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 13758980293) (lf 16040878279)) (node (node (lf 14832345237) (lf 3359083) (lf 14832345237) (lf 14832345237)) (node (lf 103916399648923) (lf 125359358771296) (lf 103916399648923) (lf 103916399648923)) (lf 119311307530389) (lf 139104396091565)) (node (node (lf 99517145063587) (lf 1785861) (lf 99517145063587) (lf 99517145063587)) (lf 140200686117023) (lf 8265118743802991411352) (lf 17181909208))) (node (node (node (lf 1695919) (lf 3187075) (lf 1695919) (lf 1695919)) (node (lf 4228259887) (lf 102264782405656) (lf 4228259887) (lf 4228259887)) (lf 14430052551) (lf 53332555735073)) (node (node (lf 84628054252200188107210760) (lf 3227961) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 846777897163456660) (lf 136351925076026) (lf 846777897163456660) (lf 846777897163456660)) (lf 14027448523) (lf 66528037642281)) (node (node (lf 14966579355) (lf 3252619) (lf 14966579355) (lf 14966579355)) (node (lf 33539064504365) (lf 138554572243056) (lf 33539064504365) (lf 33539064504365)) (lf 119311441748167) (lf 132507192090831)) (node (node (lf 11342766243) (lf 1105937) (lf 11342766243) (lf 11342766243)) (lf 106115691421873) (lf 990912328639266970) (lf 139104127525053))))) (node (node (node (node (node (lf 548899) (lf 1153060608667254972) (lf 548899) (lf 548899)) (node (lf 26940786663461) (lf 12080701492) (lf 26940786663461) (lf 26940786663461)) (lf 141300197744817) (lf 53332555767837)) (node (node (lf 401425) (lf 3416479) (lf 401425) (lf 401425)) (node (lf 11879702699) (lf 14630977560) (lf 11879702699) (lf 11879702699)) (lf 1646665) (lf 106390194929469984315408416)) (node (node (lf 119307817394327) (lf 3277117) (lf 119307817394327) (lf 119307817394327)) (node (lf 35737953558581) (lf 117660629778496) (lf 35737953558581) (lf 35737953558581)) (lf 14966972619) (lf 1630363545496281130)) (node (node (lf 1318945) (lf 3506553) (lf 1318945) (lf 1318945)) (lf 35738221977645) (lf 122609976631495) (lf 140203907735759))) (node (node (node (lf 565253) (lf 70927023841393) (lf 565253) (lf 565253)) (node (lf 828755251310133384) (lf 15301927012) (lf 828755251310133384) (lf 828755251310133384)) (lf 13624713411) (lf 123709890928797)) (node (node (lf 12013756563) (lf 3244303) (lf 12013756563) (lf 12013756563)) (node (lf 62125695672361) (lf 123156577386536) (lf 62125695672361) (lf 62125695672361)) (lf 972891882211819716) (lf 9445746397716005126304)) (node (node (lf 10404224882845128286226) (lf 3162443) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 35737953443865) (lf 136352864600136) (lf 35737953443865) (lf 35737953443865)) (lf 132505178595529) (lf 1941613)) (node (node (lf 123708011454621) (lf 3506559) (lf 123708011454621) (lf 123708011454621)) (lf 139100906021021) (lf 66526963769429) (lf 111225898279995991730552880))) (node (node (node (lf 79790579942186610048679940) (lf 70926620958785) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 129205167022243) (lf 12483436602) (lf 129205167022243) (lf 129205167022243)) (lf 55531042054213) (lf 69825498701855)) (node (node (lf 117110136283283) (lf 3277083) (lf 117110136283283) (lf 117110136283283)) (node (lf 8855301943827497320592) (lf 128654940913716) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 981897982156300482) (lf 1603340847750348836)) (node (node (lf 4093911069) (lf 3440993) (lf 4093911069) (lf 4093911069)) (node (lf 1116998273120764072) (lf 131955757547606) (lf 1116998273120764072) (lf 1116998273120764072)) (lf 14698569923) (lf 132507057873101)) (node (node (lf 1351717) (lf 1089590) (lf 1351717) (lf 1351717)) (lf 35738356244527) (lf 136903762043081) (lf 1040505))) (node (node (node (lf 918828892453732484) (lf 141304224686273) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 15906218155) (lf 15704662122) (lf 15906218155) (lf 15906218155)) (lf 8412670172895966150788) (lf 140202699579599)) (node (node (lf 118208171548823) (lf 3211569) (lf 118208171548823) (lf 118208171548823)) (node (lf 101716973740181) (lf 16912449590) (lf 101716973740181) (lf 101716973740181)) (lf 15906513101) (lf 15973761190)) (node (node (lf 6375612447) (lf 3539307) (lf 6375612447) (lf 6375612447)) (node (lf 102816351084699) (lf 139653010145376) (lf 102816351084699) (lf 102816351084699)) (lf 119311307415701) (lf 8855504637150434525356)) (node (node (lf 99517413531813) (lf 15301910628) (lf 99517413531813) (lf 99517413531813)) (lf 1144019871287689374) (lf 121510733439179) (lf 2072701)))) (node (node (node (node (lf 1597573) (lf 14093889002892771967038) (lf 1597573) (lf 1597573)) (node (lf 89464347826474012186542088) (lf 12483354682) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 141300197728433) (lf 12839492372788570325020)) (node (node (lf 1450129) (lf 3547567) (lf 1450129) (lf 1450129)) (node (lf 11745452199) (lf 131951596797976) (lf 11745452199) (lf 11745452199)) (lf 99135754527527676485877828) (lf 141302345490649)) (node (node (lf 101715631349909) (lf 3473729) (lf 101715631349909) (lf 101715631349909)) (node (lf 35737953558569) (lf 128655746220096) (lf 35737953558569) (lf 35737953558569)) (lf 16040845519) (lf 131407546245291)) (node (node (lf 35736342732825) (lf 3375485) (lf 35736342732825) (lf 35736342732825)) (lf 68723839311901) (lf 999917878962176150) (lf 16040943791))) (node (node (node (lf 1613957) (lf 70927023808609) (lf 1613957) (lf 1613957)) (node (lf 58827831877675) (lf 16644104312) (lf 58827831877675) (lf 58827831877675)) (lf 14161600707) (lf 139103053717661)) (node (node (lf 46730922074131) (lf 3227925) (lf 46730922074131) (lf 46730922074131)) (node (lf 91882494582086001678942224) (lf 136350717116456) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 972891882211819656) (lf 15369789635)) (node (node (lf 120407194837147) (lf 3375445) (lf 120407194837147) (lf 120407194837147)) (node (lf 94300641436780481776779288) (lf 14631469140) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (lf 8265082710607389065360) (lf 68726792478821)) (node (node (lf 8265006124671624773776) (lf 1089543) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 139101174472877) (lf 66526426865689) (lf 132507192107185))) (node (node (node (lf 7379454313395251101828) (lf 141304359002337) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1417261) (lf 13422960712) (lf 1417261) (lf 1417261)) (lf 112713432342723) (lf 140202833862875)) (node (node (lf 117110136348821) (lf 3178789) (lf 117110136348821) (lf 117110136348821)) (node (lf 12148170899) (lf 139650057355316) (lf 12148170899) (lf 12148170899)) (lf 5167996997) (lf 125909316706469)) (node (node (lf 10537361557) (lf 3539297) (lf 10537361557) (lf 10537361557)) (node (lf 1414164371881812010) (lf 15034171488) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 51132995510293) (lf 130307900350637)) (node (node (lf 29140078370853) (lf 12885991488) (lf 29140078370853) (lf 29140078370853)) (lf 69823350956087) (lf 136903762026697) (lf 1040439))) (node (node (node (lf 1433745) (lf 141303956119745) (lf 1433745) (lf 1433745)) (node (lf 12684992677) (lf 16644186232) (lf 12684992677) (lf 12684992677)) (lf 47834058006599) (lf 9371954918371161194654)) (node (node (lf 963857191877664902) (lf 3473717) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 103916265447573) (lf 116560715481146) (lf 103916265447573) (lf 103916265447573)) (lf 8707854109071898132676) (lf 66528037642341)) (node (node (lf 6375858207) (lf 3375473) (lf 6375858207) (lf 6375858207)) (node (lf 846779546229620890) (lf 138553766936676) (lf 846779546229620890) (lf 846779546229620890)) (lf 972894631594852500) (lf 1957999)) (node (node (lf 6641602578041397330052) (lf 16643981317) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 35738222010417) (lf 122610245066907) (lf 1711438235534327868)))) (node (node (node (node (lf 1335443) (lf 140203773386943) (lf 1335443) (lf 1335443)) (node (lf 101716168335525) (lf 13422878792) (lf 101716168335525) (lf 101716168335525)) (lf 9445602264933595545760) (lf 123709890977949)) (node (node (lf 1812111379) (lf 3178765) (lf 1812111379) (lf 1812111379)) (node (lf 16040452263) (lf 98967321215016) (lf 16040452263) (lf 16040452263)) (lf 99135754527527676485861384) (lf 123709890961617)) (node (node (lf 119309428007061) (lf 3490115) (lf 119309428007061) (lf 119309428007061)) (node (lf 66524279136297) (lf 139650862661696) (lf 66524279136297) (lf 66524279136297)) (lf 53331750412361) (lf 131407411962027)) (node (node (lf 87045020344130017658339344) (lf 3473789) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 106115557187765) (lf 1777753) (lf 17114718383))) (node (node (node (lf 319495) (lf 70926889590897) (lf 319495) (lf 319495)) (node (lf 10994736874783114616866) (lf 10200743953) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 8338874188302428700867) (lf 9298167940976811278492)) (node (node (lf 46732801155093) (lf 3375385) (lf 46732801155093) (lf 46732801155093)) (node (lf 132503030849705) (lf 102266661453876) (lf 132503030849705) (lf 132503030849705)) (lf 1486230763086635074) (lf 1859747)) (node (node (lf 120407194820755) (lf 3490133) (lf 120407194820755) (lf 120407194820755)) (node (lf 101716973658265) (lf 131955623329876) (lf 101716973658265) (lf 101716973658265)) (lf 8855446076609772716176) (lf 62129722662989)) (node (node (lf 11476967587) (lf 1089553) (lf 11476967587) (lf 11476967587)) (lf 7084401006900703232156) (lf 66526426767385) (lf 1085498367919390896))) (node (node (node (lf 1417361) (lf 141304358969537) (lf 1417361) (lf 1417361)) (node (lf 3288703013) (lf 14362484822) (lf 3288703013) (lf 3288703013)) (lf 125907840311491) (lf 123710025162911)) (node (node (lf 7822230220957885309060) (lf 3408169) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1482805) (lf 14227767350) (lf 1482805) (lf 1482805)) (lf 7315497029) (lf 125909249589412)) (node (node (lf 12684894365) (lf 3457381) (lf 12684894365) (lf 12684894365)) (node (lf 105016045559979) (lf 16644784248) (lf 105016045559979) (lf 105016045559979)) (lf 1531274456545656852) (lf 132507057823949)) (node (node (lf 88253503491431971867082756) (lf 14228168788) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 106115691405471) (lf 123709622395033) (lf 8120901689))) (node (node (node (lf 1695879) (lf 9482770506746634698944) (lf 1695879) (lf 1695879)) (node (lf 1433647) (lf 92369177608216) (lf 1433647) (lf 1433647)) (lf 13490512067) (lf 1843297)) (node (node (lf 48930482233367) (lf 3408183) (lf 48930482233367) (lf 48930482233367)) (node (lf 846777897163571348) (lf 125356808634426) (lf 846777897163571348) (lf 846777897163571348)) (lf 6375989319) (lf 66527500738601)) (node (node (lf 14966595743) (lf 3482023) (lf 14966595743) (lf 14966595743)) (node (lf 35738222026797) (lf 138554169589866) (lf 35738222026797) (lf 35738222026797)) (lf 5973401623) (lf 69826572574767)) (node (node (lf 1368103) (lf 17046683653) (lf 1368103) (lf 1368103)) (lf 96718788228421268019740704) (lf 8191345281055680184474) (lf 141304224653533)))) (node (node (node (node (lf 1089541) (lf 1153061708313116862) (lf 1089541) (lf 1089541)) (node (lf 97318121808009) (lf 1785863) (lf 97318121808009) (lf 97318121808009)) (lf 1597507) (lf 139103053766861)) (node (node (lf 14161191059) (lf 3293453) (lf 14161191059) (lf 14161191059)) (node (lf 35737416622121) (lf 109962437656616) (lf 35737416622121) (lf 35737416622121)) (lf 119311039013063) (lf 123709622460577)) (node (node (lf 7969822186296669536392) (lf 3424585) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 66524816023605) (lf 123158724870216) (lf 66524816023605) (lf 66524816023605)) (lf 62128917192781) (lf 1071986469458690218)) (node (node (lf 106113677910169) (lf 3383707) (lf 106113677910169) (lf 106113677910169)) (lf 103916399665325) (lf 53332287348809) (lf 62129856913457))) (node (node (node (lf 1368199) (lf 70926889525313) (lf 1368199) (lf 1368199)) (node (lf 129205167038635) (lf 12080783412) (lf 129205167038635) (lf 129205167038635)) (lf 46734412128323) (lf 53332690001999)) (node (node (lf 99516071190675) (lf 3490073) (lf 99516071190675) (lf 99516071190675)) (node (lf 132504104607917) (lf 117659824472116) (lf 132504104607917) (lf 132504104607917)) (lf 129207314784459) (lf 59930162274341)) (node (node (lf 981871590655615122) (lf 3318163) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 136902151184553) (lf 14631485526) (lf 136902151184553) (lf 136902151184553)) (lf 14295916691) (lf 68726792429613)) (node (node (lf 12013854883) (lf 11275378728) (lf 12013854883) (lf 12013854883)) (lf 9298010295745849426076) (lf 119311441764505) (lf 1859795))) (node (node (node (lf 1679493) (lf 141304224751857) (lf 1679493) (lf 1679493)) (node (lf 7315365933) (lf 15033573472) (lf 7315365933) (lf 7315365933)) (lf 125908377247941) (lf 140202699612375)) (node (node (lf 84022336846697872777953286) (lf 3522857) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1387141674136010772) (lf 15301640246) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 14832738507) (lf 16040878247)) (node (node (lf 14832607389) (lf 3391851) (lf 14832607389) (lf 14832607389)) (node (lf 103916399583387) (lf 128657893703776) (lf 103916399583387) (lf 103916399583387)) (lf 121510330785941) (lf 139104127590605)) (node (node (lf 125905424130211) (lf 1785989) (lf 125905424130211) (lf 125905424130211)) (lf 140200551866543) (lf 9150593986187843141784) (lf 17181909176))) (node (node (node (lf 927837191354318982) (lf 3195139) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7449485359) (lf 105563317338136) (lf 7449485359) (lf 7449485359)) (lf 13893165251) (lf 106390194929471084095537232)) (node (node (lf 84628054252200188107194376) (lf 3359035) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 3825655831) (lf 138550948364346) (lf 3825655831) (lf 3825655831)) (lf 14027448519) (lf 62129453998121)) (node (node (lf 12819095703) (lf 3408249) (lf 12819095703) (lf 12819095703)) (node (lf 33539064504349) (lf 139654083887216) (lf 33539064504349) (lf 33539064504349)) (lf 119311441748119) (lf 132507192090799)) (node (node (lf 11745435815) (lf 1187975) (lf 11745435815) (lf 11745435815)) (lf 141300197744829) (lf 999919527894007962) (lf 140754468831452))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 2089087) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 31339370061861) (lf 442375) (lf 31339370061861) (lf 31339370061861)) (lf 141300197744801) (lf 68725987057741)) (node (node (lf 663569) (lf 3449251) (lf 663569) (lf 663569)) (node (lf 11879702695) (lf 123155503644696) (lf 11879702695) (lf 11879702695)) (lf 57729796874309) (lf 123710025212121)) (node (node (lf 101715094462601) (lf 3350935) (lf 101715094462601) (lf 101715094462601)) (node (lf 31339772813353) (lf 14631305280) (lf 31339772813353) (lf 31339772813353)) (lf 16040714443) (lf 13355938164705535279146)) (node (node (lf 35736342749209) (lf 3539321) (lf 35736342749209) (lf 35736342749209)) (lf 35738221977629) (lf 118211661586583) (lf 140203907735727))) (node (node (node (lf 1122437) (lf 70927023841377) (lf 1122437) (lf 1122437)) (node (lf 828759099802173576) (lf 15704580202) (lf 828759099802173576) (lf 828759099802173576)) (lf 14161584323) (lf 139103322218701)) (node (node (lf 7748434236364146507923) (lf 3260687) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 62126769446957) (lf 125355600674856) (lf 62126769446957) (lf 62126769446957)) (lf 7969930299079227113608) (lf 9445746397715736690848)) (node (node (lf 1270031589472165906) (lf 3195211) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 66524816023593) (lf 138551887888456) (lf 66524816023593) (lf 66524816023593)) (lf 132506252353743) (lf 62129722712165)) (node (node (lf 123708011454617) (lf 3539327) (lf 123708011454617) (lf 123708011454617)) (lf 106115557138605) (lf 53332287332377) (lf 111225898279994892218925104))) (node (node (node (lf 110512261243017) (lf 70926084087873) (lf 110512261243017) (lf 110512261243017)) (node (lf 837765199746654370) (lf 12885426193) (lf 837765199746654370) (lf 837765199746654370)) (lf 55531042086981) (lf 12913288357382309134366)) (node (node (lf 99516339658901) (lf 3178785) (lf 99516339658901) (lf 99516339658901)) (node (lf 8855301943827497287824) (lf 131953475846196) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 1053955576194228418) (lf 13134568226422339960868)) (node (node (lf 4093878293) (lf 3473761) (lf 4093878293) (lf 4093878293)) (node (lf 1116998273120764056) (lf 136353804124246) (lf 1116998273120764056) (lf 1116998273120764056)) (lf 14698569875) (lf 132507057873069)) (node (node (lf 29139809902627) (lf 12482723845) (lf 29139809902627) (lf 29139809902627)) (lf 69823350956091) (lf 119311441666201) (lf 991319))) (node (node (node (lf 385055) (lf 141304224555201) (lf 385055) (lf 385055)) (node (lf 11879686309) (lf 16107044881) (lf 11879686309) (lf 11879686309)) (lf 8412670172896167501956) (lf 140202699579551)) (node (node (lf 118208171532435) (lf 3375413) (lf 118208171532435) (lf 118208171532435)) (node (lf 103915996995733) (lf 17046683702) (lf 103915996995733) (lf 103915996995733)) (lf 14832738501) (lf 15168225446)) (node (node (lf 2080595991) (lf 3309933) (lf 2080595991) (lf 2080595991)) (node (lf 855787295844221098) (lf 128658162139236) (lf 855787295844221098) (lf 855787295844221098)) (lf 121510330671253) (lf 9298240007368015970476)) (node (node (lf 125905692598437) (lf 15704563818) (lf 125905692598437) (lf 125905692598437)) (lf 1144019871287591070) (lf 121510733439131) (lf 68726792364093)))) (node (node (node (node (lf 1204359) (lf 141304358887647) (lf 1204359) (lf 1204359)) (node (lf 89464347826477860678582280) (lf 12885426183) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 106115288670369) (lf 123709890978005)) (node (node (lf 1712273) (lf 3383707) (lf 1712273) (lf 1712273)) (node (lf 12819226795) (lf 136349643374616) (lf 12819226795) (lf 12819226795)) (lf 99135164195684672269221896) (lf 123710025179297)) (node (node (lf 119307817394325) (lf 3506497) (lf 119307817394325) (lf 119307817394325)) (node (lf 35737953558553) (lf 131954281152576) (lf 35737953558553) (lf 35737953558553)) (lf 8781650092566125297862) (lf 130307900334251)) (node (node (lf 53328528777241) (lf 3391869) (lf 53328528777241) (lf 53328528777241)) (lf 68723570810925) (lf 972895731106496662) (lf 140203773485263))) (node (node (node (lf 1105927) (lf 70927023743073) (lf 1105927) (lf 1105927)) (node (lf 58827831894059) (lf 16912539772) (lf 58827831894059) (lf 58827831894059)) (lf 15235342531) (lf 9298167940976811344076)) (node (node (lf 46732801122323) (lf 3277077) (lf 46732801122323) (lf 46732801122323)) (node (lf 91882494649641645491191824) (lf 138549740404776) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 972891882211803272) (lf 15369789603)) (node (node (lf 120407060603027) (lf 3391829) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115288703145) (lf 123159530176596) (lf 106115288703145) (lf 106115288703145)) (lf 8855378520966094717072) (lf 59930565189709)) (node (node (lf 8265006124671490523280) (lf 1106053) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 139101174472861) (lf 66526963769417) (lf 141303419363537))) (node (node (node (lf 237573) (lf 141304359002305) (lf 237573) (lf 237573)) (node (lf 3288703019) (lf 14227767313) (lf 3288703019) (lf 3288703019)) (lf 117111478853827) (lf 123710025195679)) (node (node (lf 6641530511650192507012) (lf 3227941) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12550824099) (lf 12482723894) (lf 12550824099) (lf 12550824099)) (lf 5436448837) (lf 130307497435301)) (node (node (lf 12684861595) (lf 3375461) (lf 12684861595) (lf 12684861595)) (node (lf 1414164371881811994) (lf 15302606948) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 1531274456747122756) (lf 139104127639757)) (node (node (lf 55528357437477) (lf 13422362629) (lf 55528357437477) (lf 55528357437477)) (lf 34638576148527) (lf 119311307448473) (lf 712759))) (node (node (node (lf 1695889) (lf 141303419248833) (lf 1695889) (lf 1695889)) (node (lf 15906218149) (lf 16912621692) (lf 15906218149) (lf 15906218149)) (lf 12027664488512300269574) (lf 9371954918371161129118)) (node (node (lf 963857191810515078) (lf 3506485) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 101716973625493) (lf 117660227125306) (lf 101716973625493) (lf 101716973625493)) (lf 1695823) (lf 62129454227529)) (node (node (lf 10805829787) (lf 3408241) (lf 10805829787) (lf 10805829787)) (node (lf 855786745484361882) (lf 139653278580836) (lf 855786745484361882) (lf 855786745484361882)) (lf 990909030104334484) (lf 69826572574827)) (node (node (lf 8412490009117514285188) (lf 16644087928) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 96718788228421268288241712) (lf 122610245001371) (lf 14020102025498287898684)))) (node (node (node (node (lf 1597587) (lf 140754603065566) (lf 1597587) (lf 1597587)) (node (lf 101716705222823) (lf 14228185172) (lf 101716705222823) (lf 101716705222823)) (lf 9445602264933595480224) (lf 121510733455565)) (node (node (lf 10134659219) (lf 3195149) (lf 10134659219) (lf 10134659219)) (node (lf 16040583343) (lf 11274731560) (lf 16040583343) (lf 16040583343)) (lf 114912455614661) (lf 141302345474265)) (node (node (lf 6789122479188201341064) (lf 3178821) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 66524279136281) (lf 116561655005256) (lf 66524279136281) (lf 66524279136281)) (lf 62128917192783) (lf 131407411765419)) (node (node (lf 88521357631641) (lf 3506557) (lf 88521357631641) (lf 88521357631641)) (lf 106115557187757) (lf 53332287348821) (lf 9372026984762365821102))) (node (node (node (lf 581639) (lf 70926889590881) (lf 581639) (lf 581639)) (node (lf 129204361732267) (lf 10201735192) (lf 129204361732267) (lf 129204361732267)) (lf 1613893) (lf 9298154428528259072156)) (node (node (lf 46732801187861) (lf 3408153) (lf 46732801187861) (lf 46732801187861)) (node (lf 132504104607919) (lf 105565196386356) (lf 132504104607919) (lf 132504104607919)) (lf 120410416455883) (lf 15772442819)) (node (node (lf 120409073901723) (lf 3539285) (lf 120409073901723) (lf 120409073901723)) (node (lf 136901614280873) (lf 136353669906516) (lf 136901614280873) (lf 136901614280873)) (lf 14430150867) (lf 62129722662957)) (node (node (lf 12013838499) (lf 1187973) (lf 12013838499) (lf 12013838499)) (lf 9298023808194401697964) (lf 123709622509781) (lf 9445818464107209818288))) (node (node (node (lf 1679505) (lf 141304358904033) (lf 1679505) (lf 1679505)) (node (lf 4094042157) (lf 1785873) (lf 4094042157) (lf 4094042157)) (lf 125908377182403) (lf 140202833862863)) (node (node (lf 1237015) (lf 3424553) (lf 1237015) (lf 1237015)) (node (lf 1387141674337476644) (lf 14362001462) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 7315628109) (lf 1062975421309026468)) (node (node (lf 14832378013) (lf 3506533) (lf 14832378013) (lf 14832378013)) (node (lf 105016045559963) (lf 16913219708) (lf 105016045559963) (lf 105016045559963)) (lf 12544200349672429617172) (lf 132507057823917)) (node (node (lf 88255274378863047984037892) (lf 14362001413) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 140200686117051) (lf 136904298930329) (lf 13872528070709319761976))) (node (node (node (lf 1433759) (lf 9482761497348356702400) (lf 1433759) (lf 1433759)) (node (lf 3288719403) (lf 98966247473176) (lf 3288719403) (lf 3288719403)) (lf 118211393167559) (lf 53332555800609)) (node (node (lf 84628054252200188107210772) (lf 3424567) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 828761849185206420) (lf 128655343566906) (lf 828761849185206420) (lf 828761849185206420)) (lf 7449862223) (lf 57731139051561)) (node (node (lf 10671579287) (lf 3506545) (lf 10671579287) (lf 10671579287)) (node (lf 35738222026781) (lf 139653681234026) (lf 35738222026781) (lf 35738222026781)) (lf 5839052823) (lf 16175194347)) (node (node (lf 10846892702916925472774) (lf 17046741118) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 96718788228420168508112928) (lf 999920078253867162) (lf 141304224653501)))) (node (node (node (node (lf 73733) (lf 140203706269886) (lf 73733) (lf 73733)) (node (lf 6789194545579406164104) (lf 1785991) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 5033730115) (lf 139103053766813)) (node (node (lf 10403111059) (lf 3326221) (lf 10403111059) (lf 10403111059)) (node (lf 62125695688745) (lf 116559507521576) (lf 62125695688745) (lf 62125695688745)) (lf 119310502125705) (lf 9445746397716005191888)) (node (node (lf 7969822190145161576584) (lf 3457353) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 31339638497305) (lf 125357748158536) (lf 31339638497305) (lf 31339638497305)) (lf 62128917192777) (lf 1071986469458493610)) (node (node (lf 123705863954585) (lf 3408255) (lf 123705863954585) (lf 123705863954585)) (lf 103916399665309) (lf 53332287348761) (lf 111225898279995991999184976))) (node (node (node (lf 1630343) (lf 70926889394241) (lf 1630343) (lf 1630343)) (node (lf 102816082649251) (lf 442385) (lf 102816082649251) (lf 102816082649251)) (lf 55531042021443) (lf 69825498701911)) (node (node (lf 117108257235091) (lf 3522841) (lf 117108257235091) (lf 117108257235091)) (node (lf 132504104607913) (lf 14631206964) (lf 132504104607913) (lf 132504104607913)) (lf 120410416439491) (lf 1603340847951945796)) (node (node (lf 981886983952621714) (lf 3342687) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 136902151184537) (lf 123159664394326) (lf 136902151184537) (lf 136902151184537)) (lf 14698602707) (lf 110016382146554406048989228)) (node (node (lf 12013887651) (lf 12080021509) (lf 12013887651) (lf 12013887651)) (lf 9298023808193998979228) (lf 123709622509769) (lf 1859763))) (node (node (node (lf 1417373) (lf 141304224751841) (lf 1417373) (lf 1417373)) (node (lf 11879686315) (lf 15301640209) (lf 11879686315) (lf 11879686315)) (lf 7822338331541218279556) (lf 122610245099679)) (node (node (lf 84023517546408279781031942) (lf 3260715) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11363464596172608667668) (lf 15704342582) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 15906480331) (lf 15235342503)) (node (node (lf 8117414157133615939732) (lf 3441003) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 105015911276715) (lf 131956428636256) (lf 105015911276715) (lf 105015911276715)) (lf 117112149942421) (lf 139104127590573)) (node (node (lf 99517413499043) (lf 15033171973) (lf 99517413499043) (lf 99517413499043)) (lf 140200551866527) (lf 9150593986187708924056) (lf 140754200232120))) (node (node (node (lf 1187857) (lf 3219847) (lf 1187857) (lf 1187857)) (node (lf 4228243499) (lf 109961363914776) (lf 4228243499) (lf 4228243499)) (lf 14430036163) (lf 106390194929471084095537184)) (node (node (lf 101715094462613) (lf 3391803) (lf 101715094462613) (lf 101715094462613)) (node (lf 4228309015) (lf 139650460008506) (lf 4228309015) (lf 4228309015)) (lf 14966989007) (lf 66527500509225)) (node (node (lf 14966579351) (lf 3424633) (lf 14966579351) (lf 14966579351)) (node (lf 68723570860085) (lf 138555109113976) (lf 68723570860085) (lf 68723570860085)) (lf 122610110881991) (lf 17114734831)) (node (node (lf 11745419427) (lf 10200743943) (lf 11745419427) (lf 11745419427)) (lf 106115691389105) (lf 1810525) (lf 140754468831420))))))
set_option maxRecDepth 524288 in
private def p2474030 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x30f2000c00118b122ae164839505e5220e03488831155000663680008aeb0dfc1a740f38a7e2302000c9d70aea000407988bd06061f7245ec48f0b8216ec2e289df13a6273c45e88fd139522f641080250042218443588bc91fb0c3c4e148bd93e227a4301851f0cf32f142ab45ad925e26444a1448f86061f82000c9d70aea000406b85ad18e216ec4e9848f078219e44e588bd18e519e647e8c6a891f17044ef85bb13a617144e7848f1396009401086790aae23f649a888b11de23f233cc023004217fc30189f110020dc41d5839b137e271c16f88eb069e221c480448f804a008400f819318b603f441988b7117627d44428889125e247c2ab867913b6123c29f865d192131ce63989f498e316b43ed4c5b804a008400f819301fa22dc45c8885110e24bc485855707e217fc3018371100227c245ec3cd138516b62d689cb117a270a2d6c9d70aea035c0128021003e16b44fa88531092277c4f8819301fa22dc442892f18e22fac62d89d2992311a42c94c8f88f6163a2d6c7cd138515d62ba85ac991b04e41b74c8b8eaa0192644c3ab1001237644688dc91af260446b45ad9386275c06b87cd0b5a27d2643cc810fd932166128bec9907116c36848c38eb2230a000cc6d000132065c588ea98ff2e2c4984c7b92fe235263cc50b0f7131de3328c68933711ec371494193362502628c29300f92f1649889b18d0a221c4a240f585fa2422000c9d71386000407a89ca91d30ccc3ef42fd932223a207ac0f5117a0bf247ec023004223f2460c6490b190bf606b80250046008400f82fd0f921f344f689f50b5a03f445b888511d224bc16d8553137e274c1998c528b5b165446085950a6e31042c789df08f616b24d4c91b12ff26444a848c38eb6019245ec7c90f9a27b442a89f490ff2614027c94b117900064eb80d70002270c4eb887f0f9a013c4fa48c193a6169c2d589df139e194c451404f809e27b42ca87da90ff270c4eb87c90f9a27b443f89f4914711ec2c8487f90a6277c2d389d318e22faa2d6c5b1139d0bfe443897e82cf2624460412592fe2604485404f8b5a16cc4e98c4113bd00064e1830f01ea059c010801f01fa22dc45c8885110e24bc48582ff18ee27c462883c1009e000441083f107ea0de44e38125118621fc45187c913da31e44d989ab136226a45e2885109de27a4150806898ef270c63b8c51804a00843e4855318a227b261dc65d0bed0bfe45c88871216048c63d89f105fe31e445c8887121622dc44288e9136626ac011802118fe0b7c4df8c8107e20f0c4e382c91032206c1b782911875320641f8c7513bd0bfe410812318fe0bfc1f84c7f86e20e241bc89bf138e31f6164836898f731dc6398c7898ef31dc63cc7cd13e931de4248c5898eb194c40d4c73903631c632e89da98df0e841b440f581ea31b606d89c298d70094010855298d31e4c40b4c6788ba0192632c3790fd9318e476820d11b3222446c4c618cb613042fe4c5f8ebe019262ec33d0fb9316e301855698b31f244f64c578efe206262ac62b0ff931364c8898e98871704601c86d0fb503d64eb8c4313da03d40798167009e00044d48c4d1805314e2dd87de989b009401180210f9a27d462689df0326272c42a8c47137e0b6c477888b126a154c628c9d3189f16ec3ed4c4d8b82312e42987da989316ec3f04c4786661f72622c5c50fb52e661eb8b989887059c027800113521f246014c418a6e16dc329858c987f197c2c94c3d857e106a61dc6650cce01f261cc76d0dc930de29c8c30986b130c2fe4c3390c21f72618c60f0bed23c644688f0985f0cf415f8226985b1dfc40b4c2b875a0192614c88b1269309e43087de984b154c611c95512ea24ca610c2db183f24d460ec94b11dd306e48d8c19932224ba60bc3370fc126765da88ec933726744cd4c1592fe304e4c08970981319742c948fd98121f72447c88f11f9304642787fc981f008c01082da97f711ec5fd4c0d88b612ba605c92111b5302619982db137d24864458920980f1d243ff4c058b9a1f6a601c0df116221fc461812698030ccc5ffc86b0fb92ff623d86e697f714dc2dc858e97f31dfc3dc4bf78756106a5fac5c117e721a43ed48df88f6171437387bd0b1d2316462896b11bd2fc61bf82d697df139c0324bed888a1b0a5e4c4dd17912fae29b85bb0b192fa613b823297cf107c26684b508962f964928989122d2f8e36a86d309d21d5c0324be18daa1b4c274845e97a3142c5e84bdf8f2a142c03e4bdd848a1c8a5edc7270e092f663bb872297af1cb43814bd58e062f4e4c6895b933a256a5e8c29700f92f3e4288816979b1ad400d4bcb871220a43f54bc989be1ff25e3c7c106b617da5e2c3df07ba01f25e1c6af0f852f063c28bbf9096205a5dec951132225f25ddca87016a2b025dcc3df0cce207a5dbc1390bed2ed6444895497671ac43e14bb18c3a01925d7c3a517392eb616782d100352eae38e872304e2137c0324ba991462e9e028889790fe225a43cc879000d2e9635b84c30e412e8e35b86b900352e86003805110f2262444a48f3933a23ca5cfc84910312e763a8874f00c92e6e26086610be52e66164839506d12e5e3998b9587121faa5c9c47b0b152e462228b1c88e311c45c7c4bf08692e3645180689717221c4c94b898852109438d4b8783f61b9a5c2c1db05ed) (ReplayFast.packedGroup 6 0x16ec6858a510d8a180c61143ed94ca02b466a8a5d14de1aec2ca86c112a2254c4428887116e250c4b789931a421fa40a486030c0e29442e685bb149a29546a18d1913f226cc03f851f0aee1e7c13e82570ee21dbc0288a73112a215443d8a491142064c1f6806901ee05ac3414d4394de29944fc89b300fe341c534851f0aee1e7c13e82570eda1dc43b7805114e6225443d8817114218ec03481890d05341e35d8d16977b29bc04688211076329453449419a7a341c05686bb0b2a25046a38a6d1a862084427884b149229a419486ed0fae2ef43604d438d76341c4a0805700aa350a6a3c05700aa21246a1c7ff19e21d924a0ca59015a03c46838d3d1282350c054859500de01ac02b8053136e20042ff856314a2034400b809d0132131c2fe8671199a29b46858d458d8a308e61185569a87296469fc6131001250652c8d070d76015c02a89410c26218c3b28802928320845328a731a0e03c435d859500de01b402b805500a626dc52e8ccd14da21744308a690eca29243b78803032617fc2b180d501a2005400b809d059a026412484c706da17f4522863b0cfe25046634d3d9a0e2994392872d0e4e29bc5348d3d14e634fc42e87c514d9350626385fc9a7f341c3928a650e5a1ffc5374d3d90961ffa69dc84b0ff9341e6838d149a6f337c2228c249a0f03c405480ad0b2a01bc02b8053136e341c52a85bb1a1629440688017013a02642638d370d8a255444489330aae17fc2fd8a589a6f2994697c08f011a1c9439687271a6e29ba683c37114ca023c0468d071a5e1c943938d3794d2244642e87ba911b22344884d2f86e2341c0788d2f015a34dc3608955111223b43ee837101520c0c17682df147934de35d8d1900a626dc3778a4d0b9a035417687dc9a5f2124689c7cb14e5341e05480ad14ca1aec2ca805700aa29bc3b4872d19aa29745c58a510b9a29346838993110e254c36086ef1a31341e047808d1a42208441d8cce9717180c5c5855099ab16542e985cb149a29442228c250d892e2e63f87f08aef147c41d87a6815b338c53681c514ca02340448d2f015a29242bb8a3d03a228ec19e82288aef0ccc6878a550b8217242dd8d0b14ba344c5288371075629bc39686030d7e1fc428dcb8b12a502b66978ce314da341c442896f123622dc0e28a651a6e29a4393851b147602b4696451b8b2a02340448229066e0d045208a3d146e1f3c52a85bb1a163354528446b8a3e1e7a056c1cf03920aa42ca8d3914ba17042e585d714aa294451b84450086124424a846b0aee146c056832501f134e6423851f0f4d34de35d8d349a5f338c53686bb1a5e29a469accf11a6729cc698c7cd148134be3778d2d949a17146884d2b840a0fba694c4430d7d11ae21d846b0921349e39687f09a4b1afc691c5ff086e15ba690c72d0fd5341e6838d1599c629b2397c2cb059a006a223c72f088e1afa689c053136e0bcc17d82cd01a1341e6838a3b12a224bc53285951a26343c52a85c50b76293452886f70d7e1c94396872714de29a468a85ff0a9d347e42e87dc9a3b02a417b4d1b811e02343928727199d02b64fc89b300fe02b40598ba09a3329a468bc7cb19e229ca68ac85d0ff9344e6858d1194aa343e3e78a409a1321243fe4c13982622e2683c1c514ca02340448ce314da08a419b8341148228f451b8d0714d21c9c6848d0b1a1b1f3c52a4d0b8b8a16ec526844514a134264a8892f0b2a1afc3778a4d0b9a33dc5284d078d7633c4682c7cd14e5340e39386ed0d7d21f64c5887c9a0311ec2544ba9975201a2678c08f011a015c02a877f19e21da43da4cff84b609541fb4cfd83160f2c1fa4cfb866e08a2185c30b148133e605882d899ef02d42a94cf586e60fc2679c31d06e60b5a678c08f011a212c5fc4cef8cba2962676c89500a133ae6668a6c99d31fb4673c993110e23ac16c4ce587ae105a671c7c91481338605a855099bf1bcc66ec4450d7d336e1c482d899b31f1c5364cd78dde335605a8cd3984a1afa43cc87b10f133463e38a54999f1eec5344ccd8f8a29ca665c0b505b1318629f8c60996f1f0c2188cb70bca1ff2664c99d0d81331e41883c7101924964c489248773109426d8464876f0ee402f83b6998b14e42fb4c5590ca330c615875918a9330e40087ff0c5a230a660c0a101d130ae1d78c2a997f139427086d0997b14fc29b863699771e0c65cc1ff0dc932de5e484c4996b205c40d83db17a12f162408bc4996713ac03286290ed132c6273845e995f006423f86e30dce1e0c1004cad995a2c742e08b18995b17142e98b3e9957139c2324c7398e632a454e86f1163d32a637e86ef154d329e3c187b8994b015402b808f0ed21eea651cb290dee2dba639cc7316d1326664a875d0ebe3262650ca69105e29ca64fc02b005a274437b89e5193b1aa436a4c9b992a1d6c3ac8c999762019464bc3af100132563fe87ff075a2ec2649c31f008603f2648cb4b0b762cea639cb230dee2aaa5d8c61f176131c61d582f498db11e43714c6b8f7a15b262dc9b313561e543c9807c98b3114436a4c3d857208a248fc975123d2f163c086e293e31c9436849e988d21baa4efc6df0f85275e136806493a70ce43ee49cf8ef22f3a4e3c99d05bd24e64c08938937f0ce43ef49018552084247ec6ab0f85000600089c291830de41a748bd865e)) (q (ReplayFast.packedGroup 6 0x1bbc393848d13521afa31bca5914aa14fc67787c3148224742fe8da106c218dc682491d99de296452a853f0e26338c53687c3148211a465e85c5149a172451b85950c262974046808b00da01ac02a89b713fa01bc02b85ff0856131c5d68d5714d2147c6d78d810ff61fd43a48d9b14c232841f48d0b0dde105c2468a49136224726d7c06f0856015c26387891a0932f63898ce314da336469948b9930222e2389c71319c629b452a805300ae16ec2e086388e2729546718a6d14b214fc677806d00d6014c03780570b1a1c4c65e80a11b5e04ec16985fd0032131c6988a731b361e2442a83e1103d36ce42a87de9b5f29646778a550a7e162c4db89fd08fe2eb265eca5919de295429f858d1b5e038c65e4db190d61f6a6d7c53f0b1a01ac4fe806f00ae03a429f858d0f8636ae3588da8910b0d0c3f0471394b236ac6718a6d19de295429f858d00da01ac4fe806f00ae35a40748cc1013e34c453987c31b5217f4389881f102e21544424dad90d623a238cc7190bf936ae6778ce314da2904047808b00a6015c31c86a710a634124c7c981123916e62dc898e9b031f0c38d871d098606fc6c04d5794b214fc677806d00aa26dc4fe806f00ae11fc6ab87c3175a36842fe84c70e861ddc38e81bf048d355e36d8d569b53005c04f8d40910b22141f04da78e320dba6d2c76f1b471ac4532463799de18dc40d4da180d6014c6cfc0a50275367600b847f01d2164a6cdc789102d366622285569b2f26dc4fe872f0f85365604f8368985b212c6164d9385a61f0a6c8c973121935162ce8d449b1f023c04687250e5a1ed43bb8a649b1b07ec3724d8b8b6a1f5a6c4c7c70f9629b44298a729b0f0e243f64d85879a2902606c08f011230324b9c97512e5360e28f848c9b032eb41234d7f859a1f0a488c753011e02344884d7d8a6e162a60ec6a903d21b5249ac935183a0b626b6c77f0f1229a453280ad0dde35ea5fbc08d01160ccc5fb4ba3802a00642a448a5914a01a24d8c193136125264a58948910b221452c498f8a6e2e4a442ca41110a214c6bc48878e521fa2442ca6f0c6e29041eb8a490782208467785ff13fa015c02989b714ba18e429c8ba30f862eb41648361147a17f41c48305084a1fb44c78993110a221c48488eb07e20b640c980a9146e15b42e88d78974718dc52083d710220f046778ba3179e35e25d1c7bf00a6015c31c853914ba29bc524882119de17fc4fe8055136e29a443b8d6d17461aac09c8a610bfa1ccc38c836d06e20efc3f98d69131e28dc442830f032624241f84d6d8a7233bc0378057179a1c5e00b81391a8118de4108cef00ae015402986371a2a2124428885510a629bc534881f149218d431c8d7d0ece1c5c3df8d6d06d11c5e53287290a7217fc4fe89b70f862eb41648a41147a0c141c487f31326221c475895305b20b5c054871714c202b42b68437089e1afc3778a4c9afb14e45378cef0bfe27f402b8055136e35f41b387bf175a0b245208365147a0c14392876b0712115c41087f31326221c47582d7038a1b526bec9fd136e1c5438687c306ca2eb26bdc7270d811c165e987049adb179c09c8cbd979a1f0a1b2c7c109862e941b285fc8e2f115c368463780aa014c3fc8637059229041df88551af118de3fc8d7b10a629b4677806f00ae014c40f8d6d0c6e1c5c02b8053197a33426bdc7f919de01bc02b80530c7218d429c881f0e2f1f0c5e68017027217f41b78717098d35e63e48a6c9aef1dfc43b4d698116022419c85d11ad135d639286d29ae70dfc3f64bf9811e02345fc4d71910a263c3f44d6f94ca1de43db4cef99de34426b6c60f14b103fe03589fd01fe025c0744d6b9aa629326b4c0cb024133be6778d329acf1fb46b2cc4d1285358e420851f0b5e19f26b0c0a91ab1222e44589489abf0f043d0876d1031357606282f89ab70d1406583489ab310dc2b64d57811e02343dc87f50f693556047808d10ba1ee26a9c08f0112354623d85c50959353e2e287e09a9b169c6a5c1930cfd352605a82da9a8f168c6a2c51f0cf923de4c088f69a87074416b899d17d934f6358871a9a6f21243ee488b9a72222c4bb4d1b80aa26dc0db81ec979b27f44db86b317993466154820e99b321243ed4cd58d121f6a65bc053136e0274069435580de01b402a8819102e1ffc3fe8cd506aa091c0df81c1196e1c6a66ac06f00ae1c7c38e85e108661312642c08f011a1de43a187b698470aa43d04bbd90761fa24aac64d0d492546222854e91131ff453744878a8e04ea1f6c0ad14ca165405483ed146e121c537895114a22ef42ec8a4d088a154c499888912aa1b143938a6910ba346a5deca6d015a0fb451b895114a202a42ca8cd914aa171c52686f3088a3212243c72d090e29444a8c5d10b7a25066688a6c890f16542438a6d128229742ea8d37149925062ca88370c061fa44c98895910e24c42a844878b2a33542ec8a5d149a180c2228d4487db02a405686bb011e023402b805500a626dc0788d3d128229bc3b48ce314da335452e8bbd07da121c3dd8a690dde1bc45268a3b0b9a035443dc3370fb9121e056887b14aa335452e84870c0629442e68a4d0dde341c534448790f6295466a8a5d0b2a1fa44c78993110a221c4a1893112a61b142a88a510b9a2934377848714d219f4428863f14e521ee66a8a5d0b2a) (q (ReplayFast.packedGroup 6 0xfba50ac4c3086928462e687e0941b1c6c13287229413064c19283f6940709840f64a018b2e2e2a4fec6b3195d27ee2a08d9c93e720f45cb401b93d6006a4f3c9d9140526d64ea8a00935b27344fe49ab938a27ea4c8c9f31355262e4f08990931327bc4c5497b93ee26224b5c9e712f5252e4e8896a927b27044a5492b937624f2493c9e5125524564de89269227272448a490793ba244a03ec9b700f9240e4db890691ff26d44814039804e00e2017c9ad005d007600e88fe940b00ac70c49af850a3822026c0270099012601380488097009c0254045810200c4022407d935e01f2009c01300f90046008807c801f003c03e401b9452006a501ca1b0035280650b801a93fb284400d49fb9412006a4d5ca2f00352646510801a931728b400d49899466006a4bdca27003525ae50a801a9297281400d493d9402006a495ca250035249e501801a922b283400d4913943e006a483c9fd0035240e4fd801a80e701cc00d407180e2006a01fc03f003500f601e801a807300e400d402f805e006a47fc9ab003501d603a801a807700ec00d4051920e0142034c93d00d1226e4b5889a910325ac440400792f6001a47dc97b11f5233e4bd88ce915b25ec456489392f6224a469c98b124d22fe4c488d29153264447f48a79226240a44fc913117d10864a5842089f324ac27c4421922a1082034c8a900d1226e453806880a3227c028489991320142440c89b00a1001e440800697bb1ae45ee4d438dee350a4d8c733136138c635986d0995f004c6574da98a8e36a26cec0131b391c5e2a38716996b00fc65a4c9b90ca326a70ec6ab1c6132960468ca486ab21241aa4cbb86823872637c2c918dd2f7e35a8cba97b300fc5ef42af810a0aba156c6b117b107de04282ac832b020c0ca40b9804202e205dc0210175075601181d483af008c0eb40df8066037a01ac03503ed11be01b846e889700942254be7804a2f9a224c0250891393e35a8b86808b007c0224e1984c23862710c8611c41393619988aa9c1302347264dd5865e38225fbc86117ed33060478dd4990b212c6424cb1805a32c2655c02d19552fa601d8cc08a67023c2994483807e120a231c02d08c5013601c804c8a6b023c29a452d811e14b2298c08f0a6114be047852e819f00a406740d180520342069c02901a50b0e04682c28583023416042c7811a0b1a0d4c08b0351012601c8048835f022c0d7404b8072012a127c24f17d106ae04581aa97a300fc5e840e9807603a2076c03b01d903ae01d80ea840300f410040ef807603ba22fc02d08bd035601480d4858b023416241ad811606b2232c02d08c91186016846088cf00b423341f3805607ca0f7c02b03dd07c601581f083db00ac0f64e038116380a70dc0291c3536f626d8dbc877300b41dc4e4d84be0b12725c19306360fc2724c15d0c72391e03183be9c8b011c08f4e43898217ca720c50d09fe1ee271fc7b30a021eea71ec4c10d621e2c38d497588461b9a4b0c97512c138ee23d85bf094938e602381209c6f07d423486e69c6b079c11449818e2217ea475c98111d525764c8895c9c671f3456a4e318e961c6c26d86d09c5f05ec1b447458e8a1d1c0324e2d847a0d9a450c8a100d138ae13282489c5318241c887ec816302c41c882d8913b014449e889c9c4f1ca43f5469d8d3a1eea712c7b309ca1ee26ffcdff0f3d21f643e800685570aac44bc051112e2392711c0a905b138861cd87fe9c3f1c9c5994e1d8bb21f8a70dc099029a034a70cc1b503e5385e0de81bb06cd38563e78ad49c271e2440f4e118eda207a707c24506cd3836239858e9c171ca45994e0983d222aa6cac2d11b29381e32e881e9c0b14fc3e14e0382de052c0d54e018f4237fe3f58dfd989a25ba6fdc4590da1322e1b78367029e2eaa3b1c75719151d863b080630ec537e63788c229bef0f441a74df59be61f343e78b4a9be72b5c6f8c7cb15cd37be56787cf15dd37b63e387c915ad37ae030805f0ec937a629c8619100233146f3c5f304e2053c5e4806487cb05f40c08bea87c70f9403b83e29bcb18b431580649bc7189c31480649bc3018403183b49bbf21443ed4ddd8b2e153a6edc2f705e605640684dd995ee0de45864be197c2375e01686d49bab13942964dcf907e361a497c991125e153a6aacdcf1aaa21443bf8c2d0fb62064333857f0dd2314601e8c509ba71e1c6e8c3dd1031373e3328bc09b9b0ad43c387b89b9700a4016856c9b93287c03e4dc78a6e16ec2b54d558efe35526e2ca2d00f9370e00b80191b2510c62fb85f90862131a6e0c14f0bf531ee63d820c914326244504dbf83a21afc4ce82d69b7b10942634dbb96aa173458d4db9805205644614db7805200b42b74db58efe29a2459c81f102e0f5c43b40dd80d20374453896b1165306e60d854e9b5f212440b4dab8e5a1fa26d0c2a90f4d360617786d48e5f26dc4fe872e9ae31e246894d5790aa0f82606c5cd1819342e3998445197b1fa4650cc7f0a9d24c64c08930975b1e7c6b8896e936320ec37787e912a7146c360491d9302254a389cd0f0c6f2964677806b13fa295429f8ce314da32f42e486370b261c4c66087c28e2729546778a590a7e18dc2c9806f00ae36ac5e6463794aa338c5368cbd0b8a29342ca8a590e26184c52e84690c6e355c35886a914d22994530851f1a16) (ReplayFast.packedGroup 6 0x3ede42d8c749f6b05dc0744fb38d661ad44b544f589ea05b60b68b8c815702ac16c4c678ad615b40ae8c669d031efc7404fb18022004c01d4faf8eee1b9252cc4370ad1292e22e86d093bb184c52c89dc8103021c0408495149527764ee8de29f5b0af420b4fab812e033a128c1b104a208d26bac1c51ae93ea64368ebc914f229c4cc4fa78636332a7d2c85f0fb53e8e13883b49f43108c2304f9f8a72183c2b54f9d8de23e6e0e88d7a9f33174c3ed43ad9d5618a41d64f938caa19447824c5f8eba317a677ccef1f253e5e29b856a9f2b25bc3cf43ad9d5637a41d68de29f27022c04786a69f231aa44cd4f8f86e63b725c9c5bf17253e3630483830fd93da628f85b11dde146434186091ed13e2e1c08f898e721faa7c3c4371bb93e16192819307e93e0e21284db08c13e0675d856e9e8f0f1c7a34c6b8b9a116c63586d49127224c44c494d911a253226ac51d09aa1e7a78cc1c51e313dfe3de856e9efb14e430c856a9ef7147c54e4f79990235ca7bbc31f19950a9615287390f413dd637e84929ee735cc6b2867c9d2b021c74a4f7186363c7a237c04308dd3dbe2ec87e088df3c0c249843908dd3db62e28b929ed70f1c765c3731d953da60c48ba89ecf13f42984f6586e20b627b1c5cd1e693d866e38ebb1989232e46585f29ebf1b5c7aeca030e413d6e1e38f5986e6392a7abc6b90f853d5675d85fa919705ec2fd489b832a226c4654f5389621c6a75dc14d0132033a509c8a9121100c601b80311d76284a7a8c749100533e6234849286fb0df467c4f4f84561c72129c3810fd6094c1a64f4d8a2a11b42494f4b878e3d261bc8f4783260fc27a2ca3d001e004c008893c9e87180c5964f418d52320a305c60b110224ea79fc01112293cf600889889e77265c79cc9490cfd146630385189e6f1454341401f8152371a000c021003e000407c4f3588b615a2799c4570ad13cc60578550887b228421e8b8c9e5f2b143b78ac69e5b02cc07e4f2b8bfe0dc44004f2990021ffc3af8bb0887b33b421e887c91a712d44698b8c99272d7c3b78b5c8cf723bc0278c2911da247c05a85a7008611144a88c930cf61252793c4370da93c9635586d2914b1aa4762847f17c1001e4508b8d114a001c6768ef708793c8e0dd82469e43325c5ce8c949e3f0dcc7864f1d962a0f0c5734f1b926a1542647c5c7191d10f621e854e9e3310dc36b4f178b2e1542363c4450d8d231609388c504693c565b4876f16cd3c4e586876f161d3c4619f8a78992f187c64b4ef9867e3be2787c5d90fb53c3605a8e4b1e1703d416c4f098d7208ec38e4f07816e0b62782c013001e00f2781c04309293c0635486d29dff07443634de790021ff46f385f69bd32e743ff4dc18c3220043fe82710a7236dc6f48dc10e921d74032814f02b217ec2b78efd8a0a36f26e0c61910021ff413885391b6e37a46e0815900ca2f242fd80991ce5370613885390c3236dc2b5856f0b9a13a42308065084a370277dc7770dc53be62e487de9def18143008ba69deb307c2ab4ef3888a24c42a74c21816a30847764ef18dee2fb2777c51f0b6219f2776c5a719c13bae05a8a749dd31c9c773c51f0ede1e7a6b0c97f05fa1b0c6b082da9dcb0dcc16c4ee3838a33ca28cc5190cf93b8636a86d104de07b276fccbf0a593b7615483ee86f70dec76dc1cd05ad3b661548a089daf2dc428f8b209dab10dc0e28c9c9da705743184ed184023b3e00c81b317c13b367668b2f0b322c72766c5970b3a2c5a765c2a906320fba764c50b09053b1e3e78ae09d8b1aa43714ec3855234e2760c53b08ae10d275fc6a90da13af62e88eb4915b22b444c4ebb8a3e124a75cc08701061a0a75bceab0c5a18ac5ce8c2b0ffd372652c8dc89d6b0cfc3ef4eb38f962af2758cb3b0f962caa757cb6f1d5b1f2c5a04eab8ffa20041d78b9c9d532f2421a84e909ce1ff2753c78916853a961b98a1e9d472d645a6863f167908de11b871e9d4315b4211858e9d3f199433380129d3b13fc28484ac9d3739fc217858e9d330f0c1bc83ee9d2f2a6c3788b0e991709146454e958a3a145c5d44e9393121f244d54e91819a0ea417a4315862a2a5c1958a78862b0c5c18a8a749d1f2b7c3968adc9d1b05ec09e4e8b88ba1b5a744c291052a070a743c1ff0dd53a1612287450e393a0e3a2871a9d031c8c50682469cff00fc01d858e9cfb05fc0764e7b8f9a29e273cc1930d0139de1e383d115a139c67388e7596ee1cb45b74e7382f604ea738c6bf16dd0fb61f68a609cdf1f345674e6d8d7e249a72dce5b16e21cb45b44dd78056375a735c51f0086124a734c0770ce1399e015802905ed399635c866d85961f0a334c66d00f219a2731c07500e219c2730c53b0d6e1f0a72fc6b30dc50136044804c9cbb397454b830f14e93976192830d14f1396e394873316cd3966004800b05a5395e3998b4e9cab2b745138ab29ca72a1406d8ad89b3b36745784e518ada056c2b44e19859a382629e87c28bc333bc30b85e09b3b1fac1bf8abe995f097c38e4453884a114c5144a25802a0b345124b979ae61fa43998ac297170dfc3998a27146732043f54a2f805600a417d4a2d807e00f43754a298e3628343b54a03836a280a513c1d117e117862f0861b141a0192512c0c514430bdc17a826d03dd287e18c8a1b83a20b5a50bc3c3061a)))) (q (q (ReplayFast.packedGroup 6 0x273418289b700b20034005805d00123fc44f38dcb13aa40e473689f71092355400d88471e1a3dc41b88913100218c429f865d102e206c1ef8bd101d2164a81bd0370b1940e67dc89cd138a00b402c800d001600241e083c3079a244c4fb88491032206c32e86650cce3a36746807d05220dba6e5c5bb1b9540564e290151fd124d605a859b126a338280ac5c1138a40543ed50378a7e241a81ac83d0e661fca6ccc5ab1b3140ce2e08fa48cf702d433d503183a226c2817c86b0fc53bc60e88ef0a05b339c3f5502b84021b92814c2010dd5183630686849f130e3c7c450258c323ffe29c856e920b22044824fb9938a3ee48024dcb8a6e372a6dbc00d001600243018db70a7226d27dcc00d001600248128fff1f71409e20f84b49f730024005800d138a3ee44e4885510313ffe1ec83db1ffe01f2812cfb9138a205c0058009001a21544e44fb9938a003400580091ffa3ee44e450238cc617ca7dcc3db001a002c00488551f713ff63ca8ffca043213c65a414587ea05141f7501f909a205a80dc5c70b190d661ac8246a003193440d4fed84861c726dbc00d001600242ff86031b6e26d27dcd00110353cae3bb899a945f06040bd836a93cb05f408b49d98f8a2622016c00d0016002401689890f9227124e4c7c9131100b601689c10592272451789d913ca016c02c885d10d60eea4f2c9c90fb9276601689c1139228bc1b889d91fda27543e089b7001a002c004801b13ca26b41d589911cb22784301883b0fda265c4a48e6d13ee3ee442a87df0b8a27446a3863b196a206c2c983db17d139662e08dd790da23a24f2c02d138227144e48a2f0592016402d83eb0776396480249c9805a27044e282c9139227647f689d50f7e0034005800906720cdc199892b122a27341e18f2b0b2a17142e089d1193e27846eb89e5088a406c00d88470552147c7c28f03203b2484487501b93b23cac2e287bf005a270419b85c10fb22714199805b00ba2f14296901b0f721b9414382c0a0371dfc80250198dc6405e373878304013cae4e287db1e56405642990049e5727647f689d50f7e375c4f287db104200b44e089c50592272419989cd078600340058009066e245419c892b1e562144802c7cd13ed3cae4f085a7001a002c004801b200a0aa437889d11f0a147c02184451216263c24a448b80b200a40138121023a03940d6402d8012002c006802d1322122c42489f71cdb1f344e2467b83a219ec16d49bd844a08a414382c489170024005800d005a26444ec8fed13aa1efc6eb87db0fba27942ca85c50b92170418189d11256278422280b51e5640544de833d139a27140c98e6d0dde27ac6aa89f7079a20cc7868371100217fc2ab8679126e122c44f80fc9cdb27643ed85c113c20034004800b0b9224ac3ee8fed13aa1efc6eb89e50b2a171418180b5005a26444e884451e5640544de833d139a064c16a82d3138a39b400d851f108e405c33c876d0bfe20041b883531e1a20641e689f69cdb1f744ec8fed13aa1efc6eb89e50fb616542e28303001a002400585c9125602d4016899113a211147959015137a271419e89cd0b8227846aa89f7079a20cc78683710ffe1c9473650178a3e211c33c85ff0ffa200439283710f3e0b644788978a02717fc2a84f2b92ae256461488f105b23cac2ab501186821f7a016c9d9001a002c004802d06061f842e4892b061226aa016c9d9005a009c80885c508f612aa808c7bf1bae27944ec8fed13aa2744222901111da23bc5da8c292026405c4de90190fc216542e085570c06278280cc9d91fda27543e0800d001600241a0892b0b56155c2ff8603120e278432485f70b823ed42c650178f7e375c4f289d91fda275480ac9d1088a074464f86c2a02727443df8dd713ca27647f689d5001a002c00480b5137617243f0833f0682273448a83891a8540463df8dd713ca27647f689d5001a002c0049011016a26ec2e487e1067e0d044e689150712286a808c7bf1bae27944ec8fed13aa1114013800d0016002401582d905b60e240e889ad137a310c19e822913c20a6c15f86030b46006c2ab87330dde24cc4b98576942f0aa450b500f8bae1f82806c86d18b9402e2228cd2a013074437882a91f82242c1f75007824204740b881aca00b00b4013805d09563d9c2575003832633842d6867ea003198c4834fff8cc2241a7fec79300f93fee1c486851aca1fca7fcc3d710aa206a7fbc96f189a1fca7fac78b1d013fce28285fa93b327647f8c7cf1389396672c82e11a6d3fbe0bc83e09fdb1f042dd8dca9fd71974483417582ea06b27f4c7cf13b13f9e4238d449f2f16dc7cb4fe58e9a1d2c0324fe381960bd23b4c06100be1da27f0c3b1076601925f7c7ff0ffa0ec41d98bee93af1ffc3fe86d302ba275a7efcdc10c3220043fe83a3074a13a40324fdd8b3633da7edc1310bf53f662cd80b5126a154a7ebcf9f16b13f562cd8ce09fa70da4131836e9fa331f41b6828f1c553f3e0f486d29f9b0aa437d87a49f9707447e04a598f7a296435f4fc98f86026c167803e9f8f1bc43b786bf1f8b37e47e1c97f12dd0e361c6818d07ed1346268860a9f8324743604449899a11227dfc1e90e9a1d2c17982f702b201927deca5d0022003c4c54efb8d623bea27ac38f0e7a1faa01bc037174e13d27ddc6650f26207a7dcc8551df1) (q (ReplayFast.packedGroup 6 0x1240fd8038a0cf00642a084291cbe162c37387831f25378e83286291bc6230c1d187fea0cb20043fe83a51185418e5ce83b3100141860fe86e49a531cec694505f909e31dc82c905520bb199c82dc3db103541664278f8b8f2a0f6440c42ab9f1a181c7c582aaa0af215462e50559482004400780131355414e2dc8bfb02fe03a2483c2cb059a241a828c2cd0d620b2c51682c91d0210ac371496980a225a439f504f818a033409e4ff38a723fcc662504d946e0044009800f1255412e0c886050cfd41260ac80cea08f17ec6e44955909a25525d4c2a717512fbe054856f0a723722004c00917dd3f7e0048fde9fc300247f04f9380123e4a7d8c0091f61317e0048c5e9fcb00247f24de9801237a275bc0091d6d3efe0048fbe93af00244eb4c678012319a7e4c0091f91379e0048de69e5300247944f2180123c8264ac00919293c160048f049d5700247554e8580123a12645c009191501ce00480729cc700247314e8380123a0a2f0c0090bc101c600480708077002401d4075801201d201ec009007939fe0048e7e807f002401f4a2d801228b274dc0091d3537960048de48ec700243b14de38012378a3a2c0090e89376e0048dda998700246614cb3801232ca461c009118531560048c549933002464c4c2b801230aa5d8c00917612f8e0048be280cb00240324bab80122eaa5cec00917392ebe0048baea08b19746e44feb9b922556047808b12a93a4e0ae815106d5326e004803d007e1efc37349d989d211824e4c5cf0231241e00487c1120d0d6626d84c484c7098c1ac49078b7639fa087c10f109e25ec43089d88c470984123410f8012326c1d58073021e188c19782c304d61ffa311c009021e326c1d58073120632243ff8feb04d613ac16180650eca056c0f482fa821f0eac400800907563a4c20d8903120e37a464d807113561ffc62f84eb0eca09bc17d8623021e23a44e446238356188c0684e9386663a4a821c3ab02ae2002483cc97120d41060ab81aaa06f054409e4c9b8012240c64d890682db13c40b64feb9fd6002401e803f1fdb1ac43c486ea9fd73fac4c487c512f53fae0048903173a0ecc3a88feb10923fb2802c2f505f20cdc0f74ffd8f9a25ea7f8c9731a713fb64008bb1120d3fae4bd87cd13550eb600483ac9fd318fc33e4fb987121fca1d6c86707593de60e781c917413ce606d80f693ef02d44fb4e8d8632350a733c5c10fb5372e7bc8bf09b6f1ac43c68fec993f1e2440c473d8e7a0e2c3f547ab8f561a9262bc6f11f95309637687d693ef11146128ef093df217c7cc49eb870a074c16f49e18cbe16324eac97f17d9274634b85f6939b180c68549c5832603da4e0c85f0fb926ee2e587e09227172c42987de9127212c40d454d90aa1f72016c5f30a1a1c6a015c78f0cc2207a014c2890589009e15483891c010036626890880170a0413c83ee801300340058009138a272444985951cce009c4e08fb9139a27140168029001a002c004802b05ee0be419b83390fb20dc448a892b1376006c154854d07820f0c1e68e8d122627dc4f08feb0326211c4c8881b07ee36dc31d8f39121d1536006800b001226ec00d8027138200b4014802b05ee0ce44958337122a0be41b888930b2a399c7dc89cd1fe2279c6e585c10b8a27544f089d1193e064c42380430a3e0fc4485890f1172263c4a480fd0a9a12524ddc9c5200a27147f4800d0012002c01389c1005a00a401582f7067224ac17c837111261f647338fb9139a17046aa89e11322064c41f89bb18ae0f041f84893938a1f243e689ef13ee224c6ef89ea912727143e489ef0012003400587cd13ee009c4e0802d005200ac17b8337122a0ce44958c4b13c20be41b88fb9139a211c1548a09121231347fe8849112626427fec9c50f921f6c4f74feb805a00a40158edb87420be2746c9c51f7227341e689f710a63a32733c027138200b41818e668a9b15343424e6d90ba1f6a4ddc909189a224e6db87ec804f27140138fe884ab0aa428f87a480bb0e1476d405b870a0b5c12a83ee80b320fc3018d72804f01744dd89c5001a002c00490411f7201744dd8e6d00b60394004800d001601640138029023205d481b405b938a4014006800b00123fac02d407d90920efa02dc05b00fa2712245c893008901f63e489ef1ffa36ba02dcfb91cda01640d6805d1376271416a805b001a002c0048991077e01f424590418b922722245cfb91cda01744dd89c50052009c006800b0012122c08c80d713923ee44e683891cda278441f805d13762714006800b0012372c1a089d5122a180c6e78d2b860a264c4cc88eb11ee223416b8d2b060139b673689f7001200340058ff113ce194c02e89bb208227143e489ef10a63ff440b407d9f7227344e2802d00b60034005800907820f0c489836700fa207a820c5c30052009c0cf80e5023140fe4848c4d1b0d40f614b83e69d1b3ee44e689c5005a0164006800b00120f041e1881b1032244c32b86590c9a3a3280ac24307ba0dba783c3871e0d33d60c28118936f0c141e18cf480fb0a4403e878f049101764e2800d001600244e489c51f722734182800d0016002480a89e100ba264481d89b7136940ee1c480b50c06169c78d49b7936e27126dbc9e1001a002c0048db7120d40e631e8f36936f372c7f4405da02a278407889c51f72) (ReplayFast.packedGroup 6 0x1bcc3778a6d14d22fe64288bf897df34c4539891103ea434c5268bef0dde36d43724bef83ea24443728d3114e6290486a90d3149a07d435d871319ca2974488805500de015c3b6877f0f1229a453287650a3e1c9c86d879f12e2247417f8bef2136435c51d8a5114da03fc37390b30032120a86dcce514ba208441d888897df010c6728a5d0a3e16c4036806b00de247445c898f05fe426c78190d714a210dc536906b14aa036c5f780f8a1b307446988a73144e0b5c5378371109e2002869d0d31481334623d8cd0a1af16cc4208c24a1ab0c3c1898317149228ec82b8a6ca1a71f3c3e48a551aa629b2868c77f0dc9433e1f48410a19b15c42b5853b08c1432e19987e0a193005c06750c78b462542862ca512187180c3f450c18dee010c19281930552147c3418945128e235c4c7897304223c0c35e8d38a17f17443f04f378c863cda85ec31b2075363e3998d8f14d142ee3968d210d820dc40e282f2a17306cc0f750b79aa6295285ac5470a8a240a859c08d011201541118227066e07ca858c5430f8542be3a187fc81ff1c4c02b906b0a6e16ec6e384610846163c07f87e0a15b02a416c80cb14793fae16487c288a7115c2294d89802a04ea08fc08b0112014c090811f012e034a5d4c2a117513396036806b00de36246728feb14e533963e58ce49b1336246724bb78a8e2eda480c6fd00860c944804ce5811e022c036806b00de295431b8ce314da170467250ab8fd227c621b89f0a1530b3c48150a786f21faa852c4f109ee1e7a850c4c30be5357e1548d5f07dd0bae15483f685c30bac17086d517c2427e21387c29b4b344c52a4ce599ca1a826c2c1890cfd35ee1e08e4a9a6b023c044845b095134be09c836c9a5b1cb436049119222345208ac11501a933de3998a6899cb19246e44bcd8e66339435f49119222427a4e3c729197924464888a690d761ac469a491192221bbc5268d531a2124466968a55179a28f43cc86bb138e1c4c48887bf00aa015c35886b514ca1d941f6900506e2344c6758bb5132a348467b4d2d979a28f43cc86bb138e1c4c48887bf00aa015c2e285bb0b8229345288a5d0d621ad4532876507da33ac3939005176a345c1b889951b4a34845398cf79a1229ba5e6c9c7179a1ac4675ca65015a35ea5e6c9c71a5a015c38989c70d762f346758a5112ae30a43cc859500aa111467b8a370b92175c52a8a5d0a9e180c53786b11a261d946844cf780ae1c4c4e386bb179a33ac528844512ae30a42ca8cf699d71ef42e68ca50add2f3635d89c70d620fb24e3c7130f7a023c046808900da01ac02a806f00ae34bc52885690ad610a40548d8514d2428453084610d621ad45e68a1114ca031425683031e8a07cc36f8ceb044628ec3788f9b03a2271a850c7bd0e2634bc5288569085215ac036806b00de015c35586af098e240c04c90469b0b361484fc6a914c136163ed886914ba2144539885d14de21ac3de87131a5e29442b587e106062f346c78a6f14922444036806b00de02fc0628a371e8a064c1c48b951b0a427600683f09b4719bc2c64d2f8fb6023c04480570a961aa4530909d1b4629a442e8869095e29bc52e8a4d0c06168c2228a6f14c224443588a651a5e32f26d1c6a914c21f6c4888da3213e293437784450d7e2ed44ca86b114ca428452e8d171b4a29cc4248a6f2147180c44350a18fb61aa45308da3213e29343588a650dde111435f8bb5132a244442f886d10a629bc5248a731f8e2f2c51d8c171479427e02b854b0d5242740478089095d42762148464a1371bbc8374da38d5229843938da29adf04e42fd4d178a3e11143cf8fc30d7d33c6047808d0e4a1cb46b74ce5976a26543f44ca5885211824aac08d01163392488c6b11042329453787130ffa015402b89110d521d92488cca514de25545368d3114e624446aa8d1714a933be21489d892ab33346528a6f00da01ac0378cef14d2210452e871312aa3722677cca514de32143548cf0994b1c4c6778a730fca2084036806b00de3294534883b21353fae3898feaa1373fac52e509988320f5c1de4cef9042208c4138a6d14ba33bc2e087cb14a9329635886a9194933ae02a86b50d521ac403682490e262f341b88057213229bc40088030eca21744258ceaa1331efc1b8806d00d601bc1bf8a4506da04e46e450979c2e080284ac3892059424e090811f012e03ba5d0c1cb174142460fd8222a11f10ac38d508d86f22b3a845c3af1739332637b81d119923a92844c3a105920d9a843c7270e05421600b80d0a10720f474c508194260d3283fc2450e4141de17b82f302b241da83ec2c905e641ee1ce839f00c941e616586af05ee0bcc36986d502b213a483bc27100c941d616782d1135541ce19b8339009141c641e8e00a0df1c9c66e506b8a6e41aa836c5470cbe04d42fb506b8b7615a2834c4eb02ba0192833c2c91fc538ee41d8b8a856314ac520847b0b7e38ec83482b120ce41ac23283b909d241b483790550caa1a840b88590a0df1e04328850ea0db1e0c37482870f6941ae520847b0b7e14ac71d9067056214dc5fd85b902fe194482a8bdf1356025c2b542b1a0d2290423d85bf0a5638ec83384e7195618945fd85b900ca05fc344865120aa0ac46535069948211ec2df852b1c76419c25686a91f222f14373878320aa19542c880e501ce))) (q (ReplayFast.packedGroup 6 0xb9c51b85b100862444036806f1076147c249898f12e21e7c3b68ec50dca096e2418019040100de3f0830319ca29740568a61181a293451d82e7146e16c4021807f1366236c534883b0a3e27345248193055236844b8897712f2235c4c78949111a083c1088f0309261a1434183f707ea0e34140825b09a600da4e6cd3310aa1f6a46dcddf1a650b9e389806d00d601bc6b485d11e8a0b9c5348ddf14e622245248bcb07120c644c988eb215a3052444c86b1d690b9e037806d00d635a47a285d1015a29846068a4d19ca297428f82e71492156e19f87e087db215475e42e799ca297441d8da112de31345ca40ad80da01ac0378d3114e602b451b8d1511120b9c4288a6911b635a47a289cd1326156c68a8d3114e60b9c4248a6f1042214453483ed015a28dc65bc3410fc12736037806d00d602b451b8d1511b635a47a28d3114e60b9c42a8ceb1491236e6988a731a2a0b9c4248a6f1042214453483ed015a28dc46d895386721f8246dcd3114e63454173884914de339452e8a510c0620844288a6907da21545248889015a28dc036806b00de3d1408f8fb90682264c2adcc5714750b9e68a8d3114e62fe4037806d00d6236c7a282e714de222468a8713015a28dc35d805500ae29a43b590db07da156c75e87df182a292418180a92129156e1738a6f14d2345438986bb00aa015c3b590db07da01bc036806b11b63d1444480ad146e339452e8a51023e180c19f8341149228ec7dc81d10de2254a1f6cd15015a28dc6728a5d0b2a17442ec8a51139a2932173cd151a6229cc1f68d151a6229cc389880106e20b9c48887c3111202b451b8ce514ba01b4035806f14d2236c7a28cf1196e156c29c85371d7a1f7c3358a4906060d0440d884714760f048044cf180de01b40358a6911b63d1468a8d3114e61c4c4008371111202b451b8ce514ba33c451d81d10de233dc181833f1f8229244858971108e357a67bcd1505ce24443e180ad146e022c044806b0fbe045c2e480a301dd33c668a80ad146e28ce1a087dc91b7345405689d3146d222638987251466236c4444a339a2a34c4539884910a233dc53742e79a2a1c4c6988a73146636d41738cf10e4a200c537873311b621445344cf1946636d41748cf114760b245228a411a6229cc68a80ad146e3e344df88211092214442a8a6f14d229241bc90a71f37003450b4f8d946636d41748cf1147602a40568a371a2a35a452885950bb229346dfc6f7201536d60568a371a2a28cc19c82cd0116022403581170242341e2e480ee946734c45398d15015a28dc51988491a0e29246c7c33f0fb935b61838dbe9a0f28cc68a87131a6229cc42488010ffa1aec02a805300ae0fac1da835317f2327c3b24a339a2a34c45398a6f1a0e214442a8a6914921ccc5194d0794de34540568a371a6229cc46d8a3314920cfc6124a3380de01b40358f4514821aec6728a5d00aa0c1441f83891a0e291416781f319e228ec0e88a3305ad33c668a80ad146e02340448cf09a0f0e246728a5d107e29041828d15015a28dc0468089214e264c4758ea505ae28ec0e28cf1868208a2675c84910a229bc4f98a688ab7156c65b4c85836a07ba482c3a110050e4e4828392982b022c044806b0ad6305408c4c7b85fa0b5a604c53f1811318e1c48fcb1877264c3f54c25811a022c02a80532132106a60ac53d0a6e03ba5f7d0b51b9128f660a8c2491b734c4539873319e229a21f6cd5514aa3214683435599ca297441f8193059229145208379061e0f0c84e87ea83ef0fc41fb827b03ed09f61eb881884bb0dc44aa4147909e322207fc5430a82240a06cc77f0f6902b605690d3149902b65f786bb0e2634c45398ce514ba244402a8057090a16c46da90b314d2147c6718a6d015a29240c9884701b228ec52090d5028e0974537876b04fa0aac52880ff14aa036c1aa86e30eda1e7c4b8891d117233ac07b80a921990d5603784830a76108c2b483ed0add0aae2228603179909f6488806d00aa01bc02b87890e3a1c6c37286e3085607ec79184831206131429f8139187509766718a6d21661aec3898d3114e6244402a805710921f6c3fe87650f12205c371857f1a21051e6988a730e4a363c3938a6f14ca1e241aa40d999ca297442381930a3e16c403f89b3064a010c15490c1041e236c46c88d7009e2484486897101fa3c0c2498a091f0a1e9c3d28147088609741418036815b338c53690b314d236d45f78d3114e6290486a827d1476010c06c83d7015a29146c78c6314dd036613e8a3b1a6229cc42a808d011601b4035806f193e106453283331e8a074463d8f9a815b338c536827d147634c45398a4121aa21541f590b314d236d45f7871319ca2974046808b07820f5c5228c6314de20ec06c90d9147a0ccc474841b06e21fac4c9891d11ae263c6b680ac84fb34c482b8a72815b291463186bb00aa42cc02b876b1a6229cc6718a6d1482435442a8ce514ba29a428f8db50b622fbc389891100da010c86c820d092628f423488e90dd602b4791871c81b3339452e883b0a3e27e403f89b311da239c4758bb512e623cc4c985770f3e0c043f48f8d04fa036430382ab0d821afc21d8f7898c734c45398ce314da290486a8db517de1c4c036806b00de2fdc82b8f451476010c0e88c6321b142ce6988a7317f234526dacd3114e6) (q (ReplayFast.packedGroup 6 0x25524fccd1510aa317403689f905ce03fc02b848508be24440378c4f053927e607f8057090a117c68a885512221f6c2ac87c28c6f2154623430b8a6e1f0a07fcd151a1e295431b805500ae24440568a610da2047c08487670daa27e451d8d350616290407f847f12063414488805500a6212482b87c310020b441da4a3b80aa015c48880ad14c21b4408f81090ece1b54036806f1dc2346c0d986e70dca1e5c42487c3146f15ec3ed49f980aa015c48880ad14c21b4408f81090ece29a439286d5038a343c52a8ce514ba30745fb8a3b14921bf41548d3912e2235c4a08a37136717244a9494180860c9410844cf8fb6274c2ed430b815a2984488806d00de1b9c76282151a6e1e5a151c91100de00640d9829d89061b9a084c0ad14c21c943a4810884bb0054067411f815a29843928753021300dc5374089802e04ea03fc84f0736255201bc0371a21017637e8ee6806f00dc5288ce514ba338c536811f00fe0ccc6a78a4d0b4601743018911021202244c989310f8602b453080ff0aa2078c68e4089806e294467290c314b901fe08f803714a2339452e8603015a29840478089149220fc1858a45132624c417f807f14da16943eb87c714aa153c21b8c1d14761bfc6808a4c80ff047c01b8ce514ba2944301805d149220fc1858a45132624c44cb89491332223403f80ad14c2078c488806d00d601bc12e407f928228ec5248a5119ca297448889f900fe26cc53983710f862fbc17b8339146e169c0c98a090aa2153c342867f07e20a7415180b3099e2e9c0b64bef94a2339452e805301520bb404e855101a2168c7b78a4c94e729446728a5d05e60be419c80a9146e169c2a84a4599ca2974524883f006e4312185c11f1a2a29244a08a3b061a290212ecbef0f85047e12e806f00da01ac7a2811f061629b208fc06f00da01ac7a28037023e35c451b411f80de01b40358f45023e34c4524425d80de01b40358f45006e29446728a5d0c061f940568a611222015402b8ce314da33ac5228c251dda28dc12e899311d6047c524838905ae071452087cd0f9e29cc52a8bf91aa622943c487670da5047e19f811f1a1e172452a425d806e29446728a5d0c06034c69587e90fe22924539882104b93096037806d00d63d1401b8a5119ca297430187e5126e24c4478899301a634ac5248a731a0e215451d8955184a0dc419f8f77146d34ae41387e899d7338c536806f00da01ac7a2803714a2339452e860306fe1fc44c9893111d6339452e8ceb0b46165c85b8a4c99d72fc40e28ce514ba180c0568a61122233aa02ec05d1a2933de0e28ceb9e4e153a1aac37f2059017601b8a5119ca2974301806d00d601bc02e8015002e026c16880a1059a29147a28a4106fe1fc44c988eb06aa28dc43cc0b506120b621aac0ad14c22444045808900aa045c08c83410bb207b45f0405d99ca297401b8a510c0601741648a4502121fa44cc888d148233dc51d835514d2144c52483330fba2154682451386f2285a1aacc0114920d5451b89d306721f84428841d8b9237d2084cce514ba208441f8c471491017667b8ce514ba00dc5288603015a2984488806d00d601bc7a28d1b00ba28dc2d380b50daa10dc77a891119ee346c0568a611476017451b803714a201bc036806b1e8a1b547bb837f148a0b3c481820112e90176037806d00d63d1401b8a5119ca297430181091492034c4c9893111d60172084c33f19d5034e41f8fb880bb00dc02980d319ee346c037806d00d63d1451d8a5119ca297430180570fca18e40568a611222022c0448a41060e33ac19f8a49107e0e247dc805d1e0e0b5c16c81c7015e042408c85c914aa3e1c36a4109932e252452080ad14c2339452e89f9011e022403f806b1366035c08480ef1a560f241e583c3148a0b3c481841d10fa21e45c68ced0a2635a433e85a3149a114423984a69ad31f04036806b00de18ec2c58dc9085617ca675c05301a6022c044806b19d533de01b8a5119ca2974301808d011201b4035806f12823d146b48a49067a31741148821038a1fa44c988eb1b6a33dc51b4db59a9235c61848a409ad301bc036806b12823d1401b8a5119ca297441f8389172a264c4758d6906060d0481d8a369ad302340448229038a0b5c698c3051481341e4a08855067a309267bc0531282034c045808900d60d04675c11f1a0e045a4a0c0ad14c202340448cf6806f00dc0568a61128234c400b84570a763454389906b19d534c65208d0d006e25045208d35120634c448885730c6e35e46e38d5f81361f0a69ac0ad14c2023404481dd212134c6488806f0a7a14dc4818d1389062e1a67dc2d1215133de0f48cfa99e30dfc3f54ceb815a2984037871319d615bc22b89030906393a675c0ad14c2014c67585d10aca30740674ceb80a61f8460b8341019d33466e3809717d530362e88cb6928302b45308c0d1a6a11ec4a04037815a298451d803719d629b437f8a4d19a234d2675ca41147600dc0568a61181a293437e8a6917f2341260ac9110f8500de01b8d1491b70e247a242e7837a080201bc91100da00dc17384690dce236c2ac89cd840206f43e148db815a298401b891105ce11a437185bb14aa1f9402a80570da2236c6b8876685cf00dc2dd8a5505ce29a45fc8d1291b72fe46d242e7947600dc0568a610b76339452e8c0d149a) (ReplayFast.packedGroup 6 0x3efe01b8fbe93af00dc4eb4c67806e319a6f3c0371bcd3ca601b8f289b8300dc6e04f21806e3c8264ac03719293aae01b8eaa9d0b00dc7424c8b806e322a741c0371d05004601b8010801f00dc0074013806e004a74fc0371d3d379601b8de48ec700dc3b14745806e1d126dcc0371b71330e01b8cc2996700dc65948c3806e230a62ac03718a9326601b8c98996b00dc65a4c2b806e30aa5d8c03717612f6601b8bd897c700dc5f14049806e0122025c03700952f4601b8bd080cb00dc0324bab806e2eaa5cec03717392ebe01b8baea06f0db41b38179206d433e3c090c588f21ba2861c0370212003c0098011007e1ba285bc0370c36185c03250b58a6e42ce2de856ca15b032c0aa81571fc61f042b550a984da07ca84cc06101a1425601b8fe10ffe424613782f89e7b00dc0098f3c9b8b00dc33086631b8941fe01b8de50ecd41ee27484eb0add41de01b81e91f9e1b5427490768d4f162473e46a38d461a9c271852ea0c7150c0745047806e41ea81dc15d077540e6138826f05f5402e00690a6a013180c6d550038d661ad448a4fcd806e12a425285d9009104a609480a69f8f00dc5ce871c9f6b162c2c985c701d11eae3d487aa9f67209c8614f3f806e004c79f4fb18e52221c6fe879e9f1f141c7c6c53f0bfa30242f98f8782a234427bccf79106a20dc5af4f7996c220ec5bc4f5b906a20e45874f4d812e03a2717c1811c5d3d2e3df86e71cbe3d2614a82009e8f00dc310862500c93cd630b85fa9e4f1c8438d8291048d3c8e38d871f0d723c1e14782469e0b00dc83187fc9deb00dc22d8f350da21b5472884eb04de0192773c33d205d3b06281842b09893a8601b84bd00ca185409685f69d3707747444e878f2a207a688c1771a21395e3948ac49cab19145c64e09830205e42fb48cd82620db245fc8bf119937763c288169b6b06043524da581ce01c26cbc17d014d360e2cc8d0a9af31f345664d718f9a2aca6b5c1fb044935a62e0858a91a720ec3018dab132a25845ed8bd712e6264c48e872d179a111c3cf87a1087e145c13b88d29aa7130426184829a6f13742634d359caa2a5a699c30506322a5a698c17d07c134762fe85f302a204ea68dc05f0c71345e57c873315e9345605a83549a23027c09d4c15806e206c60a88169a1f2adc5598a77156a343618783c314a9342672b8b529a0f1bbc22285a31b05341601b800f1f6134060e8805699f73d0c5a64cef99d617f42f9815109c618e2675c4fb09b214c2672c3b90bfa17cc0a884e70c71338e2d39002938b02d418d89c4877f05641df4ccf9d4a03d47c74ccd8cca1e3c40b4c6d8f222062628c0370022004c0078990984b12ac25684e108c930861448226982b05f45e84c1183a230825fcc04704512fde023822697df0a540844bbd95a22e2685e8a78821300dc0844a739e862ef2155c83b055519ee18f867a94cb1c9c5324633806e0534032462f8c5e0184319446f8b5611ba537c6ef1a2d29b618c900885571bbc155467b8dee19ea534c0231ef1009e41e802694cb20c47e34a6190663d1a52ec83f1e95295641f8f489137020c44d48a59f222292229c42908a5294629d8ea08a2720f42894a4b8b3a40e23aac755149529364218fcc949320cc7ad4a458b3a3d32520c7bd1d3528ee3c1906082db021c0b649f99052361a4aac6b51d0d112635c907e883f107c22449118d5a3b02481c28d1e451b263648cee84c706fc1314623836a188a397c09f1f691c4e3588fb2873700dc008800f002626b2170cc6d028d0a8e3c4871c828f00dc0078013002228b208fc03718a104260088f0481ff2e0c06cc7cb169102b644f8936811f0e6c400408d8c063082045c0a905e900de52080371af101fe3018ddc806f290468680371ad501be00a81e31bb501b61c48057860a0b5a02ac97508bd00de02a8a6d006e047c0a388511a65015601b811f011e023406c8ccc80a70b3c3e140379a66014c01b8a6501fe1214488806d00aa01bc02b878917121c6c38e845f098a14e41518bb2806f29a4029803714de34543898d0880a7014c68a406b8eda397a029c05500ae04243b38053109234ca029c71300aa015c0848767015a298407f807f1222014c3ed87dd100201ac22b85590f86365c67d83b480d703fc03781091b7a02b4530807f090a2444036806b00aa014c02b845f05c2109c1da87c306b6411a03fc0ff090a015402b8d1500fe255422f808b023e04243b38861189e369201bc729006d0a8e0df890305a2091a045c0ff00ae12144aa845f00fe02b45308d1512221b4c151872f0e26022c43087fc854702b4530871300a6240c0f182a30b76371c3f0833f019d1cbe07f8057090a255422f89111c11022e046808b00da01ac02a80530e5e06dc0f68903067a0b441de90ce92ab02b45308d1501fe2444046808b00da015400c842512aa27e451d886b10c229a453780370e522994390824704c60b241af86d303da0cf4208495581fe108c03f80ad14c201b4037811f0212255251dc0ff084e30524fcc019015a298468a891100aa1f74369833318ba07b24aac7971d89051e047808d0f7501fe68a80ff122227e400b8019084e10943e188550e26015402b89551476047c0848767028e01fc1694a3b90aa1c4c488808f011a30443908a6f14ca00dc3948cce92ab01b402a824704c6))))) (q (q (q (ReplayFast.packedGroup 6 0x4a456e8ded0f8a2b9c37f877f0fa61bd43798a9715a607f423d899b05623bec3de907915b62b7c6ad8ad5107230b42c98ae501ae038c073900914f204244c981930a4a22e407d850f008244461dc84a89073199c41c4d5b8b722fec33386651a0932863e487c515ce32845728ded068a30b2650cd5b0d621f246508ab3023604a456e8ded0f8a2b9c37f877f1d1e0e245ca902d132602a448e82ff0dd211ec56986f319be356456a4d5b8f921f148688ae6994332843e287c915ce1dfc3e48d5b15b141e635a86b31355356e3e287c915ce37b429f8d2522561ad43364d258dd621fc6044ca18f921f14573877f0dd228ee6f687c90f8a2b9c23d8ad3068a1f240948add0de6046c6f687c515ce1bfc6168ae50faa29e42da8d8b12fa25fc60c8c4d14762b542228cdf0a9e3a3c6cd860310ae2b6a51dc2cd1bda150c3e48add018a2ecc56f8e8f1a4a36aa3eac6f31bda150c3e480e30b1a16542de85c30fae2b5456d897d088a180c497411b87d61f143e48ae70efe37b4181831d064e0c445598a970faa1b9437487bd0f7e1ad489580bd01c6029c17b82f503ca053c08d8c2d103e0d5c1dd411b8ca6199c2bf81ad02351f563e48327152e0c7455983eb06221f145738ded03fa07ec3ea87bd0f7e1acc36f89ab017a038c053859302f620e633281088fab1f241938a9703f607f418e8ab307d60c443ea812915ba37b43e28ae70dfe1dfc4cd86e315a644648958667177203942a180bd059a30b4567858d014e2b941bc85bd0b8604d456a8cfb22221d5e2228ca082531f246f687c515ce1bfc3bf86a90dca1b8c23f812906060c741938ab3152e41dc0fd82cd13551bfe41c884515ca2b6c3298c2c825337b43e287c915ce04a41a2c65d15b104a66f686a9178a1f143e48ae70efe1b94094811f032f381c56c41299bda1f143e48ae70efe1aa4371847f0dca3e441f587c70fa204a44d581fb037a06cc0cb8ab320f22f8436983491ab643743ab85bd18ce0be20cbcded0f8a1f24573877f1f221aa437286e308fe04a44d581fb009a06cc5dc8acf185a2b9437f8ad307d61f4416a83450da62f8c3928b9506aa264c05482ff1b1629e40728197022d04a63e487c515ce30b4572877f1bda2ee4567837900ee1bfc35486e308fe1b947c880150a86039c100858d0b2a04a43eb8ab312fa44f417e8adb21fa0b642e18ad5016a29e237fcded0f8a1f24573877f0d521b8c23f8bc50dca3e4456986ff152e28ec0fd90551356199c2a180e70b1a04a4559913d15b6215c40b41298d5230740f482cd17c22f8c2b28128a27b1f243e28ae70efe37b43548bc5147641545dc8acf0cce30b457283790dc611fc37281fb135644f447589930fda01642ff8ad915aa04d4662513d8f921f14573877f1bda1aa45e28a3b20aa2ee45678667185a2b941bc86e308fe1b940fd89ab0a86039c2c68f9105ae071440f913d121231343698725172944f61e08e4b14f216f45f0513b8d520b8289cc6a91de93f167ce87271f8939ae0068eca9a532a445bd8e6b16c52e861bf8cf106fb229c1a741f783260e244f981f681570dfc37983231b1625f44bf8c4d05fa34a427a837d17e202ac5d051378ada39440675135838a372a6acc7c721ba1f5c35f85951ab144ce35a87c2a2630acc10f512f838238aa862c793218944b63948354a25711fc01f512987120fc2893cbef0dcd44960ee8be0a24720d45be47b785121eda890c95d1a06421c21b84b108693cb6007801312f52f465e886e4831b0634796511f8f021e0c68248cf8f721ec413582c09133233c44c511d81663a5288dc4c31e4d41c61549070a23311fc240800f007d4116009800f0022279a2d9c6652089037e04980de824b16cc37d812521c9445e0ad80d084cf089c112826705894456032845d0ad1444e03081530a5e1a82888ccfb0fd921fe35a86b300750cae19580430fae21fc07c510f84ce0b0a886c4fd0905442e35a86e4a213071417b510783c60bda882c7930f2a3412881c47d22031e4c3714e9f9d3e15042c94125824a1f5a87fc47d0f26397a87ecadb0b6e37b2750c64f1d4143ee0de81b7044543e616682cb12f5380e275886121f2105c2098157067e0194132836b06ce380c0b782d10c2604f287cc4eb04d601940a88e9306d20a1416782c30e86092287bc3db103122fe06382f4840b0ea41d38064806b00d42fb405b8a72331401ac5f3026212f4032400b8712002c1f782d700b6081401a88bf03ad43d63de8723141a240a879c3ef21e303d416b50ef90d63112876c5bb1af938b61d18e2c8653213463a4311862e29f41888a78862f0ca418b8ad0a1d717346ef50e5908e4392874c1dd0da9439e4308eb6a1cb0aa47c250e383b60bca870c8010ffa437e3ac8fe09d931b9476486e6848309040084e8b8f2a20621ccc39907620ecc74543998f820be41cc855d18be200a86ec5370a722cf286dc36d02f204f21ccc7c1019a0be21cbc399072e019286cc80321ab0e941d180649d171ef40328c5f1d15378e4318de2a1a70d8c783508b8f7a2e4a01bc037211541a601b9068a0e700dc839507d806e41f26f1c0371bc5419601b9064a0f300dc83c5021806e40821d6c0370759002601b80089fbf00dc7ef4fe1806e3f827c9c0371f25317e01b8c5e9fcb00dc7f24de9806e37a275bc0371d6d) (q (ReplayFast.packedGroup 6 0x1cd43748f91133620e456e87bd20f2205c40f86ed0b2621dc1e080d71a62038c3f2834b14f20c440c990d712fa26144c3897f009e223422386c101ee27141f88cff01660e4a39acded0f92098c569847b032e1f14573879320aa199c09290791bda1f241318ad308f6065c3e28ae70f26415433381250eda010408d8adf15a202ac5708bfd03f626ac2a08e9f01ca29e4188873515ba435c4be897f22411cd63e287c915ce065c6f6847b1d3e035c2a080ab15c20a8c08d8adf1ab62b542d28451183a10d455984b1138a1c0c4ad88b48547046c56f847b0e4a1c9c56e86a91f222ff43c98bef0da220e40fd8451135604962a180e70b25046e3588789133501063e48ded0f8a2b9c0cb826315a6356c56a85a508f602ac5708ad110862a5c37d832705521f5c4c189730e6a2b7408d820103761ad402087250e4e0a8c56f40418f9202ac5708a970df62b444218ded0f8a2b9c0cb826315a6356c56a85a5064e1f5c4c188d9055211ec4b9873515ba046c0fa820f008220e44be897f1b421e8435f85110eda10dc40f84a70782171c0928a7882371f240558ae10df6210c2d283270fae26144a4898312e625f44bf82a9140e28fc4e187c515ce37b47f68adf0e4e340c22386c11b421e8421f81c90eda1dcc37587bd20f2024408d8a6910fa05b4825473588f61aa47c8876d0dce1e8410087250c8f06cc36942638f9237b4131860d8a7e2b622d7c6a92249098e3e4826315ba16bc0558ae10a3e065c3e28ae71bda191c30646ff886e3072323c48120aa199c23f84690d522b8437c848515a2210c3e19075159e191c2c686ff0e6a1f5c4be898305fa247c24684370d521b9436a82e7038a07a46798ab28e6b1aa439a8ad08dff11fc23486a90df2121456888430eda1bfc4c187d70e6b0c74193831115662a5c2de81e917c11bfe4b9891f0f3e27c424646478cce2b8456888430fa203940be80e70622012c40f912b0fae1db437082cb036e260c1a3822512e6293454b460d8b5e2b8428f86f915a2210c15890550cce164c072817714f20c440c987d7130a2524342848b8bfe17dc56c42b18d524402131c7c915a2065c3e28ae71bda1f1c1318303063a0c9c18886ff15662a5c15885ff15b214fc32e85f70be60d142c980e51a0a027c88284bf1a4a07ec4d543458a7e120423f905520da41e433689aa85631f2454b85af01562b8437c88431bda1f1c5e68ae50562254456a90dd06890ac62d787c901562b8428f86f9108628fc4e1893318322ed448f89430d7e125434287350e6e0ac21a2c5bd068a032c2b584e71bca3f841bbc1e505f5098e2d787c901562b8428f86f915a2210c0cb87c51bda1f1c3eb8983130a25cc027894906ee10dc2228ad521ba098c6b186850c76064c53c85bd0877162c2c6848101ca3412131c51f15ce17fc1318d39054217fc5038a3f0ad215bc2de80a914f2064c07b868302d64294210c883127e191a131c7250e661c9c5728adf0d621e2438e880304c62eca1bbc7c901562b8437c8ad1108616bc3eb8983123e25f44bf851f0f8a2b9c681848d15be11a435887890dc50ac60c881930915065e3e487c515ce37b43ca82b1032d0d1606590b485630a4c3e287c915ce1e546f682b10f921f145738795068a204c1e0829307b20f7456786f515ba10ec572901f15b602ac57086ed15a2210c1478a3f138637b43e3851f0b5e1f5422284430dfe1f4c3eb837706e60dd44c288811566252449d842114f2064c30647d58f9202ac57086ed15a2210c6f687d512ae2ed44908983091a1f5c23483110dd61ef483c80e30b251f563e480ab15c21bb435f8d030e4a2b7c358871c8fa716bc3e480ab15c21bb456888431bda1f1c21b844515aa1bfc3eb897d130e0bf444683f1032629e421090b51c462aca37fcad1063a0c442108ab288771f240558ae10dda2b444218ded0fa21f941bc88770e66429c4c9898d123a1afc37f888f15a610ec1a746ffa1162ff237ac6a90dc910ee3e481230f8e111456a90dd18622b62210c437088a2b5486e80cb21650d163e487c515ce1e546f68345102d0ac6569812988f61ba208dc6ed10860c9c154812514f2038c6478ad30b5e28f469c40ab8f921f1457380ab15a221643bf88170f9237b43e2834515cd02ae3e287c915ce37b41a28ca10f8a1f24573877f0156046c35a8128823702ac3e487c515ce32843bf811b02530804149881e82371f246f687c515ce1dfc4cd8ad3087630b457282b11942046c0948add0dfe07fc0de81bb0022108424086f313261fa440b885715b6180c1858ad48de737b43e4891d05fe337c3eb8ad50b2a35f221dc7c901562a5c3e28ae7185a2b941588ca1023604a456e8ded0dfe1dfc03b8bb904022b3c35a81bb13362b4c2108c63214e2acc4c9891d05fe337c6c58ad514f2032c6ac44218e4a1c7474740ab8f921f145738c2d15ca0ac4650811b02522b746f686ff0efe281c51f89c303f61bcc5dc8acf06f21bd42a180e70b261634234847b0dbe28ec2ca8ad315661f5c3ea897d130a29e462680ab0fd610ec3928e8f1ea6108237ad07922561b8a379cca103f607f43e487c515ce30b457282b1023604a456e8ded0dfe042488c8bc51df61ef43df907915be3a3c2c9858b012e16543eb897d12fe313469687eb172a07141b882f915650ac6650811b0f92) (ReplayFast.packedGroup 6 0x208c8914cff969233ce3e78ae499bf15fc2414ca185522c2a4bece5b12fa2db2620c7cd15b930c64bf896f0f9a2b4c56f8adb15c2017454b4a4d8546010451ec7cd15c528ee1678293130f08fc0e1498587ba0f7c0084983904a1f524becb750e4e2dea49fc297051e1c7249dc65d0de524b644690e4919b06040bc85f8906f053409d482d905a2e0441b8b82917f0dfc6b648b595f22c3c5638b5f1ee22a3241bc83716c91f263e48b30905b20b445a8b7e905b208c4168b62916b209c5b04895866e438a43ec33705e520d65c18b490c7e2d8a3ebc7d716fa209c5af47d7904a20ec5b247d596fa20a458747d396962d9403f8b3a8f93180c5ad47c7907a20ec584459b8f8e166c540859f165d166e2cb859b150d1f1e59f8b2b0b4e2a0a3e2c5390f851cd67bc8b7b16fe21045b146fb80822dfa37cc60316111bce02086ed95c61f3c5a3460d874a01922fac2c91d7516d682388cc8b530a4c1f345a58c36371a2c3c53916b1122e2a290a0887707a419782fa8727062433f816b01f50ca632a8651064f0044796431787621d6c3ff431585923b6a188c5391fe60bfe6de85fa85472e04020c7c90081065e22684a909b210d208dc065040a22fa059c1db1ad502ae29c8ad8808302ac570831715ca1f1457381971bda046c151831100820f6c7098adf0e5220d40598ad50b722b4c3e390dd05fe0c5440f888712de1db456c85ff12ba1c0c25890228623065c6f687c515ce046c0598ad501562b8418b8ae5106a0a8c03c85b915a61be43e390dd15b643f4620843b01ce05f40b88a7920f21a8c2da885b15a20c443eb897d189a0c9c3948e1315bd0c9e8538b95159e3fac55943178546065c6f687c515ce046c0598ad520be0ca4020817d18822b6a17fc2a301562b846f681970f8a2b9c08d80b315aa16e456986f90f8e43744c9899505fe25cc18a8adb21fa0e4c620843b182a29e442d83171b150c5637c80410a3e0f6c708879e854702ac5708ded0f8a2b9c0cb811b01662b5482a84810726010482f8ae50f8e43742c98d7d0b7a1cd456e8be90e5e21045d98adf0546264c6d585ff1fe62b62151c0ab15c237b43e28ae7032e046c0598ad520aa12041c9804120be2b943e390dd0b2635f42de873515ba1ccc7a68be914f221042dc8ad30df2247437986c106060c8c0e282f71565046e332866720a902ce6f6860d032e37b408d848120aa1f14573831507b6010456d80ab15c22b4442183df159e0c9c23d8ad30b521be423f854b0b1a170c18887d712fa25fc17e80b305462b741958be11dc62aca195c7c305960b3401f43159bda046c23d8ad301562b8437c87c515ce0ca45728835062a207c7db876d0f122b6c56f86030a3e3ec218ac3271bda010456d83150b8603cc56c431580822b6c0558ae106522b9441a8ded023611ec56985a90df2065c240905508fe1f145738a7906221f5c4be897f01660a8c56e832b016a0c54559803f0693150c6bf432b92ba30642a885ff15b214fc70390230eda1e242588adf0e521c0a194c7c515ce0ca46f64327832e37b408d848120aa1f14573817d064e2b94194c32920be010456d4327832e37b408d848120aa039453c80e720f211fc2c185871cfe05dc06b847b15a616a40558ae10df21f1457388350916342c56e83150656154454b892d126207ec4ad89930bea1bd218aca790a9602d4559826383c62f8208dcded064e02ac5708ded0f8a2b9c131905f15ca0c5456e85a502360d222d2c5c30b8e2b6c2bec2ab15a5046e6f6857d01562b843e28ae704c6417c572831515ba1ccc3768595106a281c51f8a790e5e122c68587e915a6264c2df891d05fe225456d86c10fae02a405a81c506062acc08d8adf063a1b8c3b6910502c2234a18ec7bf05ed0c562ca80ab15c237b43e28ae704c6417c57288350a961f442d2857d0fa61cbc39a812507b61f5443e8a97062a1bec3eb897d189a25742fa8f91063a20722fac76d0f122b7c39488870e0617fc25885f515b121f63548b868fab1f145738ded20be2b943e9873507b615f435480ab15c220d42a587d100763b143b6878915be1ca47db8adb0bbe180c2288887086a265425889610e051cd635487348fa71aa43e28ae71bda039439ad1050dc516966f687c515ce0d266048ad8863b216c2ef42638a961f1457380ab15c237b40cb87d115a20104131884315b641e42d285bf0b862b4c53c83110df20c746c58add12fa260c17e88d90e6a164c74f87c1135616bc54b83490552010c037820f156607d47bb86eb06e60e243c98acf15ca41541ef83288e6b010456d8ded0b861f14573857d01d21cbc0be8ad913a2206a2d2cded064f18342c5431d8f9201041c98ad50b5202ac57086f904c637b43e28ae715b6194c5688843088a0a8c4ab8bb51852260c2a987d701520c0c18e832706222acc54b85c30b161f042a082f703b626aa1c9cded0f8a1f245738adb0ca643f46be42a39bda1f143e48ae70ca602ac570909b19be2b7c3998789203e2b92131cded0f8a1f24573804115b6194c0558ae115a2210c2a181250b26162c88280e30b7e43f453c831115a62b5437c8d8b12fa25fc37180b38f9202ac57086f90d621aa456f906f15b901063e480ab15c22b444218197147e270c3e28ae71bda1f4433a826315a611ec6ad8ad50b4a010408d8adf0546))) (q (ReplayFast.packedGroup 6 0x3c79e51258c2244923bdc4c10ef61c6a2eec5690ade032c2ee52418c2e453a91fcfd3216d238e45088e3055d48f625f8074a47712fc0094d1b80c6346a91cc5fd09ba411c91bcc7d06da0a3c12452358a8a004c09b85fc9f5b05442fe4e779cee3c7234cc6150d321a5c7d680648bcf1f042f38fd2a4672cbc28f8b16a463411c16491d2a45f23ac036522d83ca0bda915d14f059209849015229807e00ec2c85227872e0daa912cb4124471f3c56e4c9590c23252907c6610cc6483a420c841161d146e28d8d2ca4433f2c4c9521f9292351290ad2151595482e4be920b16f5487632d865f002545d62dd9174a43714343cb52198c96193c009521796b620ec5b45215964e2ce45578b6d16c619ec548521395b6180c56a520b96ea2c9c59c8b6d24162d8a8f3d1e716b948461b382850825455e8ab8b8316ca20fc58a520f90321e54009520d8e4e482e3b78a6ea4130924903c28d05221baa902cabb03a22a7a901d04706cd48063e68adea3ff1514465802d2352004a8fec83b0035369e4288dd2838307043e145ef8f7e17bc6d34e0f859e383a1aec35d0e4147ae16791eaa3f704dc1b751f985a21f0a4c3c2cf0d6a261c8fbc1ff002147d611c81c2a3e70b3c8f747058e521c147135185a30a2aba8f8c01b122a25ac4d6876d1f8947be039807500e2340a8ead1d5166947b61c48e26a3d31f043de91e885d72dc458682eb155147ae122836ea3d300440fc8986a3cf180c59951e5826e193c2fc51e38ede2b824c3c987002129965528b0914ca2d72734c07b1cd1478629c918f0ad5477e5708a971d962b428eec539231e0c446de8079106d476e2eb8dd6917f1ccc45f51d9836e1f0a80fc51b0d7d3a7e3e38e9e9d9b3b3458c901f1655475e44c8b48a3ab2dec3018b5ea3a70be4179833901a147463e085fb1196367a800c8532001473e3f6915f15fe2ad44fc8ae8a39b1fb48af8af3156a373c57451cba2be46cc55a51c98fda1fa46ec872915f2319458751c78a7e19242f951c595d60f1c58051c38e521e8272bce57158d470649089769e3b3c7457f4c3f8a7e30fa8dfcafd15e6180c57651bd95fe2e0c58a9123214d46ee0bb8592a373193c2fc816f0d4946de0a58d9ea36b03242b5402d898200b23d2c14f1b3d0d46260864b0be50d1e2fb85fb0cc236f210fc04b068e087a12cc7a504b21e7a13fca81153e3b64581423586a20d3c13f8234a3670e245744eb99d72296a44ccb3f0c062caa0eac89903a946b68d68ad49943328455351b1828e255451651af812e00ea8d6c3c3160546ae19782f6a3531c6c1488720a34f07e40e151a583b2070a8d1caf91ae62b1a8d0c73319e1467e0f282f2a33b19246be519b8a0e36f28cccae9079a2b3a8cbc58f012e39fa8cac6b904821c728c9c12d026a464c032518f8be6463c2fd51939e1201c28c8c7cb1685463e0bd88369adb2dbc5bb8b831ada146c6d5518d8f9a2b92664cafb16d62dcc5928aad16fe2c44564872d1991462e2db80f2a3133e0c23084e70be5461e57e83c7162546160e88acaa307003c09d5181a2ba1fb46d58dd8a2ff343c560517d86660bd28bac53921da45d42c7435387ba0f5c16383530f8545ee147828904e545e61ee8661002545de11e8720a2eb196c6825155830245528b9c7c305a20b3c73f514f8592453a1afcadf0e522b821a9c35f06a609ca8b8c7cb15dd45be42a88e8a2a315148a8516d8f8639941668070a2a3005c26191509933218464c516ba2d645b45af8831161145b64178833161d45ae5b28b7d108e2c527bbcab1159a3ddc54951258c2a01926add16b224a1fa23eac7d51ab545ae6b99169958e221c562516782b6057417c5165840a10ea8b1cb6116f2211c5885161966a2cbc4238b029eb745847ad8b79107a2c428b0cb1316fe210c5bd515f86fe0de455b515d95ea3194585515989ce4564233515b840a0bd23dbc2970f6d456629c8f8308c2005c8a85157a2ae2d8c4198b12a2af20a44138b08a2a345442fe515580f205e46de85fca2a7218477c515182a205e409d514fa08e0be28a6c9e70f9625ea721c5471c86003a8a5c17900e2151c2fb50dda1ba25ea89fcbb7227d452600785051adf151c6b751479b8e16ec04b858e9abb0b346ae51458b26162c2e4872ea2872bfc5c18acd224633c2681c797028d16662cc8b3a9057340c5c18b7f10562dea797cf2f1599450626d842508bd44fe86b85f2a0eb1bec020907516e61ca45bc50fd8cc243f23eac7d5130620f458a4599965216645a5513d95963dc45484001800226e2892caf70e522be2891cb770e522df2890c373069d440603d83e0a0ab0c9c3e69054a1fb19747d8cfb120a943763e59044a1af36f42128074a16744ac2c749a993523c0a852c5390bf220dc2b550a199922ac2845c423090541d60208afb17422b223e3c7c7161e20fc5af506f83e209ca811ce7f1cc5407e2d18b3e9f6f14fc6fa4fb18f9e41127bcc6491be93d4e3308f2d8be63b8e2a2854700e93b6e5b78b3b16522e0c5be82ab16c9340e6818b81104a2de241bc099106d3a7e5bd8b13108e2d8a72dc995214d38462a2854700e537b63eb8b8316f620bc5b14d8b9cb61faa6b6ce71170535ae57e8acb16263a9455743bb80c2018c1dd4d63859e44ca6adcb8316f620c45894d5995c234963e78b449a07) (q (ReplayFast.packedGroup 6 0x188c390535786723dba9aac99323994d4e74a8684a6a3440440f534f94fa0f0c53c534d86823dba70ace1516554d2e29f85c10b1a35a44298c14a69321b475ac5d71d6942a61bf83091fb11a7615f8227045206cc85481f3083609bc34e5347860a0c2453e534590f22a1a9a1c999111a343299bcb03235a4cdc56a5341a17a29ea693cae916162c348af8d26a6772c5499d8acc918b4cfc17a82f70776231299fc099029a034299ecb65267742f45495339863e2a4a99bc30f14a94cd627584e30f754cce70d81169c6738cc59d532b95de2cac59f8b0526562a0a998caf515322ad45748fc515ed4cbe5a08abd160a2a847e28b42a65b2b0c54a8df9156d22d645a8b34a657211c7b85329829e055421885f909f61a928dccf2925ee3f8264bcd3f0c26325c6158bc909ca46e42435327959a2ca4558867b15254c965858af515862dbc5988b5b15120f1c7b846798a3e02d40c986789e432184790532390be184c69f87fd1fc2137c27291b925a14c867378afea63f2d94981c7cd15b5437e42e831717624382849d0df100140760ed8dda9c170c1c18f8a789a53382c98146a396f60aa45b18a911a52407450441a790da175c0d3833f0d4601e4849531d8f9e2a5a98dce9f15f22aac8ea8ac7161e074418c8dcaa6331114591518795fa2ce45c18b6315222c4c56591871ee14c5e275876aa62b2ca46c18b4a926b2cec5a58935152519b6357866ca62701c403a80731a8148b693382cd018a48b485b44a7807e01d4253531198822dba987c5390c1e172c2b4530d82a2367a985c4d90a5d01be165806ea61303b40535307888a2ca2982c83d214d4c0e54f907116054c065a28b3514022d7a95fc00f257d3a365508b051d1a2af297fc1b300794bf60c980fca03f407c80452fb86e6350a4eac9d512354be600b80e8908b14e430c8de69087210c4228b5e9083210458452f78eba18743fe52f597823cf27c3c5f31f0e17f27fbc3791fee308a979c3c31ee125b64ad896ca5e30f641ed8f3c86fb0de485383c306f94bbe57c8a9918462ba2976cb03156e352453e52eb8a0e131a974cb5d03262a2a973c61925854ad65798ae9159e2bbc95a8a7aa5cb37ac401510180f24402971c079002e12fc09d85fc918b09b40a7806482c70fbc1f8827702c62312939cadb15aa2acc7768a7889a7134c93952e1a2f60f8296fc50b0a0e10d403a45c38b8603a27c7c50b1f1d36a604f8da90bfa13742fb52dd84c22e9292ec4c30916497488d52db8982283296cc4c114514b5e8ae87e90fda345c3998379161d4b5619781db05f5456e197915aa5a70ae420852d180c213ac24352cf909642ba966c3df00e249ee2a3927a8ef71aac3bd52cb89ba17f2964c7790e824b22662ccc51ffe05e441b52c3a5863312964c6ab127e1c7431186d6a58f0b4491f4fad89824b147d68b9a80b7130402d52af90964aba962c7450ef53d3e1bc8c4d1152429c1a687251e9d4b0e41b8ffea5832cac59f900916914afe0088013124d48fe2f1923ea57b3ffc51082f703be42da95dd1e716e935068c180131a814ae658590a715e94ade8c091bf0f92479c39690a71606402458452b583263ce2959c3dd191601ca958d15f0fd54abe3bc8816a3ff1adc26191fea55b2fc48bf47198f7a04e438c8d2ea48f017c9234d97964e49446cb52ab8cba205a50ac54514294aa65a491d7160a319457752a78cc6452a952cb3f16922bbc52a8b04a547038c01d52a196123194579529f847a4a3c5d2897aa53b186429c88010ffa0e847f084e909be4a6e8c78ffea53330647765297973a187c5d78800a52b15ac9489284a5273aec2b552919d760c42947c23d1a5d44c609c80749303130c03945b5826226042da44a78a62129a02dca0d00b507e60fc9130a51b2194402841b0346230a8fac2cf23e94a2e167836c8d871b0c4ce8056a5130a3c1b444878be6121c2fc50af8c32330c85787fd118636e40a783111ffd3ef60098fbca50f005406852858a7215a2043c08701061a12938c39724e14a0e3f48cf1237d465635c877b232a004288dc0190d6e446a8cac77d23294a065798d73158108ee0ec823b04e549fe35b84c31419365e5758c65160111c616884711b2e003a2dac2c90b6a019293ec53f02720b442388c6106de197c121800e99171ae41678c8aa4f70b44238405ba16e016a93cc2c9208e49c293bc083010a0fd279fc00f1e7d18369388e2d0c1949d67f08802a4e30da41b3813124e1285635b8a14a4e7135c35f5271847a0192937cbb1006949b625e84ec990b0984642526ba1761f0492150bb92fe313485d414b82de052c0d4526983a234b2921c95d189a36ac9218bd6a4cf03147ff5265a4ca07ac5d88f50a4cb09b43a486ab03c63f8425e8f26a4c72dc45ae8ed70f3d49863e68ae0a4bf01e43278430a4bb17f40a88fe4a0e30de4838525b818e0bea92bd255216e3e02923c539019a491a0b5c16b24ad49661bf834ca4af059407d5255a16e3312928d251164d494e2638d6ea4a32c5c3018b1ca47b48f47a9524f8cc23772926c361097e17f2925c3a3176134be1688d2ea49324140f58bb0a48f42dc2b75239859204e491c8bb6a48b15142fb85f3026212e403252438bfe12c42f9447182722edc7e983690bfa42dc892815d09ba18e2198c47100e9046e198811a9e7b) (ReplayFast.packedGroup 6 0xb72a0dc40b251104561688139001e029c9448159022950662758766a82f00fc01d8592922b408c2e489b5122a252c493898b125619ec49e541586123522a09c33d17fd50465b68b7b14de2c9aa07c4eb0da1489e03c8077026e01c491a824909ba489a3fdc8610ff6023a38cc53f05921f0c7ab803f02721c6432f86a7001e029c1769288a81b1abc0295289a5120db2a05c7bb0f620a2c160442f886610bca0254098f9a2b4aa03c85d2496419430f88c29c1b39fc0748e0c97132e2455947c98fda1fac95d872d0f91501629f91450bf93d5e1678f56a807500c58b85a714fd500e2d185b1150150063018b12a7ff0d0499153fd895a12ac2708530a7f7064c53a53f995fe3c7459d937b16c94fde5798b2f16122a1c56083731f4d4fd65818a81061e2b528e2d1c515d514d629a8b0ca7e72d6c5af8b1d21362d729f8c10904cd4c9e59d932716c94fbe5758a991ed629ea9f6cb0916be2d8c5ae886315814ba6124836a9a6f17f469b85f69daf2dd45658b1316f63f14557453596ba4ba476b86828a1f17cc287861d0a6910a6255842918494fae5ae8b7116422a2c7b58aa8a7d30c141868a94a7cf2acc56f8ad115c23f1454b537d961e4df458553e595ba2b7c3938ae0a7c7079c36c53e18a0617f29efc6d11006115486a53dd8c3e2ec462f93db83ce1b4a9ecc28b044d4f5e2748466a52f4a5c92553d5a77245da9e9cab118222a4a9e8c33f1edd4f3e0f4887ca79b214443d53cb801a2822175cb0d25d20baa980d30116f54f265ad8a0116d94f1e00a861f1762077c8e9471982721ef438c93c70bf94a3e8c68b829c5b32140f7826d1a5d16d616483a10b6a4a3c716807300e20f9a2dacbb1120a1d3c2da53c7897a411a9e2c66325994f0603093c0a787280457252318da61b5427492312783017c3b353bf859248e409c8e7d22260bb405353bd866e41da9ddc2c9208e41f417a81eb018e0192924c6ab0e92492436953b98bd20daa9dbc63d0c82220c49484cd0e054ed64a68684a7673f4c12453b187920a841fa53af8cc60f7c40d53ad8c12181c5d453ab90923ca497b90d4a4971ff492587fea2a30f7c9d55015a2a20b4409c9014a75704dc8f580770cc64e9c96653a987ba0f7c1cd53a7898648d28a8c7910486454435b84c30e454e96330802b09821e3c5ee8ee31ea617f468d931706c61c7a9d1cd1b262d4e866bc8ab2a69701dc09b85f70bfa13747248d1b0c720db40ad84712696131c00c8248a697130c1228070a157174c3f050938c06306462690ab00fd371642c9093249e3714978934aa127216440d924f25e134ee8498d3aa73f1f3c56f539d83263cea37cd0a70df21fa29cdc33d0fc54e665b7874916ed1a7619e869d1dcd4e5e58a8fa715254e563a4938d0c461c72660c7b919821eca9c9caf715e62bf48df883b0e523cec3f44c6d87b231b2817c33f0bb240ba7eacfd515254e463e78ae6a71f0f649ad5237801e004c91b535b90a24d2e3c38818a567003c009801112954a1618d8a78a46f00444da4e8d96320dcc746522b90ba28ca8f9c5d91bbd47b600b801905a54306272853089e313dc27887a283ef20fc0fb4f6b8b6243027b4c2d123e5218e41e91ec8ff71fec710483190623daa147c78925561ac464f8c77102e199c147431790c60c5c4ee90e0927f1e2442988170c9a1ac432b881903020a3e08f86eb028e0a3c391893f09be3b020fbc31b03ed21be41d8f688d3b21bc34e4ff7907a3fda2dac5b500c911c609c84709e1b0c6c78644a78072129a8dec7d52379430642390c09e37172c7d248e38b2e3c6a042c08511c547ce3df91f2a4230f4c9085113859248da34cc6110d31380e0ad91128ff71fec701405d905e017284ac06321293f461648fd09f5b19847d643319dc60cc28eec063245546762b391dca29706048a549f78b5627da8bcc0190b5d27162d389c49e9700647a54f8d8cba3e328a8c7912565451e29e91468b6f16dc8ce5149a2922eda883d151091541fe0c09178912b0b2c44a504389d641fa74dc6af1d353cd629c8f34880f101c8214e858d723a1273bc34b1ced409e1f5935a99bf19249a548438c324a12420c8431081260e40389828ca7142466f43298ca60ca23d2c2cb220d133626690268eab1aa43aa435b86b61e928dbc16f236d0d662128358a0d309c48344bf986762fe20caceed0cfa1a143208194a71b1d247924f1b816e181478d538b8c82062c33f477b8e821dea11ac0950469395677b8e54a38b471458e8b0115723dc453f5389836e0b4a9c3c6ab0e924d6636893590da54e161b98056a7071aac3a492650da54e063de854517c14dfe26f8764a6fb2c24586937316014ca61e388b4a64717243f04c978c264c8c69f87fd04e2325c6f0932907694dee5498acd1ee22c5249ac93515994de69308b7ca6ef2da45638a8d164619ec5555327a64e2dba9bacaeb26e71c9c5374e3f8f7638fc296532ba6562af278fcad515662b6c78f8a78a6e32cbc4138b3a94bb31940068a5ca6df14fc2c686ab0e821f0c36980a1036e48a299ed33d167510362068228a67b2c54566933d17054db64368c46a6d7137c368536983d241dc36a845121f14d9e27386d0a6cb35cc63f8fd4a6c72b9c8548a92a6c3175c808535f8bae26fa9aed1411eb94d6e9a3830f14ed4d668a091a9a352)))) (q (q (ReplayFast.packedGroup 6 0x1ac4749944302721c5e96587169ed3014c7b482cf056e49465e883d51f6e47e276ecb151dba2ac28fccfeb26953da60298f6907aa2f4289dc5450a8e47ba7b4c2b700a62f4489d92971ed2478e2a2854706613da609b8feb283e17f42158f68a27704dc0d480710a8e44ea5e8ce17023e2f4289dcfeb0bee17f472484dd098618e4198815b05a24a2423842b780a60adc358850f227645ac1ea83d3218544ee15b86a90d621ad435994430c3a32ac2988717007200fc254913a856f014c15b82cf0ff738146fa450f852e1e5a1b2d1e327cd0ade15b83618a8e47e215bc3310a8a1f0c64583610c3e17f41b2850e80a7014ca03927b1bea14fc91d8bc51ac60adc3fd52099d9a3a6c2a88553088a494274dd3c916810e9635986b522990ade435940724f60e9419885451916346c9138e17002611d415b8783198136de07581af03051feea03927b074a0cc42a28c8b0ff610ac91a85fd0f0604c43728639050e13ac27187b4991717cc2fb81371c2e2dc6215803e874b49ec1d291b10eee1d140a38a2d0262384461a47fba80e346c37386e3007a1e0c5f78545049204dc7f585e79c920daa029c0530ff649ec6fa853f0bce01e4240858b0b26172407445e79bea14fc6b185e68e232d745b88e9b16cd179e02987fb1bea49ec7498711191614fc67292090bce17da645c53f24f636dc9d185f309161c2c64594168e2314fc3fd927b281a179c89585f70e224a5a938c4791f992e3e23e8b8e9d2737b43de86b30d6a1aa49bb47118ff646c43a58fe524e204c474987c10e2217f23fdc7fb2893218462e5443976e1ef435986b50d621aa48f4913aa81f484c939450f88564a5a198c03d007e1b9a029c3311bea14fca07850f24f64e8c672923b288638f402954439bea14fc287927b24760cc4672940f274636dc029c0532413346c8f7912b086a137431c92091d2536de93d853f074a36dc6cac0130022505a287cdf5281e14fc198861d21aa510c240858b0b2617146ca923b0a1d510e30e853f28861ac438b923aa88718745e38e050e2e0b3c8959296a81f14fc5db85f70bce48ee35986b5282d179e3e182cf22564512287d40f00f601e430e8bb108ce179c3e182cf05a23da496f847d2476143aa07ce3d178e4e8a9efc6c716414f5603d80790a8a48ec2f953b996762ca45668ab1152627dc5b75377a2763394677803f007212a28d8d27b074a36dc0098011007e46c294bc6e70dc60a543cb527983fa1b9a8d8d127236149b623a8f4aa4934ddc5af52318ede2cca649cc9316c947ee37281ff037647ec86151e9976e17cc89f803f007233ac2544bc78c3a43545d8861f173a08f49ea460d8fc2127c113435d978e1f04306874f097a200c1ae85f8978f1f0c9378bc70ea2200a89dc6b50d661c4c4bd801b131626d4493920d1295425e56a8adb15a629bc56e4e9b9a0e2c821b2cb9d06c9385e3738bef0dc528562418e4f28850cc635483310a7e50343e182d1282e44ac37386e3280a3d2c0fe850709861e5a198c6a91c2e21d493d87dd142a01e403d935d288a3a6c23c8f0f06620b8472781b30f1648c41a14e9b8fba1f6c2ed93b9067228cc7249096942b385c43a87dd24f61aa489d8f0f142a0d0c16487c30a8a47a493c8e9b08b2503a8f4c6a92462078c8f74e9ba4f211643a58cbf24d9285670b887524f644ec354887b1d36346c7248a1528321b4c36881dd08a247ba50ad27b074a383c7d8807308ea114450a4e9ba4f61aa474d84db026e3ec48f481fd281a17cc373842b00e53a6e93d83a509163ec474d8072a2771f743ed86a90bb60ce45198f2d0032151477087c308aa5122796c6a90906511c5f04e178d52492403c807b26ba511494b84792276140479693df1f9a2edc22c833121aa385a796c6a927ba07ec796529780f64a5c9ef93b8a88b141c28186e2a7bf187486a9096a7732edc2f9854525fe4e029aec6e50a161b9a94bc6a922f24f747718bb70bee17cc09884c121ae508a924c6a926ba512c9dc9249252d4ee635493b9176247942f384511ed21f0a9dcc4db0262317c36893df10054a5e94b8749271a51143fc8a0327721c82a25c6a927ba511426d81370262340c62f91e90da2503489f54458e923d4436893df88b243529aec6a9288a512c9ef924926b9512e354861d1762179c3e191e52893117c8458f4aa7bf1aa45db84db0262317c36986d127be422ca23d2ff0dcd136e2fc843109b64daa9aec749271a4d7436854458d5245e49ee8bb7288649143af93dea887120c01e86e6a88320f44b889931846221c5545285a04e4a12a1ac5fd02720d84a1a87c2a87f0f7c1ee8fb097ef0d045fb543d90d24d8201ac0630c2200d2a1dc2651a5d47a603b807b1c2207748f45439960a50de3e78ad09d370b3c74d8c8aa86b1ab4357807486630cc42288074a867193c1d24c8d85a2323215ec5270c961ee415e8403224a1a9234ec8690d3a4d840255431a09a3cfc95f92b3246e27dc7a2542f84de07caa16d1252489497e294869524bd50ae00c8ee0a8534e445a5542790be4a5aa12c04b0451508e8f286d109be0192925d1250069479636a826f0da11a7e1828ce8874b06a409b927b23d601c20d4c07700f24e9a047c85f0c2634fc925808f074a43542728bc90d4a1a7c8f285d7035150861eb881aa83f01e49a5541d816a) (q (ReplayFast.packedGroup 6 0x223413f854f125a2c2c5b48ca107dd09fe597827f166924b649693188d472c4c55786a3164d24b63f48d0b13322c745808a9d125a29fa1abc13106ae474a4dac11500221ad401a87930dc61204077935d03f60b8402681bb1b5e511463482cf00a61a1c4da81311c3624540d68e498fb2045a4dac5f91c920db248ac1311c3606b408c46878bb6221208ac053006a03543de86b30d621aa4389801b135a262c01f803d007226d40398075257e211c374876d26e6252c8f48cab0952138c29840d58662440c5e88e870025014e01a90010c9a214c6348cdf287d00d601a81a70d661ad43588053026e06042f6405380a6069c35a87bd006a1a1c06a886b282630043ee87db067e2454731865b0b020452731c6711cd2176c10090ce922b1aa435a86b30f7a21fc731803d11be245206ac68700a6501c0d386b10d6a1acc3df87bd006a035409c8d0300f61e0c73492891ffa4524374811f236145262c4857f014e0bb43f04ffd9c8e392492942918d521ef423d85c50852163c3f081070091035635a86b31ffa41e2029c0d5034e1ac435a86b30f7e00d4029865b052200fc2bf911902721f6ca0d87e080a749f406a81a70d621ad435987bf006a19c47348e630a12143409c91490dd24534100833d18ba30cc1fe8d1b00a549f60d380350c96035443686490d621ad435987bd26920a443ee87db188e03b408a803ea4bf2a1c53f920d1515494676d920b0f9a2b5456d8ae115a648c61558adc8a1f2ec47244365979235ba06ac1a70d521ac435a86b30f7e1ef401a850f22d648c436d8509007e430c338813908f616242bf9289014e1f841b882ed02b20c0c06a834106c949363938a6c86cb0d9459d8acd16522ac46a1cd4316dd48c60d386b10d6a1acc3df8035052201ec03a81391a070f9c8a6450f834e1ac435a86b3006a19243258d0309060a46148811f0a1e1ba2148c29121861ba403991b1851a3232148d21b052232340394d03806a069c34584710c961aa435886b50d661efc2e987db0fc2217c68186db007e430c09c8d6f25123bf426384af20e6391a681c4ad094a00e41dc8d6e8bdb01dc03882d1229916b65ef801088cf16b46a2436189ce119a11fc51f1759069e01a81a7011e08fc5ef91b100210d6e3928f00847f00d40d391b1011e2f4411f8331001e3354646423f811e005c00992310f064374434868b0f71069e01a81a706b60b3c89985ed047e01dc0c091eb0f2e47ea1adcd0306c200d41ad85450a7e47bca138e6286b7340c0d3803523620d6a388c711166534fe5be8b6f0dde2ca21adc7c306c200d419892311c2e217c309842b1a7e0d6c2fd4d03834e00d492687c10bda340c11f807703020dbc8f581bb0f2e1b9211fc011047e2f441b7524d9ac6340a1b2c7cd24020d9462052318ce244ac70b4d038d0e069c01a8d03246219c470b8bd124fa44aa918d1b10069340e34381a7006a4a5c68180771cd233545e88c8d2255340e0d380351a0646c632f8df4a29b4ecc1b750dd85160a1c372468b8d161a443ed4f7996de426c5944cd5851a0a4437246879ef200d2238c68719a9069e01a808f8a1214343714053849234ba01ac053011e00d43de86b30d6a1ac435481a710d21f6c2e985d708e2504c60090dd07f601cc0389430a1bb01d43c082bd24f511c643487db0b821ac435a86b30f7a11c41fd914c88e3023c8d841a780a600d435886a90d6a1acc3df87bd246221b462e81a707f648ec039807121b9069e03c8e9700ea04e45db8e2d0c2a32ac7268471009a069c06a9308a46300d435886b50d661ef491883fb00e601c43cb90c2a463014c04780350d6a1acc8d8c07900f601d41f3927a9daf3b5c5b6513ba65e2d1201acfb71ac600d27ead23116693a5e2408d6888e3148c938403580a600d477194450bfa04e42384e2196fa2ac46fc8b6e892f2c2c74b86be87f32cec7ea8b4a806b014c01a88691c42125c00a8019059e2f7c00881371a6e14fc3ee87db0ba6175c92f8a1509061b9c0dd836d06de0fe40b983430d4a18448234497806a478c02984971c4321a43bb8efb1e2a492ca16853f1c413c5611e87470e3938863ed85d3090500d67db8d6300691c5e69693de806b00d489d8053006a125e1fd84719bea44ac6b444039e2a2dba01ac0351f6e358a15bc4970d4100d6029808f23c600d49258feb00be0adc03b81a9286601c4238817d01aa37d42e480f2856f2f4493d91b106621d3426180130f1a28a2029c2b7280e014c3de86b50d620e9409c8bb707f617f468d807b096e49321d2c7bd24760e921fdc1390e2e2eda029c2b700a6388400a8019059e2f7c92880790f022f149ae82e10dc607ec0d981bb221a01341f380ef1c9a21ac3dc840307fe0fec3f1836d2666176a928ce2100a60adca0382cf24a13a4e7498b38a3f339242188e4780c2391a749cb630b2e2d22710c2b723c638843c094450dc617f423e91309c430adca03805317a20f540be813723f217f41688071085630fc6fa42b7856e01ec74987bd0d661ad4358807502722edc2fe84dd1c424b2e68d924d8c7209240ae8d2e9c430adc74987bd0d6a1acc03a81390bfa2edc26e86b100f601e402990d51a5e38ac71083e69d273edc7494f6989823da2749cd631d253da63c58bdc9d27014c15b8ee306c21f0c9268074856f0adc6f68f690f7a) (ReplayFast.packedGroup 6 0x15bc05494390d4735644be8e5d244a1a1c9f592532562218c55a44899e7e0b4c03983538d661f0a03ed05b0a72358c03e86a90fc21f0c7f591e50fba17441688ee1216e495c428880f00961bd491e866303fa4fc203ec3530cc2198c03e8da7125901f685f8353259a416c02586610cc63d1429c8d63122601f47f58a250d6601cc79f407d9cfa198c330905b0a7212241688139001e029c944879507ba030c40c8fd300f9122629c8d6303e21654331863b20b63cfc3ca83dd1d1601cc41088490d66398c72f86e519aa437423481f509123d542b744898ec225f463985ff216e09cc1b886a30fe6264c4ca8997123a235c4b989490a6a12245878b5f1a962a32244d4070d7e12245848b011dde29f2244ce5d27b236841548f9d041e122455c540796b62c7c7778a889e7f198c330863b275a4afc826839b1f7a3cfca0392b2a59b14e43ef8569102648fc16882c9226d3d163f087dd10a2203c9f881fd0dca304e37486b30ca50d4e1a987a78efe2f3a1a9d0bf00961f84a0f85950a72358c489905b18e60d4c7f58a2505921acc389900320f24af44c5801b1296279c49589ad124e0aa418680a9108e147c02180db0e4e1e9c60980f886a714e46b1905b24ae3d1402f8849259a033c1a985ff1ffd0d4e42487611042017c1ab81f128360f7c408835321861acc03a541b92fa0d5c40f876d0f263b5ca0d801307363ee400d4f4586ae416c29c9061275e211440d8817130a0fec95f801307363cfc7a28e9f0eda25ac7e2801aa83f0d5c489905b0a721f74424885104ce07ec966803d283e1acc881861b19154b3629c801705a204e496680ed176e158c053541f807a1acc06a83df283704dc6db4ce78712339a8b4d39f161d40c65808ab720622a6a7dccc7328822474650896f189a3ee48b454079ed6006a996c3b724ae41be125906e994331cc931879f0f424cb46508f9d1ef62a929efcabd1fce2ae29dfc319277d4f665528aa11fce2a72667cb13155e2db457e8ccf15954f260e893c586e643ca9dfc3551f722bd49108a98a7670c6453a52578a72495a9d6c6610cc6004a9cfcae1158e1a7e1c4869ea347108c8c44ce799ce3ee2894c539225129664bf8c4d14b217fc6d551298cc21e3c260805b0bfa1adc8984fcb801e004c01c41ad835a054c0ab856a9497147c4a1896f14961a0c34285770c824eb277acadb15a62acc56e8a970a3e1ccc7e589711b41345e3558ef482c70e2489492590aea06440d8809502c52e5e8d191fb172e345a9c0c6f117994dde2b091e4a697005c00c82d31cc14cce9f88bef27b1308688083e1023e30824a9c5d112a54cbe29884a4a6332cfc984c7cf15b54c062e68c16a293264c4cc88eb111a45248bf52e9a2fe0e241f752d9a44a1ccc6ac52cb99fe49f693e8ae906aa2ada93ed25323f64a02929c993133223ac4468cdb22fd48267c18d930e3d47ee95880d31569364e7c186c90e4510ce1f0881502f217f469b8017003210cc6c951f9979e206433183e0a3631f3c5a04d279216264c8bf8d2707121fc28bacfdf108545261c482d6a19f14e430c929d10023f7c824856ea0b7215482d90618cc231a282dc8551f16404c009800f002200fc8ba8fb0a06b25fc28f8f94a0272154331905a9ffb1e348304ff98f164b627b4c4831c2d3a6e5f08ee103da018c22f4c9790be325a731d4450856385a724c7dd0d1a1f8270dc7250da225f21cfc78d0e450a762fe85f302a24b8a029c03500a601e433183df026e4ebc7fc8e132002212493d89b500321ad4167913306d20dbc29f91f903760e7c6db9357053926d609b83df0cc601dc03c93c5229a151416485f723f2346c9744053806a014c4288da7249e24b63bf90c280a724b402949558d661b92496c03510aa0f5c7fc8e8b21f91a1e5898aaf164e2d8c7b58a9082eb006400884830f2a255208acfc31b41014e01a81150cc2197402985e702ea005c2a382d10272003c944879507ba40547458371191a3f4c410884904560a141468cd51ffa1ba435484830c1a4d5c9df8687166a2ccc54f8b39166209fc37890bb12111a1e4be813905a2151c2cd80ed014e02a474d89150d0e33fa48ad39f16851a1e6908993132a24c44b087090962404c6b7460d866e18322f3c6b5059e00444c2879523f505d601a81150cc205d4354833123c6385c7f5801317b2108c37281fd1dc105d601a81150cc2014c49681751092179c1ee8e8a8bcf004c7de839b136a211c00d417580a600d408a865d125a03bc3308e9f136a1e541ee8e1100e6397c40c86b308561b9466a8feb03fa01342f381750d0d179e2f385fa82eb04c470d891502ea39224dac0131f7a48dc86192bf2566006c198876d26e61c4a496c035022a198432e8fb10e231e5403984751cbd0456029803506ae045401a8357002a151c09c8bb7001e17f43c984c1096e36bc965435787ba3a1a08ac1150d6a00d4008879326ba511440f82e103660d5c9c0943486af014c08a80110d6a00d43c986e309020b847668469103e0f049ae81bb036607ec63488211b5e3da4a2282cf12fa26d41ab85f906da17fc1b8892d06720bdc05487111d362cc2388c97d260231cc3888b03153e48cc59c90351bfa3682388c97d260248244998931176a247c4c987110fe6426c593492d98e625f46ed83030d461fcc4c989991262))) (q (ReplayFast.packedGroup 6 0xb8c0db856f01360b4a012c5390d521f0c6b193ab1fd60b44198845723ca1b543688ee1216e0854606856f21a24f04067401d804a0074018853901aa468c8c4801700321acc3e18f4b066e0b4a06ac031003a00947c1905b0cc2198c8458e1701aa329418891e100c21f648c18795005d009600e8f830a7200941ab91890d66440c91a4025803a009429c8d631f061984331908b01aa35bc3ed8e17101e1acc01e86e881ab185c6528e16804b14e46b1801d1f0600c482d85d10fb2172c2b09061275e3f7c6b7913f2116158c70b876d0f2a1dfc35992bf07363ef49598c511e7e25f474f801b0a3e1bbc6ff833711b5007682d801d004a21443bf802f1bbd009600e930f0062416c29c8025108615a42b6897d0ec23a7c2ff90b7015203544a98341017e0edc6398443226606fc0db8273058e01ec03b817488870b4c3e186b3200626b44c893bf1279035629c80250ad2185c2b68e51003a00c482d80d5243e110c89b8ebb002e34da221c53905ca03143e191330d664c4a06ac539004a15a42ff8843003a4c3c018905b0c76198433180d5066e1f6c89b880f002e003c24181f183fa1ba206acd591d3e25f463981f0804b0074987803120b616542e887d920c237044be8e9f1ab200bc3b68795004a17fc7d88663198a206a017d061102e206433183e10526304c5e840259ef633fa00ec01d10a2493c3bf93af0ac5007629c8d63261e00c4181905b0dba0d5c06a88430ad215b44be8e9f0bfe02a400e8953068202fc6398201004a2dec5898b63164e2abc5b68acb230a147c6d08d6112dd00960128b0f161240c45854025a73e3ee4673876d12aa24f200ec539261e1b7406a8569216e09342b680a90bfe416c4218e9f12fa00c4181801d066e44dc75d82d124f617f43e183c1096233fc8b49439005e1c4c22187f30dde00923f9cce71581110e6738ac2804b147c5d68773069636ac52c8bcd1362265448480250886258493b8709045606c41198d2f11c20dc444e819183220fc2389cce7158900be6738ab8803b3a7c6b1834318e63fac06286b30e2624ac493801b11fe007401789ad1316252c4f389911b56064c2cf8c4d149503561ab85391ac600c482d85950ba21f6483093af108a205c1fd80d5257e004c822839b1f7a4acc826897d1d3e31443b68c5b0e26006c47f802f0326490c3778a4a8dbb14e46b1930f00620c0c82d86dd108615a42b6897d1d3e17fc054881512a60d0405f87f31ce641fc6e889909ce7483c40c892723e224f26e8c66120fe4ea4673893c8fe731cc2f185ff20b63a7c4be86630cc218ec01883030a72204c407923f21861efc66a836b06e237449f687f316f62d245938b6d159646146a28d61128537464c9899711d6252416c8ac1158e4f7c55b48158a7215a42f190b70ada358c987905b102a0cdc3ed913710264b1a40ac34305ca03141ce92891e7d1b7633186610a72358c987905b0ba21f642b18795102a2f640078e170f7e3cfc91f914d066e3e022b1cdd1218501f6164914f073a09841b640318a7200c403e86a90fc2115c3e185610622029419881bd26ba122684586e680fb00c4489905b0a723e0c3f085d10ac2159418888cb024601f42f9866121161f74343804b1e8a31cc0ba863b104221244be8d591c2e12243df8a2128724c6477a837d27de2bd203ec53900623e0c34387e10ac2232c2e8804b1226416c6b1913f1ea63d1484585391ac63e0c82d85611ade3cfc3ca8e5f00e500c6343853900fa00c435491e50da21f7485b88490ade1d9c26f918e806301f4343891320b614e485f804b0062487c2b187e10fba16547398821109201dc4be8d5904ce396c3b686dd0f8633fc7bd85ff0ade17dc75d82e904520a6c9128f950dde2b4c3e78b189f2b1e84700896f24d637627bdd181132a265c4cc8973129222347bd8b0916162c04377846a9ef74c647bd851f0f3e1a14377819315113dee5698a7f1a1a2baa72dc81f02f234dc2fe8ca18856397a2b1c7e10d0e31cc01890bf00fa244c82d85390b2a158c2b785f3198a02a4258881b103e2084424876d12fa356467f8ca116122c2c5808b0d0a3e490c7ca4ca19cba489448a9243210e22dc4b08e5b2569158e03e8687006239cc03b905b243e42fc48985ff0c32158ca1c8cff1ab23a7c4be8c7323024c644ca897319424af43df82e70dca1db43cf8c231ef532864ca89731326247474f876112fa0b1c9968ca100321ad43b6925389061b8a739d05b243e14e4961861b0c2e39ca90fc79326a139ce6a087951d0e0a4c3748bd10d471acc241468790a21f72018d05b217e012c33086631e8a18ec03e89130a7231cc01887df108615a4410897d0bfe35640f8c489230207c44cb8b09160a487c58041f1a3024c644ca8997133225cc4a4888d27b20aa469c8ad30a262baa018d05b217e012c33086631e8a05d431d807d122607c49238a251ce63cfc039803110924a72018c2750b2a416c35985391cc617ec2ff90b7049a50e474f8c731ab2397401884898d0e2db2018d1812632264c4cb88b9131e252400080310cfe19f40c581911d2907c6330866302ea18ec82d853903e2122400b800f0906494c6e08e8b076e25f43b08e9f25c233fc85b856f01521a8c5748ad114fa2adc1848354a4a71e5482d8539104221241db87610dd20a341438273216e) (q (ReplayFast.packedGroup 6 0x384c3588539173617dc0bc8bd080b71e24358865d06ae016c5dc90c281db00c432e8539043e1aa4076877f1c0e2f141398bd081db087c35480310cba14e4076816f047e42dc30c898b23ca3e1c2b0858c849725b43cf423f8d5214e43e185f30bee466c49380a5258644ac8dd416f8d5214e43e1865d281a0b44a0b845702dd03b610f86a90a721f0c01885b70cba007470392ab047e03b430d86170c32236c40a88770dea07ec1ed91190dc503b670386a90a721f0c32e85f30bee23fc0bc80a501da430a11fc5b70885087e018865d0a72092c3bf82730062197411f824b0efe381c2de91590c2e42dc9558859259e16dc00e85391182430c08f852d108a0a24359923b0f6a34dc04c826f04e242d46ae821f0d45230632e921e908b381c08f861b0cba14e4375847f1a6e367c18545bd849608fc018877f1c0e197429c85f31f06331211fc24b00621dfc32e853906ae2ee486184810b26162c2de89fb0e5e03a492a8015047d179e09a8d368497179c30c801d006216dc12585ff1181179e12585e70062197429c85f30bee3e0c961906d02ee48ec61f858d08fe00fc2de92eb00c614e43e182cb24ad092e2f380310b6e197429c8e0704e6211487f9189198a4b9c2ff824b216d211629c865d04e616dc00e90c3102a186447f45e7806216dc32e801d0a72110c3b6879307f648ec2f385ff0c3221122f3c5f7191604dc2f344438cba0d5c00e8539177222cc8618619088516de32e8539231630dc2db809f02ee120423f8bd9007e03544c28e06828f1e2440b8e130d62007485b861925b6205443b83db028d262e35494451b7a1b449e09422880b0df457143fd903e487c1fe86b317a10ff640f83e1243e0a4c24186e884e701e472d424b903e0f0440b8821003a14e43b0881510ee0f6c1fe8401080a13ec861824b04e6347403a86b5288909ce00a8a2520dd092e3b0898b288a1ad41258273038a01045928b6116f22dac4d88b7e931714e42fe8d1d024648b483a498180822c945bc86ef16d525564a58d1300e1252e35986b500e1236e00e88150a72207c46d82e71a82367c9f086e8927b2dec5578c23162524ae8e48cfe924f00640db92eb09be1b5a47fc5390be601ec03b8dbd2585236e03c81791a6e17f400c86b3085640a2460c76d108b010401e48158f2a3a1c40b83d910ed1fce4be8c4d12ba1c4c6c58dd917ae4ae2389cb7b16ea421c5b646dd85fa31348c08d6b16d91a8e0208dc51991178e3ca81fd0dca1a8c374456396022b4c50b8a9c89f71acc5c78012894f0b3c64d449795822b1c69c8ab882c71aa422b940d02c61f0a221c5f3176e03b211fc075027217f427d85030dd2080415d87b504e250ea0b7c5390d52503436891e50f86410c922816385a20cc2076d4450d6a48f201ec97d0e6a2c945b08b7916d62dfc377823e80630074379402583fa1bd200ec01d004a19742dc4025803a17343ed884910a6208429c913914220c0c875905b004a00c438086b10f122ecc37186e508ea11e40de803d01363864050856d0ad6126c2ff90b70bc2093470983c1023e05cc08c8cff25b250e401cd27d26322e5c4c689992292223c446917f0712392c0b18a7a8063009482d80ed243e03b400e85390b9a44e43ed884921d625f4012885310422844181905b006210dc227919d1a6e03542b581230bfe42dc01c8135001e06b43ca8e870782047c374849b023235640b7930108862c4c58593811535110e67f9181131a223c4608af527022a620b7c76112fa0edc67f917b1ab6349c0e2899911d6452444692ad15d100e62e68539142244e43ed882112fa00c48ce856b216e17fc2278d3701aa36f43b083030072347435a9133037e06dc0de816f05961b9c1db849b04e6046414d9439263233fc6ad8999111a45fc974838907ee064c9a78a7a81db007429c85cd22721f6c42490eb12fa009442988211422416c3308663101e430c018844f01da01cc35a9133037a1b92076c5cd0a72284489c87db104225f4018919d0ad6178c0d680ec87373a944ce8f9c81db17342b585ff086e44e44be87db1042284418180ed0f7e029c73e9357196e0e6c5bd8b1315ca2bf41e18cce8737356c4c9891d11d6125c1cd8d35159d0e6e3e78def16822af47528aa081db430c3e18e170dca3864050849b03fa27241a140318606173429c85690ada17fc30b80a90a6212bc83981112595009600e85cd0fb6214c8758a110a72358c012803106ae0e6c03c879308f243141708e5f04021efc8f48075196e086409c80ed0956159c053439b8a720fec01cc39b089e00e401f93fc873714e42b48617094e14c423a84a48063009429c8d63003a17343ed86610cc6204c40790c30e220b4409c923f062215a200ec539003a19745f590ed090211fc01880d50d62384c1f28bd082eb2b949f48cce81ab3e1c2638d3700c23442018c65d21da11fc24085bb0a72358c01283fb1cfd007682d801d0d621e2401280d50cc2198c01881472116481c7628d930e3903563c486b11c26487c883925280630074012853917661e2435886610cc617840ba81470ade463c04d8980804b14e45d987890d623d5c80a82d1225228b49d693a6803b416c29c8031003a1aa43e1802501aa115c163921f1a6e422c7b480a50dce01dc50a82e6858f19843318f6881ab14e48f286d5216e) (ReplayFast.packedGroup 6 0x11b42f18cff256e2e841be899914f22acc4468a550c1a0c0c51045e397ee3dbc9ab8303199e2e841be8ab288db1e4457943fd80ee1e5474383d907f90d3e019834f07b23a1a1a7c041162200742f18b3716c22dfc301803308da24541ee8afb18ca26344478379168e0f041a78123187e14fc1ee8293052e01dc03d82751a6d245640d881f0f0e21da2f1c033187e010448a80330bc611b45a38b6112723a1c3ca82930de924e65bc8b6b16e614fc00e8b3700ee01ec743879512720a4c5928275213603544ab8c09124211a468349398a7e01dc03d8e870f2a11ec1498c0904ea035248ac03306ad1e465b18adb16ba2c245ad872d06f91c465768af315ea341c57546eb9602426c585466195d6426c57a4601976249122f1c787177d15e6675911088db15cc37942c7a4ee2ea45d3837507dd09d600b86b30dd615142158d1c81031aa470b40338066198c87e40338cba007404090150f2224ec358843f26b6327c42a8849088e178c0198ecd177a3a4c1638cd50a8e1c746bf87252562266444680dd0b2e2c1456b8b450a262a8206ecb0908da2d7a019c08112760074223843f193e212442a935b202a19743008def00662c149548ad7168a2a841bc8f9a8067180431d865d0102405449d843f26b6327c42a85e31bde50dc7638379088e1ac43c8827508da180c6328993132e266449889391292223403f8eb927163f9c33e867f086e158c28885171f9a064c23482c70af202443e7803301b911b656d8aa5078611b42894601810224ec21f8c9f1092197467f45e3803a24ec040843f193e2154581935b166a111c54f901515da212459c83790d621e4456a91ad142e11b67a78908888f1ac47fe443f8d62198c3308bd08103020449d88551f150ef62098419072e0814138815507790d1e21f86f114d234b2163c795135a1c42040c66101021e1c49d935b10a20a4c144818b8fb61ba4660849d194d045630191cc810319746ac865d1276062c0408115058e2d043788aa0858f4c743789222822b007431d893b00a6062c040865d0cc2045416393570b3638541a38e7d0f2a0cdc43d896d1092151c166897d118a029c0549439244a245498c844715ae2a0c96083c3061e003495244478f9e2b941bc93c2868f2bcc5748af514f61bc40c98a992726212443d4115858e38541a3811516cd0d1e16386011c290b1e2f18c72810324ec0c5865d010235620c5c01d0f2a198c330865d0d523b141638bd10dca3a2c0fe81ff10923b84708908b093612643e1871108b21f8405080a501360d0c1a3811902ae18e2040c081088d045657b8b0d158a04540c58aa8888f197448a411585520dcc0e88319171643cc5ba83c110923a2a040ccb9003a24ec02986610cba020408a846d1d99045649d801d0cba198433180531972020431d811526ae33146f78cc914a6286459f8b0516822a8456b8a830786111c8728e8b1212212462692c0999350dc91187cf147e281c56d8a9714f2064c2238e8b10922b9495b86031e75111e39383c117a2439446d890b121e024448e8949088d331632e893b003a1e540298c17066e21ec0fe81f1093e089442481c512fa48943608bb5132a37bca1c90a719e64aa208ac5e3022a2cfc5828b4116322a8465dc72721360aa4536cfc31a710456a1b92230e4e1f3c5698adb152e426c28f8114810302042ca859b196e2ef465d8abd160a2d045508ad706e61c9c1e18a6c9977165c9844bbd95e6165c57740818c760204300cdef03161802302cabd16822a845c58b488c0350e41cd83c30f9e2af45a08aa106e649321cdcadd15660e6c54b418ba8724d340c583c30f9e4caa0c5d34d15b62acc0c58bbd10922b920c5ccbb1d1629e41e08f708103178c0408abd160a2d047468aee810302043e78ad2810350dc9118727213611144ab897f19a630a4490894912de00843e789510102281c56d86010c0a062c6834cb9803a197470a446da6ae166a163c01d0f2a014c33186610cba1aa46628ec517a20b1c8458e8b0a8a398c36891e510921f0c9e0941923a1111e22386c10d7e412c65c418b8a3e11b469c818b0d05331635486f503fe385c7088475065532e621f8a68991748cc59a41479002051c3fe4c5ba7e62cba61fc07700f6384c3588bd0982706b408c4be590b2205a52cca590bf92f4e1ef881e979b41a48484b9780f2130468e4b8f8136326a376c2cd05e900c635491e4803b007401886ed0b721bca52cc503085634da516c33b1c8904ee03084b900e204ea512c70317a6362a4f3c193061e3ce24e4c6a90f851bb6020801d0cba1bb220fc41f17ca13324d8c2c9247d26b646d8cb8932349d47f0909092db07f48858710924f11d421a48ff9bc2200a46dc6b30d6a01ca422cadb14f24bf45684841a2a23cf240ac48b0be617dc25e812d0e8a464a351c5390bee3aec7ff42859f06118438f84e1050a1ed22dec159066916de15c8e348a5b0aec0f2822888871abc0f086d2866b317c0328803047f09b4369418b83162ea210fc72906f905be19a9076828f37ac7d140ed84e24dfa02dc84122c500c6018865d01da384c02d9107028e087c0b792c90ac24dba10fc03101da0a3c0a386b10a723eb442b865d1c26016c88387892312087c30d90b70c2e1d14296871d04be1ed210fccc51c25051e01880ed0cba05bc307814682df)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14c13a9155086617f467584cf10f63f320eacb33166a2cc46458b170dde092c843401b8062007401580331b5e1e243b6884918d230b40298275001e04240088fcb0102006c2bc86e703131ef468e4031805600cc6d78789109231a440d86db17b22ef40bc87db14b215142418499031200c45d884da83130074015805300664084424881b1b5e1e245ec8bbd02f22964634854509063c3c70a83c10eda30b46f7931902d20242076c7fd100203b4466409195a22b8456e93e514f23dc4559887b01222a5a0b4c07d23621834692876d0f9e3a9c995872710f62a84048cdf91b22439203ec7cf150500f66fc8a9880571bcc01982b1007a09d4020807d00563cf40488c0902fa384a015c53f003a01e4015878f098231845cd8b97025e346c31c92d11e45024601e804116c2007459b82b116fe180c03e8afb0de600cc70987890d620a3c240847b07824bc45928b1110ee168c632837913262634498888f069a08ac38e874112a22daa01ec03d0de601f41ae80331f1e3b1400e8041166e0ac45b08b7f16e600cc379853f007a01f41ae8f8d096e01e44608a1716f2428c4cb8949132a25844c98931123a1ca47c78e070962162c2ca8c09078213bc3018afb14d628ac4f68b6b17ca421c7da85c70e121dcc048809f151e08c411685f70c72050400381890d0a19fc3cd851d02d234b480f8ba1068e07521aec6f3090200f6379803304ea010479e8bbd1c0e1db400e8b37056201f401e835d1f190d869a18c6486bb12c45b98b6116fe26b450b8b7921461ca45ea403d8de600cc13a80411e7a2ef4703876d16e62d8400e8b3705622dfc301807d0a7e26b450b86e108f611fc5bc8b25007a035469b90a30e52147c2c68135132a2eb42ef912b12e61bf43d18aad05360cec0ee8220856301f437982b106ba13042408f8c86bb0ac403e804116c21bcc13a80331e7a4abc5bc801d166e14fc70987890d6205f47048917181216342ff86bb08d211ec2ca83d9164a306c68342b180fa1bcc01982b11f1e205c42788c08563010401986f304ea3cf45de881b109e2c44703889316f21db45b9807d16c214fc1588b6b0d5238141ae8c091f1a03943978dbd0bee00c45d8435d8d5214fc00e847b08fe34dc5f0832b026a4e22158cae302c2007459b8a2b13da14fc9b98b25177e11ec5478c091f1a169c187819301ae1cbc25885f7210e17fc5d8895f12c6259412688b91292223407b86852762447203ec04104ea00cc03e82b106ba1dec420435d8562010403e86f306c237141ae8785097e381a1b0c07d006622cc3c98984856301f402086f304ea007415888410f1e1304630802b274a2f74098813906c62f4c4c442b1806609d43798041003a01f45b58b73056237141ae80790a7e339427d850f0d6a2f121aec0410de614fc13a8033003a26d479e42b1803a010459b807d16fe2d84804899512c21bcc29f827500662de445982ab0eda2c945eb84b10bfa04dc09c8f3d0a163ed203ec04116c21bcc13a8033109601f415886f30a7e5034019827500820d7479e83fb026e26242fe86011b7a00c203ec35d16e62dac5bc872717ee30243838f3d01ae24ec588801d166e14fc1b08a8f0e5e3d342fe85f7096e17fc5d8807d1592271494c88b68e0f035c49d8b11003a2cdc29f83df177204dc9d780e50eda17f42fb8c6f151e12c43fc8ac906d6271411588b712ba1c1a5fbc35d0a7e120423f8f3d17cf04dc69b4be58a7e162c604801d0bbe038c91d86e28ef71e3c3bd88b2897f14fc0199435281a12fc2874bd38e8a2e92287c2750066007403a8bb71a36092491c850f1a5d1c467c791011c0d0ac624082b086c314fc240858b181201e407185c706c21c425c6d28116c505160a28b8c978f46b426a4bbf81ca406a5dec53f02fa05e452c8c0897532bcc57b8af926ea2bd25c8cadf15ba421c5704b47801e36524dac137136a006469b49858de600cc13a853f07f62614703801d135a2d1c09b8d370bee006468d9226930b0f7c4c28013282d2d1e6828bd91811245e9ca8b6a8e2b06ec10044d5965e2c0c55d8f5915010d7626a8f3d03520f7c1ae8bd289ab1e3c26a881686bb04dc8f5835d00e21c54646435d978e0d7226ac4c117ba3b8c7a9926f0fea08f438f444b8da2262c64e91e52832078c8f185f2845f1ca45d684d50a2e147c2258be7122e1c1c11788a094d32c9c9b98b6c942f1dfc5f249ad903e35dc40d496d8d6a28824b5c1e323c524ee42794209097212c9d792f4878b0dcc1e2822f21023b2a163c1c50da505160a282c6927309cc3de8d8d23c51bae3758b0c922b003c00d43618f820b3c1b08074906f1ad40fd935c8e230d84899807486c300749ea836109f50ff69f2909687b32c942228b6a869f2cbc5c88b5a803748dc7de801300224acc95f896b26e6006a13ac033187e0d3c01983fd0a7e00747b680770f2a014c743829304ea205c6d78bcf07b20f0403d80d51a6e30242c68123106e11a42e487d917a2012c3df86a90d6a30845109215116a11b495b8993131a26644c7888f111a1c442ba8d0e87fb00cc7438293122a30fc1fe49158f2a178e3de86e487fb01ec00e834f0f2a00cc743829300ee014c13a86f51b5e2f3c4be828907b20f0469b8123106e0ff45e886e90f7e1ad46f794390bc61e465bd837d15c118363e78b048bc7) (q (ReplayFast.packedGroup 6 0x384c88386b1010e494a01cce5d007100c6019802b003a1e9c00d805300621aa44c5807d0a7e1f0c2f985fd01224c3203ec07d003a00ac01886a900a6006c01987a704ea021c0769013026a17fc95d84db0246087c58194011611087e8ea91bf19fe087c9094135803a00ac00d80330f4e00c403e8275010e03b404886a923c6404c02981350e4a386c3698437038a078c1178b03160a2c245898b0d161e165c4e3422f99fe0d7c8e68e5702d348bc4c94135806600ac13a803100fa021c076901328720074015801b00661e9c018807d04ea021c07680910f821aa48f18169026a1db4809816100a608b467f87e9132626544cc893111d625cc446822f06f208c49ab844b0b36356472e82eb086e271a118cd5906f208c456b8adb140e270c56f8a9715660c64154837b078a238c74a87a28463144c3e78aa0845f1aa45798aef159e01fc21b8c9d089607140368ab4845b2ce45768ad5166a2a7c0c4c3790a2600343f741698d5207ec0ee90e90da6070c27482650ecd04d6019802b003a1e9c13a803100fa03b404885470a8a006c4c586a9103e1bd446692ff1a36506436940ed8d520b845ec808080fb00cc01587a7010e007401886a904ea01f404885450a8e3cb2048c01d003600c44c586a9006617cc2fe8d1b283204b49b38064810f0074029906110aa487a03ec0131ed100c600d801d005600cc018807d0a7e09cc3bf897d0eda3db4809805306ba00740158033006201f429f82730efe006c4be8f6d0eda0d1c809807900a606245d4937d04960f0c0918d3714b217f42178c090b1612c406b80e50b2a1fcc37388f503ea0c041878a9114fe2a246858a8c80fb00ac0189013003600740298033026a206c40b83c1010e1f74181877f12fa50e478793191ab21db470a80ed19fe4adc4ca899912e6223401e809114aa01f201ec03d15e903b63bf87dd060650e4787931910f637bc0b48f1e810f00740158053003600c48098033026a206c40b877f12fa50e43b6817900f2021c2ff91d5119a17dc25887bd0a8a151c3f981d5142a25bc63984fa810f00740158033026a205c3bf801b12fa00c440d876d1d9a014c809943902c201e40c480ed263208b43de87c10a8a151c50a8c73046212c44668d1b20760d8c1fe81c506fa4adc4c98995132e2474498897312c2252438b854f24c6021c5b48a23163e10e4117437d92fa50421b1c3631dae4c6c5b4422d803a00ac0298031006604d440d901300f2205c13a84cf086504d600d801d026a385498c860319fd04d600e802b00a6006c018901310a225f4a1c81350a8e1f041dd88110eda08b40198e1506fa4d5c2cd8d5926320e6c46287d920e60cdc67f91c9132626544cb893112e625242a78437095e14443d1868505524fea1bec01d0056014c00d8851026a00c480994390a8e0eec408876d045a00cc1be812307363dbc9a683031ab244ec76b93312392264c47587cf1a690e6e03c80eb1b6e060c0308157086104d600d802b0062404c00e8053006604d42ff85f7024611b48eb8e150c0633ca09ac02b10a200cc00e801b19de33941dd822d0062404c03c8053094a34dc091813500e244cca1c82cb06fb1db44be84b7269a356476b933106fa0e6c56f44b79bde33fc693837d1262503a252c76d10a211d43598435094a12c42ec87f3121250e498c8def125626544b08713172234345458bd715110eee015801d045a2144018901300f2006c0298033103e09cc49c83c102f21ef43e085450a8e1b9497f8d59096e17fc8eb92bb237e10c403083bb23a650dc1a6839a896f3564a1c8e15096e4d5c2cd80491bb633fc3ec91c9132624c42a78551086e02a425782f9077614c225bc6dd121237bc1a691df15650d369f487cf0c0908b600d802b10a225f4018901300f200740298033045a1db41a687bd0f8215142a38483142a31cc25b85ff237e475425f937d0496048c2fc84b10fe625bc27dc93d1846180c552424ba6fa092c23644bf9a522ce225bc76d00a625f40c4937d1d9a03b463983472632092c1188123096217e468d903b0dce4bfc1fe87cf22750ff68b391d286c725f47dc8ed6869b08b43b6801b005621444be8031202600740298033069a0d762ff91bf0bee232c09184b108da0754125937c869b00740158851003625f4116876d068e3b34018901302c2014c019818901da4df498c824b024617f425887f31286021c3e78a191d4e2d145a08b1916921bbc4694347a12e2b82158c3c3060a0c02125c97d0f2225f41fe837d14d22dd20c4cb39166a2cc46458189162d08c69be897d0fe625bc49e926306f22892116c03100f200cc13987bd0a8a494a018c22d006200ac00e805304ea00cc6348013002204ec3de8bd0845b00c4015801d00a609d46ab41898dde2eb209dc00f1a6e3474007813b098d03b657c8af515fa342c57540318056007402982750066206c40f88510eda1e4c5ec8915001e004c0088fcb066215e40c4401b805600cc4248daf103631a43c4801b02f203b45de803081db1aa479492f709b641a44eb40318036007401580331b5e1e24424881b185a08b43e085450a8e01c4076803117620ec49e34031805600cc6d78789003630b43b69013045a151c2a280710062393c89d922322761f3c9f3422d806600ac424881b003605e48098031003a36bc3c48c69185a) (ReplayFast.packedGroup 6 0x1b3c4bd87db014e21d406b80fb1172251433f86850c763a8c288858b01ce447c88c90dd0f690d7629d835c86c715c42b5845706bb14f44bd4357868e033402f858718cd0d1e1a38ae6869b017c030882122ae3f846f28800868f152c3e78c9086570ccc74882eba1f2115c9238b5884eb30340268273819a0ce42e890ad024109361d588610ffd04268b681088497217c3ff87fd0c4e3f82118c7e101ef0d0419e833716b200d4118833d16b200d478e8b15066e2b345738b3b06822a4c57f83731f4e239c44787cf16964484091853f11de013c61488f3016a0c0c32480f31d2e2e4c06b8b29056216ac0fa85510aa603dc2ff8437003a06142fc87db0dea1aa435086d10f524c2a118d3f9267a39b48b5422f866e4da2116cc330cea347c8b593f8843f15cc6fa418b85920bd483e80cd04de01920bac05316b104ee1c482a9107a40fc1f74135959e33c455940ed837a1f043df935d0dca1e3438588cb002103763558fe50dae07ac0f18f2709ba019203fd2dd2235016e0078a4c8063003c32d857f252d00be007865b08f64a5a00ecb3b260e2dba00dc3d9166d003e007864d00361e9c66f8d59001e006c00e802f01ba337c41e9438805f00bc00ec01b001e19344298817003a418402d893f00a6404c65a807f17de1ef4373402f803a006c007885320c2193402d87a700a624fc64b90011fde00c4007801b20020074029864d10a6016c1f08fef01ba00bc40b876d20c224fc64b87a719be25f407681350a8a151c3ed85d312aa31cca1c803d1ab104d6007801d0036014c326893f2002214c02d8fef102e418469b8a5900321acc373820110f610ca076c00f0036007466f8e14807b429c838899315522a9c54e891d213500be00d800f0c9a214c00e90610f4e014c49f8c970062006c00e8053001e19343d38853102e1db4576893f15ee2be4394906119be2bd401785450a8e1f6c2e9866115d625544bf86ef12de4bba017c01d0036014c007864d10a6205c57a87a70eda24fc57b8af90e522ba492185fd12de12c401e8a2510f60e2401740dd801e006c326801d00a624fc64b8cdf19fd00c63ed86a91316136c2e985fd0c2244942a2845f23c9006e00d80dd0062003c3c7864d00f6205c42d881f00f20f8206ec0dd001e19346cd801a81bb03b4007884d01ba216c00d864d1c263fbc69886f30a7e274407940ed801e006c3268c3e81bb010400d9015108100e63a38caf0f6500ce0f586d2806313043c7800f0c9a2f74771924b0bfa49fc898401b806641843798031001e216c01980790c9a1c4409c801a80670104019800f0c9a3cf401c86f3177a31d201cc03300823cf45b9800f1042215c42d884d16f22c445bf87290de600c409181370071024630a9125010f079c5f1407f801e193400980110275006e240801a80fb078c3694033801e1934019805b8f2a205a019c00f1042215c42d884d0de601045b98b7f16f22c443948031024600cc01cc40515f500ce007864d06ad00c629f800f0c9a17dc52c86970b1500be8af8ab480571aa4195401b8a7e003c3268c090b86162a007c01b1042003c64f8789087e205a007c01b10420074007853f0cba205c40d8297177a2d1c7c7924f00a60f5c02d400f8036208401586f320c200bc007866320261e9c74f400f801e004c0088fbd125a47f4628402f90423e2c745879505260a240c58e9e8057006c41086f320c200ac80990591f6100ae00d88210de6418401580311cda1e9c3bf802f0cc647e440c811f0512329c24e86e88063006c98c8d59108e50e2015c01d00a61bca00dc01d006609d40158053003600c470987890d620f04883881710aa00e47628e1d1fde34c403e853f1eda229419585f70b1a117c0e285ff0b921b44392807f16262ba45688ab7268e372a03fc07f010e02448538f4f22922424942917e81232bcc9a08ab4810f2bb49fa8dcb157501fe59c8b63227a2bf203ec01d005600c4358878900721b94019881710aa006c0298275012208040dd81b30e3a3274392843700fa2c0c5828b0916262ba403f8c7f0df101f60158039003a00c43c48ec500a600cc7099107010e120c35886e504ea024410081b3193a10dc0dd871d0e4a205c42a87a7003601f49ab8e1519fe03b48df860301b903b670a859b197901f60158039003a00c43c48ec500a600cc7099107010e120c35886e504ea024410081b3193a12643f08303086e06ec38e8fe50e4a0b9c5d990f50bca205c42a83e102e63fbc3d3801b076e057c0548cff00fa03b48eb91bf22be03741aa8a01157503b62aa822c8123007401580310f1200e476280530066384c8838087090609d440b885507c21ac437283c10f4e006c9a681fb1ab201c48a591e31afe346c99589030e3a1c9467f807d0f9e503a03ec93113264ac46f74039805600cc00e80310f12205c42a86b11c261e9c00d805304ea3fbc01c853f0bee02443724039803a00ac0298275006600c47098789102e215400d87a707c23fbc88383c10d6201f43728091119a17dc95384bd0f82151c0fd81bb03661c74392876b049a017c13891d300a61c046ac80ed02ea00e48df834d242503b65848b1315d22b445858a9b156e0c1c71d403982ea00e47b7830301da264c8fd8b8c81db23ac6f7834d1a69024668d93a312061c7203ec01d005600cc018878900a6))) (q (ReplayFast.packedGroup 6 0xda2232c5bb0a6e1194054856b0bfe473425fc4bf133107de2dd853703ee15ac2b684e708c2005c2118a5101d212de0bf858a83ef16ec29b81f70c7643b45f58097226e033c211806108c107de62788210b761f8419e830301ce136c0fb8b8316c62a445728acb1626064c1e684b707e107de27088eb132623bc4a480e70b761f84181833d189e208426d81f713ea28c45388b1516ca2dbc5948a93159a2b9c1c485b10326392c28c86830cfe0f2c1e485150c12228439e8cec83ef313c41085bb0fc20cf41018d711882133c27a87cd1796361c4e18a3f14f22b6c39d8609112e07da270c0e70b761f84181833d0152129426780e70b761f84181833d015212946b884b705b1136e054890b11d612946b880a9121623ac25282d9096e133e3e68ad0896f0e248c644a5962a2b3466d8b8288cb12dc48587cd11d62acc5688ee5159d039e2dd853705b6313c410884910c2217c3f093ff182e039c23284a50bfe18ac30c87f909c21efc35886b30d6a32942b691af232e2fac240863b0cde38bc26784da89c316ec29b87c309c2023c337817f0b1e11fc230856d013644da270c5bb0a6e43b45f5847f0142118489b44dd8f9a2b6226dcb7d162a2d945948a93159a2b9c57f81930b62147c9da89b6894b11949ff8c4f109216ec3f0885f01ce012c60b886105b614dc8358dc71f0610bc25283d908461204230806100c6033c668809b0cde01dc16289df0445133e25389a7097f223425bc7cd0895129e90087cd15c22b44567876f198d0f6629b858f0b1605fc1ec44a5842a11b42308ca512e911b60308063019e00540f94465a7fe313c42485bb0fc2217c073804b182e218416d853708ca1aa422e8457094a371c2368beb0b1e142425381e703ba01940618e7e894f115c3548537271a1b4c77e8c5f0ebe10bc06189c90cde39fc87d8077058912966f287f527b511b68d78f4d03ba20dc0fd8077271a1e5c37a4465989e41ac6f287f527c511361b98f0b136d112e56d8ab314f22b445248ace887f17fc8354439960e0f3456c4431a33e0192217cf7d0c323d521eccf4d01d215ac00b862b08c10b6e42e8c4e81cf414c5fd85b9012e039c7be866f1d3a143410c812883a7074c151420b9aca35120e9c1d3008a2dbc475891d06820cfc5588b1515ce074402b837107122e0c10587ff198620045be8de51f3a1d445bb420b91d62dbc1a08ab1067e2c540e88ae700ae0e245c1830305b602a41b88485194601142e888d7123a217442f8b7d16ca3e74154851f16ee082c0fa86b126ba1b9c1ec84370ada42d429d848287b311a42428ca3008a2dbc4c7891d1dfe1234392859d10062d2c31590b508fe11820e9d0bf008b0a8c242801d16762dbc4988431008a074c5b2842f03a20f62217c93116de2cec242801d086201140e98b65123a2fb465183d995620f162a9854f016a180c549922b1705074e022848505aa0f1458a869d26924ee2022c431090a00745b7891d16fa34fc0228b6507b22e0c39986be808b247459d898f0a3e12545f6891d03a2074c57386bf11d624c453889f50e4a1ccc5c1854f0bfe3bdc401889106e221e402243d9923a2cec5b7909b16ee217c1d68b15085e0f64219c5d70fb510c6242891d087210c469f8433170510c659d85ab1526168c5b284850b3216545b788eb10be10c477c842f162910e659d85ab1526168c5b283c526922c52219c595090a00745b78b7d0e663bfc1188ab08863217c77c901115ce2c546808ab0885f01045c0837306c51016400875113b90f161e2848516762dbc1f5891d07b250f455881d119462fb21ecc8eb272d0f161c483731706378c57f43bb8ec60e8e221806487370b44253437b83a21bc43998fc086ef23ac7d38b3a86c705d457f434d89c61ef47b1432ba8062c742d58a8683f31ffc3fe83a313b9065ea2284c6823b11d422884a8821f019462f8dfa8027004c2ec85c70de503be3df87c10869028e05e810e8027065c07780a3145a0674023833b023a032c040837d002630920cbc0a3008e0cec08e80bd145a0674077819708ea00fa077c0ef008e11e4256852100ca079415c8bf8832f076c0fc8010820b19ac0078670820313ac31840ef8676031c0d18e3881c30d5c2a840a381460cec02380b306fa03846828479065612b425580cb017a46bc28084510852266c07740e18676011c05980a301c205f40ce80711c7211d406384ad0956138410292d300c9028e19d80470bb202cc0518079069a065c10240a3808e0cec1be8363020204142e385cf0baa17646828479014608141bb82fb04261b9c3df915a86ef08141be8d0508f20ddc0778017059a31c4232841b0952149443840a3808e028c1bd437d83fa0acc113419781c201c443f8475032e15141ae434d82020cec02380b3020a0bec1a68d0501c205f4038887f082211d410986e686f711e429084a8814704041bb833b008e02cc2e785d9089a139c01d80a3013e0ee42fd835c86ef459422c8c1c86c7003c2ec835d80822d521abccfb16ad0d3603d80770566089c08f841086570cec0238e39095a12ac0d184e105d708141bb806484eb033413a85cd08b631ac72881e306b909d6066805f165209d4549832b162a0bac1a38ae7061e0d5c17c93cf03c62ac402183630bfe37947a390b702a22d941a685b103260d7472884570d9a) (q (ReplayFast.packedGroup 6 0x171427d85950b322bac4a88af48b3714fc38945999a3e087c6008349029618343f086870e760e943ee8821073a26cc2e284fb0b2a31944c989310a522a244a88a7e8a530d2468f873b0fba20843068c65133222344c9893118021a1c10f814b0fc20e944d985c509f616546868add12a22b4a27dc64d16710e76343821f1a3e052c084883518020d2430687e10e760e943ee882109f64d5c1ce863f0a5113ee27d814b0fc21cec68f8687021220d460083490c1a087c1d287dd10422d2c5828aef150629741878ad689f730041a4814b0c1a1f843438d1f0e76042410f83a50c7e4e421d2c7dd10422d945b192a1132613ec49889b30b8a0d3a10fc1090e761f744108d1f0d0e1f84306814b06920b240298ea3136617142cd85df16ae1fa44c9891d12622cb458d8b4f150a366422280a922121b12084c3491a3e1cec3ee88210fc21654306814b1802087c0848b2f16062ce459589b31502064c33f8943189a31942cc859b15d9042610f83491a3e1f7441087e10b2a18340a58c010f2a04245ad8cad074a1d5c95043a582961cec2aa410998020d240a5860d0fc21a1c68f87dd10421cec10f87950b2a042458a8b4b13662a4c0c9867f128631346328362821330041a4814b0c1a1f8468f87dd10421cec10f87950b2a1e6c60c89311286264c33e8d2b0a221c941d292a923023bec358877708fe12042bd87b50dca437408443a598020d240a5860d0fc21a1c68f87dd10421cec10f87951262264c3f683710b2a0b2402982f5074a177c2cdcefb0d6215ec7f543a59262264c60c89431682166c9608669018e02f45a183a50ef51e6e6008349029618343f08d1f0fba208439d821f0f2a16543cd8b410fde0b24029854f01c211140548b1905ea4d5c1b88d670b351fbe9548997129214a49ab859a8f3730041a4814b0c1a1f8468f87dd10421cec10f87950b2a26cc2e2854f0f36014c58d8445169d1e6e3cd8445160229fc9ce8d968f372c2c544939d22b91e562ca8b6316262db45a489b30b8a2a4459381930cfe1e4677989448ef73bec3bb8e8516e23a0a10fc687043d1cee34385cf0fc11c5e6508711288a494a388c6b51296236c03a90c28cbb2cf4308c7cb16b118360a583491802197419b887b279a305c68f88210e224ffc2dd83570e0e14fc02991bf0c22183495b87139df611fc01f460d933222343e6860d16c918460a5865d066e347c60b87110b761c1c9e686108e2319749e68df48e131ef42a28547066207ec7644707a4262b92335c53905921f0c83c92671f0635ba32ec65d0cd6214462786dc8df32f3c46783df09fe041236ec00f0af119ae3358df48db714e486b902300e244fc85246638d66198a335c5ff0cba19ac4fe89071b8e14dc06291331cfd1b363e68b588ce71f345b2466b8b9e1972331c423203119863e78b3c8cbb052c2e185ff001e214469d83568c73003c5a645c386c2437c28c436186c2146626e8b5886c3170c600814b1bea26cc0298639251e0d84990403f9df61ac47328d7f007d0d868ab8519162a2b9c1b08a928a33133c8ab8e5d0f9a1462326cb0315022cec9fa8a5d15d918e660080530c0a170c0a59157069237d44d991bf251e180c3068b0312120de462687c90d621ddc7a746118f9a2e0a306c603266e2a022e1c14b263d0d3e597834f0656153a2cccb311b562cca2aac053169914a67668b49168222645958b190eae4aa21ced157003a2c5457f87d318fe31920a5cbf510d221ec0a580190d6637d4434877f0dca080414985970d16207218bcad1211a2b920a5c34910d221ec6008bf50fb6174c18b814b0b320e721f0c36d06ce05e481e439d8dc61ba435a820121720a1c13787b2862f120c886807b0aa9052e43487db0b96174c2ca887b17ea4d7c1a48c011df6170c80c87bd0f7e0c5c1f080530c1a18443c0878302964534681817d00e214a4053414ba67e052c17c839d20d21eac0bd86728c231ba4100828705260a3471292028c1b1dfc6d382010dd10f864348c0109c21dfc5e788190dd2196414983e08b872fd435a85c30dc5181678e8e77233118067478ae48a5302a42ef85288bcb39d45c145df969e2d5c3968b508bab394c59e4529969e2cb45518dbf16350e7617c914f073a14a4a0545998efe13865fa8df486931384762877f06921aa400c81e31e021ea46fa8587989e31145f044e189c21aa41a481e30daa0b2c9de8bdf003230043ed849917c2313c88684830aab1e0446744e18692078c78086a917c60b2c8b388510f5237d445280cd1b8d0d261a484e108fe1552270c6a91d8a13842c345558aaa16622e7c5bb1be916661a486a9180221ec3ed89fd0b0e11d423e85990b963b7c2cb85c3119d166e5418b3f1a962c122ccc6a9069221ec4fe859b0b31170e3bf8df48b370d2443d858708ea274c3ed89fd0bb61aa410086e10526165c345881d1be915e659e849d8f9e2b621a4c6a906620b349de83490af21f6c2c3859b0b9a174c24e459ba21a120c2cb820126b912763548331059a4ef42bc85870fb6274c1a485db093a165c1008599a1a237d22cbd0dd194d161e35490171d8915e61a4855590a237d21a4c6a906920cc2290c3790fdd146656d8ad115ce2b9453c8a5d159d143e32a85c10b19142e5b284fb8f962cfa270c87b0f523f3a26dc355236640b21dfcfd3077e) (ReplayFast.packedGroup 6 0xe8416481b500a612ec424886100ea4cfc1b6928918fa444c00c86af03c606ec1f38be1178605f446f8548862b0b2411c89050976212418a81e30d96098603887c30a8237d20dac239120a12ec1d081b518be1d74066818b062a1f643678570836b098411c89050976217416483a10aaa06d42ae85a90bc601943b280cd048a40122f1c07509d2139442188f30e7516a625d890510ba16a43b284e920d615a43de853b1d9116a65ce874f019a43322aec2c907420a340dd8e2b200a03345ce41b58976217443089af00ea0b241d087d90b9a0bcc0c5804b036a32143a78249051a089a2aac4bb04c208e4482884910c2217c16483a121120db40bc855505ea062c82784df09d214e42f9906b1cd20f9a2aac2c906da05e43ec83e10b52178c2b4856b09d218ca130c239120a12ec424886105920e8402f826521120db447a81370a720f9c46d87c2847312ec424807505920e843fa8907206e15546f2826104720be4038855d06a515561fe81b504c201c440685550d5a427c368480d80e20344032900509ce38c225dc3a11002203425d800f120f186401a480d87421ffc40084eb116e0b2400a85551bd201947e880992129155602f815b200912ee1d087ff100213ac45b82c9206e09946f2806507fa056c0da900480eb0b241d0833920ce0bcc17a8053018e02f447a826100ca01d43ff84eb100101d616483a106720bd405e82f320ce014c06388f5036a01c413080651042217c4308849122a245c751807300ee09245ce84bb0d6e1c6c3b680750872203203ac3a10672419c42f8555134224c416483a106720bd4063906700a602f447a82f3036a0984430884900e601dc1248b9d120a17fc42f89170152241a039c2c9027a4a241f38c7c80e301d4039807110e1245e164833905ea02f4063906700a6172448b807500e219bc9144917859215043e18a410d6e039409e911291eb0b241d088f4922b212419c83a120ce05d2483cb2d1e2e2cf247ad0db211123ce16483a1066e22548cf82f503160314066874f1fa204f403b817904924222471c5bb08f616e4460ce9d27f922de16483a10ffe20046038c5f0ebe05448b381e3222522ce56f909b15b9228e42a8c6d199a0fc682e83f09143250478c8f029133064c2d88684912f0ec43ff48939c3e2cc2448c731071e1faa202c7490d563d7a0fcc40503f1097e12f822290ef2e744014405975e1012438c3f120a9216e2e68db087e3003c6e443cd866e042212bcf37079a0fc41fa82572762147c3418e550d09215e2c5858f0cbe196c3978d0517d24a22426c56d09ce371a214c5bf1145109e23d8c25085200642138e5f0dce2e4c14a8f9290974ff428084ac90832cec3018b828077039407185ad007516262c4817f1c2d20d6594854b0cea471401a8b1a903b37ac080480b888a1bdc2d3851f1352426a25bc2cb17d244ac25b47f38a3e1bc47b58f031246263c446897121ca202c12a47b595b21ed436647ef965a2d341558b568f6b0cdc3ee8d4f163604245a987e10b8216ec2ca882110922cb45ab83571a151ebe23d8d511336140494b479ba0163a623cac6a91d8a1dee7a486e68eaf1efc823914f0c660db4944870f225d1cee02484ae8e2721b42e9939a8df314ec22b856f20d21b5a340c33f217d19ae52b800f14e1183631f859b95ce16660078ad88a2314dc6e3856d08ba18d21d2cfc118750e76762847f1f221aa445281b3042a3a6a1b0c5cb1f3d00fe0a5803f06c218e45b24361807e0e7431d87a72722166c1ce863b007e1f940848337060618341a48c0106c22c545b78ab1169614dc0c989fd0b7616e46be8beb1652328c23480d70b62010c07d88b71176313448f8c651b56124457f8b77086e1ac47e4856c873b00fc3f2810920e60cdc306834918020e742cd859906c22c545b78b4b0a6e064c2888943189a31946d58aff074a2dda288c67f0d0216c42888d51165116661ce859b0c1a0d24600800f10a2166459e8b4f051e19366d58b508b33377c2ca800f132e252433f8193160d0e7601f810906720e742cc459b82120ce401f85999526003c542439d807e30041ce8b150a53003c583439d8b3e15cc01f8109066e18340a58c01032619fc4a18c4d18ca1f3c5738acf10a21dfc6d386f91031087e00785de807f201c6fa839d02120cdc3f2880706c2087c2e687db20e60ce4181814b180214dc6a885b908f62fec82985250f5e1ba40bf9147023e19bc4d8803e873b052c981421f8692042419b87e5100e0d8410f839d09b913ee29b8df4874b1ac47f5439d8f9a14e47f586b3059244cc4d5866b018a38b4920421f82120cdc3f2880706c20ce4181814b1802087c29c9303007f00fc1ce8e6e807f18341a48c010fd246043928efb0d621ddc847803e873b26644468e7b100e181452a84ce843f04246008339060618340a59303150a2c1c52e8af08213052c60086871a3e042410f839d1d462d5c4d98a85160e14a4578439d98020d240a5860d0fc21a1c68f873b043e0e943ee8821073a26cc2cd84fb0bca2c545c18a9315fe14844cc888d1a1a2b9a27dcd1f231a347c10f839d0b36300430686870fba208439d834902961f841d289b30b8a13ec2ca9181132624c42cc8b0b12a22c022ccc3491a3e1cec600860d0fba208410f839d0b3646044c989310d0e052c3f083a51366)))) (q (q (ReplayFast.packedGroup 6 0xba403880d10eda017c3b58c1d08a210dc025822905362cb42ab8933126225cc4c9891524c21e8c58d851f1699031e6238855088e1ac40518037006a478c6bf87c300e2089426188cb09d6445c0c540bd80261ac401b832f0752081483483951fca137c05e91d10f86151c80e91e2817b311c42a801b9bea1ed45a740138026311c9ff88551be9004e05e839504e20dc401b80130146031c7f280ef0df61c944c087eb132624740208b6b00361afa077c6b1105603bc3c48baa81df240c7f6878910421cd465a8f8b21ee195c1208246817b0cbc08b80bd01de01c416590e281df03bc08b842d02160ba45d9410b81de11fc08586b10dca03bc215801903fa04841648e8082430cbc17940ef8d6203bc3c586e281df1ac43718117006e004c05180c71fca4f5c38587890f1a21c4358832f02420bcc3e080ef22d9048605e86b103b60ba4130411b87aa0d9a08bc6b1022e067408d86e30f161e34438411b822e067419780a3018e3f9481c931725aa046c03d878b08fa142482880711c8640141ae411b888e21c208bc32f0146031c17584df05f63f9481c803700264f5c358811b0426087437286e7022e04843c485831be9046e19786ed065e104496a82f500e21ac416480ef1e0e44ac391810b8f1237d2063c06100be0ea4063843b0ed5028e19783ab0a5a028c198810b0e9e2e743a881a3018e046c17d92d505920b340388623109e1fd40af81770822434c0bc83e9027e130c1cf4177856608741128177022d188e20d8415056608744f2822486630eac19782bf10ca230c45e81572519042e198810a899344ac37192df252d028e3df86b30d6a028c638410b8a5a042c13781e909921d92085c3ab065e0bec0638c8909d6019415c82290216106a2eec6e526ba1e5a296c4310de614b419883ab006e0cbc64484eb222e0bec17a92d505d61efc89581570dce084c20d452d86620eac19782cd18e20bcc060826f00ca13262758c88886b1f0416590b2881b151c2a280708663213c2188a4c844b1ac44388e631fe908863df82cb059a47ba01bc32f006e089427484df09ca13ac206822107560bcc7f181db00e21acc29d8927086a012c23e912b06fa21c419885dd08632184623433190ce06846da8414844300dc11284e909d6103460e832f066207ec0ed86b5038608843b0870d0dc9088615f8220881b031429e856e877b0cbc2068c46866301c401b86b30a761f0a112c32f1d2208142184037865e1efc16582cd066200dc26483bd08ae13a43b482eb01960ba411243bd899200dc16682cb0f7e0cc43e0832f183a1d8415f83bd09be13ac493856f01960ba4a1243bd899200dc60e8761057e1da416682cb0f7e0cc43e0832f040a0bac03280cb0a5a012c23a89270dc6398c3d483bc899300dc16682cb0f7e0cc43e0832f18aa30cc48b8c1d1bd6188c3b282eb04de032c26446238f821efc26f84eb124e188a264c765057208a4110804b03fa11d449386e3288a1e5c00784c8922f0cbc22b84e91bd61d94175826f01960892311c2cd05961f043df8c9b191210d4433912b0bb90ef620d8173077906663f48b56806f00dc17482cb0f82033406580c50d620cbc19882250332019415c8229009611d4493844f8e161b8a112c4e9089e01940258c3c83331ac47fe87c109be414421a89270dc2012c11240378d6206647fe803720f6062a0ccc7c10a7a14ec8d581db0661062e197903922ca456c3b5877720a100de19790390d621d245ce80370e9e379463882fb25aa062c3e082cd1936188c2b7844f0846364c373878b04262fbc0cc815f02f2104248ac7e91705241600e87d291eb04b42fd4417940a088a1cbc39707aa105a479c1d1060e35244ce8ef0905b152c3f28b6510821f4c49b893111e2264c6b98821105a0dfc16a8d8f18ba3dda406c5d717e51d5e3c1878110e11cee4be8d9c82a33184260865b0a7e17cc0a8878b0d6238f450692c5173a4c5a387c6b11f5d1a6e0078b3c8cbb003c5a94629969e1bc455146118cca199c23d85f583e221c2016cf830be6232c082802d09d23fe22f1d18f0bea17ea2dac1b3040116ce48187228b53199c2d9455da16e4a6a2aac6fd11b2247c68c8e3709211526508845b180a41cc257869b1ec615c43de8d8080ab1b4c36882150ac2139c02a44bb8d561d243fe86d10743139c4eb43159f4e21e45684265900218a46f44239a2022064286881a83730ccc61341b5888a29fa03ac1b5059208e42a187c30d5208e416481b50a861f0c0dd80150976217c03a83a103720c5499f80c106da0994358911284cb018c132863112090c560dd81b5002a12ec42f82c907424014031805f0c6226420dcc1b9036a150c0dd84bb1092218442f82c9074235742dd80e707ca32141f3836d00f6027c6d1423983762cf425d88490c2206ee0da8017002a12ec4248861006a14e44838bb71ade499c2da8efc837306d400a82c9074231bc04c91dd200906d625d885d109201d416483a1047224140da81bb03720bd4068933f1bd60db4387824500e2014c3e185410cb906e625d81bb036a014c11c890510ba2124430807505920e8419b81b905f2474c99f806100be37ac1b692890eae1c34122902a83730b241d0826f190a07bc844836d07c223d400c81b902f201846f583e70e4601ec26241bb862a08e4482875f0e92) (q (ReplayFast.packedGroup 6 0x3d1c5b288750a3e056c54985b11e0508de05480c926720b6205ec00b0d560b54368845d017a2e0c0cf86191efa16f47a840bd8d561b4c0e2800b15621f6c41084fb15fe152c05e8a9302b62c5418c8dcb0bfe15ac06480bf074502f657f837f0d561b4c0e2800b15621f6c41084fb063e0b5c6e588eb0bfe264c2b587eb017a017c6af83a2823721a44368b7d12022c5205ec6ab0da61b4416a81ed017a046c0cf400b8fb6208427d8aff0d56152c573825f0da21b4c22e8457038a079c0ee806500e2030c2b585ff0c5a2e0c6e5800b046d097e57387db104213ec57f86bb0e021c949cc8fe517060dfc678899311d62d6430d856b0152032416c823786122a4a0f7c5cd1a2d067e35586d10da646a4501817986b2141c38e415196de1aac27d8f5711fa0b4403884570da23f945ac861b09863f6a0a6c1631dc102ee07d80fd012602ea09ed35d0dce3b24845942a82371c9400c80150abe15942ff811b027a018c02f844308c2033c5b7873316fa4654295819f0c9e1a8209ec5650abe1c9408d85ff027a2dbc3998b7d232a3a84465413d8aca157c392811b0cea135c00a85ff0a9629c44fa845d074618cc0a08c370c16193c39c919516f9046e33a84d70e4a1f942a58a7113ea2ddc2f287310886182c0a0813e817b1f9c2ff8b590e4a2d942af856501521f9409e86b902a2046c0a68159019202f454982d905fa24240208b810f8606dc57386d31a1a2dbc58a87331b622df20a8c7e5027a157c2b2830302a217ec0bc80c915260c8c3f08b8082f312f439280150abe15941d1806516de3c24399877716f905463f2813d0e4a00542af8565029a0e8c5b7873316fa46540bd8777102904f639285e506221174221863282371c9400a855f0aca0e8c5b7873316fa465446584bd00ca1ddc78440bd95fe097c188407382360b2403986b10f8614dc311825f048a4cfc09e82f480e7046c164807b04864a241b382970e5e01cc17c82f502f23d5c3e1815103de02f435b85bb00c608dc02984c482f31ef42a0853f0e3a1c8c26f84c482a301ec1648f570f86163c0f780bd0d6e1c6403184c5046d01ce164928904860d9c39783dd00ee02640a6933f00e614dc2dd8e6117d619247ab9022827b0d9c1b683e702f21cbc43886650f1e33343ec858d0b221ef4281872282370b2472683950666321417a836702360db41e98871013205340a8813c8c47150c2a080708beb205c40c8dd3030221c2176d04705da15ac273856c8563120404790ec82b71a0459d400b967617442ad85d104ea2b343ed88211ca2116c573815702b61aec58a8389060a361c4c9899911d623dc4468057181a2ac402681c70232035c0b18aff0c0a002c15843a38ad23ccc22e8fe5074625ea2c1c33f184d14b63cc8675162a45ac12a448d96b2152c5668a930b4e17fca14853f0f320cdc60b822d1652012c28f84b70bee451499f846908fe43e417b81c500562ca42a58b6f003a34fc4ea848c896f196c32f857f266617d2254c22d0bb5113e566854b0f3219d42278b29045a4d5c2e2847b00920a4442586e2889f2b344d985a30a3e12142a587990cea45ac58a804b15260cc44a28943128e235c4c78973089e0074497444f959a2c543cc86a9089e2ac47e7833703d21d7c11490dd0589113e15486fd1b421c94450422d845a2cec0738df4845b152c11680f7085b17146fa422d8a9610b44f78b6516b200d47b7822c885b0cdc6a79428870b1f6407b42eb85a242c2167c0530c5e01d455f8053169a10b4029862f059e212442e882105d601d42ff84a916b2113c4108b53150a02d4583831b0326169c50e89db0c8a2b6421c8f0d070e0e142a88937183222344a193b126a512a69ff84a887cf0db41b3817907cd12a602982cf0c5e21246fa42cf80a618bc167832f15b2014c330432f9aaa1462167c05315b210b419782eb00a618bc03a85ff0fba1f6c1a084b70bb614b42c184a91032206c7458793020a05ec31182cf174644ca311c62f0bda453435984750f821b9c75482190c624354298811d0b1337ac3ff44a987be0f744388793218a31a428484ff21fe3b1410c8cab0951160e3c48d9b088e1ac464f818105c114b6029916b089d12de02984350d99113e55f8b07169a338c542443598ee10441ef83dd10e1104663b8410885b014c596441190363a2c3338870865f18ec19783e9902e206c14b83df0f2621c2198c84706610cbe029832f16b10f565b28b1522d62df4198c51f11310cbe02984dc85d7014ca24862e85d3172c09f856b1e660ace061807084cf122c5db807084c3151461a425f848a4a2a10ec26700ee4cca109c53d0a7601c43de845b21d107660ec825f2349076e43881ff04821e3414c41a38d6a07fc74486e4833b1acc23f818b8b1619440bbc58f0b12162a09fcf47222904862b58bcd2085045e36986d103d6117403240cd819a18942b5409d8d52272470c809c82172a4c3b78a8a817b09bc0f740a3811e385a04ec4b70869006e35887890b663fb2009c0130d62028c01b832f017a225406380ef00363fac1648dd511560bd4137809d21321daa077c6b109be3b04227401b802602f444a80c7188e2154077874b003503be00980bd112a031c623882110da215422380a3006e0cbc0c580ef05e63efc137876a81df02a41ab87e10b2a111c39282cd1d02) (ReplayFast.packedGroup 6 0x23f417181b7171e0e6c7be819e884b1aac3a486d1271a4e1c8a080751eb90c8e35587490da24e3422b8455084a4e1c03a832285d7150400c80170b8a11cc2c5858f02fe3832167d027268e2ada10ecc45109208b2000c0e70d520004175821d00e245e40fd8bfc843b000414b80e720660b3c35493ff01d6150423f8e5f0ea21b9c93c821d02490a5e4248434843b1aa414b874908aa32fc9b584ec824b1d0c3cb807913f50006354944927fe40cc07380eb00021b9c76292791c9e188c3a8804b270e0df43a185931b8601c45f08125014207148828e050d9a0bf43ad93f50dc10006819800115b618e4339400181d6039c81993ff08f61aa423f8be1038a07a431f84810dca012c10e83030dc21d4c00092ed0f26352455a8ab307861eac00787cd26f51eae6a48abe8f2729e453b938514f51d4e075903322d6003c294884716a500063a9847b280623bc027800105fa24244a480eb0dc21e4c57c8a4314162bac5678a7b15e2064c007825715fd1e4e07586e10f262f64424866710360f040078abf05fa24247ac8a848f270bf4484860526f61f340aa46e196062aec8b08aed06e643c45e3463f88f6039c354847f17c207a40e291790c4601c424093ff20661b8410a87dd18661f842bf863f10921f0c17580a51a6e1b3417e8b2d0eb72a1455f941515b11d669bd8afe8d9b242436681548ea714a437547439072486a375c4cf162919a6166912b0e5518c635486b10dd504565898b031612455c08a444b84362c521ffc7ff1bc218c21ecc58b0b1e0f640bf83af9e9a15b2160cab3152e2b5453c89f715a50a563a98ad884732aec5818b2f153e2bb45408ea501ea292210dc7cb160903ae075885d058243843ee8295118620041d787db043617641a1421b90ba1f6c3ee80eb052a230c1608801075e4384832872504360ffc1a185d70b9208e45668b6f15fe2c548508b2887ff21743ee87db01d60a5446182c110020ebc87083c50b920d0a1e2c8071be90cbe53e8ab713ee2c0a053c0a700e108de2fd85f70a0a131c3598dc281d7217411b87db01d60b6e2e08df481d7217411b87db085a0a54461885d058220041d79065046e18143ed85950fba0c0c91590e106e2086c07582db0f9a2b4456d8acf10663c7a16dcacd16ca2cec00e9397183e0f120aac44b15cd03ae14a88c310ba0b0440083af20ca08dc1f1922b21c205540a78db90eb2086c85782db07fe19a43de853b0a7a01c40758183106e3da211bc85d0582419414a88c3100205541d78237065d0ffe2b789d9194a370a11bc2370f562f3a11bc2370d163732197cd550473217411c87ba85830a543ad8743043621746598de50f261eb41978d551032205c3da87dd07fe0a2408282c1059e08e2197cdf5052a1d6c5d8832e8fcf0d0c3ee4793852a1d6c5d88793065e37d23c9c2950e861d6c10d8cb310ba35543c987bb8f0e1dfc3dac8190302205a3c3c871020a1e1c5e747939c822f02285c50b1d621e4c3bd87cb157a30445414793a7a62b323bdca9b152a2a6453a8a9f078e20cc7b84753965a2afc5a78a85163623cc551462b95662b7454b8adb1e222b4c33d8ad48c4f0cdc17a44e395662b7450d8a96852b21743fe87ff02ba1f6c14a806504d21eec34a8e3f0b8a173431884a1801e37d214ac85d0fba057403193350c4e18ac271840928160b3c43d83b4843721743a982950fba1ff43ff815d04d2102403284e709c61b6410d940a87430e843fe42958ea621743dd87db0ffa1ffc34a933502ba38fc03284a104da1b62143c295050e1eca3a8c5c508f63db428681768e9f1714622847b10ea203c3f08591220a03941a1449785521e6455c86fd092d1ce642a827c8e632ae484d8aba8e5f3e2c63b83f0836b06d4540472b8ef61b8a356c6d30db21ab465888028e33222c1984145878623e447b8973121634e467e872b0289040640081010ffd16261d9858884973c141329069049518fe70e829684bf2af455f863f001e2b3211fc25f047d1bee0078abe8de721ec02585db10da0df2376c72f131644942fc437d8d520cdc0f48fcf045209ac376429d8fc21f742e08874818f0ccc2a680350d5226cc02582630c4607a47e78c1d06fa031c5f088a52282486c14e87968ddb07a44de465991824ff42c5859100f2418a280c5c51aa211ec7c8850127f9098e00c86af04c50d668d4944506b1195e35481e91f9e317c3fb925a8c672e8c336456590be092c2b283b318bd18c63fe8ed30ffd18b635781ec8b7b0b2c06ec2cd00e1002645b87491e0a301c004815d01b915963ff88010ebe2772060c0c100e100ce3af8032846f195c11b447d8d523b843ee83431e1e1e5474d847d2115157e35486230a82098c2e28f9108f61e4c9fe42558dfa095227dc339201d1016286810487bb108c3ca411d823a11d429885011d890f4e35587410da5054e0a983a3882a106c14482c2847f1aac3a48c070ffa057411f806486db0c8c355805321aa13147a88507059e280c38e43238d561c848d48a0321aa0b3c7a842978d624e1c9c6874900ea4354368880322820b3c7ae425f8e9e1ff45e484e7080908de32c887082b7120c8868c78817b00341fb400b89f607bc5948aff0d761c042a587db1042002c55880bd0e4a4e643a08fe50e9a2e0c5be8e5106fe33c437e8437132623ac4c782370ad6))) (q (ReplayFast.packedGroup 6 0x18ec73e85050d4e16042638063200a0dc460b8fcd04ff0d4c25389a1134e247444687cd04fe139657088b315a50d4e59d8b770d9a2df219ac237028e217c4108665029e151c19a85fb0be6029404f83530f850cbe11c91c50656497c2228a650ef61fcc19743538c7603ac067800f006a18146fa865b09ca0d4c6a7847b0522237c2e2821927f9139659d875916c90d4e30288b5264a129c4d089a3134a24744b9894918b6500c17185350dde3ba219ac665001e033c01a814f0a8e005c19a84c70a0a140c2fb809f0b2637d219ac4df11fd08de0a78547019e003c01a86a91afe1f0c05285fb0bee08dc77e936a828f19940a780170ffa051c35491b925ee317c3ee81970b5e0d0a0a3c7fd100209c40a785471bce199407580cf001e00d40a3937f0eca21ec46584e909ca0d4c622833486a703ac067800f029e005c3328035028e088443d85470ffa2004138937f231e35fc4b683030bf6048c6f3863b0e4a0dc41a991c71be90d4e639916b1c660d4c5be8b2316d230c466e4353a2d638cc1a98b770d9b2d945498b2916de202c558435386a6129c618899f134e18c462d88a9111a37dc5308a788ccb033c0078c99192a218462e8801191201246158bc909ca37d48e38d5105824c9a1a9caf715da29ec5798af915ea2a644058aea85831f341604335a4e23e6433842c185822b720a7c0eb019e1b24332800f006a053c64c8c951bd61b320a7c0cf0d921994007803506a6053c62f91d1066a200c36987c312d637820a7c6c90cca003c0a7808f1f6e17ca0a7c0eb019e19941a9814f00321b242d7804900c21c4429884a11c0a35440db8be08e23471c42f8f991e59053e364807123c617ec46585f3029e028c0478f2908fe1c422d7c0eb019e003c00085af23c617ec46585f3029e023c794871190be04122d7c0190b5e077441b81fb1c9e43a4372849b0f2e1b6e86e822286a703ac332800f06a637ac401814f1f6e17ea366d1d10ff51b2635986b500e10d4e33280cf001e00d48e886c900e215141a946c98cca033c007803523a21ad43fd46a3866e2e12332c0eb001e033c16884b900e21ad43328803006a32546f082210ff51996075800f09be0b461688ca10e22065a178c47f1cbd0b46283879725d601dc46d8e62819f033c30c906b094109260ac826d05e20ed2067c0cf0c3246741888f7d1b8e173412486190a72033c8ce8f7d0b9a3e0c2f98dc110be371c465810510c2003c31d83110fb2048c21b854b01d6023c3648ca510060dc46f0831d038a0b441b2d20116ed0b4600782d127223242168c4a7133e22a491282d115f237dc57042d19342247439386c48437371c10d42498c3214e422b845d0d523b2419a87c3037a04bc64d41bb8a724a52067c36510be06ec30c853901d6003c36685bb0ba2199481286a31d7639a47f986711c120b4406790490db6017c1b5940d04910b4630c801505a11b6e067904925c919961b286cd0b9a16ec42f86190a7203ac0078311026204e409b86651f0617cc7348105243614246b18e5f00e11b3630c85390ad20c4409b836510be04e40078d63227e1b6c3598423014519ce3e68a968ccb117462f90d885a314e4007813905a22edc7f98e690ce238248a64365801e241c02991751002174486a8365219d0f7e1ef88708c5f1bf4154872714da3e722c3c53f0a33212428c4473815233d2237c7cd15a62b849188ae488832df45c18b2916de168c685437b864614fc56c818f0f9a14fc5ac85c918950966424828e84af27cc1bd8992831f14fc3328b4d025614fc5ac853f0a6e2cb429f85370b0e2afca0182570cca2d4c5428b1b105e063c2ff835710c23aac40087fd16a230ac3b7875d08e5063e29f8b1b16a615cc0c78aa3067a15ea0c7c82f0a3e3bb460c89430d0a063c33e86430c8a24cc48f897314ae28744ed86fd1e06110412c891908dd096602888830eea09622bdc6231c9e150e2bd87e084af14fc55f85870cca04ac8b585370a7e19cca0182e316b2150c5a78b2d22d611145a989db143a295c5838a850636064c05a8553126e3064446894304ae2b622a1c53f0a6e19cc31780010a8518be596862f16ad150e29b85410f7a2f842a185410f7a4bfc373857b110919ce33283228b0f199429b853f0b0e2d3459680eb16ae2afc317cb07217a2a122c3c62f10d615043de85871b6215ec2a194468c5f14dca09862e836b500c776854f036a2a22332cc430b821f841a185370fb604ac1c2853f09b918be29f82948b0b24244184533838a43ca276c4cb14fa4ecc53b44cb89960c7c18d8a9a89972adc1928a9488e74dcc5a744638cca377222acb7b16262a445b18331164d0b165898a9115ca2b2c5b18b3925e62bf2095c12b08aa14dc29f85430a821ef41a182950fc22f842bd9446825711cc20888530a6e14fc424862f06ae21447dd85331042115402585410c461f043de91791c9e07ec0ec84630af6161437287e11d0e384c3b68bd906060b142658761044613b40e28a0500ca18fc095836e8c7f1b849be863f16f62dd45348b628c7f45248e444738c461ef423988111b1a11cc408863f08aa221231fc7bd0af61b8a239c45508e61f9a31cc147103a0ffa239c623146e393a22ac8550e5d10d6563873115850c8e29f8b4c85c720d458b419f8e920004819938d064610942dd85370fc2) (q (ReplayFast.packedGroup 6 0x2ddc5b78b831a7e146c69041f1a85e07cc0318e3e819f033c0cb802e83bf0b3c53c8ab306362b420cbc5bb0941051e56d860d15ad033e0178c0d002a003c60b87e10fb60cf40a38197019e21d41b0930f0c1e4a42067c7830f02033a0cbc02f03be065a0f2cb15159a17945ca41df805e051c29c87510941051e01787e1067a00543ed8539001e077c0a381e5019e00d4250418387c6060a0f2c4790dd2086425685230a4a21d2067c6c910e2033c250414783be00bc3ed88210fc20cf41818c17181a14e400a800f00f607f40f881290dca1efc36481e5251e21d473482b507f60f8c0a382990936105a0f2c53906c24c3c3078ebb05fd077e01781978942305c606800f03ee19243078f60828f15a42b685ff01523aec1df91cf13262664475888d094a48948c8917f0e5a136a092cdf5024714fc2e480e513c100be0178097a7fe128201ac751133500be04b9413001e00d401784a1012e00545fa9157267a461c25f92b68217174c5f940d18dca085c3dc4097801e025c6fa40a5888a16ac66b409781a2029404b8547005e03a42e0864901e63a5c6d440e9802a25f4007803510ea0a6c99e9325230e311495b8993132a24744b98c5b05c6147c377879f1faa3cbc08590bd1e25034619e8c5d10da02940078df51a9e003c00a9250819f197c2a3801700f2179a052c00f002a208462e87d4812f003c04b84a100321b2489582f124f2049437340978d92003c038883703f6393c372879700ee025c05280b388f637d2052c015001e37b441b81fb0dca1e5c145876d005e00d476d804b2416089c1118303067a0714370863f05364c941dc91e6812f12842e080e901e500be00783cd182e0cdc01786c9014a025c0478031252e176c24f8475016601c204bc02f012e003c09185f9222e033c2a285fc812f0f3400782d1012e018406880ce824700bc1e6800f267e033c04b800f005e4cfc0678545003202943648c17079a005467289270992176a067c3cd04421a8c03840a5866e305c43d83cd0d1a174c34b85c100961c2405980710be6025e00784b905a100be19b8c1710f6003c01a80150a8e0b34017868d0d2e21b446285f6805f005400783cd10f6208419b8df51a9e494200ac0cf002a2ec404b80a504720ec401781e5066e21f417d82cd222d00be0078df5014a08e401787bf013f0b2c334402f8246033c00a8bb1014a08e41d88147226600bc03d84810402501428386e8805f03ac0678e050d921acc091802f002a2ec405282390762051c309800f03be025c01a80d51a6e027c04c90950fb225b2091c02f019e005405281df012e184c2ff80eb001e00d431d835322d6129c4d089a5123a252462d94030a6a19fc0918b0f03262a32052c097002a1874309861f176203ac067800f006a1aa43af86d1088608dc8f180490f86029404782eb252e14042118cb0814b478c00780a508464b8c94b40a5a3c6065c03880a50bf90bae734921b205508e60ef8097002a184c2ff80cf04720bac075800f006a0a6c8b5823116762c545b28a93045a2ca4566801d0b2a19e2175c1df002a184c04b800f01d645ac0678035264a0a6c30e832f15ee2bb41dc82eb22e10cbe19781df002a184c04b800f01d645ac0678035264a0a6c30e85ff0c0a0cd4175836507722c5c6458a81165e13544a6889887731dbc8e29373213626749fb436596ba2a2c5998f7115890cd63e5932a85d714fc1758f6d08f61714655865b265d0cbe0ef84ce853745ac5878b7d26522be211cc1df002a184c04b800f01d645ac0678035264a17fc276850b005e0d4c11c832f2491077e04b80150c3a184c5d880eb019e003c64c8c9510c230ac1358c5d03be0ccc6fa8c4505820d4a0efc41b082605cc82041478f8215142a383fd03be01c204bc097001e051a13fd3ff1be908de35493dc828f4c8c6fa4097802a184c04b800f019e00d40758303067e0d0419c916b0c0a37d42e487db0ff21fd40a38b77162a2df457f8ab1159a048c15483730a661ab20a3c7cd15c22b7c5678adb15662b4c54b8ad10ede477c6c88254802b00540a3814f90be10ca0a3c015012e033c0078035094214fc9ff81470d5227244d991ed17c206dc74d4147801e033c00a84a122a603ac9ff8097028e4de4091c123029e38ca091cc7322d625fc4b793110e4e048c0eacb1516ca2ac47618b28829f45ac7bc81238f9a048a0a3c00f06c9048e56e8ad515c22b6c9068ad2812f003c9a68df5005f03ac067853f1eda0a440174015801e0cd400a8337012e353c6fa409781d6033c19a8015182e0cdc04b8665001e00d40a7814710be08dc00b82210c0a151c6bf82d51042012c2ed86eb096e17cc2fb85930962048c04c84690dbe189c1138371053607545be8af916be2a3457081931bee284c1f941d58c0a03ac0ea8b3b16ca123422741d584fe224c7ea81d484ff4c4492f827f12160fbc1f9830f03262b6a13fc91d131e316c6839408802b025c06780eb029e19940a3885f046e0cd400780170442151c6bf8821002a00d42c087d91442463c99f85f70c76141426384df10060dc41dc827e8b03003c06780eb013e0ee61488df4813f0d4c9308353281237d43e6858d15ba2b4454b8a7915b618ec7b54097819e03ac0a78665028e217c11b8335001e005c11085471042005401a809f012e17ec2fb83b919d6) (ReplayFast.packedGroup 6 0x179c2c7858b01ca038c05145e78f7a2e1c311403b88fe120401d427d90b21dfc13e42878efe3c0442c86f5050e16d22f1c70f0072240a2e1c725100916be2e28c4508f621b432c80490b4b0cf43f045939a9e140419e80488b230cfc5ff435b838a0d6a2c1c39d0dc916062e58bf288f30cc42a2894688cb173422d84ab095e11e423245778b96300a2b8d2210fd1158e05482e3038a31aa177c5cb05de07ac3678f470ae10fd6369811703d6078c0ca41878796061c1fa455d833e04f22adc6fd1b41154e29f80348a8f16f43e14545864a010c35488d90aaa3b544804531841e12440fa89e8815b154c05680f889fb11ec29f86490b15119622d90c10a62320c36c80630c590d3625784ab09fa4304298834d19050ed660a90ec84d316ec9ff8c172826077c5fa8464849317642c140478ba20fcc1a0801506ca18644218f7d23c209241da8269271a08a40238f828a7b2bc40079320839f1bbc39b81cf0d8d109e2e28c17009231146a8847b0956196421386910a6e35a21ccc39903c60312214c65501ca10a229ac6451b0914ce2228fdc8a4b1acc35a91ae8a473f9408b44d589aa019228dccf1114e4962285c0710add137e01b8fce89ab110c05f44cf922616ec08244c992020cc455244c78b3a292a01ec83d007913060ef914881c3152c07044bf8a7e215a25cc82f0fe5089600c8224850b1df414244b7907e3fea258c00f253d0ba606282e882770c6409d444d860a1132256c0190cc50cae1958734832b03140ca43fb8f120fea24fc7c10bc5004e1e680128937003c118442f8a7210ba246c53f0e1111de2cf89e6826704cc2f64255908e0952165c623232d04b6165812c87e714e41f9419d8a820672229c3cd0b8510ce3c48d3c882f14ec79943cf9e420052062c53b079d01c60628070826704cc03840bf817e01c209cc13900e102860508070879f14f40384099813201c21cfc4770b8e1642196cb5316ae20945ac432b9042317474f42d3801a45fa15bc151001507be10981ee8513005c5ac4169a8060cac59740d3957e2d5c56c8b0702d2034a12fc85518da205c40d878f07b621c2120cdfd0aed085e5b18b1303262a420e1c0c90ba204620cac62505d1050672e8a7d15360c4c568412f8ac62baa096c1e3038503b635087d90d49037616486ab048a078c7078a3b07cd025e20d82890829005e3a68417002e025c25040c390822d9204bc53f0d56025c261925d08fe4874903839e812f1aac702866d01b9005e02d86ab012e14e43a68417002e42dc04d800f1fca3d8c3e1819501da0b4c09780c324aa15ac2d281410ce1025e00787490e82026c6f684170e4a010404b812d16fe2bec5648b37151e0dfc05a902d06122b8a096c097001e1d243a0809b082e1c940968ded251e082c3e682170269082e57f8b3b15262ac4566831f1a2904b63928749082e026c00787411bda025c355874d032a3f942238871025a080c10585db0a7e197c92e85f717c217fc0e2928f0fd2264c475824104be2cec54994151599097e3f48217932624c410b4241959e2acc53c8ad506fe507210bc7cd281d082e3a08749001e026c10185c50941080e3f082170fb5025e00787490e82026c0928097263d0496007805b1e1e03669e88874812f025c020800f0e921d0404d8ded082e1c940928b7f16f22e0457d8ac9166e2ab459286030dfa168c06c4125812e105c3a686ab024a06545e8887119aa43741cf81db09863a6a0cac4c10f1616cc9ae4125801e049206cc51f175a20247b940978082003c3a4874101361c94105809717062dfc9ff80d882833f9409688f50bee1c2c3298ec4812f1d2410180f1001e1d0404d8ded082e3f940a087250d564a0c4c98997126223ac4a4809714622df45c08aff16ca210459d823127fe28cc9a6859516961f4c43a8b291e6210dc1f5851f1a8a1b540ca86850c8218f40e288c71192226c5f8816711f60cb409383cf1741025e04b8a3c8417003c6f68ac7159a2b2c5648ac115764ffc9a68fb30c062af412f820b1571066e097807082bf07748d3409b801e004452640178a72130c22b855c80231d3489284171fca1d243558011002e151c09785f706a219243278d7f1ed21f0c7cc809b10da1a4c1db815e80231d3489286ab002201c424584c3243233541cf401180221d3489284171fca1aac09680ed0f8617c4120878b21ea4d72008c74d224a3f9435584530a7e11f42fc84c10e161c5c3728ec50866174c0d98011193a066c15b447d8c9e192c2f5824190e209041cf44538e9a44942fd83511d421c2c438843383fe1bd2005c00b1599105e02d80531fca04c43a68539216e17ec26183fd873623f2170c8710f160b821fdc6b1141a006a144c289221d0fce064861b0ad50f8e7c1845313b21c6a1dcc33f1b650ec632e8b7c86cb174400a86191efa032443b43358fb628cc3548f0f0ba2274c23e8ecf02790cbe32e937885ff323c01a80e381c621fa175c5c90ab50b8e64382d6834f069c158917308fe05da00fc5ff003d0b4600c847f0f290b3e622899b189621243a742cd83022f4215ac3891b9e320450f422181ce088214dc0cb200d0a664ae8c4d0e5a42ec6d58703059217fc25891d0851716ec60b4239801e20846f687d50b964e6a113c60f0b9619249ff8c171ec108862dd8c4f0fc2085e19e887483e7))))) (q (q (q (ReplayFast.packedGroup 6 0x13e62e58dd685372c1c14d84638c022d3c3178abe85372db4593862f15950906120888684e72a8c74f897d16ae02ee16a804d053633ec30486070c0609cc52b89db160e2c6c5a78a850a3e156c1928193008616c44b8896f1172313439e88ad01750a6e58382a905362a1438c8b1a85370aa4026827314e626544b98d39163509ce19c85d104e60a6a21dc46316ed0f5600780cf15620054029801d1db614f46fa86451cb218f20fcc85f03f10ef62e085411ad2163c32a92f88063132c2dd85c50b92012c3f28b3b15262ca48918edb15ce1fa43548993132e23ac4a483d500620cf402e8acd20ee07a47e783bd087616f49e0908480bb0dfc43c40318b8a16ec3f28edb16b2003c26585c90d5200c42ca85530a7e00544c58ded09f23afc70d91e528321fa42fc8993132a45144c78973065e11a498f805d15262ca4558851f00863dd202ec7cd15be2a5c02e8ad289f30b4435480310aa614fc00a898b196217ca275c3d51651132e2dd85c10fca030c3e6921289671ac404f8e04894f1ddc38e447181723d6a0f6cb0d161e44b455b40258b761f9425385bb0a6e1634259845708ba1aa43ed80250ad62e3c4e4402588e218d443a805f278216a440786d3004a07b2259c5370b7616342b48e5108e218d42758ebe894f14dc253856d1ca243248d744a788ae028429b89c8846b08d40f58c670ada0bd422b85bc846b0bdc25382fa81731f943ea82df0f8d000e05c800304690f4e249843708d23944325856c855f1f14029427993361ef417f4085810a14a443940858d522c4c58482110692021421b8ee10daa1b440d987a90dc908462948874841b14dc2af413187362722042c6a9104216c454d8043090a0d244288ab709962c5431084690922246c491898f189a237404286e503ea08340e286d50da60f4c5f184230e4a2f849588d2b0a7a17fc5838131062102164108e290f321aa450789cb148e1db43ab87770f52058458686d311220714106821104f20abc04288e50a2a190c27c84b3174d18863548ec50dce1e0c3d486470401129e3df86f90b79095654b8ad304aa2b42236c2ff077617243ed87e10d52163433385a9101e1b944e4839d03fe2e3c60943bb8b922fcc064425d8eaa070c1dd80be83c32acc37d8d7883b30784357804b0fc21b4c1a1826b21f607ec0ec422383ce088a014c53706f617040ce8c4f00521a24310862517d643b47d58fa10ad900a60ce8c4f10be21b4410853706f6012c16f906b1f2e02a475d864f08461184030806308da391c12e91af17d6143c31d91190cb6111c0fe81df12fa088c01489af06d614f432e84a71342267c4758c4d25622b2c7728b128cbb2e0c1aa8acc8cb741ac32784231f2e0dec0ce846100c209748d78c4f10da2fac1a18e488c9f0dec7cb85370b8235a42c786551e9907ce5c18b1516de07cc5be464ba1920974165464597062dbc5738acd117e2df2320cf4d25f211842b6419d8b8214dc0ce85bd0c8a19047cb46458b8206742de85370c4211842b68641a26601c231ec00d16f918363b7920086f726cc081400d97062c545b78ae7156218f4006851283e7095c558410385be40cc94782df0b8219d41bd80c9188640cc3f087d527fe040c322931118e607cc3e6860d15a107ce3ea8b15159a2ac41c481d10c8207ca322c97d0c8306740c5c6b122e5040e18187d5065e14f4302928f2396040c95887332621040e4c9899911d6223469a87cd1db9032633a837b065e170416f8cb7188640cc3ed87d50d52062c0ce8481047e190406485ff0d123d1c2c680e5254621c422181e103fe1c944c386e50a7a1db408186eb0c8a19cc55846458c0a04ec947410395722adc54a8acb0dfa3fda064d03305be17043f086a9033a19d41bd818b09020c0c6218dc7020602a406480bf0caa04fc22181e10e4a261c9d084db251d19062e08cb70d52067433a837b1d3647645f041038b82163408180ec8c7f0dc41bf83670a7918f6399930485bf0b7c625452f907a39ac43142df8c4e0b7a11fccbf0a5d0026004823e8c5b382c53b83131565189e007849c810304f420c807b00ee07fc7b4808108463b8220cced102790b0e0d0841508320e9c161461f950a02d459642df8b821a6a07fd2610a7a201c07f8ead1d661ccc67887cb1326315c550427d95ba2b7c13e82de8bdb10dc9878ad884fb21ac62e87dd180a311c6278a9706062b4c5598ad70dee49a44ac88f1144e14f413e8df085bf02ac56882df0bda0d0c2c08adb107e00fa1efc78507be206a30ec97f189a1afc3f4843f886e10fa16fc21f15ba0b7c2f68ad10c3a2a5c63181091565187641f882915b6244c57342df95ba0b7c2f68a970dee284456942df95ba02ac16f85ed819e2b6216fc343152e1bdc56985cd0fb6208401f40ab843e174456e85ed21d640bc5738ad1217e0c0c1a08339152e2acc1c48bcb03a2264c48e88eb0d8a0b7c21b80a9015615b2306c34106722a5c6318ab28bdb2b7410f8ad3217e0cfc1a0833915a22a5c55986f718c620842f64601963e2a745808c63157117f62738ca4851742743f641f785164ffc0fb45f18b7636b22f2c7130d39118e0078b5087e34e3c23183f0843f1f94300821f0bc917b62e887da8a07142428185f2823f047c37445eb8cbe196c438421f8fca087a2f2c7cd0bc9038e2f3858e8147) (q (ReplayFast.packedGroup 6 0x265c4a48d470d0a0594210409986660e72042c6a90dca21846198431189e0e72015c5410eda00ac00a811f16b100ae01587e10b821f7443a800f16ae1db4178802b010a02643ee87e10b8221d4098853d1892003c1ab86a90dca22940d981c510424c8c7c8804b076247244cb894901760844394812b1d3616f4074412b86fa1302074c999111a26544b988210d5213041bc9077037a04bc5438a750a3e156a05dcb0d16422d741988a8a813300ac62493230fba1f8441085c10b8a03a4007884906ae25f404c8957176a25244ca8198813300ac62480bb26461f7441087e10b821714074800f109225f41d8812b0132165462d817d16662d9c59082ab16e905f61ab87bf02fa2ce45408b0316622c5c37790bb12860cc20bec1d90f7e18c45ab85510fd202a44cb899905ea0bdc4a4888d06e207140be8ad314fe2c7c18781931a5a1e741fb417d85560cc4544409992fa026421a8b50825725f41ab81d901320622074c02b0fc217142e08c490a82118c76d40bb805602ec3f040e58dc612042c6881f02fa2f4205dc76d0b921704015808518920bc43ee8821017603a409588490f8625f41cd81df058a039455f412b8a822d62072c61f09b502ee015876d05e2151c042c7bd0a861b8a015c3b10eda03940d681b9001e0b7c042835700561ef431186e5133607ec0d9812b114a25f4639827303b20d3a015c0850eda00ac05d81458d52160a05dc02b03720b7c0d6800f010a0d5c74f80e508760ec43b6897d013202ec0a2843503b2062662d81b50311076674f8c191262250c4c981998fd211520c4c16916722a045819233032612da0a2c6111ed902ee072802b068502661ab8bb5132a0662015c1b905be06b4007808506ae3a7c07283b10eda0cdc015897d084e02646398bb504e626543f48b6280570bc40158ec481330cdc04281b905be003c0d680e50762109c62d8c7304e502160d681b905be3a7c00780e506061db41788c4f010a1efc35486b501761ba423d8145015202648d7807117d6204c1df853d0312076410b8acb089a2b920ecc97d1d3e0d54169873a831307b458941458a6e16ec6e385fd0ad902ee35a86a90a6e16ec16f86df0b160b2c2d48dc70ada07f4273804911c61182042c1b901ca1db417886e5010a2fac2d4830b03fa16f41a140858b7606e429b876d05e245cc29e86e503ea266c62781ad05be3a7c00780e5076210ec3b887730606035c0c491af03f60d0c0a281d916262c245808a9b010a1ca437e80ba83b32a8c56c82a907860c0447b890b210643945b14145950e28d453e89b913fe29fc53c8a75269e0aa437e8145060106262dd81b90a6e1db417891730a7a266c3728c4f035a0b7c74f800f01ca10ec1d88dc70ada17fc273863508c24f0436981c5042a06f45488a7d14f229d43948188837b02140de8b63164e2abc2d88478837b1ca40de408596022a6c37e8084837b0de42908993132e266446b8949111a132409741b9835a039421d876d05e20ec42a08b83152606e42e08297189e14dc19180290d521b94158823f06522fac1a98f9f1f2e3d1c0de8025014204841fa41bd837a110c09081d886a746bc7a681b302e232742b380ec86531a241948f9703fa07fc03883428647266c5fd85b90a4a1a247cb42978a820ec421d81ad01ca2a4c0dc85c10eda03dc306876d05e20a5c3548ec5114a1b940d9839d0c4600aa14bc3b10a8210ec0d680e5152606e42e080f715622ca437e83d516b106e63ea8b8310ea311462780c3110e359427541ad81ca10ec18183b10a821db481983bb035a0cdc08f8b151526324c59483231952100c0dc8352823f33644248daf173e1ed463b857f023d06b681980150eda118c66c88491b5e2e7c14b85bb07fe31dc16681ad0d962292231c54103a90eee819821d13361804148432380021aa47c88ec515621b94594846903ea16c437e80430a3e0a6e2498c0b1a31039621d876d05e20ec42a0827906820ce42e480e5002a40cc66c87db19262b3458a8b291562161c3178b6f0d523b143728481073a0a6c03b89cc853719bc4388beb03fe4a8a072c5c906720d043b682790a82039456681f3077604d643a87da81cb1db413c8341009a0ce421d82f10762003c16f8e9f026a2c4c5848b0115361ca437e80e5053504d616f876d04f20d04026833908760bc41d8813516c62c9c5658aaf0c5e2db4072c6a91d8a1b94240839d0a6e11b407291f7254504d616f8e9f0b920ce41a0876d08760c0c17883b10e5204d456d832315822a9412b82a916b61e6c35491730a7904d621d83b10e520b7c74f800f06720d043b682790606118c29e91cb026a2a8c39482a90a5e0fbc6c8849688c710ec1d8872905be3a7c007833906821db413c82f117720e6c3108b1b1546272437e8462826b14f41e18a97026a2b4c15489950dfa3fc221dc541087518964318b508c431ef431186e30dca12048fb43b18a820ec2306c2911335180602488e28abf208462389828a83201c30693788a53310c6fa45158d661ad403841ad90920b7c00a8638823317440d680bf02310f665a88b1b15462d3c5838cbb1659075600a8b5883732ca428f8727156214dc2dd81b9159a3e743178957162a24848a98a9307b2010c2d88cf8837316ec29b8b290a3e2ac44a98a9307b2010c2d884690926263c4b881b903a9) (ReplayFast.packedGroup 6 0x376558810b16fa21b458a82a91042001435885d31f4a2e0c3f0830302a22b3457381bd0e4a1d2c3cd853d208e0b2406e81690e1a335481541bd8da6078c059c0b30f2905462e98fa5170621b458a83890fc20c0c558810b16fa0aa441080050d622b9c0a8853d0c0a1e6c6ba90f282a3042c00285d31f4a06f443681f30d7605440ba41bd980a05d20dcc0eb03f200120d5c71d0e42141c262417d96ae2c1c5518733004d05a61b383e107ce0a4c372412f8bb22fcc81785d91bbe2c540759157025e4d5c566412f9bbe1f6c1c4830516ca03ac083884105c607146fa8f910f523c02083c1070bfe2d6429c8f62820f0e2418285630d3d00c62ec86a90fc200c46fa40c9802a1374002403188f61ebc94b8107011e0e7a002c1d5000900962e98230800b37d40188b7716fa2e0c3948037000a26544b9899311d600ac064812f165200a4081804b1886009455886fd02d100963548227004a07ec0ee86db0bb904be097816390da3e62097cacd025e2a4c58a831b180a12940548dc70d1216e2097c53705fd03260188b83006e00144c98b591676170456688eb00a613f429e8b2906fe01140648c43272d00c65bb8b7d17061ca401b8acd000a265c4a4899512c225cc4c9893100562d946f6812f165205f428f86fd0f462ac410181631676030c6a381ab00620d8a0d5cb6514e228c45a587d31d46014c9db853d04ee09ec28d4163825e00ac002899512e62ddc5be8b830e522ca40be86fd156208846fa412f82c62ac40d580d9025d06ae0b18ab1006e2b3400289931262030c9a683f91a9e0e146224163806e2b345bb8b7d000a264c498891d1f3a2dbc06c80c316762d945c18163162a21d485e8f0f1525058e9e8859307f1036660280d900a100de0028997129226544b08973132622e448e8b7716fa00ac01b8ab102c62dbc39390870de207545c181691a5a39c419981ab16ca37b40be91c30f3e2ca410482070a2e06e42a5841e83732d945c18a7114622cec06188d30fc216542ec8393152506ae27c8dd70ba600720b1c02b16ee00144ca8973006e2ac40b18b2903aa2df437e8b830e5205a49b6817d96fa2d946f6846a82d32df458a87d51845058e5ac81498d52045e2a98df4806f04bc60b887b10422d6400a80051326052443a8dd50a7a045c0b48931006e1bfc3e941498b96174c2eb85c10de5045e0188b82800b05f459d80050b96058c08b8dd70291045e08b812e829306ac5c18b1516fa045c5bb84711c4e0e2c5b787270fd20524002867502fa29c44fa802b156238843788971123a134c3054163835605f459d80050b962b345c18b7d02c62dda0d5c17d16763c6c002411782fa2cec00285cb1f4a05f459d80050b962ddc5be8b83022e2b340b1c86318062c5208bcb7716fa2e0c394817d167600142e5802b04ea15245948dd7162a11c460b8ab10dfa308c35487e109f625c44bc811706062a4c46b888d05de2b9c0218513193a346429e845708ba07d43b3914f23ea01c2002c17d16762d940ea8ded03562a4c002805102c600dc5948b7d15621bf428f80430b6200ac5bb8b830e5211ac4b8898f092611a424a843716761aa44c58c9d1d7e479448881e3283203142854037866e1f7443a80370255058e0be8b3b03aa06ac0028b7716fa2e0c3948ded22861fa42ff8b590a721aa44c581630f86127c2b74051980a284443a8333067a0124232400583562a4c5bb8b7d02fa07545c187291bda2d9459d8a7113ea00ac5b78dab16b217fc30486070a72033c55886f103722ca42e68569086e1afc4a7897f12b625bc5eb8bdb054a470c3cf8df9113a014428b8b1511c224a425a8005049e0d2c865914283731bc429c8729037211ac4b8896f123a3e7435f8acd086e0ccc9238298835700ac5be81d517062ddc39481ab156206f459486fd03b20cfc19c8b15004e2b320ecc17d217e2cea0dec17d03aa2cec602868110e906ae0be8c0d1675044622d8c49022242d20b9c86106660eac209841b02e6101c0d541b9962a1bf429681b5809e25da0bec17d16b106b621b8ebe82fb05f45b28b7716fa00540b48ded214505f60be81ad0a5202e20d6c7e50a962d6402991bd26da450a0ccc2df1be9062643687dc81d303a437a417d96b205a60078015170503a62e6913908b603140d98c9c805700ac074800f167a189c07441658e520902027c32500861bf40c985b10a3e013c490894901fa3c0c19880a91a4504c637e86e30dca11a40fa829a825f033c5ac412b8d523f3a074c02b1be9026636a81b31dc1021631b8abe80570ec42a0802b010a0264181833f06660cf42d78c7301d204ac62785bb10422154430840b08062ca46498b8315262b34558897d0c3a16c471d851f0086246c29e8b59092611a425f412b8056026419f85af010a0cf463983330a820f5414a40e98056026419f85af067a0ccc042854105be15dc20180bb96522a4c59d8ae7159a23cc55840998056353c04c886d0b821f8a04ccc49005630cc04285410a9a3b6a042c02b05d61db401580851d8a11a46218f910d520bc41d885410132313c624882110aa0ccc19e8b2919262a4c55885b10a3e1bf4021849316b2246c626914307360aba04cc76d0056021435486e518863e442b983b10a8205a404c854d16ee28c45388ded1652324c5c180c316761dcc3b8851f110e))) (q (ReplayFast.packedGroup 6 0xb61998109005a176c06d882111d100b61998109000a1ac45b28b2916fa147c5b790e7170637b43998b590a721f0c7f585bd098605ac016924723a105ae2ff8617175a1db4514410d80a64e1c00a40fb8f9e09f207cc73303a2255c3604007800e37d206dcb3b16962ca45b28b7d000a01745c180c308821aac84989431a8e3a8c05dc053002e4d62056c05d1bd901f603e9156801b032c11a40078016001c0068821015a3be403ec0eb22d50036003800d167601f45c18ab122a62c540758b7d055200144a98acd15ce0c1c2e4811b03a202ec06bc53d0c0a4f1205dc6b10a6e17248b98f5708fe1caa03ec00700fa0bac58a407d809a001c0068b3b12a62b345738ab1060e002c5b2838900fa02ec5b78ca303a20ad421f86c281770fac30287e50a6e172462487db0d520b4443a82b102ee00ec05d85ff1b8e043412e40bb8712024c239828a80fb001c0068b3b12a62b3429b85c9165201f435481a716b101f61c483eb0fca17245b781f303a6264c4fe8d2103162dda006c54b02ea02ec58a8ab1000e002c2a58ae7061a003403e80ad01862e0c29e86a905a226cc5f09135159902ee175800680fb002c006800700fa02b64108ef922ad01f65588ca30a96002c00680c3003a35b45c18b2916b2014c259853d159a35cc022c045132500362a5800716522ac40759153000a2c54573830d16b2014c259853d270e2b341b98d42800f001c006805d879e2d62006c00d16762ca4549800b16ca16c45c180c315ce01f416a80b5264e05d429e805d06fe1aa447788eb1852264c2ab89f10fe1024e29e837f19d101f6566800d16b212cc2298036800f00340058ab1000e03ac5c18b651676114c99d400795262c541928b6503262cec59480430b6229c44fa8a3116fa001437e851f00fa067c5b7801d1ed63c0c48d8923131e25fc60c889f11ba22344b881cf031a01ac07e816b1a322404872852d01260a040e484f7000d01f615486fd16ca16c45c180c30e321ccc23c8b6e80df35cc566406b83260c9407d400d801a1aec2dd800b0fb61f840138005033e046c1998874804f1f841a48026801b14dc2dd800d00d643b42c7817f1e9a2132035c00d1562328c5498ae706262ca4021800b00de01ac835861716b101ae23485370b762d945948a930b6210dc27384911b8e248c48f80a9113e251c07c80fd01ae064c2c68b150c7636c45be806b000901be23485370b762d945948a930b6217fc8358dc7086e3e0c21180a90922248c44f80fd03262c546d880050d6245cc8c78b58801b01bc00685ff1f4241aa037c5370b7643b42c7817f0c8100365588ca315262b9c18985370b762ca4021800b16ca16c4234800d16fa001428f84931246247c44f894709d611fc230856d015203e406b858d0c7601ae77788211d6e37b2006c5bb001a3124013cdb1068500360758b83001617c48ab803e8017002c5be858100162df443487db1562003459485d71526010c2e08b4b0b2a2cec0058b7d08a62b349dc80b5063e1aa409e8099086e02b406d8ae6801700345948ab10f32001405d8b6f0d5605a44368b15001616542e085cb0bae1f64346869716762a4c2a28933004e01ac03786d122822d6420685f2804f2d2c566813d1fba10dc04c400b82d221b458a8799000a02ec5b7800917061aac0068b2915621bf4005801900fa2b340d081bd0e4a1d2c22f80991872009a0dec1a100161e6400280bb16de00340de844922823afa0dec1a10f32001405d8b6f0d5600349ac41a18f32001405d807d02370adc5b7407d80161e6400280bb16de1aac035807c80171e6400280bb16de1aac005806b07ea2d6402986d3081a01fc2a3406b8f32001405d8b6f01362d62005cab102d221b458a82a910421e6400280bb16de00245c186ab001a2ca437e8acd0712002c3928fe50e9a065474d8ee11c02108c035400b82d221b458a8ab1159a0c641548799000a02ec5b780090d56002c08d8b5900a60d84029860f23fe02fa08dcb8310da2c54566838910421b4c0e2860521e5002e3cc800501762dbc0048b8302d221b458a8acd07122ac418c86ab001a2ca4549800b0dae071408d8c7b11a9002e5498799000a02ec5b7800b02ea031422b83fc801710dc3cc800501762dbc0048b8302d221b458a8acd07122ac418c8821001a002c59d9141016a3f646748b4b16b217fc8e3400b8f32001405d800b16dd05a67338df48013217c00440bb8f3200140068b29156202ec5c1885f03f20eb4125853d162a2b340e88ea511da23644808a9302170dec6fa40bb8d7600343cc810b017237d472c81bd005202ea085c7330d76042c0b481a11be906f63cc86bb0fca042c29e93490c7906863cc800d06f6003400e8b3b0a7a1e640028b2915621bf4549820b008616ac72c8b1505524c14838832513261db446b898f0d6214c20b4c10b0a7a1e643f286bb0c7a172c085853d1562375c7d48acd1c162e2a085c10b02ea4c3c5ac410b82ea1e64002800d0fca1aec06e810b000a091400680290d620f8c3c582010911042e00680050d7603747c192090d621e2c390887113b213a43b5826b0a763fac56681f310da06841cb40dd8d76090c3c69208801b174c00680dd0fb50036006810b0ba63e940f9934902a316bc6fa400d82162df42e98fa5000a1ac4566936d001a14f416482af16b1) (q (ReplayFast.packedGroup 6 0x19c093402385b20b7418c802303620cbc44e89f30181002e3358087148e002c527804114d6020c626882913f217fc03780a9089a28fa037cdc700dd024e0e28f00810f002c527804114d6021c4358c4f147e1f3c52940919dce0cf415f85d10b9a5092043c04114d6299c51f808710762094048408794ce002c527804114d60bf4626837f19e2389c392873314c6297c3558087058e2fc2048ca7105be296a043c307061228e46068a3480df1f2c529405181520b740e286d30db21aac8ce400b989a002c6b9805114d6208c3354051989a002c6b982fd0cd627e44138a4714b6014405a93491469002e2a582fd05aa180c52d8a57001e01045358051016a28d42eb806f14be1f6c5f98cb710da002c0818df480df0bf462682d500aa28e45138307147d01569b0943d269220841978733256101461bf82d9060601448078a3480a30dfc18f8fa714724034523402d801e001c0378c0d001e2a4c02a8b7d00a22dbc037861917061ccc3078b65000e17fc1108b4b0b3e00b458a8875032621ec6028acd1652147c25b402d80a2003c0038055019e1ac403785390f86183c1108a930c3237b45c190b715ce17fc19e82b9142234fc025802d045243ec56681c504de09b41848dcb09622bfa037c00f00aa2df4573800700a22dbc59d805315fe126c0378a93010e0f3c5c1809116ca0aac2168b2881232cec00387130b824db400e8b4b21522b32043c06f001e001c24d805315fe2cec02a8b7d00a22dbc2ff8605010e184c2e985c117061f5498a4087962a2a4c59d8b7d000e2d948b5937b1ee221ec43a844f095101be007827f000d01560078ae7000e01442ff80eb1706015459d845300a6126c5668aff00de175c2ec85c9120a0074416893122ae4d52037c00f159a03ac5c1805315fe0dfc003849b16762a4c05a8309012624d4a0985c122ad0156007800700a214e485b861b0c1e033c3bb8107181a1d1c78486b1141a4b6c2f0927f035e3ff43e18f150bd221c4050818280a3003c0288a4d0d52003c0038055224a02440f3800501361b4a02ac00f162a001c35493dd1706031c5668389021217fc5b2915700aa035c0438b3b09360e1499d82e30bb201bc0e28be10f5232742118e5e810f42dc30d808681af003c06380070d524f745c187db14664cec59d9377216d01560078b65018e001c35493dd170621d400282030fba28cc00b80552676173459d40c7801e001c35493dd023a21ec1a4887480a31aa40078051023a043c06b8007045e041c26f832b018e036a08ec6a9001e449430a81eb0da6005c3b18005054501460078051149a041ea09800680a3003c083811d025e186485b82a300a2001c19e804b0b6d04be0078acd020e2a4c08e81090bfe2cec05a8125079e0a8a092c00f17060a8c6f68053012504760078041170240340034107801e041c007811d181a0a8a08ec0d70676003c9a493d10fba4ffca09882101b504260078109159a049408e801700822e040029413162a0c14573411d801e04245668125060617fc35486d303ce2ec489290b7170601bc08e8b8080df003c59d86d3038a2b3436880530fba10dc29e882106fe01bc4c9893111d61f4ca0e93ff152504960038ab106422e02084c303001e04745c080070fba305c34b81090d523f3c11b8005002621d208ec7d101ad043e354800f27ba041e00382a281af003c15140c9919604142f940c191a2075a053c40d02ba056447a84c3014d01be0378afe80ff1aac369807f032e02ce29c800f0f8606dc5c78f7d026902362c4810080db00c49e881508063002c0188df50686353a018c031001601246fa86a90f5d00c60058049006214046fa40318d56001c05981e30da6004426e400b801637d401886ab188a21d413c847b08521e2c893400b8016052406480338d564e343a48a030da205e4390400b80ea002c9c1801480171aa4019810f0766002c36a84510b7a0be40609357009215942808632801700cc087806126ae012400585650239002e2de81e31bea188c3e1400780da041c00286ab031a1b4c092800700ea49945ac40079562041c5be800700da001409284bb10c22c5415488210d56063436981c50da2114422c800b025e2b341b6808d01ad04960368007020e0014355818d0da60714368845108b2002c0978ab1170637b406181a1159a280c0928a93063e372c29e8053035504960928b588343001c0368107000a1aac0c686d108a21b4c2de81e316b2067e20687c2831b01b40838289000904be35580d90e92320a083c06d020e0d245664107800e041c58a90ef2851041e0758b8300da001c0058b650712041c0618dcf13260ddc549812f15cd041e0758b8316ca20fc0838ae6811b0c6418f8b1504922a4a036c18d159a023458a81a101d62e0c005915715622dbc0e8819f03ca264c475806d15cd07261cd87c2837b14dc01a41a1800a067e35880071bea154c5ac408d800e2ac45b7818d159a002c046902f04921a045be8b831bda030c37887330ae102365588b6f031a2b340e8800700162d94549831f033e03ac42d8b83011a2cea0cfca9300ba00145be8ab1031a2b3418f8b6f000e002c5c18ded171614f40ba8a11180a10042058e0f018a001435880070e561f0c23a839a831b001ca149357188a109c41080eb007e2e0a0c5d26d0b7905ae29b82ed00e5) (ReplayFast.packedGroup 6 0x21ac15f8c2f10f608a40d981f0806f00dc20e808e806f2b345ac8007005a014c2298037091a1ac47fe87c30b7a130c4658224811f2b9c5498b3b016a2d9458a819300fa11341b1406f80de023c2ca8b650fca2cec0618ae70122026c58a83891b9e0c144c982e30d5224c467b409b820e036a048cae70fca030c59d8b6505aa4ffc549933b016a0c24a09812516b1023e3f285cd0b8a176459d80c316962a4c9b2836280df01bc410816880df1f943eb941322ad019e2df84fc8017002c0288a4c80b31ec43d986e50dc6149c29590dd04b50146007835d0017014400182df011e00840058c4d0006008c1bf87f1043e1c94047882105be22a43bc828f00cd002e047800305be0144010805106fe0bf4037808f104217fc02c8b3d0016008c07d40598b76371c02c87de801717fc047882100060b7c03780231152024400580b921d6273c3bc874510320f040c092590456364c83581050a0a1c8c3de86b70d720acc2b7400b8122000c2ff808f10420b7c037802311520bf41bf82d50696097c1f688a3013643ac3bc9413103243dc1e0934b0016041492c89d905b2141411580a91efe1c8a04dc00305be0144010808e812317fc047800305be01bc02880231152021c010408f8006008c6268cf1043e0144454806f0e4a0dfc3f685ff010e3422033c067102d021e16f885121d6273c3bc88190782060492c822b0e3e4824282906b0f0d000e028800316b101be028800300de2d62041c0f70fc501be0288023115231341bf87e505be0d5c3f88d730e4a087c410806f139e1de440c83c103024964115871d0e3e1adc2828871098a13643db406fa42e1ccc5a9406790320f040c09259020a08ac282871e80a3008c00182fd189a0dfc0078007019e014424d8b3b00de1c3c03381fb081901be59d8b6f06fe2df43998cf10fe21f5c26585d30bae2d2c00e936280cf003c00380cf088e00b43bb8efb15ce140c43c83271526232c40a85d90986194a028c003001e00b417e837f0a72019c0018346804701bc007800300460144265942880a3000c037800f000e00b401182fd189a0dfc3f2834b0fe235cc392882100a22cec5198c5d272d0146410800f0b96173429c80510472455c2b782bf08ba38fa037c003189a0dfc5ac82df169a01bc3f88d731b9e1c94410883b160e31741438b5280df2b64001802316b20b7c3f283570b761982031cc9f04be018604782cc80ab3c945a8402385fa31343ed87e110420c0c678835b17e100865a9883b1699000e02a80030aee008c02a80030b96008417e8c4d06fe02e43f685ff091e0dfc16c80a90435008e001858100a9002e16a862d152e0c2453a4003804600840018b0910d601544038c4f1be9000e626882719e21c94001809306fe015417e806e800731341bf88270fda33c426b8e2900461e6400588a9043e1c0400189e312d2094c1e88adc800731344138cf1043e1c041bf87ed09ae38a401180550042002c27a806113b62c1c44e888111c222bc00181c503a2024455140038a9622a417e837f05ae0b74001830915b10186626882719e2087c1bf87ed0bfe1c94011805505fa0d2c29c91ff01060b74054856f1b8e15ac2e684611f060a148c4806100c6032479a88cb0a1a362412392088107015401081c503a21f345688091152d008e626808300460cba041cc4100aa0dfc17e86a9189a1f944038ded19e21c9436981c500df0b5c1818c490789015640382fd189a0dfc3f282d5069601540378083010e02845ad809b0d522d7c6f68e2719e22d743928ebf0da607148d482dd22824f445dd40a18c06209c6b9409b90d61f7456d833f2689021e0378055100e313401180a110d63134403806f0046028435d805505fa0dfc3f280870d62026c41387c881431f948ea8ded1ae5021e17e8c4d0d7601bc02a8087104e026e3ee94130606289c552408786fe1f941a58cf10f921c943bb8086810701bc02a8807189a0dfc3f2834b26e233c439280830d76008c3e48b350d621ddc43580878bc61c72041cc4d06fe1fb4678872505fa2cc435486d3038a0b5c18187e109963ac2037c05505aa21b4041806f1662058c62e86a918860202037c08300aa0bf462682d50d76008c59a93490bca2a04037831f153d020e02a82fd03120dfc181833d067e2fc416c806f038a02d454486a9193a058c04140558042201c17e8c4d18320dfc3f282d506960454581808700462c3c43480950fc60c0c16c8a27016a2a6c02a8a7c812b174c2e085d716022c142998a7c810f2c0c17e8c4d06fe0d2c58586a9010e02e45878cf11c4e1c945868ebf0da607148d482d722820c0c855408790d21f744068303199629f2041cbe100320f72037c37f05b22fc416a8a271dd64812011c825234100864548c4d17960f1c39292590456008401186bb0082087a033c7e10ad601661818e2280831ac4253402380421e6462689f911520f1c2ba81431796135c392882904a6002c17e8023181e2fc444e81c512ce1cfc3808f01043d008e62689f90042008c18d8305060629e485f8ad480470c6c1828c4d0fca152c02c802314f250f4383402386320fac16a84ed101a2a92010cc4d13f222a41e3857502862f2c26b92591052094c403800b05fa0dfc0118021012a227467688e102ce010416b83031bea132c3f0404193f2050c930886304a2)))) (q (q (ReplayFast.packedGroup 6 0xbfc58d40bd8b9232dc29b80f7216a1444a06804d08ae4a8c0e1405787120b7c1ab8677017a045200fcad90cc2137400282df169a00b44248b5715b242f45968305071221445a988210a6e16ec00f8949022a264c4758cdb00ae02a40e2856b18d617fc1988b1a822b16ec29b83890fda18945ca85ff0d561c942b48dc7082e0c2c22e81ab037e2e3a00fc3050712265c47787ed003e336a016c02d0239018659e80518f960012016c02d160e0b7c5a6805100c203ac5ab87dd107e0c0c08a8a850326047c1bc849d167a313c1ab828b07862b6208fc53d1b4e0f7c40b4115805a018408a8dde80c300b43ed8061022b172419a406180a2206c56c83e90a7a1f743ed86a9078200b458382df169a2d4c4238a850f9e2cf462285bb00962cb47b88abf066e083404f87c280a32b64354806108221982016c11f1636047416f8c5d15461aa431b8abf005a2d5c0318115284214f4028896f142e04965a88b4d16a6008401586fd0e5211aa08ac6a900c218dc3ed86a918ba3e2c20881150832080417380990ab244ca016c2d5023e047462e802c823f31142bc411d89ba0012016c6a90fb6416408a809904020b9c016801917861d742ac845e82371bf439390351f390456354813d0dce16a465a410580f601dc08240fd8a0a14241fd40df83260c9403580df01f9044e15881fb03fa3e4c4388da517d5044649284cc801b174419c800c8197218475e80ca821f0ed45f540cb82e632241358de4818b14942b5400d819600343d280c48207040c56d41098faa0b7c74f409d92a614dc2dd809c820f1fd48da8b9c82072b745688ae114f22a5c0a38f6b15a503ee1a18c4881ef044423240d98b1a380c7d5406584d6088a02dc077026e019402d84a10a7217ac52c90ec80cb019429c81a909861adc46590b7047a45dc1388a2e814f087c3f44065801e293409b806524aa003c1cd80d91fa50196053839b0a7206040bf923f00ca232a053c39b026e01e429c8be703020dbc0e0813280cb04dc1b48fd3097a47ac053806481e314e422b83fd062103661f28df480db036403640e9870e0642072caab104a2aba003c00709a1020e0038083098d0376003808311a5036e041816c81af020c003886e8193001c77b40c78106001c21e40c381063a52034c083000e01a2060c007174d02e60038cec808f14f41e78e77013603ac5598155008e477a059c01515b102b67a38f96814b20fc58340a382f6101204dcadb15a2211c41f8ae101d62b92046c00f0756213c046409187560e8c44b841b04d60e8a047c47b0b8e028a00dc3390fc2274c27d83490d5205bc1be8c1d025607a432b82c9022645042749039008a21d400d8766810728740078a310f9a281a03ec3950592508490885a880df2d4c0758b54808b1b542118be0806f1e2482b86b10dca111c0fd86dd0d621e2437182df001e047c17886230b5244641478e1301ca2ee441083e50b9214f48b6835703be0b148af8abf0c3e33a2019c213227100c60f482f30f7e31642de402d90920e82012c47f0779007660280e90f523d02003ca57001e001c3e68a3e801312ec3a4938d0d6203ac0048849004a00cc501801d174a02cc0188424804b1ac43a486d1271a01d49c18358803b1d249c686b114061c743c685b50d621d2436886e709321572009c85f04c900463588f2a800f0a8c002c011000e00140128012800b001c00980110e262c541168b83003a0e242e9802d16fa00143ea8ae703de0c145b78733205a02a47eb401d800e004400985d3011d004600980070022007401b8045070a21a4436829d00de2b3460b84fb0de501be0098011000e01bc54985d7046101be009804510da2c5400e803717060e24008800710d20e1414e8b4b10422cec05a831b02ea2bfc1aa8fd90e4a06b2022c01300220b6c03740378026217c07584bb000900760088b3b0026001c00e803706060cdc1a080f7067a2b3454985c1162a2d2c7ec838906e62e0c0dc8afe806f001c008801d1676004c4e08b83008a2df4434943d10f600dc5498acd0d3a17045738309162a2d2c1c48fd8808b01f40228acc80fb004c00382db182d01160088b3b16522e0c5b78733008a02945494045800e004459480130bae4d849a48c1710422c545668045172901be041800680bb1b44369845d03ba079c0ca8064805b1604009401196b2004c2e5802d16de0174008806e80bb001c009860f00ba172c792806f97e6001202ec1dd03ce0ba2016c013261e14e430785cb000e1aec0678f8306a2478446580dd10e1004e0038013005a001402e8c0d0fc2305c08d87db067a1aec43a822d16b2210c7c1842e805b00b402ec013006f08c4003402d800e004c65b80070026305c009803716b200b40dd403796b2001c0098ee700fa2c545b2802d0a7215ac054803715fe478425e84c300ba2a4c0c9806f011f305c566406f889a2b9a02ecee701d6254c1f980bf076e1d1403282bb047500de0098007006e32dc5494037805a004c29c856b15ce001c0098ee7162a0c3c07880a9005a01f40758b8316ca305c7ab8acd1d76099c1c485fb094a130c17e81c9121235ec2f740138b9e004c2e294288027004c2e480370b2202b406d4013806e01740258007006e2cec5c1808f00de504c5668005002604aa047cb8316522d940038b6f011e0aac5be408f867a) (q (ReplayFast.packedGroup 6 0x14608e80510c4e2cf2028c11d10a20fc201bc0eb16ae047416f8037169900c608e82df169a004c00687d10c522d4c0378b5700622afc01bc637014a00fa018c00d002618a45a9811d15462d3c37b8b1b23e62a14343830321d60b7c3e8806f06ae2cb46088b4c805b03ac43083330756024478281570201007e2d384450971004e00f8005005a004c58d934d00c203ac3e58b3d0b8a353c23d80e30bce19642c5817f043219bc2868128803f00b400980551635004e0288b070fa200b40378061169a211c075801f165a004c2ff800d169e04744248037006200ac5374061805a0b7c7d285c100c10156403821d0af10146a24802d803e004c0168356806300345a787250e661ff45ab401f80622b6400f8abf066e3124330401f8af2004c2ff80e70b76371c5ab80a90fc22b64181833d160e1f3466d800511d6214401b89930c4a2d4a009c013165a007c018cc4f0af1007e0288abf00262cb4410801f01d621ac428886916ae2c1c0028b4d071227e44cc888d181a2a1421c8e4a803f004c596801f16ae039c4248060803f00c40098b2d003e265c4a48c0d150a2d4c410867500d22c1c19e885500aa31247518eee80d319d40098b2d00a22afc006801f133222344cb8949132a25844c988eb181a2a145a98b4f0e661f9441089db07d60e2418d819310ea392c1fb803705420a9c5a8802b15b2034c3828bd71a1a0f2c0e582330162030c4708e7909e601a202ac7d11b761f82028c013165a0cdc62483cd066e004c59689bb167a21ec02a8b571092014202acb5300262cb49808b1b169a147c2ce887b104200345a7873300aa2c1c42a80051fd23594695405596a600345a787330fca004c5968c0d150a2d349808b1b0dde21ec41089db07d6064c43a8083006e3134326401380aa004c542809d16a621440458b1b011e37d2045c08b16ae02745a9886b160e214400283cd157e27e44c98931005a2d3400690c7169d02760458b57005a2d340098a85001a2d3c24e8b3d011e0aac58d408b805a2d340098a85001a2d3c3e8806f269a2c6c2d1844500aa208442493ff167a153c751846680ab004c5198a848027004c55f805516ae146443d406b8f220cc202ac013157e015458d8c170b8a15e202ac013157e01541e68b5280ab1f943cc805500420b7c1964055801a2d3c02a87e50a961fbc0068b4f0b82360c59e40558026305c55f40138026169c018cb4d005b0b7c08e4013816a00345a787d100622c6c6cc8933126e30645da88f112860154583831b005a2d5c037909b06622d445a68f65002501560068b4f016a00c458d8d99289200b45ab403180622d5ca24803116ae02d40068b4f160e0c6c6708937183223c4446894313d615e4583831b0fa201bc4ed9033188a08745a688210a6a064c56c843927621a1407480c2806302d42a8802d926e24c44788993003e504c583838910f22b6200fc7e5001a2d3c5a987330fd2208462e8108801b00b40068b0710aa0472006c02d0fa2137400282df10a2007c55f800d16364d5c018804900aa36ec22d834c80ab00b426e800510a200c400f8abf001a2c6c9ab804905be212402a87d900d610dc354805680d7276c016882109ba00144248b5705be2d344288b53003e2afc0068b1b26ae2a140188aa306ae2cb42d38ad90a9e0c941548193126e306444689431db20e340c393b10d0a0e2c0614057a3ca1b442578057197e1d9a02bc6d1095e12ac3a58f6680ab137400282df169a003458d8b2d005a21245ab88211a9e2cf4354909300aa003458d84dd000a0b7c5a6801f157e4d5c5428b2d005a21241ab8031154621445a988211212250c8728d4d078218ec70940558d52003458d8d4f167a137400282df169a007c55f9357150a2cb42d3802d10920d5c0188aa310a22d4c5ab882116a2424c443890913263b6449883710316022c0704031803e2afc0068b1b09ba001416f8b4d005a21245ab885107d6305c19b81e9260217140188b2d167a0df41b884a30daa1b6418e872501522802006c4dd000a0b7c5a6801f157e01540068a850b621214025802d10a22d4c1f5837d1546010c2a288bb00d602742ea4055890a007c55f802d09ba00144288b5305be2d3442483eb165a0d5c2d1801b1546015423c8a8480ab00b426e800510a22d4c1f58849003e2afc242801b15460aa44108b5705be0d5c5a686fd02ca2d4435580550da24504219405586721aac3a6874b01de1e2437293bb0b65006e1be801b0095007e01684dd000a21245ab838905aa21445a982df10422b64182801f150a127459e85c9196e2a8c1548055022a264c4cc88eb111a336c28983f7015214f40c280bc80ab015c01684dd000a21445a9801f150a127459e85c9196e2a8c1548ad9060a21245ab838905be2d3441089db165a0d5c6c382e30d3e04ec4c98995132e07140e381cd016e02bc1e483cb126225cc4a480c7018619f427887250e52015202bc4dd000a0b7c5a6802d1092214416a801f150a127459e8ad916ae20845a983050b9232dc55182a900ae1a7c054813b078614f41c48d87133222341fb8185017a2cb42d18b1b07d603dc3de82ce81ef137400282df169a00b4424885105aa007c542849d167a2b645ab882116a60c142e48cb715460aa402b869f015204ec1e1853d0712361c4cc888d07ee061405e8b2d0b46) (ReplayFast.packedGroup 6 0xbc033854b0fca016400d82630f2a01140f5803109f6021c00685c1011a03cc32486ec80b300bc0a580308073194474b4035888a1bdc35f402f806200bc4368eb5006200bc4368c5d0062022c033854b05be0b04002401990da2fcc2e080350fba1b8c37280590ed200e400c842b040201dc2cb80890d161a542fc40398b8221b43298483221a056c15e8409081e1a6407640358d621ddc3878efb0072240c6a982ac805f019c018802f006a21a403e87db0b82003435887dd0eee3bec1a1803901a24494345848b221901f6018880d006b152c03e80670062022c0f0809106f6175c3f282df196e00d2048c03105be152c9bc800503be003402987cd15ba29e439980b509b500be017806700620b7c0858031101a00be045806700620b7c002854b001a00bc160408b8116003203fc6a9188601fa045c08b00ce00c416f87e51bea310c5fa837b06860a72045c54b00ce0234018900d011e00c416f80050f9a152c029853d1bea2acc1af93ff01163204958408f85be1382045c7cd15a229e41c4831480cf00c40338087833200c201ac0ff000900c60188034807700bc0064035810e0014413854b0c0600d4045811d011a1f346fa8ad315be168c01d937900560d7c28f90a3138e2eb44c984370dfa24c464e8a9703d24ffc939403b9bea00143e6854b010e0474029853d011600d43018453156602844c9893124e64ffc01d408d8d5202ea045c035010e00142a5808d0116114c93087cd0af9022e045854b006a021c00287e508de0014a098bff0f9a18aa046cc410009022e01a8005011a022c620408da8120012045c0870c060014413811d0116264c49890c68117152c3f680532396114c96b406d80fa14f201ac0350a9637d41488553001900d601a800d019e1ac408b4035800a4d340369413006a0d246b84035811600d4006408b85aa0014045808680db4d343f28005010e01b443a8c4510f6022ea1c87cd171101b63f2842d00d9021e018930300090216842805f02a5020620686b108f901be0379033033101fe8068577010101f6029800c80cf00c4033811c809b238c2dc868b1aa100ee16885c91b621aa45e28349009a2fd429f812302ee16b401d81191d3501ce624804b0ca219544388cd521ba07fc096834321f6057a01ac53f0d5200d2037c031251d01b60b18db10b4a01b2034c28d0e2901862138d4f20e6140202bcd630d52053202ac5bd220e09848db841480a3116c2e68056806f12840064017802e01fa018c00f0019008628f846b23821252009c35d001b00345a780131546047416f8b4d006200dc5a9802116ae21240288b07108e0aa402a8b5100561c9c7e287a1157e25e42c4888d00c20f64080837114122a142ec89be80c300845ab805516a200dc5a9800d169e004c5518051160e047416f8b4d108e00ac7e28abf00ea14f4018872705521e844bc888d15b20f0c87289531509015608e802116ae212456c87cf051e2cf2028c11d00a2228c2bc4051823a00845ab884900a22b643e78b3d1f1616a40874051823a00845ab8849006e0b7c006805106e21ffc6f5810080a300345a7803716a6004c08e802116ae014455f8aa316a23e744ac88f103a20b5c1818c3280a30b7c12680cb005a0232010c11d00c2021408e82df0fca01541ab8b2d00a201844518b3d006e00845a9800d169e01a429e93651b062a1458d85d9077101a6028811d00d2018202ac051023a018442a803716a60b7c5a68013154600345a78ebd150a015455f831f1c7614f4034c7890e71015612f8855066645bc02a8c9f07b603f42674061806e2d4c0098aa3160e0aa40068b4f0e66047416f80210fca00c45a689db00d22cb41ab8a73132a265c4cc8973129222346118da10a3a01840378a8480c30c946a68061071a3e141c580c10506036a037c11d05be2d3401b8b53001a2d3c0348b2d05562c6c0098aa3160e095c9ab8abe80d3004c551800d169e2c1c01b8b5304ae2afc4a98013154600345a7803716a6095c55f82a9023a014439982df00422d34542806106e20de429e80730af101869e587ea80a300dc5a9800d169e1ccc08e82df004200c45a6801315462d440158051157e018458382a920e2308c700853d12e225bc1b882c9123a22e462690bb1a5a29cc19c81c50c3a2a1456c82f9167a02a423b406180a22afc01b802b16a22d4c0068b4f0e66047416f80210fca00c45a68013154645bc2ca8061165a0d5c539937301ba264c4ca89971636247445c89731292176469691c3150a081c104839280c304740288abf00aa14f48b7833310aa00345a78b51006e00ac5a9873305be00840188b4d00262a8c3e889db1d7a36ec6298a850a3e04940218b3d1bfe2eb44b8896f07060e04303891d131e257405c86bf148a044438140558666215416f8b99284201f4051873880a300dc0158b5116a600345a78733023a0b7c01087e500622d340098aa305aa3e740be811b129e2ed442a8b1b12b626545ed873b1c4e29cc053822b07ae0dc431f85cd1d7a17fc1b587c1252500de018811d05be2d340098aa3001a2d3c0758b57006e2afc0288b07107e01542ef8c6280ab004c5518037157e0144583800d169e03ac5ab811d10a200c416f8b4d0ef2273c02a853d1ba617d427f88ce80ab0c6441f81d1144e372c63188e70bfe3d0c392888f010d))) (q (ReplayFast.packedGroup 6 0x170a01cc009002a00de1998c48801300740008017001201bc00c8ad50b9600cc01b80250a6e00a401c86a90fc221c41a1809f019a0fd429182ef0242068c038403780662b4c570801714f22b5c2d08ad9002e0004037801915aa172c3f08343152e29e402187e505be2b441548141261e0d8421b851505ca0abc2aa83170c0a24341f7403380de006456a8017000228441a1818b001a14e41b085150f85002600e8001002e01240138ae500662b54004804d0b9a33646f9400980662b5400e8ae100022a5c0048add0de22b6c568801714f22b4c0818f6b0b7614dc31d80350b1a4f945f48bb28067002456e801d004e2b9456d8ad115c2000454b801714f200cc56981031016007c56f825915cd00ce05986b105c201ec3c690dd19aa2f4470b899b03b63f1c391871d08ea041402f80ef176210340cd85f6801300740138ae50002002405940318002009c572800900562b8400b8049006211942e68399227100c6568801714f22b6c0c98001152e2b4c12a85b10a3e15144bb8947009e1a0c29b8146804f2b6c000801702822b445708049152e29e43f2801915aa009c354805115a6010c2d8851f02621db400682550a7206d2013c01915aa1f9456d8ae115ba00c42cc887518090076000801701d61d5c572801915aa160400e827d004e00fc01b8343189200cc56b40378d6236c443580630b9d009e3588adb1042026c413806315cd00760758ae500322b5400080170692009c354801d1d8a1bd404c84ad0ca603ac572801915aa000400b80270b761e9c6fa40338002005c1a186871be1005656b800d001e37c2000c001002316646fa4001802200042cd40118066208462e809a8003201c0008ae101d62b9400c8ad50b7614dc13480110d52069c56c401181d62b9400c8ad5006607dc008827c8003201c019879904422b5400c8ae5000251245684001900e00cc3cc822115aa0064572800115ba2b6c00b8a790b4e00dc5598337084e15ec569806b0bfe2b6400a84470bd60d148a285f6806f00cc56d801714f20fac3cc822115aa2b640298acf0c0a3dc2019c06f00322b542e585810fb600cc01b81990a6e06f42dc8bfb0d12031201bc06f00322b5416f80291be900ce037801915aa172c60b85770b02005c01986a9009601740cc80250a6e00e408980651e8e02b4174807301b100be0178ae48037006456a40178036174400b87e080472b4404d806f05be20a4573401b8036008c3ef85c9006d00be1e78ad880472b6400d8ad500323dbc5698ae510c22b44424802315ba014c00a8acf1bea4ffc2598a97156634cc97d402380362b5400c8ae51ede043456c401b95b20cfc5688ad500322b940758ae106822a5c154806f01360ce45598303001e014c2508015159e181429f82ff011a010200bc341152e0cfc5688339156617443ed8821002e2b9456c800f003621d401d85ff00462b74017803c80470ce455985d107e614e41a083030ec6008c02b853c8047024c6e5401b801e2b9c4348ae104ae2b74011801b0a79005e2e887db029e2b6430c8016807717443ed833f001e14e41f9856b0ad2005c57288750076105c3b1845d09a900ee1a080ab0e8a00ea00bc5d10a7215ac0078341067e0ce418180eb002a0d94083837123fe02fc7ab8047002e03d42714041a7922b7201ec0eb15ca006456a85d1217e2224568833915660e243ed882115a6303454b86f703a20e9439286bb04fa00ee3878069008100c656986ef0e661e6433a8ad100322b543f289c3001a003c29c8875006229e40c98035152e21ec5598221172a2b5c6268082806b147c02789771b4100c600c8ad5181a254c54b8257156500be00c8ad527a22b442e68cb7152e2b7456d87e106720ad455940238046161200dc5cb0c1e4c3c29c80f1082e503409c4019808a00c416f8005003620a401e802f00762adc585801900ce2c0410f8a9b006a255c614809512b223c4410854b0fc60c0c513806c808b00c40cc803105be001400d88250b8236c4197403d8062006c4108e6700620b7c002801b1052112c0338031007a01fa00cc0670a960064046800c807b006c01882df000a052c2af40198062152c00c803b02961ac402a800c807700c400d82df000a052c4c140198032006c41087dc803300bc01882df000a006c41280670fca00ec19f8019158e2a345918b6915c223cc0724019807600bc03380310a961f9400687770d62014c00c403b805e00c416f80050036260c4068342805f00c416f80050036208462e808f1305006e01882df00fa00bc2e08eaf006200bc2e08067003600342a580530a7a1ac403e80cf00760b7c00280590a82087c042803c805f00c4033801b001a152c029853d0d6201f4067803b05be001402c8541043e00bc6eb8045010200f6043891d0d7e1114591803d1601021e4c990a70895020635986b10f7a00e4079864901a900ee02c801b0d6201f4033854b007631ca03ec6a90037021400d405590da31740298dd723b60ccc040807d012e0694347805522fa4a1c0cf4081874e08141d49125097a47443e18081090e01dc46682c2810b00bc9b6803080fb0bec17980850b79006e02c802f0fca152c01882df000a006c04385c1001a014c60b84b300fa264c6c587cd062d01f602c806700620b7c002891d0f9a1392022c21f18e62c2c01e8b688037) (q (ReplayFast.packedGroup 5 0x1aa41fa823f02e2148c09f812101da159c8f240018022006456a85370b760054006800915a6000454b800b15c21bf4001802315a2005c53c8675009e00d40138031121e4f9457290e502d633643024019801a002c5708001152e005c53c800915a6010c001802315a200442b9800702c2270c00c85ab15ca01bc03a8adb159e006c45d890d128e037c76c833111620dd4064401b80122b4c0058ae1003201bc56d851f002e29e42d5800315a2000454b82a90dfa010c4b988d9123e151469c8901092a1af456e4015801a002c570800915a6000c568801100022a5c00b8a7918921f743f08ad50b2a170400c8adb15ca212403a8ae70c0a007c8728add0a8a2432006c00b15c2000454b801714f20024569804300060504568801115660d0c62487e115aa16542e080b515b6211433d88bb0a8a2b72005c00300460044000801701d62b9400c803f01f62b52004c0030046004400080171a9e0d0c00480eb007e2b92004c017000600040088d4f068600cc03040038022005c00190ef0b5d000e003801118862b6c0008a97002e29e456980430b620024430885510d62b9457080190dfa147c56a85bb0a6e00dc559800307a61252001c91b000614f402d800c8013004400480eb15ca313c00d40098022001c03b80790002005c0048add0d520b443ee8c4f188e2f840a28ad5031e3a6c00c81b715ca23f482f8796801300446218adb15c2002c5698001152e005c53c8009006e2b5400c880b15ca2b7c1e7802c801720ec4178ae520be2b9a004c0070022310c56d8ad300022a5c00b8a79156619ec56a862d15c2008471d853d00b62b62003c01d15c2001c011802f104a20ec57382df15b5001e004800715aa006401740078012007400b80070b5e301456b88551be1001e2a58009003a2b845698039156600840058add002a2b6c01485ed00022a5c37e81d10e660e941c8838f002e29e456b85a113863bfc4ab8bb51242265478180070fd1005600e800915a600e40108001152e005c5598ae100162b7437e8a79008616c428f80f912423c0c249843708d200542dd8537075e163a005c01d00122b4c01c802115662b840008a970dfa005c53c80430d5201fc56d85b10a3e00ac2dd853705a20ac40bb84690926246c005853d07360abc006402b803a2b845698039001201fc56d851f002e29e42d886a90042000454b862d15661bf402189c3028e04f40fa8099086e115c24a8f691236248c48f84ef189a23744a38f89041e0a7c06b402195662b840008a9715a61bf400b8a7900862b9403788611d6e2b6c56f802b0b62046c56e86a90fb6313c09e8099086e158422e80211856) (ReplayFast.packedGroup 1 0x18a4d0026003c00287cd0001000e00780128003002c0048011000e01e400b800d002a006456a85bb0a6e000456d80250caa067428780cd0b7a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2474030 : (runProg 6 (evenMask 217) (s2474030,get4 s2474030 0) p2474030).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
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
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1332 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1341 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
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
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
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
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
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
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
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
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h45 h58 h59 h91 h115 h116 h122 h125
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2474030 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3207 u122 122) u125 125),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z945 u91 91),Z3944,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1620,Z2340⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3321,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u7 Z1127 7),Z4021,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u115 Z1789 115),Z2459⟩,⟨⟨Z557,Z3593,Z557,Z557⟩,⟨(R Z1343 u25 25),Z4090,(R Z1343 u25 25),(R Z1343 u25 25)⟩,(R u71 Z1994 71),Z2700⟩,⟨⟨(R u71 Z732 71),Z3861,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1490,Z4166,Z1490,Z1490⟩,Z2203,(R u115 Z2838 115)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3264,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z999 u116 116),Z3964,(R Z999 u116 116),(R Z999 u116 116)⟩,(R (R Z1661 u41 41) u49 49),Z2366⟩,⟨⟨(R u65 Z408 65),Z3382,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1172,Z4038,Z1172,Z1172⟩,Z1836,Z2483⟩,⟨⟨Z579,Z3658,Z579,Z579⟩,⟨Z1390,Z4108,Z1390,Z1390⟩,Z2038,(R Z2751 u125 125)⟩,⟨⟨Z775,Z3883,Z775,Z775⟩,Z1514,Z2232,Z2881⟩⟩,⟨⟨⟨Z141,Z3281,Z141,Z141⟩,⟨Z1043,(R Z3986 u91 91),Z1043,Z1043⟩,Z1704,Z2389⟩,⟨⟨Z453,Z3441,Z453,Z453⟩,⟨Z1210,Z4055,Z1210,Z1210⟩,Z1892,(R (R Z2563 u49 49) u58 58)⟩,⟨⟨Z633,Z3758,Z633,Z633⟩,⟨Z1421,Z4125,Z1421,Z1421⟩,(R u121 Z2104 121),Z2780⟩,⟨⟨(R u65 Z837 65),Z3908,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1534,Z2255,(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3303,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u70 Z1089 70),Z4002,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1742,Z2422⟩,⟨⟨Z501,Z3524,Z501,Z501⟩,⟨Z1296,(R Z4073 u91 91),Z1296,Z1296⟩,(R u70 Z1944 70),(R u115 Z2639 115)⟩,⟨⟨Z686,Z3806,Z686,Z686⟩,⟨Z1466,Z4144,Z1466,Z1466⟩,Z2154,Z2800⟩,⟨⟨Z878,Z3924,Z878,Z878⟩,(R Z1581 u91 91),Z2304,(R (R (R Z3102 u116 116) u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u59 Z3228 59),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z963,(R Z3950 u91 91),Z963,Z963⟩,Z1624,Z2345⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3335,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u71 Z1144 71),Z4025,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1812,Z2464⟩,⟨⟨Z563,Z3615,Z563,Z563⟩,⟨Z1378,Z4094,Z1378,Z1378⟩,(R u71 Z2002 71),(R (R Z2725 u49 49) u61 61)⟩,⟨⟨Z746,Z3866,Z746,Z746⟩,Z1494,Z2214,(R u115 Z2843 115)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3268,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z1003 u116 116),Z3972,(R Z1003 u116 116),(R Z1003 u116 116)⟩,(R u65 Z1676 65),Z2371⟩,⟨⟨Z421,Z3388,Z421,Z421⟩,⟨Z1181,Z4043,Z1181,Z1181⟩,(R Z1848 u116 116),(R u121 (R u115 Z2516 115) 121)⟩,⟨⟨Z607,Z3670,Z607,Z607⟩,⟨Z1394,Z4112,Z1394,Z1394⟩,Z2051,Z2755⟩,⟨⟨Z786,Z3895,Z786,Z786⟩,Z1519,Z2237,Z2887⟩⟩,⟨⟨⟨Z188,Z3291,Z188,Z188⟩,⟨(R Z1053 u69 69),Z3990,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1715,Z2409⟩,⟨⟨Z460,Z3471,Z460,Z460⟩,⟨(R u121 Z1249 121),Z4060,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R Z1902 u69 69),Z2573⟩,⟨⟨(R u6 Z653 6),Z3762,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R Z1426 u91 91),Z4130,(R Z1426 u91 91),(R Z1426 u91 91)⟩,Z2112,Z2784⟩,⟨⟨Z849,Z3912,Z849,Z849⟩,Z1539,Z2259,(R u59 (R u57 Z3003 57) 59)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3307,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1097 70),Z4008,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1746,Z2429⟩,⟨⟨(R Z521 u91 91),Z3564,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨Z1303,Z4077,Z1303,Z1303⟩,(R u70 Z1950 70),(R (R (R u115 Z2645 115) u116 116) u123 123)⟩,⟨⟨(R u7 Z701 7),Z3817,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R Z1477 u125 125),Z4149,(R Z1477 u125 125),(R Z1477 u125 125)⟩,(R Z2164 u122 122),Z2804⟩,⟨⟨Z886,Z3931,Z886,Z886⟩,(R Z1586 u91 91),Z2311,(R (R Z3179 u58 58) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3246,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z977,Z3954,Z977,Z977⟩,Z1634,Z2357⟩,⟨⟨Z368,Z3352,Z368,Z368⟩,⟨(R u71 Z1152 71),Z4030,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1823,Z2469⟩,⟨⟨Z567,Z3619,Z567,Z567⟩,⟨Z1382,Z4099,Z1382,Z1382⟩,Z2011,Z2736⟩,⟨⟨Z755,Z3875,Z755,Z755⟩,Z1500,(R Z2221 u123 123),Z2847⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3273,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1022,Z3977,Z1022,Z1022⟩,(R u65 Z1684 65),Z2377⟩,⟨⟨Z433,Z3424,Z433,Z433⟩,⟨Z1193,Z4047,Z1193,Z1193⟩,Z1852,(R u121 (R u115 Z2525 115) 121)⟩,⟨⟨Z616,Z3710,Z616,Z616⟩,⟨Z1413,Z4116,Z1413,Z1413⟩,Z2061,Z2762⟩,⟨⟨(R u1 Z798 1),Z3899,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1525,Z2241,(R Z2906 u116 116)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3295,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u6 Z1063 6),Z3994,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1722,Z2413⟩,⟨⟨Z469,Z3495,Z469,Z469⟩,⟨(R u121 Z1261 121),(R Z4064 u91 91),(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u6 Z1920 6),(R (R Z2588 u116 116) u122 122)⟩,⟨⟨(R u70 Z668 70),Z3776,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R (R Z1453 u25 25) u61 61),(R Z4135 u45 45),(R (R Z1453 u25 25) u61 61),(R (R Z1453 u25 25) u61 61)⟩,(R (R Z2140 u41 41) u58 58),Z2788⟩,⟨⟨Z860,Z3916,Z860,Z860⟩,Z1547,Z2265,Z3052⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3311,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1103 70),Z4013,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1773,Z2433⟩,⟨⟨Z527,Z3570,Z527,Z527⟩,⟨Z1312,(R Z4081 u45 45),Z1312,Z1312⟩,(R u7 Z1967 7),Z2660⟩,⟨⟨(R u71 Z717 71),Z3828,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1481,Z4158,Z1481,Z1481⟩,(R Z2169 u122 122),Z2809⟩,⟨⟨Z895,Z3935,Z895,Z895⟩,Z1610,Z2320,(R (R Z3183 u58 58) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z3259 u123 123) u125 125),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z985,Z3959,Z985,Z985⟩,Z1638,Z2361⟩,⟨⟨(R u65 Z399 65),Z3375,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1158,Z4034,Z1158,Z1158⟩,Z1827,Z2474⟩,⟨⟨Z575,Z3651,Z575,Z575⟩,⟨Z1386,Z4103,Z1386,Z1386⟩,Z2022,Z2745⟩,⟨⟨Z768,Z3879,Z768,Z768⟩,Z1510,Z2225,Z2859⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3277,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1035,Z3981,Z1035,Z1035⟩,Z1695,Z2381⟩,⟨⟨Z443,Z3434,Z443,Z443⟩,⟨Z1200,Z4051,Z1200,Z1200⟩,Z1883,(R u121 Z2532 121)⟩,⟨⟨Z625,Z3719,Z625,Z625⟩,⟨Z1417,Z4121,Z1417,Z1417⟩,(R u121 Z2096 121),Z2768⟩,⟨⟨(R u65 Z828 65),Z3903,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1530,Z2251,(R Z2910 u116 116)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3299,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u6 Z1073 6),(R Z3998 u45 45),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1731,Z2418⟩,⟨⟨Z477,Z3512,Z477,Z477⟩,⟨(R (R Z1292 u25 25) u58 58),(R (R Z4068 u45 45) u91 91),(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,(R u70 Z1935 70),(R (R Z2593 u116 116) u122 122)⟩,⟨⟨(R u70 Z676 70),Z3783,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1459,(R Z4139 u45 45),Z1459,Z1459⟩,Z2145,Z2793⟩,⟨⟨Z872,Z3920,Z872,Z872⟩,Z1569,Z2269,Z3097⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3317,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u7 Z1116 7),(R Z4017 u91 91),(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u115 Z1778 115),Z2449⟩,⟨⟨Z551,Z3577,Z551,Z551⟩,⟨(R Z1320 u122 122),Z4086,(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z1979,Z2664⟩,⟨⟨(R u71 Z726 71),Z3832,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1485,Z4162,Z1485,Z1485⟩,(R Z2192 u41 41),Z2834⟩,⟨⟨Z925,Z3940,Z925,Z925⟩,Z1614,(R Z2326 u125 125),Z3200⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3209 u122 122) u125 125),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z951,Z3946,Z951,Z951⟩,Z1621,Z2341⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3328,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u7 Z1130 7),Z4022,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1794,Z2460⟩,⟨⟨Z559,Z3596,Z559,Z559⟩,⟨Z1375,Z4091,Z1375,Z1375⟩,(R u71 Z1997 71),(R (R Z2721 u49 49) u61 61)⟩,⟨⟨Z735,Z3862,Z735,Z735⟩,⟨Z1491,Z4167,Z1491,Z1491⟩,Z2205,(R u115 Z2839 115)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3265,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z1000 u116 116),Z3965,(R Z1000 u116 116),(R Z1000 u116 116)⟩,(R u65 Z1670 65),Z2367⟩,⟨⟨(R u65 Z409 65),Z3384,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨Z1174,(R Z4039 u45 45),Z1174,Z1174⟩,Z1840,Z2484⟩,⟨⟨Z580,Z3660,Z580,Z580⟩,⟨Z1391,Z4109,Z1391,Z1391⟩,Z2042,(R Z2752 u125 125)⟩,⟨⟨Z777,Z3884,Z777,Z777⟩,Z1516,Z2234,Z2883⟩⟩,⟨⟨⟨Z161,Z3282,Z161,Z161⟩,⟨Z1045,Z3987,Z1045,Z1045⟩,Z1705,Z2390⟩,⟨⟨Z454,Z3443,Z454,Z454⟩,⟨Z1212,Z4056,Z1212,Z1212⟩,Z1895,(R (R Z2565 u49 49) u58 58)⟩,⟨⟨(R u6 Z642 6),Z3759,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R Z1422 u91 91),Z4127,(R Z1422 u91 91),(R Z1422 u91 91)⟩,(R u121 Z2106 121),Z2781⟩,⟨⟨Z840,(R Z3909 u91 91),Z840,Z840⟩,Z1535,Z2256,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3304,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u70 Z1091 70),Z4005,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1743,Z2424⟩,⟨⟨Z504,Z3545,Z504,Z504⟩,⟨Z1297,(R Z4074 u91 91),Z1297,Z1297⟩,(R u70 Z1946 70),(R (R (R u115 Z2641 115) u116 116) u123 123)⟩,⟨⟨(R u7 Z688 7),Z3808,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1468,Z4145,Z1468,Z1468⟩,Z2156,Z2801⟩,⟨⟨Z880,Z3925,Z880,Z880⟩,(R Z1582 u91 91),Z2306,(R (R Z3103 u116 116) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3231,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z973,Z3951,Z973,Z973⟩,Z1626,(R Z2351 u45 45)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3337,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z1146 71),Z4027,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1818,Z2466⟩,⟨⟨Z564,Z3616,Z564,Z564⟩,⟨Z1379,Z4095,Z1379,Z1379⟩,(R u71 Z2003 71),Z2729⟩,⟨⟨Z749,Z3868,Z749,Z749⟩,Z1496,(R Z2217 u123 123),(R u115 Z2844 115)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3269,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1004,Z3973,Z1004,Z1004⟩,(R u65 Z1679 65),Z2372⟩,⟨⟨Z424,Z3390,Z424,Z424⟩,⟨Z1184,Z4044,Z1184,Z1184⟩,(R Z1849 u116 116),(R u121 Z2519 121)⟩,⟨⟨Z609,Z3683,Z609,Z609⟩,⟨Z1395,Z4113,Z1395,Z1395⟩,Z2054,Z2756⟩,⟨⟨Z787,Z3896,Z787,Z787⟩,Z1520,Z2238,Z2888⟩⟩,⟨⟨⟨Z189,Z3292,Z189,Z189⟩,⟨(R Z1056 u69 69),Z3991,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1716,Z2410⟩,⟨⟨Z463,Z3472,Z463,Z463⟩,⟨(R u121 Z1251 121),Z4061,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R Z1904 u69 69),Z2574⟩,⟨⟨(R u70 Z661 70),Z3763,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1428,Z4131,Z1428,Z1428⟩,Z2117,Z2785⟩,⟨⟨Z854,Z3913,Z854,Z854⟩,Z1540,Z2261,(R u59 (R u57 Z3011 57) 59)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3308,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1099 70),Z4009,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1748,Z2430⟩,⟨⟨(R Z524 u91 91),Z3566,(R Z524 u91 91),(R Z524 u91 91)⟩,⟨Z1306,Z4078,Z1306,Z1306⟩,(R u70 Z1951 70),(R (R u115 Z2646 115) u123 123)⟩,⟨⟨(R u7 Z704 7),Z3823,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R Z1478 u125 125),Z4150,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R Z2166 u122 122),Z2805⟩,⟨⟨Z889,Z3932,Z889,Z889⟩,Z1587,Z2313,(R (R Z3180 u58 58) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3247,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z978,Z3955,Z978,Z978⟩,Z1635,Z2358⟩,⟨⟨(R u1 Z370 1),Z3353,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1153 71),Z4031,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1824,Z2471⟩,⟨⟨Z568,Z3620,Z568,Z568⟩,⟨Z1383,Z4100,Z1383,Z1383⟩,Z2013,Z2738⟩,⟨⟨Z758,Z3876,Z758,Z758⟩,Z1506,(R Z2222 u123 123),(R u115 Z2849 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3274,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1025 u5 5),Z3978,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u65 Z1685 65),Z2378⟩,⟨⟨Z434,Z3427,Z434,Z434⟩,⟨Z1194,(R Z4048 u91 91),Z1194,Z1194⟩,Z1855,(R u121 (R u115 Z2528 115) 121)⟩,⟨⟨Z618,Z3712,Z618,Z618⟩,⟨Z1414,Z4118,Z1414,Z1414⟩,Z2062,Z2764⟩,⟨⟨(R u65 Z821 65),Z3900,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1526,Z2242,(R Z2907 u116 116)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3296,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u6 Z1067 6),Z3995,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1724,Z2414⟩,⟨⟨Z472,Z3498,Z472,Z472⟩,⟨(R Z1263 u91 91),(R Z4065 u91 91),(R Z1263 u91 91),(R Z1263 u91 91)⟩,(R u6 Z1923 6),(R (R Z2589 u116 116) u122 122)⟩,⟨⟨(R u70 Z670 70),Z3778,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1455,(R Z4136 u45 45),Z1455,Z1455⟩,(R (R Z2141 u41 41) u58 58),Z2790⟩,⟨⟨Z863,Z3917,Z863,Z863⟩,Z1562,Z2266,(R u59 Z3060 59)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3313,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1105,Z4014,Z1105,Z1105⟩,Z1774,Z2434⟩,⟨⟨Z533,Z3572,Z533,Z533⟩,⟨(R Z1317 u122 122),Z4082,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u7 Z1973 7),Z2661⟩,⟨⟨(R u71 Z720 71),Z3829,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1482,Z4159,Z1482,Z1482⟩,Z2170,Z2810⟩,⟨⟨Z896,Z3936,Z896,Z896⟩,Z1611,(R Z2323 u125 125),(R Z3184 u58 58)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z3260 u123 123) u125 125),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z988,Z3960,Z988,Z988⟩,Z1639,Z2362⟩,⟨⟨(R u65 Z402 65),Z3376,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1163,Z4035,Z1163,Z1163⟩,Z1829,Z2475⟩,⟨⟨Z576,Z3653,Z576,Z576⟩,⟨Z1387,(R Z4104 u45 45),Z1387,Z1387⟩,Z2023,(R Z2747 u125 125)⟩,⟨⟨Z769,Z3880,Z769,Z769⟩,Z1511,Z2227,Z2865⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3278,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1037,Z3982,Z1037,Z1037⟩,Z1696,Z2382⟩,⟨⟨Z446,Z3436,Z446,Z446⟩,⟨Z1202,Z4052,Z1202,Z1202⟩,Z1884,Z2541⟩,⟨⟨(R Z627 u69 69),Z3746,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1418,Z4122,Z1418,Z1418⟩,(R u121 Z2098 121),Z2770⟩,⟨⟨(R u65 Z830 65),Z3904,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1531,Z2252,(R Z2911 u116 116)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3300,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u6 Z1074 6),Z3999,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1733,Z2419⟩,⟨⟨Z484,Z3514,Z484,Z484⟩,⟨(R (R Z1293 u25 25) u58 58),(R Z4069 u91 91),(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,(R u70 Z1938 70),(R u115 Z2632 115)⟩,⟨⟨(R u70 Z677 70),Z3801,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1460,Z4140,Z1460,Z1460⟩,Z2147,Z2794⟩,⟨⟨Z873,(R Z3921 u45 45),Z873,Z873⟩,Z1570,Z2271,(R (R (R Z3099 u116 116) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3318,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1118 7),Z4018,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u115 Z1780 115),Z2450⟩,⟨⟨Z552,Z3583,Z552,Z552⟩,⟨(R Z1321 u122 122),Z4087,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u71 Z1988 71),Z2665⟩,⟨⟨(R u71 Z727 71),Z3854,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1486,Z4163,Z1486,Z1486⟩,Z2198,Z2835⟩,⟨⟨(R u115 Z928 115),Z3941,(R u115 Z928 115),(R u115 Z928 115)⟩,Z1615,(R Z2327 u125 125),Z3204⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z3210 u122 122),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z952,Z3948,Z952,Z952⟩,Z1622,Z2342⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3331,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u71 Z1139 71),(R Z4023 u45 45),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1799,Z2461⟩,⟨⟨Z560,Z3602,Z560,Z560⟩,⟨Z1376,Z4092,Z1376,Z1376⟩,(R u71 Z1999 71),(R (R Z2722 u49 49) u61 61)⟩,⟨⟨Z739,Z3863,Z739,Z739⟩,Z1492,Z2207,Z2840⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3266,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z1001 u116 116),Z3966,(R Z1001 u116 116),(R Z1001 u116 116)⟩,(R u65 Z1673 65),Z2368⟩,⟨⟨(R u65 Z411 65),Z3385,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1176,Z4040,Z1176,Z1176⟩,(R Z1846 u116 116),Z2485⟩,⟨⟨(R Z601 u5 5),Z3661,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1392,Z4110,Z1392,Z1392⟩,Z2043,Z2753⟩,⟨⟨Z781,Z3885,Z781,Z781⟩,Z1517,Z2235,Z2884⟩⟩,⟨⟨⟨Z162,Z3283,Z162,Z162⟩,⟨Z1048,Z3988,Z1048,Z1048⟩,Z1707,Z2392⟩,⟨⟨Z457,Z3446,Z457,Z457⟩,⟨Z1213,Z4058,Z1213,Z1213⟩,(R Z1900 u69 69),(R (R Z2566 u49 49) u58 58)⟩,⟨⟨(R u6 Z647 6),Z3760,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1423 u91 91),Z4128,(R Z1423 u91 91),(R Z1423 u91 91)⟩,(R u121 Z2107 121),Z2782⟩,⟨⟨Z845,(R Z3910 u91 91),Z845,Z845⟩,Z1536,Z2257,(R u59 (R u57 Z3000 57) 59)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3305,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u70 Z1093 70),Z4006,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1744,Z2425⟩,⟨⟨Z507,Z3546,Z507,Z507⟩,⟨Z1298,(R Z4075 u91 91),Z1298,Z1298⟩,(R u70 Z1947 70),(R (R (R u115 Z2642 115) u116 116) u123 123)⟩,⟨⟨(R u7 Z695 7),Z3809,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1471,Z4146,Z1471,Z1471⟩,Z2158,Z2802⟩,⟨⟨Z882,Z3926,Z882,Z882⟩,(R Z1583 u91 91),Z2307,Z3158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3235 u61 61),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z975,Z3952,Z975,Z975⟩,Z1628,(R Z2354 u45 45)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3339,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1148 71),Z4028,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1820,Z2467⟩,⟨⟨Z565,Z3617,Z565,Z565⟩,⟨Z1380,Z4097,Z1380,Z1380⟩,(R u71 Z2004 71),Z2730⟩,⟨⟨Z751,Z3873,Z751,Z751⟩,Z1497,(R Z2219 u123 123),(R u115 Z2845 115)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3270,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1013,Z3974,Z1013,Z1013⟩,(R u65 Z1681 65),Z2374⟩,⟨⟨Z425,Z3415,Z425,Z425⟩,⟨Z1186,Z4045,Z1186,Z1186⟩,(R Z1850 u116 116),(R u121 Z2522 121)⟩,⟨⟨Z610,Z3707,Z610,Z610⟩,⟨Z1400,(R Z4114 u45 45),Z1400,Z1400⟩,Z2059,Z2758⟩,⟨⟨Z789,Z3897,Z789,Z789⟩,Z1522,Z2239,Z2889⟩⟩,⟨⟨⟨Z190,Z3293,Z190,Z190⟩,⟨Z1057,Z3992,Z1057,Z1057⟩,Z1720,Z2411⟩,⟨⟨Z466,Z3488,Z466,Z466⟩,⟨(R u121 Z1252 121),Z4062,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u6 Z1912 6),Z2577⟩,⟨⟨(R u70 Z664 70),Z3764,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R (R Z1450 u25 25) u61 61),(R Z4132 u45 45),(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩,Z2135,Z2786⟩,⟨⟨Z856,Z3914,Z856,Z856⟩,Z1541,Z2263,(R u59 (R u57 Z3012 57) 59)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3309,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1100 70),Z4010,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1751,Z2431⟩,⟨⟨(R Z525 u91 91),Z3568,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨Z1307,Z4079,Z1307,Z1307⟩,Z1952,Z2658⟩,⟨⟨(R u7 Z706 7),Z3826,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R Z1479 u125 125),Z4151,(R Z1479 u125 125),(R Z1479 u125 125)⟩,(R Z2167 u122 122),Z2806⟩,⟨⟨Z892,Z3933,Z892,Z892⟩,Z1598,Z2315,(R (R Z3181 u58 58) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3257,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z979,Z3956,Z979,Z979⟩,Z1636,Z2359⟩,⟨⟨(R u1 Z373 1),Z3372,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u71 Z1155 71),Z4032,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1825,Z2472⟩,⟨⟨Z569,Z3629,Z569,Z569⟩,⟨Z1384,Z4101,Z1384,Z1384⟩,Z2016,Z2739⟩,⟨⟨Z760,Z3877,Z760,Z760⟩,Z1508,Z2223,(R u115 Z2850 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3275,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1027 u5 5),Z3979,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1687,Z2379⟩,⟨⟨Z437,Z3432,Z437,Z437⟩,⟨Z1196,Z4049,Z1196,Z1196⟩,(R (R Z1874 u5 5) u45 45),(R u121 (R u115 Z2529 115) 121)⟩,⟨⟨Z619,Z3713,Z619,Z619⟩,⟨Z1415,Z4119,Z1415,Z1415⟩,Z2063,Z2765⟩,⟨⟨(R u65 Z824 65),Z3901,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1528,Z2243,(R Z2908 u116 116)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3297,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u6 Z1069 6),Z3996,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1725,Z2415⟩,⟨⟨Z473,Z3509,Z473,Z473⟩,⟨Z1269,(R Z4066 u91 91),Z1269,Z1269⟩,(R u6 Z1924 6),(R (R Z2591 u116 116) u122 122)⟩,⟨⟨(R u70 Z673 70),Z3780,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1456,(R Z4137 u45 45),Z1456,Z1456⟩,(R (R Z2142 u41 41) u58 58),Z2791⟩,⟨⟨Z866,Z3918,Z866,Z866⟩,Z1563,Z2267,(R u59 Z3062 59)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3314,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1110,Z4015,Z1110,Z1110⟩,(R u115 Z1775 115),Z2435⟩,⟨⟨Z534,Z3574,Z534,Z534⟩,⟨(R Z1318 u122 122),Z4083,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u7 Z1976 7),Z2662⟩,⟨⟨(R u71 Z721 71),Z3830,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1483,Z4160,Z1483,Z1483⟩,(R u59 Z2180 59),Z2815⟩,⟨⟨Z898,Z3937,Z898,Z898⟩,Z1612,Z2324,Z3198⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3262 u123 123),Z35,Z35⟩,⟨Z989,(R Z3961 u45 45),Z989,Z989⟩,Z1640,Z2363⟩,⟨⟨(R u65 Z403 65),Z3378,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨Z1168,Z4036,Z1168,Z1168⟩,Z1830,Z2479⟩,⟨⟨Z577,Z3654,Z577,Z577⟩,⟨Z1388,Z4105,Z1388,Z1388⟩,Z2025,(R Z2748 u125 125)⟩,⟨⟨Z771,Z3881,Z771,Z771⟩,Z1512,Z2228,Z2866⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3279,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1039,Z3984,Z1039,Z1039⟩,Z1698,Z2387⟩,⟨⟨Z450,Z3437,Z450,Z450⟩,⟨Z1204,Z4053,Z1204,Z1204⟩,Z1886,Z2560⟩,⟨⟨(R Z628 u69 69),Z3756,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1419,(R Z4123 u45 45),Z1419,Z1419⟩,(R u121 Z2100 121),Z2771⟩,⟨⟨(R u65 Z832 65),Z3906,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1532,Z2253,(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3301,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u6 Z1077 6),Z4000,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1736,Z2420⟩,⟨⟨Z495,Z3515,Z495,Z495⟩,⟨(R (R Z1294 u25 25) u58 58),(R Z4070 u91 91),(R (R Z1294 u25 25) u58 58),(R (R Z1294 u25 25) u58 58)⟩,(R u70 Z1940 70),(R u115 Z2633 115)⟩,⟨⟨(R u70 Z679 70),Z3803,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1462,Z4142,Z1462,Z1462⟩,Z2150,Z2796⟩,⟨⟨Z875,(R Z3922 u45 45),Z875,Z875⟩,Z1575,Z2274,(R (R (R Z3100 u116 116) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3319,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u7 Z1120 7),Z4019,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u115 Z1784 115),Z2456⟩,⟨⟨Z553,Z3589,Z553,Z553⟩,⟨(R u59 Z1332 59),Z4088,(R u59 Z1332 59),(R u59 Z1332 59)⟩,(R u71 Z1991 71),Z2666⟩,⟨⟨(R u71 Z729 71),Z3859,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1487,Z4164,Z1487,Z1487⟩,Z2200,Z2836⟩,⟨⟨(R u115 Z931 115),Z3942,(R u115 Z931 115),(R u115 Z931 115)⟩,Z1617,(R Z2328 u125 125),(R (R Z3205 u122 122) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3211,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z962,(R Z3949 u91 91),Z962,Z962⟩,Z1623,Z2343⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3333,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u71 Z1142 71),Z4024,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1811,Z2462⟩,⟨⟨Z561,Z3613,Z561,Z561⟩,⟨Z1377,(R Z4093 u45 45),Z1377,Z1377⟩,(R u71 Z2000 71),(R Z2724 u61 61)⟩,⟨⟨Z745,Z3864,Z745,Z745⟩,Z1493,Z2211,Z2841⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3267,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z1002 u116 116),Z3970,(R Z1002 u116 116),(R Z1002 u116 116)⟩,(R u65 Z1675 65),Z2369⟩,⟨⟨Z417,Z3386,Z417,Z417⟩,⟨Z1178,Z4041,Z1178,Z1178⟩,Z1847,Z2486⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3663,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,⟨Z1393,Z4111,Z1393,Z1393⟩,Z2045,Z2754⟩,⟨⟨Z784,Z3886,Z784,Z784⟩,Z1518,Z2236,Z2885⟩⟩,⟨⟨⟨Z187,Z3284,Z187,Z187⟩,⟨(R Z1051 u69 69),Z3989,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1710,(R Z2408 u45 45)⟩,⟨⟨Z459,Z3469,Z459,Z459⟩,⟨Z1214,Z4059,Z1214,Z1214⟩,(R Z1901 u69 69),(R Z2567 u58 58)⟩,⟨⟨(R u6 Z650 6),Z3761,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1424 u91 91),Z4129,(R Z1424 u91 91),(R Z1424 u91 91)⟩,(R u121 Z2109 121),Z2783⟩,⟨⟨Z847,Z3911,Z847,Z847⟩,Z1538,Z2258,(R u59 (R u57 Z3002 57) 59)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3306,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u70 Z1095 70),Z4007,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1745,Z2427⟩,⟨⟨Z513,Z3563,Z513,Z513⟩,⟨Z1301,(R Z4076 u91 91),Z1301,Z1301⟩,(R u70 Z1949 70),(R (R (R u115 Z2644 115) u116 116) u123 123)⟩,⟨⟨(R u7 Z697 7),Z3816,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R Z1476 u125 125),Z4148,(R Z1476 u125 125),(R Z1476 u125 125)⟩,Z2161,Z2803⟩,⟨⟨Z884,Z3930,Z884,Z884⟩,(R Z1585 u91 91),Z2309,Z3178⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3245,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z976,Z3953,Z976,Z976⟩,Z1630,Z2356⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3341,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1150 71),Z4029,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1821,Z2468⟩,⟨⟨Z566,Z3618,Z566,Z566⟩,⟨Z1381,Z4098,Z1381,Z1381⟩,Z2005,Z2733⟩,⟨⟨Z752,Z3874,Z752,Z752⟩,Z1499,(R Z2220 u123 123),Z2846⟩⟩,⟨⟨⟨Z88,Z3272,Z88,Z88⟩,⟨Z1019,Z3976,Z1019,Z1019⟩,(R u65 Z1682 65),Z2376⟩,⟨⟨Z431,Z3417,Z431,Z431⟩,⟨Z1187,Z4046,Z1187,Z1187⟩,(R Z1851 u116 116),(R u121 Z2523 121)⟩,⟨⟨Z613,Z3708,Z613,Z613⟩,⟨Z1412,Z4115,Z1412,Z1412⟩,Z2060,Z2759⟩,⟨⟨Z791,Z3898,Z791,Z791⟩,Z1523,Z2240,Z2893⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3294,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u6 Z1060 6),Z3993,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1721,Z2412⟩,⟨⟨Z468,Z3491,Z468,Z468⟩,⟨(R u121 Z1260 121),(R Z4063 u91 91),(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u6 Z1918 6),Z2586⟩,⟨⟨(R u70 Z667 70),Z3775,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R (R Z1451 u25 25) u61 61),(R Z4133 u45 45),(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩,(R (R Z2138 u41 41) u58 58),Z2787⟩,⟨⟨Z858,Z3915,Z858,Z858⟩,Z1545,Z2264,(R u59 (R u57 Z3015 57) 59)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3310,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1102 70),Z4012,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1772 u51 51),Z2432⟩,⟨⟨(R Z526 u91 91),Z3569,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨Z1309,Z4080,Z1309,Z1309⟩,Z1958,Z2659⟩,⟨⟨(R u71 Z714 71),Z3827,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R Z1480 u125 125),Z4152,(R Z1480 u125 125),(R Z1480 u125 125)⟩,(R Z2168 u122 122),Z2808⟩,⟨⟨Z894,Z3934,Z894,Z894⟩,Z1609,Z2317,(R Z3182 u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z3258 u123 123) u125 125),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z982,Z3958,Z982,Z982⟩,Z1637,Z2360⟩,⟨⟨(R u65 Z396 65),Z3373,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1156 71),(R Z4033 u91 91),(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1826,Z2473⟩,⟨⟨Z574,Z3632,Z574,Z574⟩,⟨Z1385,Z4102,Z1385,Z1385⟩,Z2019,Z2742⟩,⟨⟨Z766,Z3878,Z766,Z766⟩,Z1509,Z2224,Z2856⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3276,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1034,Z3980,Z1034,Z1034⟩,Z1693,Z2380⟩,⟨⟨Z440,Z3433,Z440,Z440⟩,⟨Z1198,Z4050,Z1198,Z1198⟩,Z1880,(R u121 Z2531 121)⟩,⟨⟨Z622,Z3715,Z622,Z622⟩,⟨Z1416,Z4120,Z1416,Z1416⟩,(R u121 Z2093 121),Z2766⟩,⟨⟨(R u65 Z826 65),Z3902,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1529,Z2250,Z2909⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3298,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u6 Z1071 6),(R Z3997 u45 45),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1727,Z2416⟩,⟨⟨Z474,Z3510,Z474,Z474⟩,⟨(R (R Z1291 u25 25) u58 58),(R Z4067 u91 91),(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,(R u6 Z1925 6),(R Z2592 u122 122)⟩,⟨⟨(R u70 Z674 70),Z3782,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1457,(R Z4138 u45 45),Z1457,Z1457⟩,(R Z2143 u58 58),Z2792⟩,⟨⟨Z868,Z3919,Z868,Z868⟩,Z1564,Z2268,(R Z3078 u58 58)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3316,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u7 Z1113 7),Z4016,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1777,Z2448⟩,⟨⟨Z550,Z3575,Z550,Z550⟩,⟨(R Z1319 u122 122),Z4085,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u7 Z1978 7),Z2663⟩,⟨⟨(R u71 Z723 71),Z3831,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1484,Z4161,Z1484,Z1484⟩,(R u59 Z2190 59),(R u115 Z2833 115)⟩,⟨⟨(R Z921 u51 51),Z3938,(R Z921 u51 51),(R Z921 u51 51)⟩,Z1613,(R Z2325 u125 125),Z3199⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R Z3263 u123 123) u125 125),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z998,(R Z3962 u45 45),Z998,Z998⟩,(R u1 Z1647 1),Z2365⟩,⟨⟨(R u65 Z405 65),Z3380,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1170,Z4037,Z1170,Z1170⟩,Z1834,Z2482⟩,⟨⟨Z578,Z3656,Z578,Z578⟩,⟨Z1389,Z4106,Z1389,Z1389⟩,Z2028,(R Z2750 u125 125)⟩,⟨⟨Z772,Z3882,Z772,Z772⟩,Z1513,Z2230,Z2880⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3280,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1041,(R Z3985 u91 91),Z1041,Z1041⟩,Z1701,Z2388⟩,⟨⟨Z451,Z3439,Z451,Z451⟩,⟨Z1207,(R Z4054 u45 45),Z1207,Z1207⟩,Z1889,(R (R Z2562 u49 49) u58 58)⟩,⟨⟨(R Z632 u69 69),Z3757,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨Z1420,Z4124,Z1420,Z1420⟩,(R u121 Z2102 121),Z2776⟩,⟨⟨(R u65 Z835 65),Z3907,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1533,Z2254,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3302,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u70 Z1086 70),Z4001,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1741,Z2421⟩,⟨⟨Z500,Z3522,Z500,Z500⟩,⟨(R Z1295 u58 58),(R Z4072 u91 91),(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u70 Z1941 70),(R u115 Z2636 115)⟩,⟨⟨Z682,Z3805,Z682,Z682⟩,⟨Z1465,Z4143,Z1465,Z1465⟩,Z2152,Z2797⟩,⟨⟨Z876,Z3923,Z876,Z876⟩,Z1576,Z2275,(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨Z315,Z3320,Z315,Z315⟩,⟨(R u7 Z1124 7),Z4020,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u115 Z1786 115),Z2458⟩,⟨⟨Z556,Z3591,Z556,Z556⟩,⟨(R u59 Z1341 59),Z4089,(R u59 Z1341 59),(R u59 Z1341 59)⟩,(R u71 Z1993 71),Z2667⟩,⟨⟨(R u71 Z730 71),Z3860,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1488,Z4165,Z1488,Z1488⟩,Z2201,(R u115 Z2837 115)⟩,⟨⟨(R u115 Z937 115),Z3943,(R u115 Z937 115),(R u115 Z937 115)⟩,Z1618,Z2329,(R (R Z3206 u122 122) u125 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474030 ok2474030)
