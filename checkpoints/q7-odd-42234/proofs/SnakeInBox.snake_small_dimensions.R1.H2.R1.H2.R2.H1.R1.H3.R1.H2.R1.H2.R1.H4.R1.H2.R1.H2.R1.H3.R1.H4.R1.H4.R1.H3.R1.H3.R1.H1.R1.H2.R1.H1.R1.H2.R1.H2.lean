import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2464816 : Store4 := (node (node (node (node (node (lf 141841429446674) (lf 103915996881045) (lf 15101272265) (lf 3227913)) (node (lf 7969822190145161576584) (lf 139100906021021) (lf 7181475939) (lf 138554169589866)) (node (lf 29139809902627) (lf 125908377247941) (lf 59930565189709) (lf 29139809902627)) (node (lf 11879686315) (lf 14966989007) (lf 9445818464107210014896) (lf 11879686315))) (node (node (lf 1679533) (lf 4362543129) (lf 14698496154) (lf 3277089)) (node (lf 981871590655615122) (lf 4362592287) (lf 129757943210148) (lf 981871590655615122)) (node (lf 810742502202319010) (lf 44535120453701) (lf 139104127639757) (lf 810742502202319010)) (node (lf 7449468967) (lf 123709085573325) (lf 8389566517) (lf 7449468967))) (node (node (lf 46732801155093) (lf 4501275802401721630746) (lf 6510338139) (lf 3342687)) (node (lf 6375596055) (lf 141300197744825) (lf 7584161865) (lf 6375596055)) (node (lf 3837174995301750308872) (lf 120410416455883) (lf 925807) (lf 3837174995301750308872)) (node (lf 11216124835161333678124) (lf 6107586579) (lf 563017031416119356) (lf 11216124835161333678124))) (node (node (lf 2080579607) (lf 68723570860077) (lf 436900847076180048) (lf 128655343566906)) (node (lf 10625756950164884652056) (lf 13624729795) (lf 61030211084331) (lf 10625756950164884652056)) (node (lf 129204361732267) (lf 7315628109) (lf 508967238280806448) (lf 129204361732267)) (node (lf 3557187603) (lf 118761551593620) (lf 141304224686305) (lf 3557187603)))) (node (node (node (lf 13020446866) (lf 103366241058964) (lf 123709622493337) (lf 3260685)) (node (lf 50031738740763) (lf 139101174472877) (lf 7181459491) (lf 50031738740763)) (node (lf 55528894308389) (lf 1026937276964839618) (lf 68727060930661) (lf 55528894308389)) (node (lf 12685025453) (lf 16040714443) (lf 9445818463007429755056) (lf 12685025453))) (node (node (lf 1695903) (lf 31339638497305) (lf 68725718605909) (lf 3211569)) (node (lf 4093911069) (lf 516143) (lf 7449944163) (lf 4093911069)) (node (lf 3154452519) (lf 128106595147973) (lf 132507057823917) (lf 3154452519)) (node (lf 16040468655) (lf 132506252353743) (lf 1024123) (lf 16040468655))) (node (node (lf 117108257235091) (lf 105015911211163) (lf 6376087583) (lf 3219847)) (node (lf 14966595743) (lf 141300197728417) (lf 62129454227497) (lf 14966595743)) (node (lf 6789194545579406164104) (lf 129207314784459) (lf 7449960495) (lf 6789194545579406164104)) (node (lf 106114751783081) (lf 51133264076821) (lf 140754468831420) (lf 106114751783081))) (node (node (lf 10671546515) (lf 68723839311901) (lf 123710025179345) (lf 131954281152576)) (node (lf 123705863938201) (lf 55531042021443) (lf 4501501008774590709802) (lf 123705863938201)) (node (lf 102816082649251) (lf 14027432133) (lf 132507192107217) (lf 102816082649251)) (node (lf 1482805) (lf 14966907031) (lf 141304157569248) (lf 1482805)))) (node (node (node (lf 145140367032329) (lf 34088618967062) (lf 1794139) (lf 3211535)) (node (lf 102814874558611) (lf 7084401006900703232156) (lf 4280131071041755430980) (lf 102814874558611)) (node (lf 125905424130211) (lf 4899528771) (lf 68726792429613) (lf 125905424130211)) (node (lf 15906349229) (lf 8781650092566125297862) (lf 958515) (lf 15906349229))) (node (node (lf 3422724115) (lf 106115288604825) (lf 68725987057749) (lf 3342663)) (node (lf 10805813397) (lf 864796144299262110) (lf 60480119652390) (lf 10805813397)) (node (lf 96218610196643) (lf 8560262142083443769540) (lf 139104127590573) (lf 96218610196643)) (node (lf 12819226791) (lf 132506252353737) (lf 1007723) (lf 12819226791))) (node (node (lf 99516339658901) (lf 103366643761306) (lf 123710025195679) (lf 128654135607336)) (node (lf 12819095703) (lf 9445602264933595480224) (lf 132506789388457) (lf 12819095703)) (node (lf 8560118009301034123400) (lf 981897982156300482) (lf 909359) (lf 8560118009301034123400)) (node (lf 132503030833321) (lf 4280059004650550607892) (lf 8255168575) (lf 132503030833321))) (node (node (lf 88520954929301) (lf 106115557187765) (lf 141302345490593) (lf 1785946)) (node (lf 1008894837821505688) (lf 117111478853827) (lf 130857723322538) (lf 1008894837821505688)) (node (lf 837765199746654370) (lf 1695823) (lf 141303419363537) (lf 837765199746654370)) (node (lf 2213861519564692815892) (lf 1777753) (lf 3162371) (lf 2213861519564692815892)))) (node (node (node (lf 13423149193) (lf 4362543157) (lf 14899962058) (lf 3326223)) (node (lf 120407194820755) (lf 4362592315) (lf 130307766132901) (lf 120407194820755)) (node (lf 99517413531813) (lf 13893181639) (lf 132507057873069) (lf 99517413531813)) (node (lf 7449485359) (lf 62128917192777) (lf 679987) (lf 7449485359))) (node (node (lf 84672462880915) (lf 105565532782744) (lf 68725718556749) (lf 3211601)) (node (lf 4228128799) (lf 292768064666533936) (lf 1908841) (lf 4228128799)) (node (lf 1384489) (lf 8560262142083443769480) (lf 9298240007368015970476) (lf 1384489)) (node (lf 1450033) (lf 6107603027) (lf 8255266875) (lf 1450033))) (node (node (lf 810733705035423890) (lf 68723839311931) (lf 14967070879) (lf 1474612)) (node (lf 1318945) (lf 4765294659) (lf 131957033566376) (lf 1318945)) (node (lf 10994520702001000833058) (lf 5167996997) (lf 131407344681134) (lf 10994520702001000833058)) (node (lf 1080961229026328744) (lf 119311307415701) (lf 8188051518) (lf 1080961229026328744))) (node (node (lf 119307817394325) (lf 103916399665325) (lf 1153045214564843680) (lf 1867876)) (node (lf 11476967587) (lf 125908377182403) (lf 1941613) (lf 11476967587)) (node (lf 3288703013) (lf 6375989319) (lf 141303419347153) (lf 3288703013)) (node (lf 4279914870218672078868) (lf 53332287234073) (lf 3227907) (lf 4279914870218672078868))))) (node (node (node (node (lf 1335443) (lf 103366442524836) (lf 15101272217) (lf 3178765)) (node (lf 7969822190145161560200) (lf 106115557138605) (lf 876643) (lf 1966192)) (node (lf 55528894275619) (lf 954875284611965122) (lf 59930565189677) (lf 55528894275619)) (node (lf 11611234469) (lf 16040730831) (lf 8892402629997261095088) (lf 11611234469))) (node (node (lf 13691617436) (lf 3825541145) (lf 122060489179290) (lf 3195179)) (node (lf 1286173) (lf 516155) (lf 127558718357668) (lf 1286173)) (node (lf 1026915284316102818) (lf 3837319128084159971396) (lf 139104127639725) (lf 1026915284316102818)) (node (lf 7449600047) (lf 132505178595533) (lf 7852564565) (lf 7449600047))) (node (node (lf 46732801187861) (lf 4501284809600976371738) (lf 6510338127) (lf 3285391)) (node (lf 6375858207) (lf 106115691323553) (lf 7584161833) (lf 6375858207)) (node (lf 97318121824421) (lf 129206509478091) (lf 7584211023) (lf 97318121824421)) (node (lf 11216124835161333661736) (lf 1744981) (lf 563017031415988284) (lf 11216124835161333661736))) (node (node (lf 1252017190694215698) (lf 68723570860061) (lf 436900847076180000) (lf 1523770)) (node (lf 106113677910169) (lf 111063963566275) (lf 59930565173291) (lf 106113677910169)) (node (lf 102815948431523) (lf 14027432139) (lf 508967238012370992) (lf 102815948431523)) (node (lf 483379) (lf 14295793812) (lf 141304224686273) (lf 483379)))) (node (node (node (lf 40134926082057) (lf 846777897163456660) (lf 119311307448473) (lf 3293453)) (node (lf 50031738707987) (lf 139101174472861) (lf 1876069) (lf 50031738707987)) (node (lf 55528894341157) (lf 1026937276964864197) (lf 68727060930637) (lf 55528894341157)) (node (lf 15906250925) (lf 14966972615) (lf 1007733) (lf 15906250925))) (node (node (lf 1695919) (lf 106115288703145) (lf 68725718605901) (lf 3309873)) (node (lf 10805813403) (lf 516127) (lf 7449944103) (lf 10805813403)) (node (lf 335911) (lf 128107132035269) (lf 139104396091597) (lf 335911)) (node (lf 11745452199) (lf 123709085556937) (lf 8389615723) (lf 11745452199))) (node (node (lf 99516339626131) (lf 104466222637226) (lf 12913153249393756454942) (lf 1245208)) (node (lf 10671579287) (lf 7121298999747529801888) (lf 57731139051561) (lf 10671579287)) (node (lf 8560118009301034123428) (lf 129206509461699) (lf 7449960527) (lf 8560118009301034123428)) (node (lf 132503030849705) (lf 48933972254741) (lf 17181941948) (lf 132503030849705))) (node (node (lf 86871620378770) (lf 68723570810925) (lf 141302345490649) (lf 1572928)) (node (lf 123708011454621) (lf 55531042054213) (lf 130307900137643) (lf 123708011454621)) (node (lf 129204361715875) (lf 15906513101) (lf 141303419363561) (lf 129204361715875)) (node (lf 31339638579237) (lf 1826967) (lf 141304157569216) (lf 31339638579237)))) (node (node (node (lf 110512261243017) (lf 30789681332246) (lf 52233044189267) (lf 3244303)) (node (lf 120407060603027) (lf 9298023808194401632412) (lf 4280131071041755430948) (lf 120407060603027)) (node (lf 99517413499043) (lf 5302198343) (lf 132507057873125) (lf 99517413499043)) (node (lf 8707709976289488486564) (lf 1712209) (lf 1007667) (lf 8707709976289488486564))) (node (node (lf 10134659219) (lf 105565532881064) (lf 53332555767837) (lf 3293515)) (node (lf 12684894365) (lf 105565935485086) (lf 57181181886502) (lf 12684894365)) (node (lf 11275657378) (lf 7969930299079227113608) (lf 9298240007368016167116) (lf 11275657378)) (node (lf 16040452263) (lf 1008921229322191048) (lf 1007707) (lf 16040452263))) (node (node (lf 117108525703317) (lf 104466155389082) (lf 15101321423) (lf 131952670539816)) (node (lf 14966579351) (lf 9445602264933327044768) (lf 128108474212521) (lf 14966579351)) (node (lf 8560118009301034107016) (lf 1053955576194228418) (lf 132507192090831) (lf 8560118009301034107016)) (node (lf 132504104607917) (lf 4280040988602572242964) (lf 7449862207) (lf 132504104607917))) (node (node (lf 119307280507029) (lf 106115557187757) (lf 1153045214564909264) (lf 1835104)) (node (lf 2886000675) (lf 125907571876035) (lf 1071986469458493610) (lf 2886000675)) (node (lf 1053937981860438178) (lf 6376005711) (lf 132507191877809) (lf 1053937981860438178)) (node (lf 4279914871868140961828) (lf 53332287332425) (lf 3187075) (lf 4279914871868140961828)))) (node (node (node (lf 147339658756124) (lf 3825639465) (lf 122060489179290) (lf 3211543)) (node (lf 120409073901723) (lf 4362592315) (lf 128108474179749) (lf 120409073901723)) (node (lf 125905692598437) (lf 13893165251) (lf 139104127639781) (lf 125905692598437)) (node (lf 3154468903) (lf 12396716465226540220488) (lf 549502932790951986) (lf 3154468903))) (node (node (lf 1220629) (lf 1531963) (lf 68725718556701) (lf 3342673)) (node (lf 6375612447) (lf 292768064666533920) (lf 7584161893) (lf 6375612447)) (node (lf 3837174995301750325284) (lf 8560262142083443753096) (lf 1957999) (lf 3837174995301750325284)) (node (lf 62126769446953) (lf 5704933443) (lf 2072701) (lf 62126769446953))) (node (node (lf 954848893111279762) (lf 33539064504365) (lf 1008928926708908190) (lf 138550545711156)) (node (lf 53328528793625) (lf 5033730115) (lf 128108407095464) (lf 53328528793625)) (node (lf 10994736881380318609451) (lf 7315497035) (lf 1974385) (lf 10994736881380318609451)) (node (lf 434227) (lf 14497259716) (lf 67077592039486) (lf 434227))) (node (node (lf 119309428007061) (lf 103916399665309) (lf 9445746397715736690848) (lf 138553766936676)) (node (lf 11476983971) (lf 117111747322053) (lf 62129722712165) (lf 11476983971)) (node (lf 7315267629) (lf 7449862223) (lf 141303419314385) (lf 7315267629)) (node (lf 4279914871868140847124) (lf 15101272277) (lf 3350935) (lf 4279914871868140847124))))) (node (node (node (node (lf 1597587) (lf 103366442524820) (lf 14564270233) (lf 3195149)) (node (lf 1269787) (lf 106115557138589) (lf 811043) (lf 2064508)) (node (lf 29140078370853) (lf 1026932878649893058) (lf 68726792478797) (lf 29140078370853)) (node (lf 12684992683) (lf 13893198023) (lf 9445818464107209818288) (lf 12684992683))) (node (node (lf 148439304618014) (lf 35737953542185) (lf 53332555817045) (lf 3309867)) (node (lf 6241361947) (lf 4228341807) (lf 129757741613220) (lf 6241361947)) (node (lf 1026919682631049378) (lf 3246987285079943315464) (lf 139104396091621) (lf 1026919682631049378)) (node (lf 11879702699) (lf 123709085573321) (lf 7852564533) (lf 11879702699))) (node (node (lf 86321931657363) (lf 105016045559963) (lf 6510338079) (lf 3252619)) (node (lf 10805829787) (lf 106115557105825) (lf 7047028777) (lf 10805829787)) (node (lf 128104984289445) (lf 120410282221763) (lf 7584210991) (lf 128104984289445)) (node (lf 97318524526761) (lf 46734814781461) (lf 141304224653501) (lf 97318524526761))) (node (node (lf 10268893331) (lf 35738221977645) (lf 436900847076114464) (lf 138550948364346)) (node (lf 123708011454623) (lf 1613893) (lf 4501501009324950700106) (lf 123708011454623)) (node (lf 129204227498147) (lf 13758980293) (lf 132507192107241) (lf 129204227498147)) (node (lf 417827) (lf 118761551593620) (lf 141304224555201) (lf 417827)))) (node (node (node (lf 145138219417609) (lf 4228325415) (lf 123709622395033) (lf 3326221)) (node (lf 102815008792731) (lf 139100905971885) (lf 59930430971941) (lf 102815008792731)) (node (lf 95119098552483) (lf 1630279) (lf 68727060930605) (lf 95119098552483)) (node (lf 12684992677) (lf 16040714439) (lf 958563) (lf 12684992677))) (node (node (lf 13825851550) (lf 106115288703129) (lf 68725718605853) (lf 3277117)) (node (lf 10537361557) (lf 106115691405487) (lf 6644359207) (lf 10537361557)) (node (lf 319523) (lf 128107668906181) (lf 139104396091565) (lf 319523)) (node (lf 12819226795) (lf 132505178579145) (lf 8389615707) (lf 12819226795))) (node (node (lf 117108525670547) (lf 104466222637210) (lf 15101321435) (lf 105564391079976)) (node (lf 12819095707) (lf 9445602264933595545776) (lf 62129453998121) (lf 12819095707)) (node (lf 8560081976655523119240) (lf 129207314800843) (lf 7449960495) (lf 8560081976655523119240)) (node (lf 132504104607919) (lf 4280059004650550607940) (lf 16980476092) (lf 132504104607919))) (node (node (lf 1253401) (lf 68723570810909) (lf 141302345490641) (lf 1638472)) (node (lf 123708011454617) (lf 55531042086981) (lf 131407411765419) (lf 123708011454617)) (node (lf 129205167055019) (lf 15906480325) (lf 132507192074449) (lf 129205167055019)) (node (lf 33538661834773) (lf 1630359) (lf 141304157438144) (lf 33538661834773)))) (node (node (node (lf 11275534473) (lf 34088216215574) (lf 52233044189211) (lf 3260687)) (node (lf 120409073885339) (lf 9298010295745849426076) (lf 4280113054993776934948) (lf 120409073885339)) (node (lf 125905692565667) (lf 1468216364308684866) (lf 139104396091627) (lf 125905692565667)) (node (lf 3288719399) (lf 53331750412361) (lf 811091) (lf 3288719399))) (node (node (lf 10403094675) (lf 105565532881048) (lf 68725987057741) (lf 3342667)) (node (lf 12684861589) (lf 105015844126878) (lf 60480119423014) (lf 12684861589)) (node (lf 11678318759) (lf 8560226109437932765320) (lf 9298240007368016167084) (lf 11678318759)) (node (lf 16040583343) (lf 1080978823360118984) (lf 1007675) (lf 16040583343))) (node (node (lf 117110136316053) (lf 1548349) (lf 15101321375) (lf 1376296)) (node (lf 14966841503) (lf 9445602263833815416992) (lf 132506789159081) (lf 14966841503)) (node (lf 1400875) (lf 1053962173398221003) (lf 132507192090799) (lf 1400875)) (node (lf 132504104607913) (lf 4280059003001081724948) (lf 8188182622) (lf 132504104607913))) (node (node (lf 119307817394327) (lf 106115557187741) (lf 1013431976446263456) (lf 128658162139236)) (node (lf 3615787041520735256611) (lf 117111747289283) (lf 129758144315562) (lf 3615787041520735256611)) (node (lf 1417261) (lf 7449747535) (lf 141303419347177) (lf 1417261)) (node (lf 4279914871868140961812) (lf 53332287332377) (lf 3195139) (lf 4279914871868140961812)))) (node (node (node (lf 1417373) (lf 3825639449) (lf 14899962010) (lf 3227927)) (node (lf 120409073868947) (lf 532543) (lf 130307497435301) (lf 120409073868947)) (node (lf 125906229469349) (lf 113263121064130) (lf 130307900350669) (lf 125906229469349)) (node (lf 7449468971) (lf 12396716473473078771788) (lf 8389566565) (lf 7449468971))) (node (node (lf 29138736029715) (lf 4501284810151336230954) (lf 105180088500219139439820828) (lf 3277149)) (node (lf 6375596059) (lf 141300197744829) (lf 7047258185) (lf 6375596059)) (node (lf 3837174991453258285064) (lf 1663051) (lf 7584211051) (lf 3837174991453258285064)) (node (lf 11215908654132681343016) (lf 5704933395) (lf 68726792364093) (lf 11215908654132681343016))) (node (node (lf 954862087519248530) (lf 33539064504349) (lf 1843297) (lf 105565599039546)) (node (lf 53330676293657) (lf 13356277955) (lf 131957033337000) (lf 53330676293657)) (node (lf 96218878664867) (lf 5436448837) (lf 508967238281003088) (lf 96218878664867)) (node (lf 3959857203) (lf 118761551593620) (lf 7382745150) (lf 3959857203))) (node (node (lf 7969822190145161576596) (lf 139100906021045) (lf 1153045214162190496) (lf 131957099724906)) (node (lf 93469629776035) (lf 125907840344261) (lf 68727060930667) (lf 93469629776035)) (node (lf 4094009381) (lf 14027448523) (lf 141303419314353) (lf 4094009381)) (node (lf 103916265447573) (lf 14564368585) (lf 3178761) (lf 103916265447573))))) (node (node (node (node (lf 1597603) (lf 101167217803412) (lf 123709622493385) (lf 3244301)) (node (lf 50031738724379) (lf 139101174472885) (lf 7181459523) (lf 50031738724379)) (node (lf 55528357437477) (lf 1026937276696404162) (lf 68726792478765) (lf 55528357437477)) (node (lf 15906218155) (lf 14966972619) (lf 9445818464106941382832) (lf 15906218155))) (node (node (lf 1433759) (lf 35737953542169) (lf 68725987057755) (lf 3178801)) (node (lf 2214830101) (lf 4228341791) (lf 1062977070777794724) (lf 2214830101)) (node (lf 1368103) (lf 3837319128084159954952) (lf 132507057823949) (lf 1368103)) (node (lf 11879702695) (lf 132505178595529) (lf 7852433461) (lf 11879702695))) (node (node (lf 99516071190675) (lf 103916399583387) (lf 6376087631) (lf 3187075)) (node (lf 12819112095) (lf 141300197728433) (lf 62129454227529) (lf 12819112095)) (node (lf 128105521225897) (lf 129206375243971) (lf 909419) (lf 128105521225897)) (node (lf 106114751783085) (lf 51133264076869) (lf 17181941996) (lf 106114751783085))) (node (node (lf 10671562903) (lf 68723839311925) (lf 436899747296051232) (lf 128655746220096)) (node (lf 106113677893785) (lf 55530236715075) (lf 4501501009324950700074) (lf 106113677893785)) (node (lf 129205167038635) (lf 15906480331) (lf 141303419363565) (lf 129205167038635)) (node (lf 417811) (lf 1827033) (lf 141303419248833) (lf 417811)))) (node (node (node (lf 145140366901257) (lf 34088618967078) (lf 1008925627771322520) (lf 3162383)) (node (lf 120407194837147) (lf 139100905971869) (lf 59930162274341) (lf 120407194837147)) (node (lf 99517145063587) (lf 43435608825923) (lf 68726792429645) (lf 99517145063587)) (node (lf 15906218149) (lf 16040845519) (lf 958547) (lf 15906218149))) (node (node (lf 1543675923) (lf 101716973658265) (lf 53332555767885) (lf 3350935)) (node (lf 12684861595) (lf 106115691405471) (lf 60480119652422) (lf 12684861595)) (node (lf 385063) (lf 128107668971721) (lf 139104127590605) (lf 385063)) (node (lf 16040452267) (lf 132506252353741) (lf 8389615675) (lf 16040452267))) (node (node (lf 117110136283283) (lf 855787295844155546) (lf 123710025195727) (lf 116559507521576)) (node (lf 14966579355) (lf 9445602264933595545760) (lf 132506789388489) (lf 14966579355)) (node (lf 8560118005452542083208) (lf 129207314768067) (lf 909391) (lf 8560118005452542083208)) (node (lf 106114751766697) (lf 3394597273064513765396) (lf 140754468831420) (lf 106114751766697))) (node (node (lf 3246879176145877762056) (lf 95507501207548606221221916) (lf 123710025113761) (lf 1736788)) (node (lf 864779649745649816) (lf 112713432342723) (lf 130857723322570) (lf 864779649745649816)) (node (lf 129205167022243) (lf 1062963875027697860) (lf 132507192074417) (lf 129205167022243)) (node (lf 29140480991253) (lf 122060287819926) (lf 141303352131776) (lf 29140480991253)))) (node (node (node (lf 13423018121) (lf 1515577) (lf 122610245001371) (lf 3293455)) (node (lf 102815008776339) (lf 1564735) (lf 130307766132933) (lf 102815008776339)) (node (lf 125906229436579) (lf 13490512067) (lf 132507057873101) (lf 125906229436579)) (node (lf 4228259887) (lf 62127843418185) (lf 811059) (lf 4228259887))) (node (node (lf 10403111059) (lf 101716906541208) (lf 68725987057693) (lf 3178833)) (node (lf 846764701413228692) (lf 1581121) (lf 60479716769830) (lf 846764701413228692)) (node (lf 11678310562) (lf 8560262138234951729288) (lf 8855504637150434525356) (lf 11678310562)) (node (lf 8781505959783715651750) (lf 1080987069898670284) (lf 8255266907) (lf 8781505959783715651750))) (node (node (lf 117110136348821) (lf 35738222026805) (lf 14967070927) (lf 125356405981236)) (node (lf 8191210140627843104918) (lf 1597507) (lf 131957033566408) (lf 8191210140627843104918)) (node (lf 58827831894059) (lf 1679437) (lf 131957436039342) (lf 58827831894059)) (node (lf 864788446912544936) (lf 4280059004650550493204) (lf 8188182590) (lf 864788446912544936))) (node (node (lf 101715631349909) (lf 139101174472891) (lf 1153045214564909216) (lf 131956697071716)) (node (lf 11208532131) (lf 125907840311491) (lf 130857655943338) (lf 11208532131)) (node (lf 4094009387) (lf 6375989323) (lf 132507057856721) (lf 4094009387)) (node (lf 4279896855820162596884) (lf 48933972287513) (lf 3219847) (lf 4279896855820162596884)))) (node (node (node (lf 1679517) (lf 4362543145) (lf 122060489179290) (lf 3277079)) (node (lf 837756402579759250) (lf 4362592303) (lf 129757943210180) (lf 837756402579759250)) (node (lf 125906229502117) (lf 1646665) (lf 130307900350637) (lf 125906229502117)) (node (lf 4228243495) (lf 114912858317001) (lf 8389566549) (lf 4228243495))) (node (node (lf 46732801122323) (lf 4501284810151336230938) (lf 1826911) (lf 3318163)) (node (lf 4228112407) (lf 106115691389105) (lf 7047258153) (lf 4228112407)) (node (lf 3837174995301750325256) (lf 12175256455500821782594) (lf 7584211051) (lf 3837174995301750325256)) (node (lf 11216124826914795126824) (lf 6107586627) (lf 563017031416119388) (lf 11216124826914795126824))) (node (node (lf 1237015) (lf 68723570860085) (lf 53332690051153) (lf 119859250413626)) (node (lf 10625612834976808796184) (lf 13624713411) (lf 1925227) (lf 10625612834976808796184)) (node (lf 102816082665643) (lf 6241755205) (lf 508967238281003056) (lf 102816082665643)) (node (lf 3557187619) (lf 14497259668) (lf 67077592039486) (lf 3557187619))) (node (node (lf 7969822186296669536392) (lf 139100906021037) (lf 827491) (lf 1917034)) (node (lf 1351717) (lf 125908377215173) (lf 68726792478821) (lf 1351717)) (node (lf 7315365933) (lf 14027448519) (lf 9445818464107210014928) (lf 7315365933)) (node (lf 101716973625493) (lf 14564368537) (lf 3211529) (lf 101716973625493))))))
set_option maxRecDepth 524288 in
private def p2464816 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf040004811888219c2407c3ff07b52036251849f031e04820ddc65503761a0a405c3db0b9e0c04144480988821bb2403c12b0e5d20163b0867e9007146c2e341bb8376089415c480185460842308c2a7054a18423ffc7fb0cfd1ff6045869c8ca71cd432947fb8b8e172c3fcc28b0d2d1fde30a86128cbf16d42d9865e8e4f16d439347f587020e2c19c47f382de14d23f8c057050a08123f7c52900460c0425247ed835e06cc07e47eb8ebe198a3f4c16f0f8e13c231fc7c709dd13de015838709ee18fc0b847e78b5e16ac330472f89061cba393c75f0e4d1f96067809e8e4f1c1c32e46498c9219f427f86768e3b15ac2ba84ee8d83132433c464989fa142433a418b83b2062c0c084f08c8b1294319c0f90c65190e08486c08c7f13bc0c384f68c67060c090462f83c60a6410f86a6820f041c35e46238b461c9a30ec5e50e39006e317801a804b18fc01246178c7e18ca304c6430c1117e632185f88003191400046158c8a1872300c6450c0118363248622804b185c01246098c2a009200dc60d0035181e303801a8bf3182400d40018bf20002393c4bd0e4d1a462ce86908fc716843df44b7890612da3cbc4bb0f2d1f862d0872c8e9712fc3a5471b8bca1c6a347c5a90d1d1e960c187a48f3308ac3cc478386ca1e0a06ec0dd044e0aea379c5e30de51f7e00980808fbb0d3420c47db873e0cca3ecc2970bad1f5e1c783810b0d1f562c083830b111f4e2a084e887230d341c847d18b52175a3e7c01301051f3605582ce8f970bcc17147c985fa129a3e3c5170a32008a3e2c1670495183e30780248f870d0c27747c1830e05ca06cc0d908cd1efe21b87bd84da170a3ddc1a30342083a3dcc2ab0f6f11142ec460b803618fc30547b589fa17023d9c58106d6161a3d8c4410e691ebe07582d08f5b16a42e045f58bea00022fbc1bd003617dc31447ab807607d23d4c2770b911e9e01a80ad00b91e9607c81248b5b16b421385be890b04b424284b08f4705bc12547a185e6127a3cfc0c5015603c23cec34b05c51e6e2f383b10b0d1e6608e86fc8de30bf424f453584a6092c05786a08a5314a437845338a66008429a479788fe1504258479583c60a8c11f4793803e007429b47918b961e3e20e841903221ac605786b100451e360d781728f17007c01082908a7b0e6429e84c109fa1572393c47f0e4d1e2624184b08f0f03fc09e47858222128239dc3f307721cea323c4bd0921183e323860e8f070b7c1a94781816a1b723bfc1dd03e51dd62d587748efb16a42df477b8b3e16fa3bcc0dd05751dde2da86928eeb13fc2df47738b521d4a3a4c47f097e1d223b8c5b10bad1dbe2a084410b6617523b6c4410ba91dae14d85d68ed3168c39d476783ba07d23b2c4cf0b111d8e24084928c27184c01247618a8e17523afc2a30bb11ca62d587288ebb03fc249475b8b5a170a396c5af0e591b3e2d786ce8eb3002c09e47578a1216fa3aac55709dd1d4e13387518b42170a3a7c53d090612ba3a6c1db03e508ce119805504711d2e2d281090d791d2608484948e6b16c439a474789f212423a2c04103ed1d0e1f9839908c11d060ed859a8e7f11fc2cd473d821207da39dc2eb07991ce629d85828e6f09540f947358a7e1752399c48109f6124a398c547095d1cbe2a384b08beb19242fa46118c220092274c3990ab90d6e27484e706b60cfa301c60300351cb612f85c28be701041e845f18be617c2395c04103e91ca627e85be8e4f0bac24845db8536176a392c48109fe1242391c2df06ca0c22296c5e30a591c862d485c28dcf0ebc373428985160a2238ec71d0e3f14bc2e3471d8d92171a38dc0eb08ed1c662e3852f0a621c62296c5c70a5a14ac38cc0230516172a38bc23101da020238ac28704091c4e22984728e2304c40a7470f8b6a1762386c53b0ba91c2e13e85ca8e130a741074707853a1762382c05507bd1c0e08e84d109411c0608e84d10a2612821bac37306e91bfe11586d48d8b08ac36246fd84e2080a320c22b03aa0b2a30cc6410bf700942fd86188df7097c11f46c18b421b0237cc2970bb11bde16e831c8deb09f42e646f384ee172a378c52700451bbe2a785d48ddb15042ea46eb84ce0aea374c2ff093d1b9e29385888dbb14ac36e46e588fe12ba371c5510bad1b860d8802c86eb0dd42ea46df887e175236ec52d00451b6e2a085d6896f151c25b46d985f60f6a36bc1e3041d163e21f85d887af17641bd85d6879f0f3c2c783d68dab075416946d384fa0932368c20109491b3e12c85c28d9b115c1a684228d970bd41ed46c98a62008a363c4410bb11b160ea82d485130a2401146c385fe0f6a0fdc313095d07c60f8859103f51b060ee825f03e51afe2d182eb09291af623f84928d7716dc35cc3b90b351ade25184a106da14a4011468f8b421a3a35ac367030e008a359c12b09611ac61b385c68d5f04b4097868d8d1a0002356c03b03ed1aae12680d508391aa604e841c8d4f04ac10746a589de0e3c20c469b8002042c34d46a385021a5a350c4f109ee06441b380228c231844302c01b0bef17dc302469f8a7a12c22f8c5f100011a76000869b803617c432386028d33061c12546978a461484011469584e20932349c2a30bad1a46284868f84ce1702346c0250bea1924308468b8c220092344c2df09dd1a1e33c84bb0d05) (ReplayFast.packedGroup 6 0xba419041a18252068425848838bca1fea440c10303be07da2b4c56908f115f616782cb0afa17a243fc4310ee502ee1c784ee817302e405d85d890fb097c2e0487b8a4a1292233c46706e60e6a43cc09b083921de13e82088eb7167c214875a84cb0ee421483d0820b099408281f282f305e415c48758b661104383487387fe0f82438c3e9066521be1bc84ae90db06d4159486b88521dca434c53f0ee1209e13385a10e5520562d085c08c5b152c30740c18556084406085d88bf309ac41340618556018410844c98b4e205219fc4390b7d0b6e16d833e84df17e4316826e837713240dd484580822112433c27704952196138824a854f16d415387b690c717942e5486189d6093a42fc16d09e11dae2da876a90bb0354067824e8eaf16a43ab485b84ce07d242cc04110af169c0fa485585da0ba434e4853870e1082428c3fb07bd1d8e0858762909f147c28e8022909b0154102484b851a0a3c01144b3898a12ca424c0950841211e13381f28f8309340c282528337031423a40f3833603cc0ac4797849a09440d687c08d37047425041bb8b4a06ea318c4930bf7165c0f944bb819203ba190c1030d350c562ce826b0a22170216cc47f0976150425785a90a8217541bc83210bae1e5c06184bb08fe14242ce85fb0c6212441bc82d906290c862a084bb08fe14242ce855d064212423cbc19f0f2d21162d3825f03e9210e11686fc80d7032c035484186f220fe061868a907b004c19b469f89061a7a24cc49909360dba41cc2fb0ced20c622386ee8e270ea4389482b888e1752405c3af08f91cce29284158bc2171a152c52d0cd506560e98584831317842e540bd83120762052c195103a1ccc10d82a3014a097c2da8414814b1a0c12f85b503ba117405280bd0b6a0a9441547338d0616d4376471981da11da30cc2a30db5112e30c844a899b11dc23e8381076906ee0848732832b19540dd819510621a0c342881d0ebe10fc33684cd101619bc38c867902121fec33f84810d7d202e1fd880b0e3611dc23983df07b603b402c8369000a0c12152c5b5054a20b2405c3fb10161c6c364c52f0d911cc6058847c8c3b0c041da4195906a20c440e8839087e1a0c34281950cf21b0408487fb0e6619fa0cac4010e3618720a0c4830e6104f60a0813d032a070241cc8310d0620e4342483b889a11da0fcc1dd04ba07e241cc5b50baa14fc3ff4831903a20c40ddc66b053606ea41bc2250cd520d634187918f2216d436d4833880e1b0a0ddc66b04ae06ea418c5e50d0920b62a285d6905310dc13185c2904f14342e0413f827e04f40bc81c0903b00f432c481187b61fde16f836506091de614d87788fd70ee41e647e385fe19de1fe83da8c9f0ffc1ef44158fc2077420a823e8c9b00ec1ef430f85361c3a0bbc30f08310406289849e807b19540bb821b0ce600f4413866e807b19cc32a85b50fc60f0c2da803d02011886252863309e90d4e33f84810cf105de33985b5047605dc3f5430f819e108206fc0df04b718243104243815a00d402c417782ee16d40ee830f0476195434282a30bae090c40f866b0bc62062121c4410ce210fc325821b07fe0f6c1ef841d083200ec0568035013e0b7c1b281f5005209541a982298d2e17320bbc67310220c3c32681770ebd067628d85cc82ef077421f82290c9e10740428443088a16d415185d7048608fc0bb819d08661a2a114c25b0cde08a422184450b6a1a143fb85d7103e19ac2f186830a8a19dc34547f78452110c32186778cee10ca12dc66f0886111434282a304361ddc3fb825704b619ac21985e30d161514341464d8b6a0c3c11d87eb0caa20743378229088611140ee80410d0a0a8c3bb881f0cd6178c34185450c9a1a2a40ec66f0886111434282a304361ddc3fb8257103a19aa400c51b094919362f9882903ed190e15382a50d15041e28881068c7b078c400436185360d82187c30f0cb110f620586c2872b0d8c1d9436184b21de2187c30f0ce50c9621387e0814b077412f87e10b820d8433b8325014a08fa192c43d0bf218f2187c64d054619542d4821b0fc604062ec8443088a1f8421a86770c0a20b4345403d83ba097c3f087e3086a07d401d803d07e20f7c337403d83ba19dc12f81f50076181432182a5054e19bc33c868b07be0f8c17282ff0cda0e54418803d001604041878324906319bc1ff864a82031dfc33b81010d3920be17c83da817b02f411f482d8bae077412f819d047920ae1eb860f0fc210e421d86770c0507e602181f890530404411482788621f823c7c4430f1d19363268658904b0a6c40f482387760ef42fa482181f605c240fc25701b9207629688198a821a0a0d0c199034204ea3fbc1dd03ea00fc3ddc2110f761fdc0314791853619aa3c7c37508c119de12d81050efd19d61dd84870b35194e0b284f08c9b16d440c86850c9a194c112866b0ffe1c6429686790d06042436087328ca7171c329843f0f21194e32685cb04aa176414d866b0ca61c643fd852d0cea1cd433b465382121dfa328c7350d0519363c7843f0bb20a6c32687fb0a5a194c328478f8b961e3c2e3481b870e1e0a40cc8110ce5165629f8776886710cc2178604878b16541e28494902320443af48178a821dda3afc5b50ebd205621283b90be5204e1dd83bd0be10fe61cc83f908c117ce1fa85f28783)) (q (ReplayFast.packedGroup 6 0xac615882bd0b7114ae331867f0a561a122dcc9470b7125b633f896d0d09029633180a50ca926461b282df060514ae341852b0cb126364928208847f198c32c81dd047d1a060c9802285631a04158496d8cda19cc29e86828563251c4c682b0928f00a43c18978848b214c4a3809d0cb6106412285cd12d9196e16f80088b730ad44c6843f0b721be232bc6570cb5263e4be881c8cf7151c2ef465b8cf6169432d446b8fee1062234c46908d616124c6c02b0f0610624c5c66310fa19624c4c97d1309256e4ad897786560da41d9496b82561a7a3f3c2190cd51a06330896a8b47168c33c46618b6a16c43304665806a25da2dcc7e70cca16e4340496f806e01ac4bb80828c9319242e042d985b21a0a185c32b06d20c2a429c853120e00b44bf896e8227044c0c9496f92de214c4a382450b9a1e0c4b6841892df214c483802d035a1b844b7849b01f925f634285a10cb125be4bf802712de001c0018947013e25dc00f8975060925be429800712de25f424d8989005a026c06a841b0f060d240b7830309e2133c2ab49898362261e0b480fc92fb25bc391889b12c925be429897d093625bc3c1897f005a03544bf89050059261640e8662930316a42da866492ff06d40d684f092df25bc4c080d512fd029605286589307167c33749818836023c4bfc02d0dc206b407e497d800e0c24391801f12dd25ee2f3858492df25bc4bcc0d5019a106a4b7c00312dd25de056809e92eb0cb41ef485390a625ce0158029056925c614485cc92df027c21042bd8b9a0af42e3496792d21762429c853048a17344b38387113625b64b4896b887e1be24b4c5a90b621a0215fc2c1057e16124b3c419069a259614b89638ee219fa4b0c5470cfd257e093872f0cfd25760eb895b8bda16124acc6850d0619fc33785ab0ce5255e2e685c704ee17ba4aac203041208bc02d45ab886216aa4a9c2810045254601183490c7d253e27885170f8e240e13d8902929b007c010829491ff179c47f494b899e1ba2405c5e7101525262d18490928f214c3c18420928b16142bf81a5030213440eb494385de0cd41b182e2924f008c492892692830ffc382493f8232082a49ec05510e51ff604387fc927707240a44939869e13ba295c4fd10f906262e3852b031124de1a7890a926b23ec1254933804624c618083da876b007c05883b508e924be20483de925b0c641f7492b8aaa072c2c14929846203b403e462d8a9a18b2493c0510409249614282830045248e20e8419012a0d24011492184fe1f1225dc47d097611ca48fc10f040514ae295884a8ef309543bc416b82d600b22bdc57b08ed247613a82730045246e2e689198502245e13f8022922b172c2e382810d9108ce1018233041105f62f0889482f305f40bc46578b3a168432b49138aa61a6e2aa802c82ff05fc13745f587760ef435744a38a2a13ca0efc18d024904162fa860503be04121e0c11d0d36128c1b683c08cd30a74334491180a208b410245698d2e13c22b3c5670ad1243e1ef83e3080e0c12486c5b30ce1242e27a84ef035e05c2449c8930b8d12ce09584b28697001c1a581729213023c20e48ed819623b22bcc4770af211d2483c0d5120b033420e4903812a0942480c16709e122a626a88a891ff03b423d48fd89aa1622034c06900110e561be8394842b0a8c0f1821488df11bc07587c70b0923ee0aa84e691f310c43ba48f78b521be247ac547118d23ce214877c91e310fc39a48ef8b521752476c037013d0d86110836091d7019402e808291d30df41b183b691cf1c8c20c48e5866e0ce41b4830891c7004c0a948a98026054244ec1b30059029609c80a4807b07a401e47638a061d8a440c0ad00451dee26384e88b5716ac3bd48458b3a22a23b0c5b10ec1209e0ee88448c631694318472784761c9a2fcc4811139089e1138826844b16842fc4105844a0412414c5af10511d8e2d28762878b168c1e245f38b4e17ca27bc38f09ed041e25f81068eeb16743ba47718a8e1dc2132c59f04c920c62d28880904316cc41847958b6a1e521c2c1ab10410b861c282e0910f03e4443406b806e01aa1bfc33706fe0cea36bc2a30dad1d3610c874c91c304ac44548df850e23762f185c880b3000c02c47458b4e1d1246dc59f114921f62d7887c91b3110c377487d8b4221f246bc22b0405235614e888a91a703e409148d182de13c2467c00300b92336117840b00aa1f3a465c1db04252136116884c919311fc25848c788fe12fc35948c5887e1072461c15302a203dc09242e185c20c72460c5150b8d22fe13381db03e922f62cf82690b8710ec2e145458a8a0aa43e848bb822e082245cc5af04b2170245bc05b041122d61b9837b0ab922ce1a784189163027412848af8c720e6a3bdc4fd0ef522b621485be915713e431148a98a121242453c59d0e492296218877c9147027421048a183aa160244fc27d0495227627d84e4913705bc27a43c1840e080c05a83c09133080c13dc27904f6008a44bc2070406128425180b506da0f060c88022832f065c41643bf877e0f0244ac5cb0b8e0a0436e48938d2e0a3c2e5489187c6127410445fb8bf61252447c3b1080e11ca083c59d020d22361d885e708f9214e429841c9117076c10c820e8bf716342fd488986da0c12443c18302e120fe1b9883e910b0b04369432185da) (ReplayFast.packedGroup 6 0xf9c20c407b841201ec10143038606035401b865b09720b9437a88a30012226c12444ed930e00b2181c49b006e035432d88a30dea17ac26784d10606007c0108369116e13b44b6841908ae20d42ac87ed001120d62f6894512ba161441a800892db228c48344ed806e035432d84ec92d719ac14e8962916f09c442188b6906b069c07e45eb806e1bd406a865b114620d426e83030f320da42f5896d120f226c00445eb8bd611cc21f844f11ae19f44b485d491af13bc4e48556906b126c17e827b0d12092c12688810eab058c004465b86ca1c8c13d849b04960934344809d1102058c32d441f805219921f5c9c903161d5217fc2550e41027e367866a806f0fac04f80370b9a0bfc331867f0a8e107c18082890fcb1dac335441f8cfe264420f86a58a5a26ba20fc68311e210621f5c09f006e173417f83eb09a2107c1808289106a198a34dc5410ed50fae2e385cd05fe126c26e852d0ad61c742788991030a1fbc05787e508390bfe17f84d305fa133c4258992806f027c1f584d1006e1a0625c867f0afb201c32a456f88121c121f5c03707d513b6226841888d3249446b43eb8cc619fc158c5950d05066e269896a82d710fc42240c984aa1ed201bc09f093600dc0b583010316032434d84f1060e0fac20e818b0d3613c41f384688193027c0b5818b060200dc268849b01aa071c4bb82b10192273c4e940c9838e05dc2b7856b0336107406484ed05a1066e0cd84ed924a2622158c4d1004e04d40e381770bda0ac427689d30132241a1f5c995138e1fba194c09308390ac64a284f0838f114420e89cf018a15ac2b6847882d7027c01b84cf13220ac427784f50aa605dc0b5419b939e023c2768680809b1ddc331403793ae027c24d803709ba107c180818b13aa01340cd41c580a60f7a026c9bf07ce00b41ef89c9009a272c01184ed0352064a0cdc9d5083a26fc0168093038900de01b818b869a1a9201bc0d5013e126c4eb84d303360ca42f482fd031600dc1f589bf005a272420b803902c2008c4db8045016208dc2be416182c2071c0c9418b8052009c4de855703160b44064841c865311344e88037806e027a0cdc09f09a6066a01bc2fd13aa0ca4196849b083a0fbc01b89bf801205ac4df40bb869a02ea0e2c02302c207140c949d793ae10fc4d949d784aa107404287950cc5107e4c88303056213bc27a89c9003e000c20f80290aad275601489bd13a7116420e49d1869a113c20c49bf89e2227448349bb802e08d40a4417b8ac605ec2ae4105820a1a2a3e6c0af0f9926de025898c932b024c004498393061a12195c2cd05a208c43cf419b8cc6044e32a862f0cd5027e4db8113013e00a40bb878306921fdc2e68289065a0cac2e385ef08a2066c20e46618b4a07d204fc9b70cc226fc04f899511061f9204fc66106121c8c00f8021084226ec04f49bf8cc226dc08984d7137e0bec2e389710bdd00ce01980088cc3239c21f81130cc221124e6c22b040d107e04f816b071e107a4e5c9c906920c1c27881611389272627781af09e926f60138557139d26e60138556936f044c17284b90489267e0b084f092cf0464101495b8fce1962422c67d0ba9044e08989cd09aa26dc23547e5887e1c9a32ec6790b4a19620b8c29d0cb9044e0b889670fca05dc1a487230fee267c196895b0ade13b44dc884502260f7a4dcc0e51119044e02b804f124a008c089800892b7259c3f281770fee0cb41a4899f0e46273c20e83df08a2211402b804f13711f964b389cb133e135400f802106ca26f4235446987be27041a689c9060f05ac27840d381a600e20b8c967139a267c26a801f00420d94183846b084227040bb87e50006244c279817107be00ac0e5846912b5273e0478099137326e401149cd89b60ca419689cb02ee1c8c1ef8459083a02b447683ee9397259c26d832d137e0f7c4e0834d05f61a6c278816b139327144e3c1610059271601189c3809a00224e0c419019e10824dfc3090e46007c0108419137b10843f289bb8006242a4dcc6530011259e4b388e7136f10fc4dac52d0e4d033e067866493671d7c331496791ce10fc4b349b18ce6192c1fa866e92cf198c15189669347151c3bb48e79346239a4d7c663135b19ac4d5c29b12c526a633189a78546258a4d2c1cd0b09268e20c899500521e0a4d0c5d70cfb15042a3867c933f134426a830480d701ac1f7499b813a0022068c0d1005925ae33f865512d61a0a4cbc6630fc219624c9c66f120a0292483c0fd001124162d38658848b19e423f824490a724941024845930a13de33c859d0d09092633c867f114e1a12122c6790d0a211434140d590a6091427b824912fe035417c890712f2251c00447318e620f7a179c36509e90356122824912fe13dc429890501aa251c4c982f30011264e48280d5048a25fc4c8899a8d1309ec10442498d12241c27b89051326251c1228853132e1fdc210824909e9267645989798d520022344c4f7048a214c391897911461064344899b89de0e3c0164689836a1a2400444f7848a25fc429890501aa13dc016499981aa00b2482c24512fe24143eec7dd00590ac64c882b10605265e1788008932b106420e87f70cca25d24c9c97f04891c9e393866285b319e416c8684856300844854245848a0ac24a3c02d070e228a2dcc8a300110af6354865b0831))) (q (q (ReplayFast.packedGroup 6 0x16a431b85d8928f02ec33c865509ee1a1433784db08fe16143868673020e00dc1ee866309720a04221844511ef04a434588290c090f7613883dd11a61a54125809b02da20d401648d391ee1a121eec43f12ba0e441d383dd0d2a0d244b443a7855a0abc01643918aa60e9c18c83908e1b0ec42f3870d08a2113c016855513491c361d888050972065429d86b28b0b195433588d30b0a0c3c33145858d0a16a44a388f707ba00841a483ad0e1a17b42c24947876220141ee895f089e251a469c03711a625924b4c89b13351f6634285a907ba1f6429d85510d16181405180230ca625e24b2c43f12be18bc331495f84f61aa4459841900120d340b7885f04a2026c016495d869e249a236c46d00ae25d24a9c5d9052e254a4acc46d0045254e1b7891d0f690f7613d87b486df145c1a483ad05f60dba062c407083a223c12389d1116615d42b585e70156031401b80ef060e0f74024c0490011251648c890b8a2a173247dc51511a70d241d6836e918b1ed4490895290f3212c2e64637905218421cdc637073516164ae8585034a13ca42ec555039a0ab423782d08f6b093412580950f69201628b80370d3104a60948551119106561d885e7100a14640ca4805804603ac19747b582ce008a34cc5170c89196e2f088c08c8b0d241b745c384da170a2dcc40707b50bb60c188d285b7017c1f7428185da143c24841898bc206220cdc37705b505ae2f085ce82c70ec4200847281a70c5c00440bb82c605ac06980bb0336146c25286830cc6150414081110236242c1a489710fc90a0628d85b9050218cc27a834912e116e63f286628a3b23142ea4281850e06720cdc0d30cfa013405dc16301761b24140809501a6146c33e84f90cfe16c424188fb04a1034e0b1816b0a4a02ec069819b094a047c08b890b033a0d24425419b82c6149405d86a481a7058c29280bb0a5a05ac4d78525094a034c2e3416383361a0c2a081630099066e334851309a2058c0b5819b094a047c08b890b06920d3c01186550cc60024049804b0072017c0f1812b00ca192c111821288db015c1f1419b82c62604334851309a205ac33182a30bae14ec32284f0830f097c0ee823c82d7125c01b41638176058c28e884f030e025413d816a830f02ec0b1884f0a3e147404a84f90d0a19640c3891d12461084275834d0b722174156802c830f1a3c335416b884213ac128416382d612e40cd846d02d602ec26e8799030e14e41b38419087e25a40b1418784f2061a24cc2730d3111b60b5865102d602ec236853906ce1062236c46d017609cc0c3c1870cb511b60b5897d12d21a0c342867f04ce1ed20b5c0bb0a2614a40b583e7812a10720b5c43f019325a440240bb806e02ec06484a50dea171c069894502d606741408023069225b20b5c18d0339034e268856b0c6613c2064c669017600dc25286810222046c2e389570b9a0a0401180c90012113435440c9922e0d142368498817700dc43c80c902d60f9c05d80d3128f25fc4cc416b913605bc0b58349069a13c408a80230aae02544bf832c87cf25144bc40d38176235c1a7834901a60f9a4a2c34f05c613bc1c688d682d7226c0b780fd069a13c40d98556819321e44b4816b019200dc2528117023e1aa448b8008924f0c5c17140c990f219f44b487d90191245e20e8419012a0d1401140c98cfe120c43c86830d0a13f44be867d12d223ec064824a8e9f0c343a74907806e129247fc473059211d2197c479065e11da43cc66910be20d443c8459005922de116892690f319a442f883510f200b242fc55510bd228e20188fe906b0d342a984ee81ab0ab406a47918aa2183a372c11f094907063078627038119a626886808ccf201c33f465b92ca092a32bc1410cfd1926016809b0845099e33582670cb117ae3c88662813f1a1404f86628b732474127457b8b4619ba276c8ef0d09105e12581a50599057e0af802281ab07341684037806e0b7c06a8418848f15ec23a418b8b9a0bd448b40d5806e0b7c06a8177887e05a63b0867e82c717640b187350cd1058e383866681ab05dc0c589c9005900de0b1803701aa05a420b8163006e03543d18169006e0354123441783fa0d94069c1fd082e0cb4129816702da008c05a800901a6251a123c2470b710f9e46b8247882e09320fec421048e13d20b4c163006e248c0b3841d013610641a680d504961aa40c680090fe61fb4016416382c605a4296896a82d313b432d416381aa00dc0fe84ed0dca135c2f5881b02ee108404a8163089a255a0b1c65712d21a1432482550496058c0b48023005a0bec1f345eb8eaa058c125827f05b113b624d86e5006e12e42f5881b02ee115c4af84ec8bd71d544af85ea8eab106420e83650e4b025401146e5806e0af440d85b88cb712e40fe82e50cfe195c34287250cf1194621f86510cfd17ae0b180fc87cf113c4ac432d82de094a181c53b0dc907f601b830303fa0cb41ec83e70fee228c26d89070bd6043c00445eb89b627344b543e789360c04344429d853a19aa0fec30307be013c00480370606035438283df00ae013c1f385eb06ca106417d801709b605dc0fe845703950f9e0fe849b06021fbc13d83e683fb196c3aa41cb821e00b40b481310396092c0fe81488eab135c17d85ea8cb70c042f5c27b00460f9e3aa824a8607035401b865b0606) (ReplayFast.packedGroup 6 0x1a0c2a081f1065e1a5c291832b012a248c2278451005a05b4128432f8b9a07c20f0c5ef0b9506b60f880bb00f6136425c86830a8206b4143822b0b9a078437e804c835b25ac335807b0d0615040f880bb09ae224c2f78329035a0caa0f0c4f903c10cae3b5866283c311fc3ae41ad803e007446281e1124606b4227845100590ca634b80370b9a224c42585c5064f0eac32243078232008a17fc13112750a963d2814883eb05bc07e41f180f602ec16c40b3816202cc10241d18f02171a0e5c40b0e09071e28b836e833f02542108387032b0e9c1264175835a09320b0c33d083504360e6855508dd03262aa84f0818b247415682d08007000c02d4093845604640a4407b812619fc03d809d887e1d8203dc07b012619fc04e86630a8e1dac152409d818a01ec049809d0cfe10743b88297053a178c13b81d5065502760be807a812701ec04989b50a2a00dc4a2801f004219142b68950812701ec21f85151166107420c8349069a23042b589cf060e00b40048093133e008a03dc07b01920274331807b0ebd027634285a900f617542ec853b052e02743f981f100121f1c1a788488187098431b409983aa08ac2f38925059901ee05d80c509aa12e433c866d0d0a01ec33f84ff013219bc08686590186049e43e8662818716a433f87630a8e11fc11d86570e5e175c1bc819f0186009431284ff01e6139a086c547009a151c34285a9087e175c14b86a9018e107448b875508320f8c04d8009127a220400b83410395031e010811908d20a7204cc67f0cf21a1417588a680f71a1405d843f09ee031403d80990cb2031c331810d083a22cc20c83490046023c0498009060e13e443e410d817610fc0ba8519038e19cc3318997086a0ca2063c659087e1354491851903a200dc197810d04aa09cc0c681db0cd60a743f381f5111600ec09388731375026603d843f018a135405d8099083211ac1a489588133031421f807b0132198c34280bb0cf213dc0ba8519038e19cc19480ab886a143c3be4099820a248a03dc6850b5202ec33c80c509aa19b427b84b90cde031c03d8659062a16a4331825f05d611fc3908439092a170c30181dd08fe040c409859a80f7031c331866f0d0a031426a866d017619e421f84f70972058433980ab0972031405d84f70cf2135433686850cde031c33181610ce610fc03d83270131058623f82810c4614441944099806e065203dc0c70cde1a1421f80bb09ee031426a801d023202643398431083a106447682e107de103c17f807a8133031421f86631166058433580990012194c0a3c53b0ed5031e3378685017619e421f84f70972051c32c85850ce6031c055c5750aee02ac3e340c7818e248a2c2c47f0886111414085a9062a170c301860f07231544464819f0bad031e1978659018a16a40e8810d04e619ac3a9832f08621aa433980090ca60c1c2b5856d013611e406387c0828f19bc06284d50cda02ec33c88ab018a135433680bb0cf219bc342847f09ee12e414086230a22051a082c51902090ca62d48443088a20a431b86030f22175a086c167116204340044195832a008c1c883290011051e21f832f028e19cc22184450fb20d244b4842284c3144413087ac8acb04644aa43dd8fee0f8a055c479015610721c8c909060f20d4183802c864f001c49b43078aaa0c1a0e3c021083a22cc0e38665121d043608681650325058608c8021124a0e440b087dc813310744e88099005a244c4cf400d801a0c9a1e2c23101da0b521c8c5e701ca1b121b7c34911350cbe1a7883510be19220f0c9030045051e01b8147032b0ebc34c4147832a05140a38898820b09e40e88104832b09ec491810582ce04640c940c5818a041428a8575112a1a92062c68103c202ec27b81050aca13e433c84db0f8e145c4d986630caa10fc0ca846d018a20720cac6630d0a11fc25c866f032a19cc22184450502041c47b4195887e198c0ca88b90cd50786340810509f2195405d867909b614643e3832f08da0782197c0bb09ee1a1427c866f065e1134491432f914a19ca082c0bb020a19fc2a38679118e1952082c1050a5a041405d84db006e23ec43c86590caa0ba6335829d11c10416082868083c31d2c32c41058d0a16a405d84f70caa19e426d83dd0cb2042408281e105d20cbc33183c510390cbe17480bb09b613dc1ee86550cf21964084810503c21a142d4895285d302ec27b83dd0caa0ba433c41f18fe624e400441e186de1a1401b843f018a2074331839103c224741d387a30e1907860f08658820b0f7405d84f7006e136c082832f0b0a207433188d303e21c364ae8009013b027435486cd04a611640b6802c8b0b0f7405d84db020a0cbc34285a9078b17641e282a30cc50f161d88805123a176414b87b4865f02ec32a86790cb2042434284f703c10416337868509ee00dc33c847f0caa12e421f832f0ce620741408443088a198c4ae8391020a0e9c354800903e3226c3d183491239041632c81090cd6099c41b8105078a07c2197c43f09ee195433c83b1100a0ba42f381950aa6155401680e5065d0ba632c81090d0a07861338584820b04242d4847f0bf6166c0f8812905d2078402181048b0b1d3433543dd817600dc26d86770d0a02ec27b80370cf211fc32a84db097219bc2c2870d07ba198c4a385a90dde041c23f86730502)) (q (ReplayFast.packedGroup 6 0xda423c41e1881220ba0e5c4410e85060e143852511b905c61ed85c70b960db4144414584a2092c066886c81a7120417584cb129102863bb81710bad024e4b3802280ff14944a5407586220c4c34640658b5e1692019c40500650156269822e808f08c4009818302a100ce0198231002601fc1ae804701c60154032809301a60fba032c055006624b202ac055002601943fa838b070212e426984d506660b94122406580660d740718013046201fc023809301a6004c118803306ba038c04987170592019403a4093821e0bfc0164075802608c4019807f00e7011c0044065800e116c03d814f12860c1a02ac0650066004c118807f008e0154164807501a501960098231006601fc0238055059201d400482870e2e01942b2802280cb0bbc19b833309aa0e7c2dc85cc806708c400980730066134c03d81cb00ca0b240f0828700ea002418b8715040601c408c814500460b2c1778093050a0cca049c06700ca00cc03d8073059202841188013056a07240d881490126043c011800905de0d1c49342b5805a0ad418c827104a2059c0b7802300120bbc3ed42c984620144162c0e70f9d0a1618582e306c60df41aa420b8d061a7c33f41e18066135426982d880eb043c14389548067019c03a80730462004c02a805100e2082c01981e1062e0cda105c007021e117c388802d063223920f0c03305de249401181cf03c101ce009823100e60b24162828504160a1c16c42c989a611a2162c1d509aa15ac142c11d00e608c438a82d909aa01d20f0c19f026e05420cfc02b004e07240a886e10595050e492893f004501d61188013040a01d40a882c5080a1f3a03ac231078201d41188207021e067a03ac231040e050c087820503c2004c07682c900ea101403f4075802601d409b802b03661ecc1f683b6833f08c4102828304e20e141428715119a1f3c206813703661a840cf866e8e1b0e0c1c7847a8e0b1c1433742218442192a19fc50b067d031e07180c6833f067c33c41838ad603dc09b4173830605ca384c0950d911b0634186c10ca9131e34184c70cd91c1633682eb0cf11bc635b811b8236008a368c51b120e15220cfc673033e1a1203bc2d100ee0b321afc40b10790d7611887de866b0d7c1ae8460802b005419a46cd88121c6235ec3930e711ad608a84a08d532494426422f845e0f02263c4c70cf113fe33f867909fe1a12352c1670a3213c2272c5b109c917e629f85b10bf11a8e12a87ac8a6b05b429a4125831e049234cc167109e13d2207c1db081d195e05c82ba82eb05d412845478a8e192624184c50d650ede19c833706d20eda322c4f90b8a24d220dc41b0b8d071e0b78645129e154c016809b04a2071c13d46458aaa05b44a746378a4e1bc20fac11703e917ee13d8899040a047c0288022806f129401b84a08be717642ea82970a761fca2f5c21f0e11069e11583c0829f054c0a781a7026d1776101811f116d170e2f381cd0a2615542c045b986d60eda2d7c1cf023615aa2d2c2fd00450dce1bd83730ac1030e2ce80c28b0b0a1448845778bca218c38f8288882f0ab420b40cb819625ba238c5a50bf50436238810c84c316741304129897e04a2140c59d050115d62d085c286b3167c47941f98b4e07e2049c1cf0125066e1ac819a869700ac1a5456b8462238a2a4c51b09410a7e14f85510bb914762a4812f0f1113662e287c9109511be1b3853688db047c250446b8986201a1d9c5890faa0eca234c45f023a054c0a781c9026d117e08b8896881f087442c436f9392221c27a40ad897a229a042c0850f29016e01a80ad00b5089e0ee8226865f172c38f884a865306c409b4327805226e2190c21b0cb10a4e08d819285171b442e641f18d42061414941e18456214a0d6c1cf0595061e2d78186833f23e433f40c784620b4a05dc065001101ee05d867903e202ec0cf857b00f6135c2d28659018e06b40f085ef050e17343c9867f0ec21dc421f8297083219dc35a889f11cd07862e585c704fa212c1b6836713820f8a0d6c8930bde0a1c2e6846d0d2d031e0cf80bb0af601ec26b81f10b4a196426c840707be16e402b803706da0ca429b867f018e1dc20cfc0bb0cf201ec341840f00f61a0c0f0864b035a19640f880bb09ae12e41938673065e1a5c291836f0ff20a2c337819f0cc616d42a083fd07be090c28e419f833e248a145c0a309f21504234866305160ef423f832085170a2c2ae845f0be511a604a86cd08420e9c430436f8d0617bc335836f08371a8c2e543218d7a0c84248432f883607c403d832f07d60a2220dc32700f607c42f785c6864f01ec34181f10176135c19386970a46113420089230e3617aa193c1f100f61a0c05d84d7006e0c9c2e68883123217aa1f5c34907d5078603d868303c2103e33f85b10a821d8421f8419067a17e20d5c1ab01f604da145c5b50ba9078605d807b09b2135c0f881e1081e08c40098405083602ec03d84d7080a13640f881e10462004c145832e8837148434b80e70106020402980ad08350a2e13b828905160d2421089c111da01fa20dc6cd076e108420e872310e1103e2f280ed081a20ea0f0c1e112d50d0614e877083c307c405d807b09ae1a0c33581e1068217bc1b786a30b8d0dbe2a0832a868315041a086a300990d062a08037064e246419541e180f619ac0f881e100f6) (ReplayFast.packedGroup 6 0xbd21c3c38704510b1e441852d058e197c17ac6730d06202433842c7858e220c29682f50b9a13e433986830fa619b217ac7f9051214b41f542c78a5a12e439b84c681f70ffc07d83ff038a220c4ab83ff0f26198a07dc1c5110617341ed8957051203ec18086630cba207207dc2310ff617341ed83df058e0a2417a830106ca012427a836f01f6135c0a5431b86361e723c9c793058a08a441c82888f27220c40e87e30cb90b1602982c48e6f146c24f830105120672392c4d5075a0cea162c2310589032609b81ab0191167615186a6843704242ce81db043607ca2e7c97b07520ebc2e7802c8157167405546e58a861a2a368c2a910591946151863384461a9a014c029004e0c7400381368c2f145443c429985321dc22e2c00907bd07160e286968a630a1c43144a78ce610fc2208419883219c208ac30102290f9e02b86e500450af614884a483fb16c42a088b50ba9045629384a68223043c33d407b84f605d201bc23b006e01ec48a85c5123207f424f82bd05ee266a01bc66304fa196429881110caa198c48a81e9006e058408a89190b8a0c0430b41158f2606741f340378cc6045401b86d107cf1b2429283e68a6324542e28036822b076c0f48139064203fc39b81e90cc604e42e68633122a14bc29885c5022a04821f3c65107cd045608a872504a11e4e2e6897c80d301a401c47918a0e1414301432186421952171c117108504ee08482e304d604ea3c0c31300451936180891c8433193410c4015881a00521aac355121d078e0f186628ebb1354198475581c6019c03e407380e61d3605d807c834b01cc1024181834a06022c2c2870b0a08a22eec9250bb91d2e22984550059136607684d88e8705bc0b3805d011a0d1c01140cd804e033239dc5e30b8d1ce62f187fa8e3f1354450416b8a4a0a240b5471b87c60c0442582088e2f075438b471989a2069a38bc23111511c4604880228ddf102436ac92f00a624ca355c4d10dcd1a8617883da8d3f16442df469b8a92146c24f836f06ca21e2349c1970379119e23384628cf708ac37e4657839e008a2c3c6d900450e1e04a83868acf03b41d487d50b0e1f5c2b3464589a2228231bc301076518860ed86a68c2f01ec24f42bd857a206c21041fd869214840fe418d831a02d4011418b87be0f6c0298697031517ae25282f90011173e07283628aaf1fb42ab43878b9e05d420e8421070e00b22e7c09b0d5516e6256860f0c5a20aa2d3c0ff03ed0a2e14586c900ae0a3c448428b8b72169c14545b987c6169e18088788b3f0be425240d1836a03422cbc0e5005916462dd84fe85430a843db458d8542195a1afc31705e20d7a2c5c5e703aa0ec447e457b885a1ef22b9c0e50bce15cc1d783628acb16043ea855889b3103444644cd8dde153c43741fb8a9e07ea256c4490542176219bc0ed0bce0cda0e5c4250395084e2cb84ad042506661bd81990c1d132e21f888e88d30f7c029882f0d9224cc35a804888b710241f6c3df105e012219fc5a1108d0bfe2d0885a85c716840f9419b8b62066a04bc5a105fd013e2cf833e8013013c00440918122002202ec097001101160228008806b00d40044005800a01720e0c0eb099906de0b681b681fb045c07e404b88be012c102413b897e04ac09d80c102520b8c0e04291816a06341008290836306c409a43c387860584212873a83a3172c0e883de879b11043af43778052009c2ac4039807200220cdc2a30cf505661bb81590c4a185c012844903350da607685e705a90cbe2678636831303b4206847c82c315ec4c181610a5e19bc2d38659065e0a1c2e64161930619bc2d38659065e0a1c1f6857b131a080c116805b033a0624197866f0b4e19641f6898d13060a1c101822d00b60da427c816086d30cbc4b88982831322143854161831219fc29f855b0b1a0da433884e50ca20582197c66f079a06242ad857b1306169c32c85ef065d0fb60c4854107da198c2c5869286d30f34339841106d10fb62bd866f0b4e196408b811f079a260c0c4855b0b1a162c385827d07da146c29787970cfe220410285ef058214fc32243ed8cde260c2d386f50cb10f3633785a70cb2260c1f686630dea260c33785a70cb20fb4331870b03120f3433f853f0b1a162c322829710d10fde2f285ce87db260c2bd8189079a19fc29f85770fc90f364c1857b033a19bc4c188830cd6169c32c827d0cc61a6c0c4438b851e0e2a1e0c49f05ee008a0c4c6830af619bc2cf86850312241433741898306062408e83c10ca9075e0eb8582878319ac2c8812b0bd506260c485250b8e133c26c85cc8313149443d8991094214942e381890ce601ec38e8671076f0e7c33f404b809600221cfc4410ec10da62208368856713c41c484f4819b094412580cd05650e2e3c985c881e3247412640b3816603c21c2c16f04a10e06250849f023e0c04011437d8c9619bc1fb866c86f30abc12543698cbe1752049c22b0fe224940494363923a0abc16841d98bca0a241674181830207621aac05700450ad620680130569068e2ea81a30bb10cde11886d4866b134c374426580820992189c36d07b50c2e02b83de860f110418742ff8a0e09ac3d642ef8a0a1df2175c33507990b8e377854f06f212d2164c51b0c410ad61d884d506710a160ea84d50f3508662d08219117d091628f8900845f)))) (q (q (q (ReplayFast.packedGroup 6 0xc042f3849b0482075432283310aca06d43d742418cfe066e2a38654810f19fc05181f9060205ac34285050a0e03e40c18255123a198c0f1819b010e121c24484e30ffa09020cdc301124a247433185e70cfe0f7c0cd843f11fe1b341d482430f06108a043c30102d61a14492891d0cc6078c12a85e70cda13e4043843f0496017c1f7830d0dee12cc1c686450ca9092e32c85e70c7a08740ffc6cd0c95021e15185050a0e021c14c41f9814613e40fc4183814613e40c181f989fe105427d41839066028a0abc94b09a2075431b849e81bb209c32540a38702055c06e84f9014626a40c189610cfe19e4059809d03ca1a120d7c4d10aca16040da81af0495027648a85ef013a13443c2841d0de20b7c20c418389f226a427080dd0cf20e04051867f0cde26a43cc86590ce61a142d8877111b21ee4154860f0aea1e42059c67f090619bc0b086ba8147258433f85b101460a742eb40a38caa19fc095872f134e1954262866d09861a0c25c896305520aac14b83810cde19fc2d8867309f2028c32c873b0d0a10c4059826d0ea102ce2d8879111b2183a051c2b70cc619fc1c0866f01ba19e427c81e904e207e40ff88bb0412047c432824d030602cc3c686850d5614141d68023014602540bf875a83ff07fc25041f98cc609c41c080dd0cf21bf410281f9065e17ea1c0c15701ba19e433f84f912d610cc34284fd0a0e14142818663070212e4268857c870319cc24f83010b2619544c783810fe2085c2ce45938b620cc405186050ee22364321450388661a1427e80dd0cf219fc4b0850309f2164c32a864906b5164e27c84d10a021e14378854b8b62175421f841c8a070e7c339450185f2127a270c2770b99123e341867f091711ac32a443392d6037433c84f909021734143828906020f8c219880f0c9510ce33f806d0865120633984410cfe25ac2d8852d108910ce121809d08390f56412867286b7252c33642f78ee619aa12ec27d040a080c0fcc05b03f1055e0ab896a847b21a434141e5853a1f420abc1e303b6196406e867902ae08b4138879909f20b8c0d285fb05ee1a0424f416983b619620abc1e501ba19e40f181db0cb21e6432a867f09f2055c0b4843f083a079c04a838083cf12e440341e583b619640f1827103ca055e339896102ad079633981db0cb219fc06e81e703ca19e43b0843f088a110c3b8841d05521a3402d82d711761bc20abc5930ed9037627c848b09fe13ec06e866302ae25aa0fcc25102ea02ca066c027016603320abc5e30f51037624580dd0b4619fc2d884fb09fe140c28084810ce613e42a581690882111422184e10cb2123c33881f90d16055c2cd8481077608f400d863506b508f612e823c83f310cc30283d503f2040c41146718916168c2d884810a9a166c33a83bd0d161a34302810303f1177e22c84570059123e14d873b0cd50f56021848b0b460f5424781f881eb040c09680f48a97077432c84e191be26b206ec48b09f613fc29680dc810f16c42a584e1048208f40438610853316c42ef40dd891613fc337867f09f219ac06e82990cc5033e20c80cf0841107e40d8783083e107206ec5cd04aa19fc37a891901ba19c432546998cb2256c0ed86608d27102c36c467189160ffc41c83db0fee129c3b040dd8cd60a7432c80dd0ce513ee33f868309f619e227ec67f09fa1a0a10fc21f0ca901f611882d5016a01f230cc40903a116a62d4861883871a4c0e1417391a205ca208c01d0d310d46208835088431084338441d883a19c2378c99b0ce11a464ca8670811f023c3384095812a19c204dc09b0ce10d161a2867088b31164338445188a219c2227c44f0ce111362268670869b0d34338445788ae19c21a7c34f0ce10d261a486708b7716ec07c86908d9f16842dd80f90f7d16e62ad86868b0f16c42dc40c38156030a1cdc5b30735159e2f385668383007c0e041d18bc207421bcc4070b0d0cc626886f0819b0de40664015802a0cc2256c5b3095901962698064858b102c16245af89a616ba0a1c22b028511b628f846c8847108c33846ab8b0615fc0e685ec807302ec01c41c781f21c1c33984410ce210fc342866f086203e40b087530d9e19640e3866286870f7c1f183fd11110886110866a82e713c41a184ee8073011401c40f98b521a1205ec0bd05a502ce07c817280f301e40594383871e0e0c23a46a18f86008a01bc4410ce210fc01b85cd0e12107224ec3e30e360c0424e887880631814457402f806200ba091c271041208141158122822f146c08b88790602200217dc6a105f5171635085c48caf0754355434b8762133c2bf434382da059c3a1802d06860d2c38841d98bca0a240ec82cd01d6195a3c9c1d504560b323c0c50f0c090bce010878105e60f6a365c6cb0b891cde10083de8d5303b4204880b0d510da60ea836885f70f6c1ef82fb13890f6638d83d9094906060c0824e8d3b0c0448e87a28cbf05842e04521804a18aa0e3c1c713390fae0ea83c485df10d4177439b895a2084307402f805e08421c3c02d0752114c45141b1800a02ea099c133026a06c40d987f284b71104477405d80ba0932070c25b01c10dd61ba860f073502f605e82ce85bf0b7c24f42f5807e010c34e42ed910614b44ab87fb0a361a5c29087f100ae024c160887705da227a163c8830a5a0b1c13b8387121a) (ReplayFast.packedGroup 6 0x85c4ad8321004e19e400680fb03aa032c336865d09f211fc32340fb804e085c19080b7001a256c0ea80cb0e0a0b9440740cb80261354461818f02a502de11e8658801b009c27c832112b61a0c065866d098e00341f880fb0cfa02dc274867281f7256c0658027024e1c1407d82d8824f009c33c847f004e032c26386790cba1d1a006c02705b2032c336868312b60c8401381270ce60e64263806d09f204e40d8819709d21ee42a1867d0c1e03ec2fe87050019049e0768403016e0b642918126832f06c436840cb8642009c4ad80cb081a02dc44182d8816f03b405b853281971a0c32c80270cf2197427c895b05b2067c0d880cb0cfe19f41a981598922157c39a877709261d8c27385f9032e040c0ac40cb92b60c8401382d90d06085c34b87f9019606c4404867281970b140738013008a10141ae836301960fa420e419f833e1a0a0d8c5b10b6a16cc33f86630d2e1fe40738044833f009c2dc40b78bca0ce429b836b045d011604a8385016e01141a78420824f179411781c106d6008a057c40500260d741c68083005a06c405a819e804f0c64190895b042e196410e80270a4a14a44be86850c9613e409380e703aa13e435182ca804f196410e864b063213e4190895b042e076401385e9015e038c073802d109e0724342897d01f217042958255074e0b32057c1d9004e17a4339868512fa03e43418659063213e4190895b042e02bc0e4802d071e0b3c14a82a30cc609d448e884f06ce19fc39a85ad087e106214ac67310d2176433f843f08820e8442740af8ce603e416a82d303220a5c1d385d9052a10fc22080af0839009e0ec80f90d06196410e864b06320c844ad821701da009c01681c9078a0b2c14b86da878b07644be84f90d461a12013c1d90d0a25f427c86a312b60c8418c8659043a192c34181d90d0a0e3c0768217035a009c42780230cfe0dac24343b5887e10ca013c95b042e196410e864b01da0c8418c802708061d2c1c683b50ea90e86047841c871f13e4093c3a7024d076628d81d9052e06d20ecc51b0cfe256c33e852f0d060c8410b81d9006e19ca1c6c06706b900de2d885950baa00dc331435d880a0d7219cc1cf03220f1218cc38f09f20c844ad83a10d06196410e864b071a19b4269843d0cde0f9c28d867d0373004c0158319080a011c19c81b9072615821f3c4f911b61a121c6c38f0742117427c895b042e0e34427851b12fa1a142f4877d084e0d340fc842112e61f321c6c3a1071e1a0c32c821d12b6085c33f867d071a14f4342438d8b621a0c1cc864b0d92039c2eb852f09f20e340dc8560874b004c26983a5081a1fd423a43a18ce60f9c1c7884f0cfa1b2407c895b0cb2087432580ed0642085c1d08021039e0e342eb43a1909e19fc1c7895b0cb2087432580ed0d06008c1d0848791e210ce2018474881f10241ed43e78ce6256c1c784f9003e00742bb853912b619cc2bb86850cb20874325840307121b541f2c3590cdd0f861a68418871f14a429385130cfe0c844ad81d5042e196410e864b01ce1dc41c6c29705460b2c48e866287130d342278418838709cc13a893282f7111422185d10ba6158c0bd81970a42070a1c0c34908310dde29d85688363233c0d84363880a020c3d384210e4623a419941b38e2e13540ea81b3008d0d2e26a81d50056011a117c5e508f907e604a842082bb130c32a40fd80120c2c07e815d1265079e378841c81ab21ac33740c58b62176a051c66d06fa1da2043c5e70cad005605184f9135200544b581f90aee1a1427e8961010e19a42f381e5018a0ec41a58589035200b42278389083103163cc8655025619fc33684c50f11021e32c801512d6028c4d481f90aee1a1427e80870cde258c14b80d5018a103c32541e58136114420e40c58bce03b40a680c5005a11440f28479075e2472062c0ed0bce07340628403101505361d4844f08f1035600a896305560aa414b865912d6028c4d481f90aee1a1427e85e70cfe13e412a826d0f22183c1b8814d01da035401681e5813609320a6c5e703ca00b40a680e5046e0b3a0f2c1cd059a06bc11b411b8cb2179c190821d09a2075432587d5074e0cda00ac67f023605ac4d480150d0a05f4051411b9352005434280a309f209dc1fb4015814619fc27c859109fa046c32a81e50bce079c11780eb02561cbc25b84c5061a19b41d88589002a074c2d2422f8146079427e89a90b22046c27c867f0caa079c2f3822f0256247406a872f098a19b41a5855908021c32117c3af0cfe179c32a85890afe07341bb802d071e0e3411780150683151c33642df87621d9214cc26d0086215a0f2c0870cde19fc2db866b03ca0a6445e8790853315342c3411b92c2046a0a6c4d10bce075407286e706c5046e27e859109a226a405184f903ca179c0ea858b0dce159448e80d5029a03ac08d424b8c661952120c6330c9508f610e864a836b08f433f40878cfe021c1a041838cfe05ae341829d10d1021e0fc80a3010e13f42bb8684810f07e40c18931030613e40fc8087014605ac252818d07c905ae0b585e7036a192c35483eb094a19644be832103b603fc3568872836b05ac1f0803b07ce19644be81db043a169c252418387f6028a043c0a307f607e4051818309f2021c336867f036a066c0a6c5e707d613440ea8645002e15940d9814c836b)) (q (ReplayFast.packedGroup 6 0x7402cc8170cc50076121801d016a09fc02c82fa803b08a41c2801d05f5046e121811a800f001c1fd81d0800f007c14e885107f605241ed85b3000e20bc18089a1033a146c0aa80ae800f0f6c01d801f046a19e400385cd04aa1a62003c659002e00144448007024a135c310814f0ca905560c284f505660d420a5c24307b90526428844d0486107208bc11707bd046e210881b0839034e2e580d30b99045e067841f07b503be48585ee81c70af41f140d18d96008a00fc0e30ade25ac071801f080e1714068828d051e0de2068c22900ae0824102810f0471007e4b580e301a2007c428805704521a5c13e884b05220fec1ed86cb0fee13bc2ab832701de0e0a071c0d112d617bc44940d1928225ac32d86730a2a19ac068864b0dea17343bc8662803f007c0ce851b093a045c13e884b05220f64365401f8cfe05ac2928879093a173400f802104021fba06bc9130945034e36e85ee81a3250411040c7843e19aa05bc0ed0812202a057c02307be02d42e6408b8cde188c3364089802a034a03ec03b0ecd01d62e385cb03221064358841c80db05240a584d5002d00a648f8008804b05cc34a400d812a06243f486f0800b02bc190895b004a075400680b7042e046c39c80f90d0a031c07683690bce0cdc2018255000a19e4014897b075e0ea448e806d089a11da036c66d097a11fc32c8663052e076c036807d0cb2198c0fd823f030e02240aa807509e615441a8861305ae18543578063042901f604586fa8053100c19b836903aa244c2a980d108aa0abc3aa83ef114625340c680290ada052a002c403066e179c07681d509a2191407185c30ace244c068874b0eaa0fbc03e80050639031e4ad8321016e003401280af02361ce434280f90cb219cc06b80c709a219e446c80ab0d9e056c3dc868b062a18120c4c34f09dd056e15486e281eb03e4342857b08fe02ac07a85110216124a07ac1db08fe166c192860b0c0e1db431283bf0aa2056c07a40c783aa031c2c140e389a2065a06bc7390ce614ec48985530eee038c0338663074e062406b809b088213b20c4c43f09d9031e0ea83950312007c1d180c70cc61ddc29d863e818f07541d3863f122615c40634189872a0ecc2b884ee8237258408d804c82a71c14323411b804a256c08d86f30d09046e4b0802512b6005433f80af0cda19640068321031219e42688153023619ca0a9c1890cf2168412d8761087e1df421881530cdd06262d884bd0f1208342eb40af8642256c01281d5001a02dc10b84d909aa06cc38b871f0ce6011c2b58583035604c419485e306960eb44be868500ca077c278801512c2096c3bb8663049e1bc41af88a50cdd019626a85af087a008c07380ae804b062416c80650cfa005433f81890d0a1a0c05b8321004a256c10b87e30cde134c2d5867301da06e4057406583121a141908025001a01940f384d30dd219bc218822f0ce5079e0c482d880cb0624342868312fa01943ab867880cb08f40c48025001a02dc190895b09a61ba42d786850d0625f407c80130cb2085c2a0872d0cc6175c14b82930ce617a4220840503ce039c032802306fe0d2446b41e7859e09d40f3429389a61ba40768126847b062434180f90dd908be01280b7081a06243428683001a0c844ad82170d8619bc21485a9037a198a0c4c00d12b625c44ad8321016e003401281890ce6004c341822f087e1104202841911d20d941a4833b066619fc25c874e845f256c05b8025001a06244ab89b2843b06ac15241e7880a004c475835c831317941fb818907560a22097c5950cc500960128683001a256c09785e5102e255c33141d9869a0e9a097c02512b604bc13b81cf8cc6067e40b8682825f00342e4802480eb121425884af025e01d2012c6830a82067c07c86830cb2003405b832112b6085c01281d90972131c0e785d70d0a03e414b82a305520aac33186df01da08f40f38429085a19bc302868b0812103c1b8861d08e9079e0a984191322127a0ecc025033e1a1407c86830cb2079c11280b712b603b434280f9001a0c8410b86d10baa175c3bb843f052e198c11e821d0726076423a8605081210ec337421d852e08f409c82b7045e087211ec0ed06ae10e448e866f035a1bba117c42d0aba06f400a421d8bee158a0f3c68512fa1a0c32c86790a121574342850901f219b41cb81cf0b8209b430281d98da2175441f85d6839f1a1407c8224804b067c01280f90baa0e4c05b895b01da0ed2012c65912fa1a1405b895b033e03e43368683001a0c8410b84c10e5a198c09c82b70b7e00540de86d10baa112422380248383073c1398167052506f60768389074e06f413981ac837b03b40d88349123a011401141b1939200b42288418804b16fc28680250c5606f42b1419f81f21a0c32c80b712b619cc0cf81b1088a110c0e086d10d15070632c86850ce603e434181d9086e10d40e041d98cb21a14339897d01f21a0c2df850b0a1a0726367860483631a0c336867307321a1407c86cf08ca10d40d881c1844a18120d8c6830ce603e436887b90dca17520cfc6730d0a1b3c33986850d0601b415b819f088a110c2a280de833f19cc07c868300da0adc36887b90baa150c06f41978a021e14024874c831f13bc35283490045054e280878503cd049e1d280ae81f7175435e8460804f236c337400d816e) (ReplayFast.packedGroup 6 0x11c2008c0050021039e003859a8023000c0b486790cde0044069c4f701a5032e0ea82310195034e25f86550006001c33786590d0a034c133865f091a07ca069c0070bce162c27c88ad016b11340b14011800619e427b8169002102864188053877a21541e740118006196434280a100061a1423f82810cb201bc0088267016a0ef41dd860700a6000205ac0070e7d01be00385748023000c003831f08fe1a142668075050218142ff868b0172136432580410e8a01bc084801081431444041c26b021618c203ac0070721006e00d86030c7617c41ce82e706220c8a006c0950f8e003201dc4010762058c23e810d0e9500ce13a8074800f03e4001c007000615dc00180a1000e000c2f280330caa020c32c4037874e00b407282ce800700dc001803b051619cc05a84410236129c0a48879069e0d0a05ac0370006001c01d82ed136500ee01b8003051600dc0018007050e00cc24080e70d061b042e680150cfe14fc0ac80d307fa045a001c007006e0a1c001819d0cfe00ec33180e7056100ee33f80030ce600dc07486830f6205540a74003800600ec33180070e72067a01dc003022600dc00380030cde19cc0b08425077202d401d83d10b0a26c205ac007088216cc38a822d0df20492001c3530cfe005433c803701ce1a0c09780330d8205840038287092603fc42182030412016c36982c10716000c05a40838a5a03bc3ff4037810619cc0b280370a36052c220816b136500de0b286730cfe039c341867d006d05ae27080068107001c0418161006626140b28033091e03a600385e30a4a03a20b2c00702ca020e39c808282cb196401980e70cfe1954077c67903761a0a074c7a9000d00ce01980e78a5a001a03ac3a705a100ce003868300ea00cc3cc8058806701d407380e9002a19f4019868701de0566339868309d219b2019c0e9000e01d433e80150cf2039c339822b0d061dec336803304ba0162074c08301cf028403ac00701ce15dc00380e7110603a433780e70cfe16c41a9865d0cb2076c35c80070bca01d2074c0e707f603a2073c0e70ce61a0c041867d006e19fa073c6790cba020c1a9867f0b6219f400a86590d061a1c0ac40838d0619cc3b7811300b1014611680e700a2020a0aac007045a17ec29789568297001c0a5819d05120c041a482c8829f001c143870b04ba0b0412680950d92255a0a5c51b000e0cd41634149800e0a1c02b82288137177c04d4125800e09dc3d180070d2a248402d812281370f8420e809b005901ae20c841d05c201aa089c00704ee173411481f9069a13ac1d3886681df001c41c809281d3001c2f2817081a71cd4434843f052e106424c846e814314c40034053820607ca003c00700a6028201ec8750ce5001e4b580ef01a6014c0038161022603a432c80050cd6198c12b803d09a2152407f877e81d31454449869b01d21c72077c29d01de044c38786628227034c4b58515003a25ac4a280d281df03bc32c81db000a19e4003866f00a619cc4b580d302c210fc221844508fe049433185b50225049628a800d083903be14e80d312d603bc33185b50c2e176408dc43f0701044e2cd85f50dad03be28a86f481d30d2443c40e3885e0baa069c8190cd60cac0c180530bde106a062c31b005902d613e85c880a7014c32d8053002a001c337866b0bc202d43318961018a10fc0b1866d0c461ccc33c40c5818a19fa03ac44d00e902d60be80538d06016414e86830306014c2d986da80a700d42918052806b113401a841d06920254011409d88a200b203fc6910839014e1c485cd03620d2448c4035889a1062001c00300b61e5a00fc03b0cc1001e01a8007003e014c28d8803129617ba029c66b12c20cac01a801f000e245403f85ee803f001c339866b013a198c183801f013a198c003803500a6200c2f7851b033a1e2c07182f90226146c26883310a921e14348836f083a0e5449585de813b001c02986730cd621d405a40538cd6014c4d5866280a719fc33680070ce600d448a85ef0a4a0e7c00380350cfe02740cd4049861a0c0a01ac053000e19ac33186730b6a0a6c36380490cd6014c331829b0b6a163c33b82f107fa0f7c08b8839083a199401a8881011e1dac0b2837680a7012400388391232014c077841a80a7012400386730cd619fc02984410b621c1a029c3fd003e014c33b811b07bd014e205869307be246402980d2816b106c2f785150b9a007448c4049809202d4003866b0cc6035e1838672816b012400f8007016a192c335865907aa198a05ac64f101e1fdc06740498092001c050c67310ea19aa024c007003e012422c85df02ee106c0b685ef01ae14541a4891a8093049420e841907fe052a00ec34908420036006809b1225001e0038409003a02842f083b108fa03a402440a1803a001c21e81830cf2007c32c866b003a001c204892f014200ec33182570d31028634981c51235012636e8414803b007430c8006803b007c3358007053a00140da801d0cc6012400f819d0f16146c0f085b50141012632c866304ae076c32e87ab125d0076204818b0c9e203c00e8053009202d418240af8fee13d2050c409125e02bc024816509e214ec05041259022106205ac16f05e500761ed84690602125c48d4007800e101c00e85e107621cc425d401d800e101c00f829d0d0621440a485b31342))) (q (q (ReplayFast.packedGroup 6 0x19cc07784d10a260074220843101f500762898047003a2472023c00d005e0e1422b85df01920e9c2aa81b6805719cc0778431132d004e0ea866f0ce613441f883f3136219b411887170ad6004c07b81370056019417e87248083003419684f109de063c0c4816d069a09d4020402f801a108c1a68194802f00040988659002e195417481310002196400b881d0cc619cc017867f0ce603bc32c813100fd00be00080bf0882144c084805d01f1005e33980170cd600bc33180f10cd603bc3f1811709a2144c08085010602011a00bc0690ce603bc3f180170cfe01fe0b2810d02b61b3c177809680d319cc33180ef00d2005443e406989a2144c08087850a020c043af8331087e110403f405d82960a5c29d86a502e604843f782750499011e2688513008e0cc43c289130122270c034401783aa1344289810100ba1e1428083010192247419880910072093400b82c102a1025e04b860280bb144c0ab400180ba1964000866b053a235425581028003017401880010cf212f433684bf0caa179c142853b09960422069c7590c9502e635286a080bb196402e8031000219ac05bc0ef07f60862041c24f0486214203ac02b0aa6173a02ec05d0cb219e4077801501060d4c33f801512c21dc4397814100ea1d84420860d054603cc074405d8276017400080310cb2014c09e8679017203bc041877d0cc603bc215842d016e056432540b78bce02dc366891d007d0176000803101de19e4284868300a6143c288865900ba034c2f3867901de04f40bb872104aa00fc0ff81598c06001c0ed847f02b1034e4cb80ee80bb19e423f80ef0a121a0c28785110b7a10b406d860301a6198c0ed80070436195402e864b02b301840b4860e81a711fc0b480750c221a2c224870e8063196433c80ef006219ac06985bb0d05034e33c80310cd619cc07786590d1e00bc33180ef01a60052017c15901de07743b5829b061e0dec40f82ff005e1eea08bc0150d1d034e069843f0882003420e40d382b2059414f868b022e02ac0e440c3818603e2018c13b0cf2034c09e803082b718b430780d98552040a05cc87d01dd00c63398659006219fc077811701561b3c30281650ec21dc422282a90d1500c632c80ef0062056c2d680be806312f407780d90cc602fc077855b0d9e036c22084270a1e14440b2815500621a2c05c846481b3143c28880d901b6059415386110d161544081415b931603ba069c13d01a619e2003c00702b503ee00380fa82ef001c2bd40038006071a0b8c00706e905be00386d082d7001c34f4169800e13320b2c00711b1056600382a0813f000c04f4155800e068a027c007009d053e00387508297001c2f94149800607c209ec00309ed04ee00182d88263000c4be412d800e1bb2092c0071029030600380c08173001c05c411b800e089208bc0070629044e00383d6821b001c3dc410b800e1c1a084c0070ba9040e00385d681f3001c2ec40f5800617a2078c0030bd903be001868481d3001c27340d3800619cc34280d3002a19fc4b0825b08fe1d8421f8419067a1392069c6730cb203a405f80030ce6137c07a40bf81a600341d38457017d03a6001800708fe1964342866304be133403a82a70d16170436780db8a221e0206cc00704be10dc3a840538bce014a069c0cb001a03c2065c517003902fe1a684228143177c211407187f61f1c0758275007e15e202ec5e707d602dc48e405387f61134366888f00d5012626d801b8bce244c2bf85810752006a023c57f072a13ba021c071048d010602e802c807f179c42e874a803f03ac019401b839a00b2000c00300020b62008c0070b19000600280030d0a19bc00086730862196417b8003000219cc33780110cda0fcc34284310cb219e431181db0ed20ef41dd803f0035004600180070cb2000433780111362076c15b86850ce610c433c855b09ee007c32a81d50366032c0098231043a13c434f401f800e04ea008c003063e0adc34286730862196433c855b0022195426a81d5003e192c0d980cb00261c5c11880470ad6160c46181310652077c1c980d90359007e00180070cf211fc27b80410e82006e00180070d0a19cc218875104d601bc05086788023001c23f8431020e042425f828100de181c30286010c5218e40d0878f027a119c34580db001d00060028003000219e4337865909ee0044382801b03b6010a00dc37d07e219642f381db0e92195419b83eb052e095400f892900be0842008c16900360042021c0030cb21a1433582670cc20f243b9401b8006034c33c4011800605a41d8800107e219e433786590d0a13dc00882e507960f1c3b981f70cd6042432a828500921d72008c003076200041f8867908fe196427b80110e92195426a8013056a0cec186872305ba0924184836d095e14ec2774011800605a433c866f0cb21a1427b864b00821cf432a801105fe19aa008c00308fe13dc3a3858a8003000c33c866f0cb213dc008866d0e0a03a40028003097a11fc342845d0ab6006c1de83bb00861afc0818001017e042c02984390c0d02fe13686608087000c2ad845d0d0a006c1dd83bd0c4600fe02080430a22143c30282f50c3604b4465820f017e018a00dc4bd08fe1da414c849107a610e4288803f03f61afc081801a81d312f423f80e903d61252074c66f0b320f4c25e81ef03da) (ReplayFast.packedGroup 6 0x207ac6a9000103ce088800081e30b8c00040ed90ca0002074c5fb0001012e025800081c31c6400040df834a000206ec67b00010366236800081ab0c2c00040d183ea0002002c00504dd033e082800081931a2400040c18466000205ec925000102de002817e816b09ec00040b38fe20002058c7990001029e3818000814b190400040a18d8a000202bc0570001027634a8000813308240004097840a0002049c279000102461388000811f047c000408d823a000203dc22b00010156116800080730004267805508da04cc03d832f00de07d44898023011a00e203dc0010a26217c23681d6805b00040068421005a0d2403d40738bd60002028c00101da11b422f840300a201cc42783c0810f0fec49940838002134c0d3408180021b2c03fc093000101b609e816a808b113c04e4031800201f40ea85e707f60c2c022803100da25cc37080e51016024a03ec001080603b41b4880b124901de2ee800080df133c3d0406b8a76040a034c8b70001018e000841d0832016c04783490285017600080ed045a100c0404013899e0174009402180020fec185893300420a0c08f85e70a52074c2cf81930356263407e874b0d6e1c4c2cb82468013000420c834f06920d5448785190ca60022030c0010692033c1b78206808f10ec1318720808b000408c810f01a100c600081d50d5208ac1fd80990f261bfc1d783130e6e0394389897b113a01b2015c941000100160f480018002001434180178a820a740814005800a000434180170caa018c015866f027600c432c804500021a0c019846b0cfd00ce01a803303b21042019c03504e61f1200bc063005619bc0008683027600c432c80ef0262005c325803309fa04e42a0845d01de0adc02281db00de0364092826b00c2042422583730bee10e43be40338cde01ac0228034802f018c015866f00021a0c2a0813b0062117432c80ef002e076c33684c1008a00cc27e867f03fa1474060844b02110116077812d088e11240b780450d1500ae000813b00621a0c1fd8063038600ac32a815d008e01a4095820a808f0004341802b02ba1954018813b07f6018c0e185410daa04ac08182970f8a082a015c03100c6000409d86830a821964077813103b6011c01580770cfe1ca424187610826039a03bc3fb038601a2035c51f038101a61fd8851105e090c1c282511386059c499404787f6070c017804680c700040e740318262000403180a50d06150407a86730cb203bc03480310cde10c411b814f0206095414b82cf059a1e7c0c0403180d204c40008063014a1a0c2a080f5006219cc077823702060a5c3f1866d09ba14f433f806b017a1e7c196824d0c9a2032035c53502da06a4129879f05a501a6098800100c602943418541006219cc32c80ef02060a5c03480010d0603bc21e866d0a7a19fc1ff880f0d3a0fb2031c0ef0cb20004341867300c601a63378045021a05bc0b2868a80c70004341867300621f8c33684c1073204e42a082b7021205ec081404f852e03e2023c3fb01da08c40d686d4808b046c027806f0c0900b60f28389005900ae419802a806708c407681bd109e09d40224017846203b42698126800300140004011885a1c82007c3170f950006008800f0cb2000400b866a803f14ec084401781de02dc06a4001801e196407780470022000400d801f0cde005c325837d04c9005e00d866d002e195426288070cfe00cc289885f070d007e000800f008e0fec0e180650bce214438983db005a0e9c18081cd00ee007c0af80828067115407285e70065011e008855b01de196433181dd04be011c335876b05360cfc2a882b902f20e6c313862f037d011e3318659008e003c07285e708aa0194019806280cb115407285e707f611da02ec0e50bce0ec422a840108f5011e00880ef0cb2198c0ee825f008e19ac14d830f095a1dac17f833f0dd60ae40bc80a70332180c21587e0808f000400780110cb20774023806509a20172032c59d0ca9018e33780dd01dd011e00781310cb203bc12f804680bb004c059404780fa214200dc4010762179c446847301d61d2c29481cd05bd005e2f38087123a0faa008c00f000200440778659002e19ac08b85130712217c0f2802c802f004400780010036005c32a801b0cfe010600e8340805f0a5c081401b8a260e241d3804103ca244a008c01b001e117432c866f0cc6004407786590cc6097c0ee866f026200bc021c44d0bce03b4019c40308ed00be395864a802303bc12f866b00de089c14d876b00220aec089855101c100762f380b48037003c000883307f62144226802b0036106400e86d505c21ad402183ee80570fec226806a803b14a4058857880370fec226845b00d5005e0ea80870bce24740d7852901d6053401940138a26006a007c0010262005c009881d01de1964339866f08620bdc337867301de198c00780650cc6144c15b867301de10c40b2810d00de0074220815508c6132406f401d801a007413a891d031e0d242aa80a0803b00ac023400f8cde19cc1fa83f303b603bc32a8065021a059409582b70862156c35388cb0552183c30485fd0c4e187c0078063027e0ef40a78255003a110408484a901cd007600e802b805e07342ef4013802e03bc32c86730cde004c43f866a802719bc33980ef0002004c015805d00cb005446d405d83aa)) (q (ReplayFast.packedGroup 6 0x4001813b000a19b426080070cfe0024058857c8013268c33140078002000c09d80050cda002400684dd01b21954095801909821504007866f000e072c0488673001600bc04e400b8016025c028805a801719b410b80550c96016c00587870131003e07780030056021c32586730882109c1fc400d800602c402c40098006001433684c1001219fc2be80010006002433f813b016204ba002c00102760034002800101de13f43f183e4800b000c0008005080204ec04186550a82001c012874b001e192c11180030caa04ac0ae86b3096a0c3416d8212801f024402a80f101d2037c1a3800e801b000409d8005001a19fc041848b00050036001803300b1001600180ef0a8219cc12d8673000a002400080ef09fa0042004c0030a820134012809a800f0164001400580021f8c09d40038d0600060778007002619bc000801506b100060018001002600240028513020a217c09a829d01a2003400d806b09dd006e32a866d098a04ac06382e11322129407f80d30e96100c1f78067018a02ea006c0050012144c08280030002133c1d8832f00de036401c80b5004608e40254003800219ac00980070ce6000c1db400181de001c000896104b619cc33f800501c2195400d8340800300140038009002600342f38513012200fc000891301ca15cc23c40018bce009400085cf074e0b0c1d48478801b03bc15b866f08520ee40b0823b0ce60034220866d07e6038c46d875b08c602a405b401381de0014003801d12c2096c3398013001202040438093011e030200ec009000a020428980130cd6001c09980d100e600f2009c0ef000a001c009896104b60084339401380120014289894b000e00843398441003e13bc0008395074e0afc05980b8801303bc003800902c219bc214809f000e002433783b902c2004c33f84830059004e00280e10caa198c00e801303c6006409582a30482017402f8214803b001c33183cd0ce50036077866f08520584267832f01b2040403482e513621faa004c663001a00243f2400d92c200243358005020a14ec331800701ae0fec04380d5011e052406040098cc600ac004864a800f0014003800d011a25aa006c0070cd6198c4d580070cd6198c00281050051001e003800501c2195400680bf00390036003800501c21954006801d8cfe005400880410ce5004601380ee801b198c3bb80050a26038432a853b09de0d2433182a303c6090402a8076800f00ac003864a801300140708655044604ac36b4007800a038432a8007017e19fc4b0854b012a151c294835a800f00140708655044604ac36b8662800b00143358679027a00340038655001219bc077847f097e10a41408129020e00d400840098cf2001c32a801d0012231c29d89610d4a00c2003c00d003a00240028007053a258c0678030800f19ac33c813d0cde042c2248447000e03bc21480350d16036c479403581de09a4390403187f603541ed87c700460d9444d80a0803b0014335867310ea00360028009053a00344b140118736180a004c0050012004400e80ef089a19ac3318259010a1072008c0ef0cde19ac33182590eb500260778009027a0014335866304b219e4003872711721124223868b0022036a004c0050cd6198c4d5801d061e10fc0a38008803b001433586631356007400140298c5e195200ec673005603bc325866b06c2198a002c01d008619bc33c8005005200c432a803b0cda00d4044867e806b03bc33783b9085219e401a8091007e00942f3805511460ea401b403b8cf2195425f803b0ccd010e33c8005005200c433c8655097e012433340318122179c03a80fb002a0e9c018808b08a6014a018c3fb00e100a600e8029006219ba01ac0a30cdd00c61dc813d0cf211fc016c1e301cd00a600280f50c96198c0f182a3049601ec018400581de007415b86790ab619cc2138441005200b411d80430cde00d446d80ab0eb6144400280a908ca001c0868170808719cc22081090a76019422087c70a32015c0a580f6806b0f0c33c402d803a19cc077825b0cc611042a78679018603ba014c0ef0eea19fa00ec679005200d400e802d0cfe011c016867f0122179c03d8417008a03bc33c80530cda1c14056401d8052198c0f1801d0caa0a8c0218240803b013c00a8035005219e423f813d003a054c33640538bce058a027c035005201ec03e844d083a0e040318665017a025a023c8f50ca900d6029802981de19cc01a80290cde10c405f806d01dd00a601a86790052195425f800d0ccd00a601a809100f603cc06e807f012e032c07e8029019a01e405380a5087e013a01ac663006a19cc33782a3054e059408185510c1e03bc33c80ab01de19e409e804704c2180a01ac1e30cc600d432a86510056192a01ac6630546258c03d807f0a2e0182019c033006a024c0b381450489029e1a28418811b144c42f809a810f0fec06a80868103023426880a7022a14a402b80c880e70fec06a83df00e6023c04340758bce0094048807b00e901c6079808080cb1a9400088d1074e03dc02b80b8801b032c00680b502ea026a024c07100ca012401dc5e70075028607e80f90046059c05740758142075401b80eb0f8e01d2012c2ad02da03b2000c025000100a6014800080f301e400041058e02000207ec6cb000103ee3c9800081f3171400040f78246) (ReplayFast.packedGroup 0 0x3002e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2464816 : (runProg 6 (evenMask 217) (s2464816,get4 s2464816 0) p2464816).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h60 h63 h64 h107 h110 h122 h123 h173
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u173 := posOk (f:=f) (i:=173) ((endpointIff z 44 (by decide)).mpr h173)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u124 := (R u123 (R u121 (R u107 Z3028 107) 121) 123)
  have u127 := (R u123 (R u121 (R u107 Z3037 107) 121) 123)
  have u115 := (R u123 (R u121 (R u107 Z3039 107) 121) 123)
  have u91 := (R u123 (R u121 (R u107 Z3041 107) 121) 123)
  have u205 := (R u173 Z3733 173)
  have u207 := (R u173 Z3735 173)
  have u210 := (R u173 Z3737 173)
  have u213 := (R u173 Z3739 173)
  have u214 := (R u213 Z3763 213)
  have u178 := (R Z3782 u214 214)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3933 u60 60) u124 124)
  have u66 := (R (R Z3934 u60 60) u124 124)
  have u3 := (R (R Z3973 u60 60) u124 124)
  have u67 := (R (R Z3974 u60 60) u124 124)
  have u8 := (R (R Z4009 u60 60) u124 124)
  have u72 := (R (R Z4010 u60 60) u124 124)
  have u27 := (R (R (R Z4074 u60 60) u91 91) u124 124)
  have u51 := (R (R (R Z4155 u60 60) u115 115) u124 124)
  have u140 := (R Z3432 u206 206)
  have u145 := (R Z3481 u209 209)
  have u148 := (R Z3508 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3574 u208 208)
  have u157 := (R Z3595 u214 214)
  have u160 := (R Z3614 u206 206)
  have u164 := (R Z3652 u206 206)
  have u170 := (R Z3707 u206 206)
  have u176 := (R Z3758 u206 206)
  have good : Claims4 f s2464816 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z1312,(R u107 Z2254 107),Z3353⟩,⟨Z578,Z1517,(R u57 Z2493 57),Z4160⟩,⟨Z847,Z1736,Z2759,Z847⟩,⟨(R u70 Z1086 70),(R u71 Z1993 71),Z2907,(R u70 Z1086 70)⟩⟩,⟨⟨(R u70 Z279 70),(R u27 Z1381 27),(R (R (R Z2327 u105 105) u110 110) u125 125),Z3472⟩,⟨(R Z628 u69 69),(R u63 Z1544 63),(R (R Z2589 u113 113) u122 122),(R Z628 u69 69)⟩,⟨(R Z892 u66 66),Z1800,Z2787,(R Z892 u66 66)⟩,⟨(R u7 Z1129 7),Z2039,(R u57 Z2953 57),(R u7 Z1129 7)⟩⟩,⟨⟨Z437,(R Z1453 u157 157),(R u63 Z2385 63),Z3757⟩,⟨(R u7 Z704 7),Z1620,(R u51 Z2653 51),(R u7 Z704 7)⟩,⟨(R Z977 u148 148),Z1880,(R u63 (R u51 Z2811 51) 63),(R Z977 u148 148)⟩,⟨(R Z1187 u8 8),(R u57 Z2083 57),(R (R Z3180 u64 64) u190 190),(R Z1187 u8 8)⟩⟩,⟨⟨(R u27 Z480 27),Z1490,(R (R Z2456 u64 64) u176 176),Z4085⟩,⟨(R Z761 u8 8),(R u65 Z1679 65),Z2704,(R Z761 u8 8)⟩,⟨Z1034,(R u6 Z1925 6),(R (R Z2883 u64 64) u184 184),Z1034⟩,⟨(R u57 Z1226 57),(R (R Z2167 u105 105) u122 122),Z3304,(R u57 Z1226 57)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R Z1320 u89 89) u122 122),Z2262,Z3376⟩,⟨Z596,Z1522,(R u57 Z2506 57),Z596⟩,⟨Z860,(R Z1744 u66 66),Z2764,Z860⟩,⟨(R u70 Z1097 70),(R u71 Z2000 71),Z2911,(R u70 Z1097 70)⟩⟩,⟨⟨(R u71 Z312 71),Z1389,Z2335,Z3546⟩,⟨(R u6 Z647 6),(R u63 (R u27 Z1552 27) 63),(R u51 Z2595 51),(R u6 Z647 6)⟩,⟨(R u51 Z905 51),Z1828,Z2792,(R u51 Z905 51)⟩,⟨(R u71 Z1146 71),Z2045,(R u63 (R u57 Z3106 57) 63),(R u71 Z1146 71)⟩⟩,⟨⟨Z451,Z1468,(R u63 Z2398 63),Z3868⟩,⟨(R u71 Z721 71),Z1629,Z2660,(R u71 Z721 71)⟩,⟨Z998,Z1886,(R u51 Z2819 51),Z998⟩,⟨Z1194,Z2130,(R (R Z3206 u122 122) u125 125),Z1194⟩⟩,⟨⟨(R u107 Z513 107),Z1497,Z2466,Z4098⟩,⟨Z778,Z1701,(R Z2726 u181 181),Z778⟩,⟨Z1041,(R u70 Z1944 70),Z2888,Z1041⟩,⟨Z1269,(R u107 Z2214 107),(R (R Z3311 u124 124) u127 127),Z1269⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R u27 Z1345 27) u59 59) u155 155),Z2276,Z3384⟩,⟨Z612,Z1528,(R Z2562 u178 178),Z612⟩,⟨Z875,(R u51 Z1749 51),Z2771,Z875⟩,⟨(R u70 Z1103 70),Z2005,(R u57 Z2918 57),(R u70 Z1103 70)⟩⟩,⟨⟨(R u1 Z376 1),Z1418,Z2341,Z3651⟩,⟨(R u70 Z670 70),(R Z1584 u127 127),(R (R (R u51 Z2616 51) u59 59) u179 179),(R u70 Z670 70)⟩,⟨Z925,Z1846,Z2797,Z925⟩,⟨(R u71 Z1153 71),Z2054,(R u63 (R u57 Z3116 57) 63),(R u71 Z1153 71)⟩⟩,⟨⟨Z459,(R (R Z1479 u89 89) u125 125),Z2412,Z4043⟩,⟨(R u71 Z729 71),Z1637,Z2686,(R u71 Z729 71)⟩,⟨Z1002,(R Z1900 u69 69),(R u63 (R u51 Z2824 51) 63),Z1002⟩,⟨Z1202,(R Z2140 u170 170),(R u63 Z3227 63),Z1202⟩⟩,⟨⟨Z554,Z1508,Z2471,(R (R Z4137 u60 60) u124 124)⟩,⟨(R Z787 u72 72),Z1721,(R (R Z2748 u113 113) u125 125),(R Z787 u72 72)⟩,⟨(R Z1051 u69 69),Z1958,Z2893,(R Z1051 u69 69)⟩,⟨(R Z1290 u154 154),Z2223,Z3317,(R Z1290 u154 154)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R u27 Z1376 27),(R (R (R Z2323 u105 105) u110 110) u125 125),Z3390⟩,⟨Z619,(R u27 Z1535 27),Z2580,Z619⟩,⟨Z882,(R u107 Z1777 107),Z2783,Z882⟩,⟨(R u7 Z1120 7),Z2028,(R u57 Z2928 57),(R u7 Z1120 7)⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R (R Z1426 u91 91) u124 124),Z2346,Z3690⟩,⟨(R u7 Z694 7),(R (R Z1609 u64 64) u160 160),Z2647,(R u7 Z694 7)⟩,⟨Z951,Z1850,Z2803,Z951⟩,⟨Z1163,(R u57 Z2070 57),(R u57 Z3123 57),Z1163⟩⟩,⟨⟨(R Z468 u66 66),Z1485,(R u107 Z2421 107),(R (R Z4060 u60 60) u124 124)⟩,⟨Z739,(R u1 Z1644 1),(R (R Z2695 u115 115) u124 124),Z739⟩,⟨(R Z1025 u5 5),(R u6 Z1912 6),(R (R Z2858 u115 115) u127 127),(R Z1025 u5 5)⟩,⟨(R Z1212 u72 72),Z2158,(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191),(R Z1212 u72 72)⟩⟩,⟨⟨Z566,Z1512,(R Z2485 u110 110),(R (R Z4150 u60 60) u124 124)⟩,⟨(R u65 Z824 65),Z1727,Z2753,(R u65 Z824 65)⟩,⟨(R u6 Z1069 6),(R u7 Z1976 7),Z2899,(R u6 Z1069 6)⟩,⟨(R Z1294 u154 154),Z2241,Z3321,(R Z1294 u154 154)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z1317 u89 89) u122 122),(R u107 Z2256 107),Z3372⟩,⟨Z579,Z1518,(R u57 (R u51 Z2499 51) 57),(R (R Z4162 u60 60) u124 124)⟩,⟨Z854,(R Z1741 u66 66),Z2760,Z854⟩,⟨(R u70 Z1089 70),(R u71 Z1994 71),Z2908,(R u70 Z1089 70)⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u27 Z1383 27),(R (R Z2328 u105 105) u125 125),Z3519⟩,⟨Z633,(R u63 (R u27 Z1547 27) 63),(R (R Z2591 u113 113) u122 122),Z633⟩,⟨(R Z894 u66 66),(R Z1820 u164 164),Z2788,(R Z894 u66 66)⟩,⟨(R u7 Z1130 7),Z2040,(R u57 Z2954 57),(R u7 Z1130 7)⟩⟩,⟨⟨Z440,(R Z1454 u157 157),(R u63 Z2390 63),Z3823⟩,⟨(R u7 Z706 7),Z1621,(R u51 Z2654 51),(R u7 Z706 7)⟩,⟨Z978,Z1881,(R u63 Z2814 63),Z978⟩,⟨(R Z1189 u8 8),Z2117,(R (R Z3181 u64 64) u190 190),(R Z1189 u8 8)⟩⟩,⟨⟨(R (R Z496 u3 3) u43 43),Z1491,(R (R Z2458 u64 64) u176 176),(R (R Z4087 u60 60) u124 124)⟩,⟨Z771,(R (R Z1687 u105 105) u113 113),Z2707,Z771⟩,⟨Z1035,(R u70 Z1935 70),(R (R Z2884 u64 64) u184 184),Z1035⟩,⟨(R u57 (R u27 Z1229 27) 57),(R (R (R Z2168 u105 105) u110 110) u122 122),Z3305,(R u57 (R u27 Z1229 27) 57)⟩⟩⟩,⟨⟨⟨Z161,(R Z1321 u122 122),Z2264,Z3378⟩,⟨Z599,Z1523,Z2541,Z599⟩,⟨Z863,(R Z1745 u66 66),Z2767,Z863⟩,⟨(R u70 Z1099 70),(R u71 Z2002 71),(R u57 Z2915 57),(R u70 Z1099 70)⟩⟩,⟨⟨(R u71 Z313 71),Z1412,Z2337,Z3550⟩,⟨(R u70 Z661 70),(R u63 (R u27 Z1553 27) 63),(R u51 Z2601 51),(R u70 Z661 70)⟩,⟨(R u51 (R u27 Z907 27) 51),Z1837,Z2793,(R u51 (R u27 Z907 27) 51)⟩,⟨(R u71 Z1148 71),Z2048,(R u57 Z3110 57),(R u71 Z1148 71)⟩⟩,⟨⟨Z453,(R (R Z1476 u89 89) u125 125),(R Z2404 u43 43),(R (R Z4029 u60 60) u124 124)⟩,⟨(R u71 Z723 71),Z1634,Z2663,(R u71 Z723 71)⟩,⟨Z999,Z1890,(R u63 Z2820 63),Z999⟩,⟨Z1196,Z2132,(R (R (R Z3207 u110 110) u122 122) u125 125),Z1196⟩⟩,⟨⟨(R (R Z521 u67 67) u91 91),Z1499,Z2467,(R (R Z4099 u60 60) u124 124)⟩,⟨Z781,Z1707,Z2736,Z781⟩,⟨Z1043,(R u70 Z1947 70),Z2890,Z1043⟩,⟨Z1271,(R u123 (R u107 Z2215 107) 123),(R (R Z3312 u124 124) u127 127),Z1271⟩⟩⟩,⟨⟨⟨Z187,(R (R (R u27 Z1346 27) u59 59) u155 155),Z2277,Z3385⟩,⟨Z613,Z1531,(R Z2563 u178 178),Z613⟩,⟨Z876,(R u51 Z1752 51),Z2780,Z876⟩,⟨Z1105,Z2011,(R u57 Z2925 57),Z1105⟩⟩,⟨⟨(R u65 Z396 65),(R (R Z1423 u91 91) u124 124),Z2342,Z3668⟩,⟨(R u70 Z673 70),(R (R Z1585 u91 91) u127 127),(R (R (R u51 Z2618 51) u59 59) u179 179),(R u70 Z673 70)⟩,⟨(R (R (R Z948 u67 67) u91 91) u115 115),Z1847,Z2800,(R (R (R Z948 u67 67) u91 91) u115 115)⟩,⟨(R u71 Z1155 71),(R Z2059 u72 72),(R u63 (R u57 Z3117 57) 63),(R u71 Z1155 71)⟩⟩,⟨⟨Z460,(R (R Z1480 u89 89) u125 125),(R u107 Z2413 107),Z4044⟩,⟨(R u71 Z730 71),Z1638,Z2689,(R u71 Z730 71)⟩,⟨Z1003,(R Z1901 u69 69),Z2835,Z1003⟩,⟨Z1204,(R Z2141 u170 170),(R u63 Z3231 63),Z1204⟩⟩,⟨⟨Z557,Z1509,(R Z2482 u110 110),(R (R Z4144 u60 60) u124 124)⟩,⟨(R u1 Z804 1),Z1722,(R Z2750 u125 125),(R u1 Z804 1)⟩,⟨(R Z1053 u69 69),(R u7 Z1967 7),Z2895,(R Z1053 u69 69)⟩,⟨(R Z1291 u154 154),Z2234,Z3318,(R Z1291 u154 154)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u27 Z1377 27),(R (R Z2324 u105 105) u110 110),Z3424⟩,⟨Z622,(R u63 Z1538 63),Z2583,Z622⟩,⟨Z884,(R u107 Z1783 107),Z2784,Z884⟩,⟨(R u7 Z1122 7),(R Z2034 u8 8),(R (R (R u57 Z2929 57) u59 59) u185 185),(R u7 Z1122 7)⟩⟩,⟨⟨Z421,Z1428,Z2348,Z3696⟩,⟨(R u7 Z695 7),(R (R Z1610 u64 64) u160 160),(R u51 Z2648 51),(R u7 Z695 7)⟩,⟨(R Z973 u148 148),Z1851,Z2806,(R Z973 u148 148)⟩,⟨Z1181,(R u57 Z2072 57),Z3158,Z1181⟩⟩,⟨⟨(R Z469 u66 66),Z1486,(R Z2432 u127 127),Z4061⟩,⟨Z746,(R u1 Z1647 1),(R (R Z2697 u115 115) u124 124),Z746⟩,⟨(R Z1028 u5 5),(R u6 Z1915 6),Z2859,(R Z1028 u5 5)⟩,⟨(R u57 (R u27 Z1220 27) 57),(R (R (R Z2164 u105 105) u110 110) u122 122),(R (R (R u63 Z3235 63) u64 64) u191 191),(R u57 (R u27 Z1220 27) 57)⟩⟩,⟨⟨Z569,Z1513,Z2486,Z4151⟩,⟨(R u65 Z830 65),Z1730,Z2754,(R u65 Z830 65)⟩,⟨(R u6 Z1073 6),(R u7 Z1978 7),Z2902,(R u6 Z1073 6)⟩,⟨(R Z1295 u154 154),(R u107 Z2250 107),Z3328,(R Z1295 u154 154)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z1318 u89 89) u122 122),(R u107 Z2258 107),Z3373⟩,⟨Z580,Z1519,(R u57 (R u51 Z2503 51) 57),(R (R Z4165 u60 60) u124 124)⟩,⟨Z856,(R Z1742 u66 66),Z2761,Z856⟩,⟨(R u70 Z1091 70),(R u71 Z1997 71),Z2909,(R u70 Z1091 70)⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1386,Z2330,Z3524⟩,⟨(R u6 Z642 6),(R u63 Z1549 63),(R (R Z2592 u113 113) u122 122),(R u6 Z642 6)⟩,⟨(R Z896 u66 66),(R Z1821 u164 164),Z2790,(R Z896 u66 66)⟩,⟨(R u71 Z1139 71),Z2042,(R u57 Z2955 57),(R u71 Z1139 71)⟩⟩,⟨⟨Z448,Z1457,(R u63 Z2392 63),Z3854⟩,⟨(R u71 Z714 71),Z1627,(R u51 Z2657 51),(R u71 Z714 71)⟩,⟨Z990,Z1883,(R u63 Z2815 63),Z990⟩,⟨Z1190,Z2126,Z3199,Z1190⟩⟩,⟨⟨(R u107 Z504 107),Z1492,(R (R Z2459 u64 64) u176 176),Z4088⟩,⟨Z775,Z1693,(R Z2721 u181 181),Z775⟩,⟨Z1037,(R u70 Z1938 70),Z2886,Z1037⟩,⟨(R u57 (R u27 Z1231 27) 57),(R (R Z2169 u110 110) u122 122),Z3306,(R u57 (R u27 Z1231 27) 57)⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R u27 Z1327 27),Z2267,Z3380⟩,⟨Z609,Z1525,Z2554,Z609⟩,⟨Z872,Z1746,Z2768,Z872⟩,⟨(R u70 Z1100 70),(R u71 Z2003 71),(R u57 Z2916 57),(R u70 Z1100 70)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1413,Z2339,Z3602⟩,⟨(R u70 Z664 70),Z1562,(R u51 Z2610 51),(R u70 Z664 70)⟩,⟨(R u51 (R u27 Z913 27) 51),Z1839,Z2794,(R u51 (R u27 Z913 27) 51)⟩,⟨(R u71 Z1150 71),Z2049,(R u57 Z3111 57),(R u71 Z1150 71)⟩⟩,⟨⟨Z454,(R (R Z1477 u89 89) u125 125),(R u107 Z2409 107),Z4035⟩,⟨(R u71 Z726 71),Z1635,Z2666,(R u71 Z726 71)⟩,⟨Z1000,Z1892,(R u63 Z2821 63),Z1000⟩,⟨Z1198,(R Z2138 u170 170),(R (R (R Z3209 u110 110) u122 122) u125 125),Z1198⟩⟩,⟨⟨Z527,Z1500,Z2469,(R (R Z4110 u60 60) u124 124)⟩,⟨Z784,Z1710,Z2742,Z784⟩,⟨Z1045,(R u70 Z1950 70),Z2891,Z1045⟩,⟨Z1275,(R u123 (R u107 Z2216 107) 123),(R (R Z3313 u124 124) u127 127),Z1275⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R u27 Z1348 27) u59 59) u155 155),Z2280,Z3386⟩,⟨Z616,Z1532,(R Z2565 u178 178),Z616⟩,⟨Z878,(R (R Z1768 u3 3) u43 43),Z2781,Z878⟩,⟨(R u7 Z1116 7),Z2016,(R u57 Z2926 57),(R u7 Z1116 7)⟩⟩,⟨⟨(R u65 Z399 65),(R (R Z1424 u91 91) u124 124),Z2343,Z3670⟩,⟨(R u70 Z676 70),(R (R Z1586 u91 91) u127 127),(R (R (R u51 Z2619 51) u59 59) u179 179),(R u70 Z676 70)⟩,⟨(R (R (R Z949 u67 67) u91 91) u115 115),Z1848,Z2801,(R (R (R Z949 u67 67) u91 91) u115 115)⟩,⟨(R u71 Z1156 71),(R Z2060 u72 72),(R u63 (R u57 Z3118 57) 63),(R u71 Z1156 71)⟩⟩,⟨⟨Z463,Z1481,(R u107 Z2415 107),(R (R Z4045 u60 60) u124 124)⟩,⟨(R u71 Z732 71),Z1639,Z2692,(R u71 Z732 71)⟩,⟨Z1004,(R Z1902 u69 69),Z2836,Z1004⟩,⟨Z1207,(R Z2142 u170 170),(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191),Z1207⟩⟩,⟨⟨Z560,Z1510,(R Z2483 u110 110),Z4148⟩,⟨(R Z814 u145 145),Z1724,(R (R Z2751 u113 113) u125 125),(R Z814 u145 145)⟩,⟨Z1057,(R u7 Z1968 7),Z2896,Z1057⟩,⟨(R Z1292 u154 154),Z2236,Z3319,(R Z1292 u154 154)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u27 Z1378 27),(R (R (R Z2325 u105 105) u110 110) u125 125),Z3425⟩,⟨Z625,(R u63 (R u27 Z1541 27) 63),Z2586,Z625⟩,⟨Z886,(R (R Z1795 u67 67) u115 115),Z2785,Z886⟩,⟨(R u7 Z1126 7),(R Z2035 u8 8),(R u57 Z2951 57),(R u7 Z1126 7)⟩⟩,⟨⟨Z424,(R Z1450 u157 157),Z2351,Z3746⟩,⟨(R u7 Z701 7),Z1617,(R u51 Z2650 51),(R u7 Z701 7)⟩,⟨(R Z975 u148 148),Z1852,(R u51 Z2807 51),(R Z975 u148 148)⟩,⟨(R Z1184 u8 8),(R u57 Z2074 57),Z3178,(R Z1184 u8 8)⟩⟩,⟨⟨(R Z472 u66 66),Z1487,Z2435,Z4077⟩,⟨Z758,(R u65 Z1670 65),(R (R Z2698 u115 115) u124 124),Z758⟩,⟨Z1031,(R u6 Z1918 6),(R (R Z2880 u64 64) u184 184),Z1031⟩,⟨(R u57 Z1223 57),(R (R Z2165 u105 105) u110 110),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),(R u57 Z1223 57)⟩⟩,⟨⟨Z576,Z1514,(R Z2487 u110 110),Z4158⟩,⟨(R (R Z840 u89 89) u113 113),Z1731,Z2755,(R (R Z840 u89 89) u113 113)⟩,⟨(R u6 Z1074 6),(R u71 Z1988 71),Z2903,(R u6 Z1074 6)⟩,⟨Z1307,(R u107 Z2251 107),Z3351,Z1307⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z1319 u89 89) u122 122),Z2260,Z3375⟩,⟨Z590,Z1520,(R u57 Z2505 57),Z590⟩,⟨Z858,(R Z1743 u66 66),Z2762,Z858⟩,⟨(R u70 Z1093 70),(R u71 Z1999 71),Z2910,(R u70 Z1093 70)⟩⟩,⟨⟨(R u71 Z311 71),Z1387,Z2332,Z3545⟩,⟨(R u6 Z644 6),(R u63 Z1550 63),(R Z2593 u122 122),(R u6 Z644 6)⟩,⟨Z898,(R Z1825 u164 164),Z2791,Z898⟩,⟨(R u71 Z1142 71),Z2043,(R u57 Z2956 57),(R u71 Z1142 71)⟩⟩,⟨⟨Z450,Z1462,(R u63 Z2396 63),Z3866⟩,⟨(R u71 Z720 71),Z1628,Z2659,(R u71 Z720 71)⟩,⟨Z995,Z1884,(R u63 (R u51 Z2817 51) 63),Z995⟩,⟨Z1191,Z2128,(R (R (R Z3205 u110 110) u122 122) u125 125),Z1191⟩⟩,⟨⟨(R u107 Z507 107),Z1494,(R (R Z2461 u64 64) u176 176),Z4097⟩,⟨Z777,Z1696,(R Z2722 u181 181),Z777⟩,⟨Z1039,(R u70 Z1941 70),Z2887,Z1039⟩,⟨(R u57 (R u27 Z1232 27) 57),(R u123 (R u107 Z2202 107) 123),Z3310,(R u57 (R u27 Z1232 27) 57)⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R u27 Z1344 27) u59 59) u155 155),(R Z2275 u124 124),Z3382⟩,⟨Z610,Z1526,Z2560,Z610⟩,⟨Z873,Z1747,Z2770,Z873⟩,⟨(R u70 Z1102 70),(R u71 Z2004 71),(R u57 Z2917 57),(R u70 Z1102 70)⟩⟩,⟨⟨(R u1 Z370 1),Z1415,Z2340,Z3613⟩,⟨(R u70 Z667 70),Z1563,(R (R (R u51 Z2615 51) u59 59) u179 179),(R u70 Z667 70)⟩,⟨(R u51 (R u27 Z916 27) 51),Z1842,Z2796,(R u51 (R u27 Z916 27) 51)⟩,⟨(R u71 Z1152 71),Z2051,(R u57 Z3112 57),(R u71 Z1152 71)⟩⟩,⟨⟨Z457,(R Z1478 u125 125),Z2410,Z4037⟩,⟨(R u71 Z727 71),Z1636,Z2685,(R u71 Z727 71)⟩,⟨Z1001,Z1895,(R u63 (R u51 Z2823 51) 63),Z1001⟩,⟨Z1200,(R Z2139 u170 170),(R (R Z3210 u110 110) u122 122),Z1200⟩⟩,⟨⟨(R Z553 u140 140),Z1502,Z2470,(R (R Z4120 u60 60) u124 124)⟩,⟨(R Z786 u72 72),Z1720,(R (R Z2747 u113 113) u125 125),(R Z786 u72 72)⟩,⟨Z1048,(R Z1952 u110 110),Z2892,Z1048⟩,⟨Z1277,(R u107 (R Z2218 u105 105) 107),(R (R Z3315 u124 124) u127 127),Z1277⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z1375,Z2317,Z3388⟩,⟨Z618,Z1534,Z2579,Z618⟩,⟨Z880,(R u107 Z1774 107),Z2782,Z880⟩,⟨(R u7 Z1118 7),Z2023,(R u57 Z2927 57),(R u7 Z1118 7)⟩⟩,⟨⟨(R u65 Z405 65),(R (R Z1425 u91 91) u124 124),Z2345,Z3689⟩,⟨(R Z682 u110 110),Z1587,(R (R (R u51 Z2620 51) u59 59) u179 179),(R Z682 u110 110)⟩,⟨(R (R (R Z950 u67 67) u91 91) u115 115),Z1849,Z2802,(R (R (R Z950 u67 67) u91 91) u115 115)⟩,⟨Z1158,(R Z2061 u72 72),(R u57 Z3122 57),Z1158⟩⟩,⟨⟨Z466,Z1482,(R u107 Z2419 107),Z4056⟩,⟨Z735,Z1640,(R (R Z2694 u115 115) u124 124),Z735⟩,⟨Z1019,Z1905,(R (R Z2857 u115 115) u127 127),Z1019⟩,⟨(R Z1210 u72 72),(R Z2143 u170 170),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191),(R Z1210 u72 72)⟩⟩,⟨⟨Z565,Z1511,(R Z2484 u110 110),Z4149⟩,⟨(R u65 Z821 65),Z1725,(R (R Z2752 u113 113) u125 125),(R u65 Z821 65)⟩,⟨(R u6 Z1065 6),(R u7 Z1973 7),Z2897,(R u6 Z1065 6)⟩,⟨(R Z1293 u154 154),Z2238,Z3320,(R Z1293 u154 154)⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u27 Z1380 27),(R (R Z2326 u110 110) u125 125),Z3427⟩,⟨(R Z627 u69 69),(R u63 Z1543 63),(R (R Z2588 u113 113) u122 122),(R Z627 u69 69)⟩,⟨Z889,Z1799,Z2786,Z889⟩,⟨(R u7 Z1127 7),Z2038,(R u57 Z2952 57),(R u7 Z1127 7)⟩⟩,⟨⟨Z431,(R Z1451 u157 157),Z2382,Z3756⟩,⟨(R u7 Z703 7),Z1618,(R u51 Z2651 51),(R u7 Z703 7)⟩,⟨(R Z976 u148 148),(R Z1874 u5 5),(R u63 Z2808 63),(R Z976 u148 148)⟩,⟨(R Z1186 u8 8),(R u57 Z2081 57),(R (R Z3179 u64 64) u190 190),(R Z1186 u8 8)⟩⟩,⟨⟨Z474,Z1488,Z2437,Z4081⟩,⟨(R Z760 u8 8),(R u65 Z1673 65),Z2700,(R Z760 u8 8)⟩,⟨Z1032,(R u6 Z1923 6),(R (R Z2881 u64 64) u184 184),Z1032⟩,⟨(R u57 Z1225 57),(R (R (R Z2166 u105 105) u110 110) u122 122),(R (R u63 (R Z3237 u59 59) 63) u191 191),(R u57 Z1225 57)⟩⟩,⟨⟨Z577,Z1516,(R u57 (R u51 Z2490 51) 57),(R (R Z4159 u60 60) u124 124)⟩,⟨Z845,Z1733,Z2758,Z845⟩,⟨(R u6 Z1077 6),(R u71 Z1991 71),Z2906,(R u6 Z1077 6)⟩,⟨Z1309,(R u107 Z2253 107),Z3352,Z1309⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2464816 ok2464816)
