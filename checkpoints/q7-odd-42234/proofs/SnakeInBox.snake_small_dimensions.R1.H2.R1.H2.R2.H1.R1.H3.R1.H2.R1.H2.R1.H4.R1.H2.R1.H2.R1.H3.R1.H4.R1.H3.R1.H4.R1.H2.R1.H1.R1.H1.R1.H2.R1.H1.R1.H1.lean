import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2312686 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 128657222615126) (lf 286739) (lf 286739)) (lf 169328817668132) (lf 136903762043093) (lf 69826438225983)) (node (lf 101715094462613) (lf 8523358271) (lf 6376054815) (lf 3195163)) (node (lf 2214830105) (lf 118211393167559) (lf 13208364209366475784230) (lf 3391829)) (node (lf 8560118009301034123428) (lf 6376005711) (lf 130307900350637) (lf 3506557))) (node (node (node (lf 13691617436) (lf 138553766936676) (lf 13691617436) (lf 13691617436)) (lf 4362543129) (lf 12765570287955625001034) (lf 141304358969537)) (node (lf 14698143899) (lf 35738356260913) (lf 1144036915530088654) (lf 3424553)) (node (lf 1351717) (lf 128106595147973) (lf 66527500738601) (lf 3375457)) (node (lf 7315267629) (lf 16040845519) (lf 69826438291535) (lf 126454038577176))) (node (node (node (lf 1946361877) (lf 139654889193596) (lf 1946361877) (lf 1946361877)) (lf 136901614182553) (lf 8389369947) (lf 3482023)) (node (lf 10805813397) (lf 1630405) (lf 6778806307) (lf 3424567)) (node (lf 56627600613411) (lf 13893214411) (lf 1117020816129196200) (lf 3539303)) (node (lf 3288719399) (lf 6107586579) (lf 1144045712428351662) (lf 109964048269376))) (node (node (lf 5838725143) (lf 8389140541) (lf 139103053766861) (lf 3260687)) (node (lf 10805829787) (lf 15369609413) (lf 130307766132933) (lf 3178821)) (node (lf 89464347826477860678565896) (lf 6241755205) (lf 1071986469458493610) (lf 3539315)) (node (lf 16040583343) (lf 990910679573102740) (lf 136904768684216) (lf 128656283091016)))) (node (node (node (node (lf 145138219417609) (lf 139652339056726) (lf 145138219417609) (lf 145138219417609)) (lf 4228325399) (lf 136903762043033) (lf 1720444884026638398)) (node (lf 119307280490633) (lf 8523341855) (lf 69825364451415) (lf 3211553)) (node (lf 106113677910173) (lf 15503843527) (lf 130857454854310) (lf 3539285)) (node (lf 8560118009301034107016) (lf 6375989319) (lf 139104127590573) (lf 3408255))) (node (node (node (lf 1433759) (lf 136354877866086) (lf 1433759) (lf 1433759)) (lf 8120639513) (lf 122610379350219) (lf 141304291852480)) (node (lf 1946378261) (lf 35738222010401) (lf 1144036915261587614) (lf 3309867)) (node (lf 6778298403) (lf 128107668906181) (lf 128108608659657) (lf 3514795)) (node (lf 11879686315) (lf 5436465225) (lf 13503584176538181550126) (lf 139648178307096))) (node (node (lf 10182981046451145187346) (lf 1564861) (lf 51133398294557) (lf 3178761)) (node (lf 14832607389) (lf 1613893) (lf 1876069) (lf 3178813)) (node (lf 6912532515) (lf 14698537163) (lf 61030211084363) (lf 3342701)) (node (lf 4228243495) (lf 1531274456545771588) (lf 206716307046456) (lf 125357211287616))) (node (node (lf 14362542231) (lf 11658900736126696652828) (lf 1135028616763703500) (lf 3178773)) (node (lf 10671579287) (lf 125908377247941) (lf 1062977070777794724) (lf 3162439)) (node (lf 101716705222823) (lf 14832738507) (lf 68726792478821) (lf 3424633)) (node (lf 35737416605737) (lf 47834326425623) (lf 208915598770236) (lf 117661971955796)))) (node (node (node (node (lf 11275534473) (lf 1785946) (lf 11275534473) (lf 11275534473)) (lf 170428060712982) (lf 136903761928345) (lf 141304358756543)) (node (lf 7969822190145161576596) (lf 17114341567) (lf 69825364418591) (lf 3326241)) (node (lf 105563922088092) (lf 1646665) (lf 1908841) (lf 3473751)) (node (lf 11745468587) (lf 14027448519) (lf 1135037413930401964) (lf 3539327))) (node (node (node (lf 1543675923) (lf 136355146301546) (lf 1543675923) (lf 1543675923)) (lf 3825541145) (lf 122060556427466) (lf 3195139)) (node (lf 6241394717) (lf 11806208974138999439392) (lf 193520355475536) (lf 3375413)) (node (lf 6778363941) (lf 8560262138234951729288) (lf 128108608430249) (lf 3457381)) (node (lf 11879686309) (lf 14027440332) (lf 140203773485263) (lf 117659019165736))) (node (node (lf 14228357269) (lf 1564843) (lf 6241820701) (lf 3195149)) (node (lf 4228128799) (lf 55531042086981) (lf 59930162520101) (lf 3244351)) (node (lf 11678318759) (lf 1053962173398221003) (lf 13355938164705535279146) (lf 3309935)) (node (lf 11879702695) (lf 121510599237829) (lf 206716307046456) (lf 136352327729216))) (node (node (lf 18143619768341) (lf 16980091053) (lf 1135028616360984732) (lf 3211543)) (node (lf 14966579351) (lf 56630151028807) (lf 61029942616135) (lf 3195211)) (node (lf 128105521160359) (lf 15906513101) (lf 68726792478765) (lf 3539321)) (node (lf 106114751783085) (lf 1540282755446259734) (lf 141304224653501) (lf 128657088397396)))) (node (node (node (node (lf 147339658756124) (lf 126459138850916) (lf 147339658756124) (lf 147339658756124)) (lf 466985) (lf 1117012018962432152) (lf 140754602934462)) (node (lf 1269787) (lf 17114325151) (lf 140202699612367) (lf 3162407)) (node (lf 2885984291) (lf 57729796874309) (lf 66527500755017) (lf 3391835)) (node (lf 1417261) (lf 14966972619) (lf 61030076833871) (lf 116558433779736))) (node (node (node (lf 10109185061857406386195) (lf 2064508) (lf 10109185061857406386195) (lf 10109185061857406386195)) (lf 66524816023577) (lf 122060489179290) (lf 3326211)) (node (lf 10805813403) (lf 9445602264933595545760) (lf 193520355377184) (lf 3506485)) (node (lf 15302197413) (lf 50033081294923) (lf 136904835670185) (lf 3408231)) (node (lf 15906218149) (lf 6107603027) (lf 1144045712696983758) (lf 1376296))) (node (node (lf 2080579607) (lf 104466222497946) (lf 68725718556701) (lf 3326221)) (node (lf 6375596059) (lf 13758963909) (lf 13134568226422340206628) (lf 3408193)) (node (lf 26940786663461) (lf 7315497035) (lf 130307900137643) (lf 3391859)) (node (lf 12819226795) (lf 120960776315076) (lf 136904835801273) (lf 117661166649416))) (node (node (lf 10330428900450345598996) (lf 1135012671898615964) (lf 8523604059) (lf 3424537)) (node (lf 35736342749209) (lf 1468229558850879559) (lf 13208364209916567371846) (lf 3178833)) (node (lf 128105521160357) (lf 8707854109071898132676) (lf 13429788191944845393964) (lf 3391869)) (node (lf 105564995961004) (lf 122060287959190) (lf 140754468831420) (lf 139652204838996))))) (node (node (node (node (node (lf 17314365458) (lf 1753174) (lf 17314365458) (lf 17314365458)) (lf 169328817668116) (lf 119311441764505) (lf 210015244632158)) (node (lf 119307280507017) (lf 69823350956079) (lf 8523604047) (lf 3244315)) (node (lf 4362346525) (lf 127007486189767) (lf 131407277777095) (lf 3424597)) (node (lf 8560081976655523119240) (lf 7449747535) (lf 139104127639757) (lf 3539325))) (node (node (node (lf 385055) (lf 139653278580836) (lf 385055) (lf 385055)) (lf 8120705081) (lf 12765570287955625000986) (lf 141304224751809)) (node (lf 119857371906203) (lf 35738356260897) (lf 1004422578034032798) (lf 3457321)) (node (lf 2751766563) (lf 128107668906183) (lf 57731139051561) (lf 3408225)) (node (lf 4094009381) (lf 8781650092566125297862) (lf 69826438291503) (lf 128653061865496))) (node (node (lf 46731190542357) (lf 105565532782744) (lf 6241869853) (lf 3514795)) (node (lf 14832378013) (lf 1663173) (lf 7181492323) (lf 3473719)) (node (lf 3154452519) (lf 14698520779) (lf 1117020815994978472) (lf 3391851)) (node (lf 4228259887) (lf 1744981) (lf 811091) (lf 116561118134336))) (node (node (lf 10256777031044749778962) (lf 68723839311917) (lf 139103053766813) (lf 3293455)) (node (lf 10805829783) (lf 15369674949) (lf 128108474179749) (lf 3195205)) (node (lf 97318121824421) (lf 7315497029) (lf 129758144315562) (lf 3252619)) (node (lf 8781505959783715651750) (lf 1761367) (lf 1153058409375531192) (lf 1638472)))) (node (node (node (node (lf 145140366901257) (lf 125358956118106) (lf 145140366901257) (lf 145140366901257)) (lf 4228177943) (lf 136903762026697) (lf 1720444884026638398)) (node (lf 119309428007061) (lf 11732696719620923834398) (lf 69825364451407) (lf 3244321)) (node (lf 106113677910169) (lf 15503909063) (lf 1071984270166769830) (lf 3359063)) (node (lf 1400875) (lf 7449731143) (lf 1135037413930598604) (lf 3441023))) (node (node (node (lf 1695903) (lf 138553901154406) (lf 1695903) (lf 1695903)) (lf 4362543145) (lf 122610379350171) (lf 141304157634752)) (node (lf 4093878299) (lf 11806208975238779568176) (lf 6376104017) (lf 3178801)) (node (lf 3020234789) (lf 8560262142083443769540) (lf 128108608659625) (lf 3375461)) (node (lf 11611234469) (lf 5436448841) (lf 140203773485287) (lf 105564391079976))) (node (node (lf 117108525703317) (lf 12819341467) (lf 68725718605853) (lf 3211529)) (node (lf 8117414157133615939732) (lf 46734412161093) (lf 59930430972003) (lf 3277117)) (node (lf 6912598055) (lf 15772278987) (lf 59930565173323) (lf 3162479)) (node (lf 7449468967) (lf 1531274456545771540) (lf 25233924152) (lf 126456722931776))) (node (node (lf 117658348617879) (lf 12953559213) (lf 995415378645057692) (lf 3195157)) (node (lf 12819095707) (lf 1026937276964864197) (lf 127558718357668) (lf 3227975)) (node (lf 97318121824393) (lf 15906480331) (lf 59930565189709) (lf 3449251)) (node (lf 1369121227842879528) (lf 1540282755446358086) (lf 208915598639164) (lf 119860995244116)))) (node (node (node (node (lf 13423018121) (lf 136354072559706) (lf 13423018121) (lf 13423018121)) (lf 1396149973103722518) (lf 1117012018962530504) (lf 140203773386943)) (node (lf 7969822186296669536392) (lf 140200686117039) (lf 122610245099727) (lf 3391779)) (node (lf 105563922088088) (lf 44535120453701) (lf 66527500755045) (lf 3490135)) (node (lf 15772000427) (lf 14966989007) (lf 1135037413527748780) (lf 92369177608216))) (node (node (node (lf 1812111379) (lf 138554169589866) (lf 1812111379) (lf 1812111379)) (lf 8120639529) (lf 999920078253801626) (lf 3219847)) (node (lf 4093878293) (lf 141300197744817) (lf 1585318752055590944) (lf 3391797)) (node (lf 10773348923201055662114) (lf 8560262142083443769480) (lf 136904835899593) (lf 3506533)) (node (lf 12685025453) (lf 14027440328) (lf 140203773485231) (lf 119858042454056))) (node (node (lf 116558702772373) (lf 1564827) (lf 8389369933) (lf 3244301)) (node (lf 6375612447) (lf 1459212463857270853) (lf 55531981545509) (lf 3309887)) (node (lf 15436415143) (lf 1679437) (lf 13355929156955920744490) (lf 3342703)) (node (lf 12819243183) (lf 121510599237781) (lf 141303956185305) (lf 138551351017536))) (node (node (lf 18143619768329) (lf 16980091037) (lf 1826911) (lf 3227927)) (node (lf 14966841503) (lf 56630687899719) (lf 61029808365639) (lf 3244363)) (node (lf 128104447402121) (lf 14832738501) (lf 68726792429645) (lf 3187075)) (node (lf 106114751783081) (lf 122610110881991) (lf 141304224522429) (lf 1736788)))) (node (node (node (node (lf 1417373) (lf 128658162139236) (lf 1417373) (lf 1417373)) (lf 466969) (lf 1117012018828214424) (lf 140203706269886)) (node (lf 1270031589472165906) (lf 1144019871287591070) (lf 140202699612319) (lf 3211559)) (node (lf 6644080675) (lf 12101532530700077023300) (lf 66527500754985) (lf 3440987)) (node (lf 3020251173) (lf 16040714443) (lf 61030076833839) (lf 117657945423896))) (node (node (node (lf 1220629) (lf 2080894) (lf 1220629) (lf 1220629)) (lf 106115288604825) (lf 1810525) (lf 3350935)) (node (lf 10537361557) (lf 9445602264933595480224) (lf 193520221159456) (lf 3522869)) (node (lf 15302230181) (lf 58829979623499) (lf 1117020816129425608) (lf 3424615)) (node (lf 15906349229) (lf 5704933395) (lf 1144045712696983726) (lf 136350717116456))) (node (node (lf 5838675991) (lf 1548349) (lf 121510733455565) (lf 3162383)) (node (lf 4228112407) (lf 14295834821) (lf 13134550210374361710628) (lf 3440961)) (node (lf 89464347826477860678582308) (lf 5436448837) (lf 131407411765419) (lf 3424627)) (node (lf 16040452267) (lf 120960776315028) (lf 140754200363224) (lf 119860189937736))) (node (node (lf 10330428900450345598984) (lf 1564735) (lf 6376087583) (lf 3490073)) (node (lf 2214846489) (lf 13893181639) (lf 13208364209916567371814) (lf 3211601)) (node (lf 128104447385737) (lf 1695823) (lf 13429788191944442740780) (lf 3416479)) (node (lf 105564995961000) (lf 118761685827734) (lf 140754468700348) (lf 119861129461846))))) (node (node (node (node (node (lf 1122313) (lf 136353804124246) (lf 1122313) (lf 1122313)) (lf 169328549068820) (lf 136903762043081) (lf 210015244632126)) (node (lf 119309428007063) (lf 69823350956063) (lf 8523603999) (lf 3277083)) (node (lf 4362346521) (lf 127008023060679) (lf 128108608413863) (lf 3473749)) (node (lf 8560118005452542083208) (lf 5302214727) (lf 139104127639725) (lf 3359103))) (node (node (node (lf 647199) (lf 128658296356966) (lf 647199) (lf 647199)) (lf 3825541145) (lf 12765570287955624935450) (lf 141304291885304)) (node (lf 1286173) (lf 35738356228129) (lf 1144036915530088606) (lf 3522857)) (node (lf 55528088969251) (lf 128106595147913) (lf 66527500509225) (lf 3440993)) (node (lf 7315234853) (lf 1712209) (lf 13503516619794991923246) (lf 1245208))) (node (node (lf 5704458261) (lf 136352328261800) (lf 51133398294605) (lf 3547567)) (node (lf 12684861589) (lf 1663175) (lf 6913024035) (lf 3506487)) (node (lf 56628003282983) (lf 15772262603) (lf 1925227) (lf 3178861)) (node (lf 7449485359) (lf 46734814781461) (lf 24831082578) (lf 117660629778496))) (node (node (lf 118208171548823) (lf 8389107757) (lf 139103053717709) (lf 3326223)) (node (lf 12819112095) (lf 117111747322053) (lf 129757943210180) (lf 3227973)) (node (lf 92919941079177) (lf 7315628109) (lf 130857655943338) (lf 3375481)) (node (lf 1450033) (lf 52232641470535) (lf 2072701) (lf 138551887888456)))) (node (node (node (node (lf 145140367032329) (lf 126458467762266) (lf 145140367032329) (lf 145140367032329)) (lf 170428463513638) (lf 119311307448473) (lf 141304358887647)) (node (lf 6789122479188201341064) (lf 12953575599) (lf 69825364451359) (lf 3277089)) (node (lf 106113677893785) (lf 127008023109831) (lf 127558852591782) (lf 3408215)) (node (lf 1342097980676988962) (lf 7449862223) (lf 1135037413930598572) (lf 3473791))) (node (node (node (lf 1695919) (lf 139653412798566) (lf 1695919) (lf 1695919)) (lf 4362543129) (lf 121510733373595) (lf 3162371)) (node (lf 2214830101) (lf 11806208975238779568160) (lf 6376103969) (lf 3244337)) (node (lf 55528357437477) (lf 7969930299079227113608) (lf 136904835915977) (lf 3391845)) (node (lf 12684992683) (lf 1513254010252525640) (lf 131407411994831) (lf 109962437656616))) (node (node (lf 10470228117) (lf 1548459) (lf 6241820749) (lf 3227913)) (node (lf 1302559) (lf 55530505183301) (lf 57731139264549) (lf 3309885)) (node (lf 10847144907794660253730) (lf 129207314800843) (lf 13355938164705535475786) (lf 3244399)) (node (lf 7449600047) (lf 1531270608053633044) (lf 206716307046456) (lf 128655746220096))) (node (node (lf 14362591383) (lf 12953559197) (lf 1135028616763703452) (lf 3227925)) (node (lf 14966579355) (lf 1630279) (lf 129757741613220) (lf 3342663)) (node (lf 128104984289447) (lf 14027432133) (lf 59930565189677) (lf 3473785)) (node (lf 1369129474381430828) (lf 1540282755446358038) (lf 1711436585126035516) (lf 125358553464916)))) (node (node (node (node (lf 13423149193) (lf 138553095848026) (lf 13423149193) (lf 13423149193)) (lf 1515577) (lf 977398781112287384) (lf 140754603065566)) (node (lf 7969822190145161576584) (lf 140200686117023) (lf 140202699612375) (lf 3178789)) (node (lf 105563922071704) (lf 40136939708425) (lf 57731273498697) (lf 3539287)) (node (lf 15772016811) (lf 16040730831) (lf 1957999) (lf 105563317338136))) (node (node (node (lf 1812127763) (lf 139653681234026) (lf 1812127763) (lf 1812127763)) (lf 8120639513) (lf 122060556427418) (lf 3227907)) (node (lf 6241361941) (lf 7121298999747529801888) (lf 193520355475488) (lf 3424565)) (node (lf 125905692598437) (lf 8560262142083443753096) (lf 136904835899561) (lf 3539301)) (node (lf 15906250925) (lf 14027423944) (lf 140203773452495) (lf 125355600674856))) (node (node (lf 1237015) (lf 12819194011) (lf 8389369885) (lf 3260685)) (node (lf 2080595991) (lf 1459221259950293061) (lf 57731139018789) (lf 3350935)) (node (lf 15436464295) (lf 5436448843) (lf 131407546245323) (lf 3482023)) (node (lf 16040468655) (lf 119311307415701) (lf 141303956185273) (lf 139650862661696))) (node (node (lf 31338296188951) (lf 139101174472877) (lf 6376087639) (lf 3375385)) (node (lf 8191210140627843104918) (lf 56630687948871) (lf 61029808365607) (lf 3260747)) (node (lf 101716705222821) (lf 15906480325) (lf 68726792429613) (lf 3219847)) (node (lf 106114751766697) (lf 122609976533143) (lf 139104127525053) (lf 136353669906516)))) (node (node (node (node (lf 1679517) (lf 1867876) (lf 1679517) (lf 1679517)) (lf 991289) (lf 1794139) (lf 141304359002361)) (node (lf 10671595675) (lf 1581121) (lf 140202699579599) (lf 3227943)) (node (lf 6644097059) (lf 12101532526851584983048) (lf 57731273269289) (lf 3490139)) (node (lf 3288703013) (lf 14966972615) (lf 69826438324303) (lf 119856968712216))) (node (node (node (lf 1677893651) (lf 138555109113976) (lf 1677893651) (lf 1677893651)) (lf 136902151184553) (lf 6241869909) (lf 3416479)) (node (lf 12684861595) (lf 9445602264933327044768) (lf 6913040483) (lf 3359031)) (node (lf 1368103) (lf 1486237360290627659) (lf 1117020816129425576) (lf 3457383)) (node (lf 8707709976289488486564) (lf 6107619411) (lf 1076488969238724782) (lf 138549740404776))) (node (node (lf 47830836371475) (lf 4362575917) (lf 139103053766869) (lf 3211535)) (node (lf 6375596055) (lf 15369576645) (lf 13134568224772871192612) (lf 3522881)) (node (lf 89464347826474012186542088) (lf 6241787981) (lf 130857723322570) (lf 3473779)) (node (lf 12819226791) (lf 118761551593620) (lf 140754200363192) (lf 125357748158536))) (node (node (lf 10330428900450345582600) (lf 4362592303) (lf 6376054863) (lf 3522841)) (node (lf 4362346527) (lf 14430052551) (lf 13208337187768711561254) (lf 3342673)) (node (lf 128104984289417) (lf 5436465227) (lf 139104127639781) (lf 3441021)) (node (lf 105564995944616) (lf 122060220711062) (lf 139104060407996) (lf 125358687682646))))) (node (node (node (node (node (lf 40134926082057) (lf 138552827412566) (lf 40134926082057) (lf 40134926082057)) (lf 169328817504276) (lf 119311441666201) (lf 210015244501054)) (node (lf 119307817394325) (lf 8523341871) (lf 52232909938767) (lf 3178785)) (node (lf 10625612834976808796184) (lf 14430101703) (lf 130857454854342) (lf 3490133)) (node (lf 8560118009301034123400) (lf 7449731147) (lf 139104127590605) (lf 3383707))) (node (node (node (lf 148439304618014) (lf 1884262) (lf 148439304618014) (lf 148439304618014)) (lf 8120639529) (lf 12765561280206010400794) (lf 141304291885248)) (node (lf 2214830107) (lf 35738356162593) (lf 1144036915530023070) (lf 3195179)) (node (lf 3020202019) (lf 128107132035269) (lf 136904835916005) (lf 3490145)) (node (lf 7315365933) (lf 5436465229) (lf 13503584176538449985582) (lf 138548666662936))) (node (node (lf 5704491029) (lf 136351858360472) (lf 68725718605909) (lf 3383707)) (node (lf 14832345237) (lf 13557612740) (lf 7181459491) (lf 3522871)) (node (lf 6912548903) (lf 129207314784459) (lf 61030211084387) (lf 3195245)) (node (lf 4228243499) (lf 51132995510293) (lf 25233924200) (lf 119859653066816))) (node (node (lf 10604445847) (lf 8389107741) (lf 139103053717661) (lf 3358995)) (node (lf 14966595743) (lf 125908377215173) (lf 129757943210148) (lf 3342661)) (node (lf 128104447402149) (lf 14027432139) (lf 1941613) (lf 3408249)) (node (lf 35737416622121) (lf 52232641470487) (lf 208915598770268) (lf 139651399532616)))) (node (node (node (node (lf 110512261243017) (lf 128657491050586) (lf 110512261243017) (lf 110512261243017)) (lf 170428463513622) (lf 136903762026649) (lf 141304358887615)) (node (lf 7969714099905612644488) (lf 12953575583) (lf 69825364418639) (lf 3293473)) (node (lf 88521290514584) (lf 1035945575865450695) (lf 130857387475110) (lf 3424599)) (node (lf 1342130966160048171) (lf 14027448523) (lf 1067481769849749676) (lf 3506559))) (node (node (node (lf 13825851550) (lf 1917034) (lf 13825851550) (lf 13825851550)) (lf 8120705081) (lf 122610245001371) (lf 3187075)) (node (lf 4093911069) (lf 11806208975238511067168) (lf 6241787937) (lf 3309873)) (node (lf 6778331173) (lf 8560226109437932765320) (lf 136904835915945) (lf 3424613)) (node (lf 15906218155) (lf 114912858317001) (lf 131407411994799) (lf 116559507521576))) (node (node (lf 14228324501) (lf 1548443) (lf 8389369941) (lf 3178765)) (node (lf 2214846487) (lf 55531042054213) (lf 59930162520133) (lf 3211583)) (node (lf 127005338443943) (lf 15772377291) (lf 13355938164705535475754) (lf 3285391)) (node (lf 11879702699) (lf 1531274456545656852) (lf 206716307046456) (lf 1572928))) (node (node (lf 1253401) (lf 16980123837) (lf 1135028616763637916) (lf 3277077)) (node (lf 12819095703) (lf 47834058006599) (lf 1892455) (lf 3457353)) (node (lf 101716168335497) (lf 14832771277) (lf 68726792478797) (lf 3506553)) (node (lf 97318524526761) (lf 1540278906820018198) (lf 141304224653533) (lf 126458065109076)))) (node (node (node (node (lf 630813) (lf 139652607492186) (lf 630813) (lf 630813)) (lf 532537) (lf 1117012018962530456) (lf 140754603065534)) (node (lf 7969822190145161560200) (lf 17114325167) (lf 122610245099679) (lf 3227941)) (node (lf 2617548835) (lf 44535120453641) (lf 57731273498665) (lf 3359067)) (node (lf 128654538801323) (lf 13893198023) (lf 69826438324327) (lf 109961363914776))) (node (node (node (lf 5570224147) (lf 2031736) (lf 5570224147) (lf 5570224147)) (lf 35737953443865) (lf 120960977551514) (lf 3260675)) (node (lf 6241624093) (lf 9445602264933595545776) (lf 1585318752055590944) (lf 3473717)) (node (lf 11544101029) (lf 1663051) (lf 128108474212521) (lf 3359079)) (node (lf 12684992677) (lf 5839167571) (lf 140203773452463) (lf 128654135607336))) (node (node (lf 1677910035) (lf 1400987) (lf 68725718556749) (lf 3293453)) (node (lf 4228112411) (lf 1459221260487196741) (lf 13134568226422340206660) (lf 3375425)) (node (lf 1384489) (lf 5167996997) (lf 131407546245291) (lf 3359091)) (node (lf 11745452199) (lf 121510330671253) (lf 141303956054201) (lf 116561655005256))) (node (node (lf 18143619751945) (lf 139101174472861) (lf 6376087631) (lf 3408153)) (node (lf 1318945) (lf 1468220762757857351) (lf 61029808136231) (lf 3342667)) (node (lf 128104984289445) (lf 15906611405) (lf 13429720636300764741676) (lf 3375485)) (node (lf 97318457409704) (lf 122060287959238) (lf 140754468831452) (lf 138552693194836)))) (node (node (node (node (lf 1679533) (lf 136354743648356) (lf 1679533) (lf 1679533)) (lf 4362543145) (lf 52233044189267) (lf 141304359002305)) (node (lf 14698127515) (lf 35738356260921) (lf 140202699579551) (lf 3408169)) (node (lf 10699552938607316860963) (lf 12101532530700077006856) (lf 66527500738633) (lf 3318163)) (node (lf 4094042157) (lf 16040714439) (lf 69826438324271) (lf 125354526933016))) (node (node (node (lf 5704425491) (lf 139654620758136) (lf 5704425491) (lf 5704425491)) (lf 136902151184537) (lf 6241869901) (lf 3449251)) (node (lf 14832345243) (lf 9445602263833815416992) (lf 7181475939) (lf 3408183)) (node (lf 2751782947) (lf 1486246156383649867) (lf 1049465172316979368) (lf 3506535)) (node (lf 1433647) (lf 5839151123) (lf 1144045712696787118) (lf 139649252048936))) (node (node (lf 5838659603) (lf 4362575901) (lf 121510733455517) (lf 3244303)) (node (lf 6375858207) (lf 14295867589) (lf 13134568226422339960868) (lf 3547567)) (node (lf 89464347826477860678582280) (lf 7315529805) (lf 130857723322538) (lf 3506547)) (node (lf 16040452263) (lf 120960574849172) (lf 140754200232120) (lf 126457259802696))) (node (node (lf 88520954929301) (lf 4362592287) (lf 8523604055) (lf 3162395)) (node (lf 35736342732825) (lf 15503794375) (lf 13208364209916567142438) (lf 3375445)) (node (lf 6789194545579406164104) (lf 5436465223) (lf 130307900350669) (lf 3473789)) (node (lf 1387141674337337364) (lf 119311441764553) (lf 2089087) (lf 126458199326806))))))
set_option maxRecDepth 524288 in
private def p2312686 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x286e11a85ca925b041425a892d0ba11c9e3948726943309845084a17869e21b412b8438942b0b8c509c4e50a060b1a508c7790bd5283e082870b1417282c25a4a0d8ef2179a505c9510e41277e0a382108ef3277c3bc4a098ef2179a31ec63d0eb21712360c78b0c7f18fc3608210940f1e0c35d8200940b17042ae4a038b2a28062f389ff92be180a4fec4c309f127ee29b824693930bb44e449f7807627da4fcc27b0b2a185a151c2a3096927de16483dc93eb04bc45849f38522185a4f8c56709ad27be20285e093db041425a49eb808a08124f4c14709f523de0a385c509f623dc3ac4921850224844ab49e78f1627963b586c093c71e2c39dc76b0e7527863c7864307911c061e5870113bf18f43b385ca931301144c485cc93bb1c4c39486c493b71c343bd875893b31c8c25a49d7876e0bcc16783eb110a0f224eac239020a274e2e584b5125b24b43b4495392a626fa4e8c9510ec91c2e02d83ec8c8f1bfc02d86470e160fb24e3c9c70405273e22783c8939b0edc1e449cb88ea12c24e4c59509f1271e4a886b0938b117421849c389b2270639587578c8e1d5c2e249bf876e0f2a4dec0fb097125ce4b984d89093226426c46dd8b8a21242e646458c8a1b724ddc59709f126e623f8602936f041403c484b90961cba4dac5130b8d26ce13782ba9363165c27d49af859a135a4d6c5690bd126ae1dd886a8d7b12fc2b582d109ad19d635e87870ce926a6140820d134f1b044d2c63f0f1618124d1c0ff008201e2318c7750c6121c643880269343016c1f7499f83460674158499d84de17e24cdc27f00c2083a4ccc59712cd265e07e827f055d243e022890e932b14c428349938c9e0062426c84d0ed126461db898f808a0f2a4c6c51f059e135a317c8e509ad18b6317862c93170bcc1f549898ede190c1e5498784c217aa4c2c84d0e5d260e167875189ae1cc41e44663804e1694331871f0ea123b613b88ec93030dc41b684e492b7256c40e497f84ea161c2c48877004225f613b85fa84eb17dc2fc827510ed25ee118800700f925e640484010ff1256e3f185230f7121de231887686070c0c28346b392b61aca4bbc40307f525d611785ca92e722642e349718f161d5648e85c68ddf1d54377496f8ace1392474c8e90b9125b609e820c92d723743b34969836e00824b3c2810c092596323870b07d5258e20485e092c3179c4afc8d50eed257627285ef07b1256e3bd869e92b311fc4ab48cd84c223324abc2810c0d255645d83ea8e1f1dac3874953910a0faa4a8c7870e15249e45a872a8ccb0bcc27c43818702249a31dc0270c7619924a7c7010ef61c8a4a6c26f0bf5252e2d086028d4b191435246a18ed61a824a4c8d50e55251e4a085ea928b0c141fd494385ce13924a0c84b0d6924fe4258702927b12f427e493b88fe181a49cc72d0d3d24de24e89358b6a1852499c3050a0d24c646a8720925f0774017492d8c7e1c9243dc87b0f0924ae22084b49253120c25c89278706180a492c6c904d1248e3bd86b28e5b1dec396467b8e5219ea490c78b0c7e1b04106491f85ca0f6236bc6bd0f0e1b5a48ec63f0ed119fe3b9867e92371da43b586da9233181c1c68604922f10ec12d85fa922b0a0410646818eea1a02489c34f086d24461f5838b0c05243e1db83cc8d471adc0ae86418c821a8a486c5c50d621e1c3ab490b89260d3421c49098b120082483c621120b14bc11e85dc920717ac480c76711ff1dec3bc48fd8802178247dc4010bbd23e620085da91ef18f439c48f588f2181a479c47307f123c624b83fc91df0d3c21c46bb8c8a1aea476c275004123ae46b85ca91d31d9c3bd86b30409190e321870691cf188c2ef48e5879a1cc639887550e09238e10288e18e0e237e39486b891bb1dec38048db911a1ada46cc2e307b1235e3b288d58f0e1e12469c4f911a322d43b248cf892a0ff2466c4410bd5232e17884f88d3b1d8c34e48c98c3e17da45cc3051171231e013865d0c6718cc340809a918b149c2ed48c38afa17e2460c40b0bb522fe17a83eb071a13e245ec60b11771c3c3b5878a8dd71d8c3754487877a121c17a83ea91730ffc1fd4897912e1aca45bc219028e081427e86b1116b1e1c39b48b3859e136a458c4bd09b1227e1b4889e915f10041fc48ad8f0a1e2c323863f0d621b5c3608203055a01c410748a5873e2292455c5b711530e7c01748a7897e15a42a648a583c200ba451c36b035e0082450c24f086d227e1b585f6913b064412c489b85320a5c01748998e5a225e3bd8766912b018402f88928e7b1d5439e48938292052c428c85100052246100812109d9223e14c849f0c35223632087309117016c1074889859e0f22443c1470419221643d870a9107155c30685f89103126c43fc499005d21f631e8701079521ee32386fe90f313b42728535026d21a6001813110d121de230802090eb09cc42e48738c3a1862438c65d10df006431986508c5b18b4001486d869e158a435c00310d3006431687730c9d219e106876510cb1e1c35e485f90be196a431c61d0c2d218638586470eca171a42fc7730df121762c285830041216e24c843090b309842f44857860a0fda42ac2fb10a70d241634851804e18c43ba865c909f1974013484d8bce212e31f877c90931d5c423c7870ec92116161855c908720dc40e8513104d) (ReplayFast.packedGroup 6 0x15e400c874886270c4c2584b498e5a248c26d89f704092d1e01d83dc968b05140a088509687100c1ec4a33946617225a0c43f167f0eac25848b9949622e449983a101e2129a59ec4eb09ca06e409b4b378afa2cdc59dca710bed2ce60a389b0966f16242fc81b7166b0b8c2764b1d876e1e2c3c787030e1e2c7432c496592ca1d92599c57d0bee17e42728373166303242354b2f9176180a596c4c30b2e18f43c48602965719a40244b298a4e141a593c2e3058d2c9625f863c8cdf012431b866e9637103c58d4b238cda194a590c52d0bb52c6658c846708ca217447685f880071c4c0018420963f1ff423a880a963b1c9c1f584b10dc30dfc1e583c9007e0c4c1ad86e0963708fc2ef400387d6000c31e40a7819e00d4053809a800712f42608002963317dc2fd827710b91b8616a86e10dd218b426282f8962f18f43c44b15913e0b1c1ba83730bed0e1608386390d19000e1c282f900061bb2589c44d16230b441e44b0f897a18f2585cb0b161b11e423f87fa9617202423a881696130b041fd4b07893a2c1624f802e87270e4c1ce83329607016c1f84b018452089c3c94aff873a0e641634afd87260eca4d8c4c313612bee220880e95ef2bdc57cc8350ad2208a57bc83515e6208a57aca630ad2135a579c4bf09ad2bc6417856910392bbe25083a1094e00a407885c10a060fea575c3a10b82129601484a88943129401584a080d703c40354a6193ba08423c3c0f100d91dee220880a8eeb016c3ce47738ed611bc1ec476b87ba031c1ec476385860b7c3b043e987d208423b0c55d0e52164a3afc40b0ebb14b42f0475b869e0b1a3a7c40b0e8f14cc2f047298aba06bc2b2471f835604da38ec6d705551c6628b8a608dab073c57540198daa0062001c6d500051a4636a86908d1f1c7c34740278e9e009a31cc74f0c7118de3a786368deb1d3c37a46358ec618d234bc7630d2d19ce3b186728cdb1d8c336464d8ec6193238bc7750e8d1bc63ba86f08d4f1dd4353466b8eea19aa34cc7730d3119663b58658823f1dec08f47138ef61c6201cc78700711b7e3c387168cfb1b7c33e46938e521c72333c7290e2517163b085c48cc31d7c2e246598eb6171232ac75d0b89047e349811e8073199c01c40278cc2009a00cc6590031194e32980188c73195400c40038c72000a31bc637000518d631a8002915b086c4564927897a249a4c1c5151305262611a898891a312f446849a3845a268a556c241155927d628b89f495db14cc4f7499d8c462672575c1a903f12ba6082822d05592b9e0648471003e09e2536c30d0a1d1d663bd875914d92b961a685ad0ab92b8e18083f695c3064c2b14adf8436222a56ec30507f92b6e3bc85e895b304d40c44ad791d626e256ac23d15112b2610086b58ed61ad23a1c77b0e85197644b85ca82c7058c284465188aa1674013865d0eea194456485710ade0062569c85d0bf1196e32d802695a306bc0cb4acf85e616324fec2f313f92b360d2820085af0b5c18f445588aa2b2e13385ea959317a42f3826704ca114c00c4ac7839a072c1064ac585122b0e24286069583010413382028caf006438f8656957f122455ec3bd07d51fae22087ea9577016c10d821113ba0fc255cc8ff0e192ade20485de956b14d42f046318c62000a169c01905a6194c372c7630dc92ace0a7850c8dc71dd43714ab18822178a557c0bb00a12ab6007841101292aae22085e695530bfc2834aa78b56186a552c2bd04da039c0874aa3832e0962550c149098a13ea54fc36b0b212a762cb860290bf0eb442f80269537064c12c4a9988f228c254bc1ab02752a5617e83fa952714e42f04a9185ba1392547c4950c352a3629c89ee9517038405c810e8b1b163427c4a898a6a1772543c34b058d2a161de87ea8b1b170c1f7458b8b16007c2c646e98ee61ba2541c2d309bd2a0600e801b0b1d29fe21881bb017b02f453ec89f004129ee07780f3115d29e628c82f30b8e27441f84a778efa1c9422a85eb015e12d2248c2890922181a53ac5cb14e7225c1004a7188ce11940104a6f88fa12e41bf83ea91a3144c2e488d109f929b626185c4930712f44c1475187721d42535c2970c2d22261dc888894d310041ed4a67805e226c24f861894c304bc53089f494cb03bc1fe4a63897a12fc41249399272057232dc7730cb5298646d8200924f13e449384d693b717144ed83ea94bf186c30a82910c55193e00c85a50c9e1d2e3b9874a94bb04ac52dc25d040129661e4873109b5295e129843894ab1cdc1f54a538c3a1852528c5690bcd1c0e3b587028e5f1dac39746798ed619e2522ca450f19293e31085de949b090c2f04a49930e085c5244a4b87fe215a3b4c76b0ed2172a524c77d148f279410746c78dbe1b1a4d2c9a50ed1291639e84f894870c2c03383fc948316ac30a4a3f84760ad251ec61f143d28ee08284ba947304bc10248c7839a231a51bc2f3146b0fac27c87378e7a1c422e7c5cf0e6d28ce46b8602946325c43014a2f93c6180a516c9010b9128263bd85671411237e2e3896b07911c1e38388df040528ae16483c894531d9c2e64a2784b617e2512c4bf09b1288e29584e48417082c27f4a21841e2254106465f8cbe009a426c84d0b8d234e46985c6908f02a404d47858f0a173e42385ce943f0a4430c4a1d8a4a1742498c9310969)) (q (ReplayFast.packedGroup 6 0x26fa37ac33f0dea1a1266ac2170419334e081845109692dfe0c185d902fd239609888e483ff01140828c5103fe01f45bf864b0019334606480bf04b10b4e47f85e708aa114c22782d2999f0f7c666c0c50099332e025841899930f641ef840d0099331e62c85c6998b030c0874a73843a29cc2e44cc38b56143a660c47f096132fe13085ec90d30b444344cbd87de0e241f64cbb828a2dd427d4125825a04944354cb980b601e24b5c96b0799238602288e0989316bc62448e584ca29d2470c2cf11ca23820ffc25d026207fa65bc3bd08ea0faa65ac49707f107a60f4812d02b532ce13d861899630ef424483ec995f12243034cad877a11d41f64cab889e2732654c6230bb9329e2188ca587421572651c5b10932186a069c0d101a6181a36cc8ff0db1328621d85e6993b072464e4c9f822e080264ec1c10555326e1dd863c993300c44354c97859e26342e183cc992b111c2f54c938772111c1e54c91825608020cec25d040206741554bcf979e0022647c38909f132360ca85649917078414d4c8984c20a0410b878b0f22321e35a89e50c8a08041068159190b0984155499b842e266a5afc12b1729246e12f8b5e891f172c48d82ac85df123c17783ea9907024c04b80e300d9320629785e098ff159c2a94c7d8986198263dc4750e1531e61308045089e080c35a8c778efa261a63ac5df0bb614d41214647877226442448646895f01142574c73828e0bcc55d48e1825e148c4704c71928217a2637c1510a1d31b62ce865a98d70a2410780dd0c0d31a62b984df18cf0d842f34c658066026a631c28900b2083a365c2690c721b2a630c4bd13b5317e3638210972312045c84c5d80c20fb262dc865042131663ab876491ef130c47b4c5783aa07da62ac4730c35314e15780af05550d761ad835d139931460948204989f04a44bd4c4d829e07cc0f14a5b8262296a625c287158e1812624c1950abd311e22e83de899f23fc26785e69093148442444cf91ba18f426783c8909308cc09784bf109131160eb815498871484097884990921722620c0f301da096261fc4c10c5912be09784af0409238616788b3040a170c4704c3d881230ee12085de9873075c0a849c7876e01144e3870a986f025c0498c3581c60442619c94f096930c6167812f14b130be2d58616985b0a44310861898570b444354c298eae1dda613c3b70e1622144c74c258c462532611c11101c2306c21a4c2181ee12d260fc4c3146930761cc84369837039c0884a258262289260cc5810afe0082153c05f0c69057e0a3805b05e6147400389a10e221c54320867d0d8e057c03d82a70425305e17a885092d317e42fb84e7019225a260ac27104e629c401083750bed304e22e85fb0bee09c41398c1186ea0082607c09f086d303601d83da981711f45814c0980b61ea2603c20f17ea09fc32d49c19382135a434c12910d1301613285750bd1300e260863c980310041fb4bff90de2fda5fec865041e083402b805911252fee3108ab697f303a40334bf78712037c4274bf5841e07241084bf3807a080a5f8c537001e0cc2245c48b12952fbe1dc842297db011450d8897912e080a0d9c1b303ed2fae3bb86df08412fa6321866097cf12fc32c4be5898e18d2470c8e107992f8e097815c9213161c4844be18cb61926324800a82c305840ae81c103d92f7e00c86fc97bb11141e44bdb89f2170c1f54bd98e4a29dc59f899297af15c42f4407380e6057a0a0c4c5028213ea5eacbb507bd2f4e29982e709d52f464378ba2979f19343294bcd85ce2f2e1ff83d89793100c1ed4bc78386057a5e2c45d07b500e606d803897871ad41014a4588221d1a4a0c94104050bc62d082f1148a252a5e0c3bd0c792efe1db83ea8ebb10443ae4857880a215a346c68d08612ef62768bbb8e3e158a5dccbb5086d1a360768436804f041c013868c976f12e41ae84b4976b02ec0264bb381760f7a5d8c147104d2ebe2948932975b15f42fe4bab86ca21ba5d4c57d09d92e9e2068b968fd7113c3f54ba585ce0f725d1c0df08fa213a5d0c4bd0a2e136a591cb2300912e7e3c0872709692cfe2298b3e973b00c41df83ec870b21bc1c2884e973700ec5344b998802103c3cd438589062dac1c08453070a12e25cbc2e707b12e56091886a97270efc01a83ec9723034425a4b8f8cfe264a5c6c3bb007e0f2a488c48f12212e2e1c583ea9713123c4aa894a96d7120c5b54b87808601f25c2c5fb0bf2162443b4b83898218c25c0c47f16c12dfe5a9898f12f70eec31844af8d7219ec32186b70dde22340228007059e2ddc4bd84af063d23ce35f8789041e181c02a88f296fb19340a0800b02b925f64be885d04e92dee2088b6696f30edc40447078e0e26fa4a2c40712892dde16785230792170c4594b75838a072c0ad4b738cb6213c4c98b5305a20f3a5b8c65f109e2d4c31a8b6f877600fc3804b6d87920b242764b6b870212c25b4c801156e1e8a5b3c5330bb525f6231897c956f08fc55b4b6588222c825b1c38509692d861db83ec96bf011c1014b5d81ce0aea5adc58109d92d66003831e89bf04bc26f4b57809219b432f4a7f8bf617dc53f843496ab13144284b5388a2113443743c5840a170c1e284da91b7236c10248e3808a238c4c74b51877618b25a7c44d167d2d362398055115d2d2e1e086348af3) (ReplayFast.packedGroup 6 0x1c3435f83e89bd70b0c21b465d87be00ec32e82029bd327341e483b90ff5379e1648dd49bcb16d46f1c50f0a0e14ac0a84de187ee0fe41868065005d377e29585089bbb07740a84ddb85860cba13bc8c90bf609dc4844dd9887a263a571c3ff15c5375e1ee876b0099375621d83d8982300bc1838c1099b309841564c9d9a02143264cc30b0a1d2e1e1638aff06a103fe07f8b86990b16bc2d6802e98db061c0c281b103f1304658383fc946f0ddc3118a3705760adc061823f004206bc5458258946f0ddc0da802119a2073c0fb42a9847a0adc15c81f501860082152c59f18d90a8e2cb84c3146d0a7e23f844f054a17ac14f85cb0eca1dbc46a8727054624ea14fc47f053e0aa4498893a854b113c23f877d0eee1e0448e88d50e4e172c49d82a509692eae10e85c88d3329a467680c5182113d621a8431013e0d1c01042ab84c232741558201033a05640a686990265068614084f5193102c613086db0efa1e2c64282ad10b2261c0d08cd901622eaa6e9c9e51441374611482230f29326613082170c0a1e2c3c487910d6a279447f8645041a083c4c38859033a080c64f80b506ca32626e7c52d195128be2cb8a2f136137363118b189b9716dc30b426d84da09ac0104dc984e6371e13880209b8b17ec2fb82731211246630289190cc534360d38d0c9b87087c09f891498b30edc62c85ca87770eec4494dc18a36051c433c8670b9136fe2898131116236f60d382009b7712f428984d69b73117c22d80209b6f0ef423a898a9b6b100c1ee4d09897e34226d9c1b7027536c61168bf29b5f126c0174dad94ba21ba6d5ca710b2136a641d8da785021f3a6d2c5c70ede1c9c3b288d50ece23fc23f83b7089e26e422a84b513122dac30380d3039a009a6d1c44f14a132ee296832f06561044008492590ba157a150c3f707fa101c033419f8432051c28b84bd025e136c3958735116a219435286bb1a6e13f410682111976056c10082050716036c0cf82a10166196c4924da18a1a141c6cfc1df02a1367622d84369b370a043044d9985ce2e5c27284eb0ed60ddc0dc80209b2f051c28e84fc8e6f1cdc1f84d958a5e14226c9c5b70c3533a6289843d077233a26c8c4470bcd319628f82cf06351a6634c8694884f130c2a64417801e105a06cc4270842036463246dd897e1b726c7c44f08fe275c1db878b0f121e3c381870f11fe1c9c4e689bf07d6179c2f58cc105a202cc17a857517bd36364af89569b030b3c6c04d8b93fe2942493c597124d36262cb8d329b0f235436f86070c0610840e683870cc536161678d8385e6360628a89269aff0edc4c14d7d876e35ee61485e69af3006c2384d778a2a1f8a67bccf70fdd35d625e84f90a2e1ee21b3c38f06ce0ec26b9c2c3087210c405f837308e135c60828c33131d26de022822d136d35be24e85b10c2935b62d98616911707842de4675842e016c0228105111619d403c4d6b84561c6268ac00f031134060ef802e99ef1e8463c87ca8dc3170c3704c438a2a3402257c231095d2bd61108d14944b151457a45bb8ada28922dcc0bb004111b62dc802d0b7511a6234801d08d9000e1de8002895f148c257415f843e057a51bc519146d0d061a08cf6938f08cc621492d8436271a11cc239125929761158a5c9377130c4dd4d698b2e1812181c303005d240e48185d09acf04dc2764d658cfa1c226b1c77d0bd535860aa81869abf09846aec2170401356e23c8441096135662ec808e9aaf1c7c2af46a3800e1a8c4f54d55808a086c1014d53858a10c26a6c5351a993546241894a940f09845034d4f881e01326a6c40f1a9709042f04c5f850233521f4c3e90e151d0662f87409a93149c2f04d478c422c6a680c4bd1a01315662a84b485630ab415881c303d5351616d8d108c7f18fc3be41178982045c26c4d438b4618140e48d3691b7086446d4d41956e019a69fc44f0bcd34f623f83b7089e0fac55c85e69a770d941af84ba9a73192c0054d37897a13ea63cc22d18f134d623c86029a67087c25e8517028e13ec698c7410d8e2452697c47912ad34b61de848913151d8e17187629a57036c1f64d29876e237a22cc4590bd5349e22b82cb0791084e11182129a4b04f466a4d2389ca13b40bc85409a4310842f38d1b866e346a68fc5270bb92e2e1c68b8a9223254446a89109a3b168c3024d1b8ace157268cc78b0f121c0c47f896f0791345e49f8c929a2b0a044454d13869e10c2688c04d07bd2fb611a8bec9a1f03ec25a4d0d83420aaa685c5c71132136a684c56909b1341e0568bdf97be0eb2682c73d0f1a26e2681c5d7030d1b6636c82ac9a03113c167898509ad33fe396870c99fb0ef458b8cae92db25b4284496f859225bc2f34cfb875a12e267cc06d012933de2bf82e10aba0e7c1634cf588fe180c1f5838b05f12f6e45a895117b533ce1368cf1813e032a677c6930f1d33b620083d899d70ddc0648020918f1c4c2108bef0c0e0e1c06b80330152231a674c4790b8e1d9c3b2876f1532237c38988d50e4e0b441678bef0c0e2dac25880d7039a217a673c2710bf133961dc86dc99c7053c28449af8ae626ba670cb3f096212d41d480af10e1337e14a861899bb187c66dc5b70526185a256c0f100cd123e256848e99b3181448c80d3038a213a66bc0190e9215da60ecc1d0869253e0238cd3129e))) (q (q (ReplayFast.packedGroup 6 0x38343014ea9843a17243b68765123a1cf446a8ea91c1a18147538e191d6f0a043e64ea9905a20d44208ea91c313ad612b85629d670e741d0850e9d63208c0cf87be9d5f38344ff4ead84c21f3a755c16703c534a609787bc8497092c6944ea99076180405887ce9d4f0a043e54ea59d161fca751c8371bf320e44018df90fe51ed63e482810f693a866fd8e1f103a135c446877f107226b42f68e87889e1fc2125c8370496171c25f876711ba3a1a512ca25109626b2694c8210ffa38446944e9f9a8621c26c4c7ff0f621f146c488009d3b157471b85c0894b00b42524e9b80fe0ad2493c92710713a665a487889d2f279c66a4e958e7620bc4dd8e939bfa200a502ce37194e2812748c84b09ad3a3e0978e8d876e2962745c44f10713a2662d86fe85471f143e587c108fe0a8a743c833100232ac3f84e859c1a28ca414cb79105137de6fb883e96f32de43fc4e8380960f6a653c34d194d3a060f881bc994b0d346524e7f8ffe1c2c3d0416d82da0ad273cc60d057539c6122808c93bf1fbc4ef87ae9cab0adc15d823b1515225e44b85c89c6f15740ed85629c5708741014e218052170270ecaa715ca30bc24d860d1986157c0eb802e8497387c1254af78b6e053c28749499c3e0b2441b8e610b8e1d9c39688391c222bcc417429b83e60ada125c8371cbe171c3b3872d1072135c70841d9904620d44208af7109629420bcc2c90a2238dc1b989490586387472d817909c60b8c29385351cfe076400d824b053626742384e0d904e165c417424b83a609220ecc27b10ee008404f8439107611cc303878b0e061cec7218e4b051a00bc24987f31956200a0bcce1d1cb60b0416189491c6e10ec13d82c90a2238841e8845d1b720b6c70f8e7f02f200bc7068c6f0742295a0bcc1e103ba0a3428786270a7e07640bc85de83b30a3413d81d91c56092c23984389c43387472d82c3129238dc1b982c905d614e429685111cfe388421d827b1ce220ec70f8e551ca61ce47214e71933a09c414d813903b1388613d88770042027c71084389cd339e460049499c6e0dcc16182c11cb6252427182dd1cd221dc1388b8503b200bc1da8e7110fe183c1d14e6992920b8c72d82c31c6e0dcc2888e6883b307640e981bc9cff21fc52b4e6984f611c404f843908e621fc7344e4f8872382e05f84709293387472d82c1058638dc1b9827b0592144470583d108ba0b6c70f83b50a7639fc74089489c3b0b0c2b18e1d108a095421c80f31c9d382e71b837305d60ca419382c1058610ec16485111cb6382c43b82711d063a142368e611d0e0a34017849307453a1e43b82710c5217e2742c297005e12641d1860f0bf13a0e2888e611d0339941fb4e7f852e00bc24c85b50745382e72d82c30592382c52b4e7d89ae22343bf883914a220ba705ce0b10ff0a5c43f4e0b84f614447054e0d9076394c72a87891c19399e41b8e011ccd39ee23f88009cf3124c0174e5b81e6396a73bc9870f9d07ee148829703f6092273ac49507ed39ce70e81930abe158c1a685c09ce318a415982489cdf21dc1388b848493094412481bc9cc320dc70b8e609cdb10a42ae83a10b8137061138dc092ff188c4bf4e6b8ff21f546b887a89cd320dc733c5c70eca2354303883a9ccb03cc249892f005e07842874e638c3e25fa730c8df0fe5397e41b8e5d9ca61d9c2e34e539c3e394a72dc0eb1cb30b0c21c4e578c462ada694c7ed1a52207a3fac5c70fea27344024e559bf6179c3be87770e5e235457b84d71b4a1812729c8ff1ca3179c41c4e4f874200ba726c9a50b8d392e3dc8c890f9d392611185c89c8f278c6b44df9876e37e2155cc9f055539165d5883e9c8720cc4158b390f7939062f5844f0fe538fe1fe83f708122fe271ec3b5074538ee3e68d690f9538e616184309c6f094c6f54e359066165c4154e3391aa181a637c52f18dd38c610e82170fa1382e2398e0b0c0e1e2c3c4891d11fe171c3fa881f1062368c41e4e2d9bf638b4303878b0f121cbc47f883915e2384a717caf10bd138b641187f90fce21044168af918852bde57b8840864f0c9c1b682ea9c5737ec288883915e220ec303878b0f121cbc47f84d70bd238a613087c89c4f208c3df882d0faa2be410c8e2584c21c62711c26115b531ce41387b90fc61e9463988029c4311cc6fd883b0f6a181c3c5872f09ae387e57888388f6b1ed440c881b1ad2278c59c4e1d83c207642af496b92d6171a70dc093012a03040284e19898613ea70bc7f3076e200a70ac8ed0bf90c86194832107ed384e26b85e71c23113c3f64e0f825e1eda706c8331ad220aa705c83f1082171c44c8af69b4b206c2cb8818905320fc4208df90ff10a7e41588290fde1ffc14f8da4945f051c517492795e220ec413882f103a200c6fe89269c132084415819f0f79381e420847f100d381623f87fc9c0711fc3ff4e01907611fc4014c1f900620ec413882f1bfa165c60f4dff9076209c517882e9bfb209c17987e29bf7298c40d84c3103137e622788de929320ec401847f129137de23f8804909320bc3dc881d109220da6fac9710c0d252641d882f103a12fc303894909ad342e2fe85f704de18a25fec4bf1a152d565fe8757050e2d526f9c0e900d9270625f89c09be3025c55a80149bdf04bc115815c8b9f144c2e78d369bdb05142cd84fa87d3) (ReplayFast.packedGroup 6 0x30c0648cd10efe073c761492783b21e1c24b8493092a1fd4125842b085211cc1b9817905d6149c0178e9d124e350644e8876946b1ee441381471bfd249e29a852708e20324061883b0a2233440e78ec31d721e2c39d8e4b1c850766125845d07a21fd43c38497092a10ac214847306e610ec0bc82c90a220b8c160892707f638dc51a852f1d7607643138a5984da09620eccd411bf2076251ac83b08e6394a3c3c7f5049628d43c388770c3a339a4ecc7b90fe63a3c40e473793fa0bcc39b4787946a126c24c81790fea092c214837308760b242888a5908e2006c06180c90f0e0bac29c852d005e276471b877f903a387c6fd84d7111a1dfc7508e0904c229443e6478784960dcc0bc87f5146a2964238849b093214d4299802f002a030c063847319a2076c3c386170ba6384a52cca3509320b0424d81790fea092c215843b059214441718a590a5e387401785b70a1e075c70f825904b63b6c446877f1b1717b441c4a59946a0b8c1258db9093612640bc842b085210ec57082c90a2200bc0c8825904b6387c6fd8839103a3a442f64a358fea092c1b9843b059228d422e84a51b160bac29c852d1cda296213ac62304e929666fd85e508e614444ce88271d621ed43f98d89076e2cb47078a589b17092c51a845d0fea149c239853310ee14d400a846304e22e1402887870ba617540498c72946b1fd4125837302f228d42528d8b05d611c4296801b1cda065c6684d8b894a0b043fa8d8b1c5a0b646374ec38576175415a4d8b849636e451a847308762bac7618839107620bc7068d8b10393b0e12584291cab064c2b04e539d72394c3c44a358fea092c21484730a4e2bac252855d05c628d2652c19310d91fd66528179049610ac3fa8e5510ed3aee0ed81d70a1d3a8e4b88eb89d2b126424d8dcb005d32961258ca508760b24742c5111cc139564e0889d84e222723facca50fea092c215847306e605e4164851108e2030c0648ea3092a27043128511058220ec12c81d7039e076c28782bb1c623a1441b4ca58496117417187f5105310ec2888e5e8feb092c21482c90a2221144368ca51c6e16544e0802f1c5a126c239843b032621dc41486030f161c0c48e87f49c5b092c4368a8b832636e2125c2c31142092c21848a1914217f24ecc6210576315c30b49c18926125c0174927892e39a216cc3a10b7d092e1618437013e1a342398ebf049605e4164851105b2306c4938499092a00bc4ec8a8b1c3e2702709c08f1d792a2e27182dd0a6a0b8400a8021049e095c0de81d50c2e174c2ea8cf91d79276616082c90a220b8c16d82df1c3e008412782571d8607bc29781bd1bf6048441c881d09ae1cd435d8d5f0f9d249e16c82c3086e027c2398ebf049605e41648511124e3b5c4ec8a8b0a7214bc6d48e2c9bf33b7c76649d98a22149c29a883b1d9a1e2c3c4873b11fe390c7568e40924f0b0c34684730592144401783a10926276451a8df90a72249a6fcc47305861a3401783a10926276451a8a8b859214447714a358a6a384a4ecc2c10592144417182db1dcd0b661618437013e1a342398ebf049605e4164851113b2126424a86210c2e00bc6e5859503aa3b1c6fd8a8b05b214e43f98e5504b620e440183b7104e28d417987dd144a1f8216ccec7027214fc16c8e809517188430b81db05b60b7c6a3853f04da2a2c6fc49d9858610dc04f868d08e63afc1258179059214447748e95005a3b1c2548eeb0a5e08f40f98ebb04b6276415a4eeb9d8e0b04127813900a23a0416c80151dd6174c2ea83fb17f2025c4ecc0f71d4a394c4ec4eeb956e2a2c03382b90bb20fea74ac4730592144401783a10926384c29c8535124f14bc4934e13858231bc41d82c90a223ae43c587890e5e1cec47f8e431d2a387c6fd8e129d2b144416e8e95104d3ba61618437013e1a342398ebf04960b040bc82c90a220b8c16d8ed7005e0e842498ee798de249a772c7f3100624b43d249c1905e385c4e0881c9dc711cc76f8ee19d9a20ea76fce1f0f163b763978edb9da6207276bc2c10592144417182db05be0084761852f03de11b4755825b1d753b0e0c8853f049e04e40de81d51d853b4e57984df0f6d3b1e27182e11d0309b474080209cf3180c2cb8ec084970b0c12584309bf337e40f98e789bf307cc15a817103c5371e09787ae929317f416f8dc684970b0c21b824f04951e1676387e0849717f41618ebf0d1a0b04288824b09321254017878512920b6c29d8af70a851e1616482e30a223a8a125c2c31d7e10dc34684730a22092c41d8ecd1c621e1441b424b849e1444164809f1bf23b5c125802f02f23b4c01082d90a8607cc7684ed39da604e47404ed7813e37e416f84731072387c76b825b04da17a476cc83b1dab3b543bb4ed7813e0b7c0108df905b6150c0bc85111da620ec41b84730b8e1d9476ac8d51d993b4e0fa8ed18c4a39526fcc2c90a22138c17182e1004220ec41b847317561d9446a8ecd1bf23b3e1358e809bf300bc2498df89d9b36a43034e8183223a023aac7550f163ae441d4ecb85021f42764c9570f913b1e3f8882510023b161db898a9d57064475581bc9d8707442874eb382a23aca760c9570f993afe3468ca71c6e00ba75ec8030fe63a9461387a49d773aec70686030f1223fc71788389d77208c41a8a251081092e249824a9d73)) (q (ReplayFast.packedGroup 6 0x136a751c3d907be100c5da4ea188ba0f6274fc57512e6068c2f44e9187160e0c632484b8b76212c6024e8f88a615cc2f349ab879e0f2402389aa9d0b0d3c3944e7b88aa3a7a727c4b110de0dfc37d8e4e937b006443786fd137939c62d082f509f126f642783ad1379393e42783ad01fa12da14fc34f053d13d66dc84f49a0f171c3b787270eda1cf43b388dd0876237c258835b1a0e16841bf84f89a0f10ec43b83cb096a12c40cc8d069c8b12d425880d30cb61be41d682d106be135a5bac65b09721be41d641c98ede1c9c3b3872d020a34ec25d835b1b75070e5ba8605038607240ad4145828a168c69b4c6791fe1cb42b98c671b7538b643b84f49ad30d1c1bc445984ce11624f8c01910de1bf442783ad01a612e20f2c511059227c40f24bd585a215cc26b43e58b921d9c3b687650e7a23544dd8d6907120a0c06f865f0dd618f41c483e505ed26c64dd8389136217243b387650e5a248c46a85bb0d7a35a406f81c917fe213c0238c5117a937e61ec83df081a2ed25eac97b0c792f1e0978d08914f1d0c47f8a511ce2229a567c05500f525c63b288d51d71109e41389b1105d059e41d842702ce2424231809f0afa144441b89711d7211cc21a420b85e6082c56749279cce36e45ea48d7828a2f1a439c4e103c9109e0b38427183220dc04f85671226144446b442782ce1384288842710e614dc236883b1c9e249c2c8836b06ee10c42398a34924f007c0da81af14b2028471648738a2221cc41b883b08e63a8a439c16710e616441b58377086121ce41b842704d6059c0da801b0a8213842b3851110e6249c46bc8d71071249e1ef83d9009a08ec0438625057d235e21d884c90e7059c0da842710761504135801b003e14442388e0d086a37e4768442782ce159c288842708e620dc288821d0b921d9446a8ee0884f20dc10e84270b92210446b8926884f391473b843b08620cdc10e85c90ece1d9448e87431076235470688731d6e109c7534e458efa1ddc48e88d51c8a38343028bab1cdf3b2c41f4e679b7210d23ebc7d70fc92ae655c89868faf113c3eb4e538692216a725c253069210e20b3c1791a46059a6c4ce6f0bed059e0b3817909da362409a88771a1536260b381790a8213b42368137036e2e1431488551b1238ee1478e33851a00ba698c1471a622ce2701c8d51c66380c6b48e7a9b1304dc0d8871f03b20284725416782ce05e4691c34f058e15744b0c39f1d39059e0b3883a85472584302429f85fa0b1a0b3ce0d0a220a7c71d8166853f11cc75c878b123a171c41b41679b1214dc0bc85111a4613b409a817702ce20dc14f843508720da4312802101920adc729429f88da027c0508257049e00840f18343005e10c4163837b060e36e4733829f0eaa3b4406f82811d523adc15183bb0f8539f621a8431013e0d0c0104e7188760cdc2184e539c1a08742e4876511aa383e6d486049b13144472781791c1e02846c44e4f9c1a38ee6fc88369c1f383c28881790a8238ec09b4e4d9b72332271dc71f1c1a11b40d88e3b106d392e0a981e3005d38ee6fc8e2d82a6078c42a802e9c1f05e42764df984f639326c4c4ed03b31c7c0ec813697af09945eb4d7984ca17aa0f6c65b0d5607b26a0c349005d2dc600f8d788d4708640a386a290e738ec1258d69016220aa125c0b1106507660db825882f307940bc824b06e61e1c29382c303b210e422e852f08760b242888eb51c3e0c842f38833104212fc73e43219dba1df20bcc17903ca0764190861b058616d46c987b5805e028421c432184960c8422e81d906e610ec16485110f6a0b04175832907ee39823dac24b064221dc138819908ba118c0f281d906e610ec16485110a5214ac5c283b5058618a421c82c11d8e0284017837b0746165473083fd00aa20dc41d8bab0eca219446a86030c0a037c10e87b90fe608445fa813f16e10c861618e0f04960c846dc843b0a222b8472f43279c0a3b22190c2e31c1d07960ec81791bf20c9c43981d91a82092c1b981e505d60c9c1908df904ea14e416188770bca10ec164851115c237ec4138eb10fe61ed46c483b717d22732193cd4103ca092c1b982eb06520b0421d82c9064e39d474243279a820794161824b03b237e421c8877064e0b040bc827115c2028429e846d074600bc0f78eaa9c3b09843e84e0b802a39c2271c7b10ffe20040a38e1883cb35040ec824b06e605e470581e50c320b0c30e8e4e83cb0b746fc824b10ee382c73184e31a82076421d8179059214442a082c11cc20b0c21c80a1033209c446780550c36095c2ca81bd03ca07bc017837b106e1fcc41387cf043a17343b687650ee21cf4432864515422fd44cb8b709c1f076412583730586393a705cd4103b2092c1b98e0f0a6a14cc00a82c3058210e405f80a10042382c13a827102222e142e985d51c7e33e4709ce0118e5383e27181d904960dcc6fc887708c609c45c286291d020b7416183b515c20b042368439074637fe050802e9bf3076412583731bf2008404f8e589bf3350412583731af135060ec824b05c6117421d851105920b0c21c8eb51c3e37ec73e881c933312f433249278fa620ac4cc88328feb0b0c57047878a4e14b4175477f835a158a0ecc7f5049610ac214837302f20b243c384950926125c0ec89270a6614e4296802f1d3a350421d851108e2) (ReplayFast.packedGroup 6 0x26443d4470b8e161ea2496c81d1aee24b279cc411001e14e41c984a901e2039c556492d903a1f8c1678ec513ae3ce43864917925a245c6134f3b84822a22337c2171aba080c094866e9e731cb426b843b0ace17da68acb8d00b90dc61b883b08d2f07d409a8d14840f264c329862d0d2e00fc1018207045604ca79bc04708a20f2a463c3b9118d2e8e2e18ba28ca3167c328420b8a32082a2fac5f513393c562c28ae0933314544cc4e658616399234ccceb0d3137e629c84111e2907fe11681fe8643256c1904df18bfe3b3238ec2170e392e2617a8b889bdb11746fc429f99d60a7a698c22b1a6128de5228df08beb17d451b4d438a26350a4a7c451129d051628b8144966f130c6f649cb887a272a599cb37166521fe079887e8d3306ec34c4f35877237626d5c3771b553cce14e8f0c867b0d5c19e4ceb837633aa68ac23b1a293cc62be84e69e5f1204796c0fd09693cae14185a30c1138662cd814b1c313ca623f8a9c9e4f0b141fe4f259c2e200c3d28e010e153c8e1b5858e9e433c141db87c4895f20743d287e3095e1ee254fc4e5153e0b1a28ec7e30a3a1ee278fc7cf1e3b31e43d24f1b877e18b278cc37309c93c5e31085dc9e2b09042f14e5b9dd2186c0758e5b086a10e45b883690b221392789c0c301e93c461208a449e1f0bb41d2832a91c308c44704f0d842e086c3ca4f0b8cb202c25e1cbc301613c2625e82cf1e093c1e2ef808d082925f6311897c9e0b2fa41e44c318fce1efc5bc8c308e3b1c7466a4f03859e1f8a77dc81d097a3bea780c43508620b1471f4eff90061fcc40e8d7f0fc5310e70f883918862072710c02b1c413bf61bb85929df71fcc3dc881d0f4a04bc02288b69df30ad43134c438fe6310c3f14ef7859e1f9a330c6670cc1165e3f085970fcd3b762c38edc9deb016c11282109de704d40de43e5808e0f926bec44f1af93bc63d787ab136e1e4a777c7f30f9e26dc3d24eed950217f2775c39f07360b1a774c02b005216f25adc13516b52e8e2628631182e2e8c1f54301860239d2773c45f1b7230645ad81ab0abd3b8e1a687289daf0d343b04ebf81ca03bc04a4ccb8ed6332c1ef44f5869a13d2683cd070fb93a1e44984fc9cf70c041504d699d0e20ca5f9c7d3100e2fcc3d34d0790321fb476287fc994b21bc2cc859b109d2fce0828cb8946308ec15e49f1869e3afa4d8c4950c29262614c802e801b003441d497385923442434c3af02cd0f9601f886882cf0f942fb400d801a059c40e400d801a20da29ec4bd0cb1017625e805c875f2174231832990ea17ea02ec8b110d2135a006c8270a22059c29e853b062239ec02e83af001a25cc194464b87b626c41ec43298a2212f432589891bd60ca45da83da93632ed46f5497382ce14ec29e8e7b00ba0ebc2b3885d097a1444188800d0f4a286c3b3872d03ca36ec4b983df17962ed40628435183a10dc2548559188125ce2b387a512e604c450d8767124608d442e80a50bca1fcc168886910ea195c5f985fb0d9a18a414e8268801b055c22e88770b0a37ec32587a114361d9c3b788dd124619ec00643af9cf60ebc68549899c1a1e9432582351796380451943af875e059c6fd805d1cf6144422e88270c9738343f987a5105e08d450d876d14661cf44d8400d8f4208d421d845d10ee1fbc0cc8045131231441e7897b16a20b443258993001a040403e43af82ce14ec73d817913e23ac41a38d69075e3a724f8ce7b12e3329443b43e588c237242fc405d80ba20da14fc8770bde07d415b405d904e059c29e853b1cf60f94288805d053e101c2e38e0112e10a7e0b3853d0a7639ec1f2805d105e144414f87f308ba0e5616d83d8853f12f42e3876d0eca1cf446a8a9d043a26c202ec26f0a22017414f84071c0228c214fc05d097a08ec0078511053e160c42e810d012e025402580bb00aa1fcc2e387670eda1d94396873d12a2079427c8b8105da200c196890b07610a7e28881790bfa12f4230887703ea171c3b6873d1a6e13e409e82ed02fe0cb454b836707620e542b0405d897a0c4428885a10b460a7c20684070b8e1fcc70088031c2e1d9c3b28d070e5a23744a88b13170217f42b3885d12e636ec052813110d221bc02e884e853f168c2d084bd0476003c1888511053e17f42b3885d014a043404b803b00961fcc2e389730ece1d943b781310e5a237446a872716e636ec24282d113e10a7e18885110876117443b87f30b0a171c0bc87670eca1dbc46e89510e4e3b5c02a8b81053e200a76bc093012a00ec07b83cf096a12ec168848510bd0f9641b8ed702ce37ec29d83110a22383441387cf105e08bc1f24edd88c217da76bce7b1dba21d43148ed70bee39ea76eced71cf618a42fd4edb90ba17f276bce7b10ee09c473d862908c62b4a1f2c3e5146539ee73d883a9d3f224c10844f58e5213d273dc167103a059c41b853b0622144473d8839104e380440184bd0b8e1d9c3b687650ede247447f8c670e7a23543938a771d3e39c46a189f09cf7059c29d8837104e20e42888e7b1756209c25e87670eca1cb446a81e5053e3ae273dc483090a08742e487670eda1d9447f8c670e7a23546028e7a9da336e41ec4ecb843a083a763c4530bcd2d760798b5c967312f4097821916721ce41e2c72d12460f1431e4eb19b9217f2754c03b112d313e396863d189e)))) (q (q (q (ReplayFast.packedGroup 6 0x10ac0288c1b0322096451b808f04f6085402a8a470e6620ea523ca470f15228645085fd197f0d0c6e44cb387ee0fe44b882c1058a019459e8431087211842318dc9155e04445c285d5146d2cde02e8535166e10240278bcf1e02125c0898bf3121230a61398cf097e713942fe82e11b912f3e231887712122e8e09a84e6966f14d455a85db0482013c4b884970226019c1fd82c109ca24242f885ef19e125c61fb83f9058a2fe421c41c5838a1fca38ccd5307ed07160e289710bca1c642b38f4b1a262ac641d847315612bae0ea818684f306ec13c4ab19daa34fa522c37505d525c64b8883893b310144c8c5390bb525c6434834f12e221742f78c0e92e325c44f841c58fe626440e2862700ba276478f8b7b081200542ed8873069e0b1c691894f1832030c04f80c708720fd404749d9932207143138f3b1e3d26460e28838929f28144a7843687df0fbc570415b8d3e1ce43c4815b1a6e051456285a103d9017602e8802917f0afc1478cc4916b25042f544f197d2263a02ec8bf00ba13c445a89d90fe6387c6fd899093b30a44310826f129a11844dbc2a90be922d645f84f11bf622d470f87f3132335f441c48b580ba188c4a6827510ee06d4278883b0c4625344c8823d0bea09ec11f88b50df71bec3c549918c46253421d826f056e0afc13d80f708fe24c445a44f1917e01744be8f51117e01744be87f3107220ec413844f09e220724a9c34d086d22fe3f9882700ba25fc45f89530c420a4430c8473076e20bc2618ebd121e37f44ed4953904e1fcc02e897f117e20ec2648e0d08fe180c4a9844f1639254e23f83b7165a20ca45fc05d117e18841488f570db624b6651802e917f1fcc413883b125a254c2b388be92a711fc2278d7d1a7a13cc500494f813e3062496c05d12fe20e2487c23f148922fe1a78a1715d6157238ec8411c6a1c7245ac47f0e673834304472b876e254a38ec82b0fa620844208d330f791c661a78a051a4638dc7368d728d4b007400d8590868315fc1a383411d3914062998ab080bb017440141c58afa07146c485f310ee064c5708e7307df10b412c41c58afa27c202ec05d104d03766518da280bb1f3c02e80dd07de1fcc1db85010bfe20e42278261038a1a9423e84810c761d4c2d384c3185217aa0e2c1c5039a072c38e46a584c2113c1db8d630e1e0fac27986588a031fcc280883b08fe113c6c689868b1b23544ab450180ba037441c83ef8b2a0c7441d8e0d0afa15742af82c3032621e206ec0dd0f9d0ebe2998a9081bb01743f980dd0f161df41d7831d1d16261c41c43af937220ea06ec7cf0e320ebc3f9805d063a037441c870319560b242888b3c81bb1a947888e8b1bfa1c3c1db83eb08fa0fbc06e8703171a1cec10b88931ba62e8c28043af8fe60ebc02e831d0b1a1fcc41c8703089e2e343dc873b028227940a3899b09fe335413e8c168b1b163438cc3af0fe5068610b81a11e150ebe38789e5076e20ec70083ae8df71c3c792458d8fe6017418e858c8db7126c14c86188b1b1cec3878703076e1a947888e8b1bfa2e342c684ff07d6037423e88928d4b19e478e87a7008a08b45f944f788fe366a1b2c15518d90c7630e8b851dba372202ec81d00ba1f3a0b3c4510203040425a405d90061fcc02e8cbf104e380425e831d0f7204bc28b81671d8a33fc4594167845638044a7883b104e17940b386db0e4a1e2c7948da90c1213dc686857906be0d9466044f78a2e04bc11583b713ea1c6439587330e6a09744a886430d4a1aec1f58b1313d613dc4378d391bdd059e28b84bd13ca1cec7388166863b01743f98e01129e209c25e883b076e055c37d86db0e4a1e2c45a8dfd1aee1f8c1f582cf169e1c34388872d11ba1bbc26b88b3121e0c740d28bce916b0174700882710763cac1888da90c1216847a687a5020a2ba45db825d13791bee1db89e50e1e0ebe1f582f502cf0a0410b8a2080bb207465f861d02ce0ebc2b387cf10061fcc02e87251bf61874413882f0df610ec2fd825b117e22d46b587b8917f187449687e308e636142ca8a52916b37e43d28ee50cea11cc65946fb876e35fc4c887b913ea1cac3998735116a254432186bb1e6e145c3dc83b713b20b4445f8b371b5a213c37d80fd09020eb425949919dfe26446fc87090f4a19f402d89b680bb37ec30e83b70e063cdc35a86790e5e209c4fa87b9132210ec2fd825b00ba14546bb81ff1b1d01764fa87b909ae01741678db11b1e1f8a4c8c9911dfe363e6fc87a4997f32fc41c883b0fe6363c40e4cbf997e20e26d1cf5b005d32fe3f98da30ffa1f2470883b71ea22bc465f877d1bf619626d1cda30fe53d362088d4b8a72352a6d1c8030f9e385c7458f4d0efa368c4178f519ea23d6c7ab802e9eb700a424d8f59869e1ed27a6c2610e061ad46558f4d07953d5e2d98f55832a3d4e1a785649ea31264651834d0b62216c21c8b711dfa3d3e12a85609b1f209c6c788029e9b0f946ae4ba384fa2e8a7a5cb711df93c2e14082171e15363e22784f19b1e26e449d847f13ae0edc5c484bd18c219643ab84f1050e1c943958e449e930f941004f478ff22de44208af9089e35ea7a2c7e90f861fdc3fc895912be261a4b7c44f11ba23fc4b78caa9e8706240c281d102a93d066e9878a9e7f22ec76241a1834224524eec9dd15bd35b61498d6c9e7b) (ReplayFast.packedGroup 6 0xe6c52b497f85e631822cbc5970fbd1cce39987ce84f31a9413c497d85ba21524afc60712be17a24b3c1b90275253e02d8794853708f414d48bf832630642b148b58a7e176a453c6b11ab921a63d784e506d600823dec01f06d621e23d7c4eb03721392399ce0d12cd0ace10b88b4853f201c41587e50f4e057c3de4155805200ac7ac411384822ad202ec05d0226055420282fd1ce9055602e8113092a30b402e8113053e0d043998155114e21a452387af0566102403388cf05da3bec67b48a780ba044c3998341056610242e9806713620e7c4674869805a07143a3c06718211cce02e8113092a0a7c1a08f0102aa00bc14b8f57151e37ec40e859503b6209c6688d7708e20da436a82ed09f21ce441788a710710d06015888f1eb63ba214fc4950c3a294c43486190db6222c452839b0da9055602e8113092a0c747808b7102aa0a7c39983411b451cce02e8113092a0c747808b710e8d0d06651825312150ace1838e74853f0c747ab874682ab01740898495063a14d40e2897100260a7c159802d02aa31b42eb89b107360e7c36a42b3892a00bc14b8a8f0c3234040ea8d02853f00ac7ad8e5a82e704bc1e2411380ba0d0424b847302e61014159829f022628d428885e1047e1cca3dfceaf0bcd0d0602e834102e70a7c159817308e6291c51a427588120fda0b9c27500ba3c045b882b3053e05cc3a3c3f3026e139c439887887e70ddc2c84341880a1a8a159c27500ba1fcc15984730926125c4f142b3856609d445f42b380ba09d41a082b3092e124c0898e3300ba09d41a082b3092e124c089826d005e065412c834f0856253a159c05d13223c0213ac29f0226017431185f5156e0a3c13a84050e6509d602e81130c462adc14f85f5051e019c146827505da27041fe427582260a7c52385f504f625f413a87ef0ff21efc3f8427582260a7c52385f504f609d42b3897f12fa20ec7068747104e36043df87e0853f0174089829f047a2a341598a9502e62ad429a840907e6004c7a1813513820a344e08a9f03e60b840c3826d0042075c04f82589563086c4f54a9580ba044c24b849308e60a7c3f989e3805e06541a7886d0aca159c2ca8839089e280441d42b380ba044c11e8a8d053e278c0b9805d047a2a34780829f15aa2ad429a840900262a5414682b31ac12a5602e8b71145e019c79383fd0872027c160847106ee1392517c02b005202843da819706d229624f1c05d02260a7c4f188bf917e01724f1c05d02260a7c7808341132311c404f88ee917f35cc7808f4b1a450a7e11e862304ea09bc4a68ab710ee0a7c0fa88be8beb188c2fa894c91670b7459e47af8fee20843f282cf1c111cce0338a948e3b17ac2f48d690ad2384236ace3f08710db647f88f286670ccc198836d076111b629c81c58482258a089c05d038a044c313846d081220ec36a82430bba144438e87ef0f861fc469887ae8e3b1f3c78e8833105634c43de46d582261c7423986d50f9d1c76089805d038a11b4202817308123c045b88ae71e0214d438e8f270872027c01083771e311c765fc8067005203bc55146d590763b343c488ff0e6620e2236c113038a017436a8e1f0fe622cc38e8ab108da389a459c1c502261b540b9862713211b560e281130c4e176c288853510761b5423983af0f161e2439d88ff1c8628bc399c2611c811b5602e85db10e60fdc38c82c516e210e404f802106ee21e20b9cc43104d044e0e2811302e620ec70688270daa207439987ce8dab017420288270daa11cc1d7878b0f121e3c397873b0e4e22ca4d3cacf07f922ce7068dfb103a1f3c6bb8aa1105e1fcc64d8d770d7a334c3f182cf1166135c0d2886a8dab01742028f0108c2269c6e482ed0da9269e40e87cf104e35dc41782810f7d1b562048405002638fc1fe8067005203bc12c8a970daa05545bf482d88620e8c23083b482e70714089805d02e625c4239849700ce0fec176882d103a20ec70683af0f161cec6ba8826905b20ec0ab83af0f161c0c33c86b50e761fcc7068dfb103a20b418887cf03ff07fc3d2482d904e35dc27c47bf9c8e26ea3a3c819103626ec4f1860482e70714089817310761f3c40e8e0d104e1cce69987b88d470bf41fb454f8f961eac59c87cc88db1f3c14083f900aa05ec70689a682e70714089883b08da05ca124c5fd06f237220bdc217041d05ce706805d0482258c61d8dfb0d4611cc24b89c1075e1e243a1817b0ace2a042f78733105e014461183370a9e025c21b818b02fa05cc12981e282f70904450846310ee10ac0288111113a07bc124817b012d1cce70683af0f121d0c2a6882e8d470fdc1fc8719058a0c1c032802f08c221dc6e485ef087207bc1298eaa875f1ccc7538733153a3ada089c7f300ba071459b83af081210140278747092e044c351890908c630a2351c4731b12174c2738121170a20b43df87e70f5214743514b859982291e28e88268e8f3c042308dc9170a174c59e82c308720b0471f43af966e01740e28cb308e62704678846310ee10ac484889d075e074c124824302421d1c2f08511198220b43df87e70d461ea21d7c05d038a2cdc659847319e2118c48483af148d33c64508909013e10dc1618b3d0a2220ec660ca2f104e1ee4698882e945f1f2c3d58a2f0f99291e59b801500ba32cc4e08473038a118423188771b92)) (q (ReplayFast.packedGroup 6 0x144146805d07de03cc611849708e6095475e41dd80ba0fbc028828d01e6308c073802903ba14bc293852d0e3a310476181a9032d0776028828d092e017407983ef184600ac0ef82ff058a1a343f9843b16e20fcc6188e1f1072207470b81dc851b0174028828d0eb6285c0178a170a5e3aca146c3ef00a201744508c23051a00bc16c839d18de13da450c05d1142149c2c5817907de0144190802f152a0c2c2544a95851a3aec1638a7f885e0d0c52c48a180ba1d6c028483585021f4a3adcae709ef0e741d0850687df017427b8a9500a211cc3ad8029092e028407983ef0b7e2dfc63785110a5e149c29682ed058a1a3421d88a10ff229fc41a43ef87de244a5bfc4f700a22a543ad849700ba11cc0ef82ed107622866f887878f161c3c3aec8031c2e0faa3adc05d00a22b9c01784a90616399475d875d113a096443b875b1b911d7602e842b085e228416383750f0d1d6e1a1843689ef017454a84f70a4e1d7450b802f069e1a347a5855d02f2140c3ad4a178b5e3d523aec05100ba13dc29685270a5e144423988391db238bc7148e1f10b21f0c3ea8a171be113de54a805100ba189c27b8ae7092e2dfc17f82dd0eb6077a27bca9500a20174573875d00a20d3c3468f4b0aba165402e834f0d1a10ec24b84731e8a2e1417682ff10060edc1f584f70e1a1c3c46e878b0792180c77b4b8580ba368424b8473069e1d6c346837305d63ce475e4ae789520c2c4be475d952a014402e81df0eba0c2c252475d952a0144239802f092e1d746f8878911fe387c162883919421a320e8c1d503a21422559c1d703b6142254ac05d00a20e741d08507005a31ba50bce1f0f123b7c47f82cf10b21f02470c7f31c2e20743d287b911c21f8a477c7f91e7a2022462cae7086913de27b87c88ebb20d441184bf1e8d095611f875c83bb179c3be87031e060f22028c0511c960144129805d00a22acc12a8a1708720b140ee8a9484ab017429388c500a223bc12a8d131e9621b2559c05100ba22940aa81df014224be1628438914b25f449788a50a11231602888c500b9285e0f085be918b231412984350872118c50b82c5152a07840eec1dd0a1d2316548825308c610e450b82c503bd1ea6034811501e919d6162897c83032b9c12c405180ba0604028802b061a0c9e1fb83fd0812019a028c05d00a2308c0c08b850a4e0c9c18584351822077a0c0c05d00a2308c0c0805d1ae60c86184885283032acc02e8051184619d45b883f31862387c21d8a2f005e0604297852d1072207446285e68303387c0ef82ed05fe20ec3d48839103a29443f1877d0e5e04ec0c0895b064234241678dc6830308f40a781f3030130c629384e50582077a559c67500ba0144611815518223d2c5594c119822306404f8cd10ab210e2611c5f51353188c4824675895e19d238ec839103a387c12d871d118b0c843f182cf0fe51ea63d487f08ceb014402e8431086a02846898675005d1ea64008d3d106519d66128e7d058a077c4aa85270272162c767405180ba231402886750f523d2c6b98c2315ca26a2611c05d00a21ea44628b859ae619d47a58c1113532dc418582c706d211c46688ebb032d1ea602e80510cea23143d4830d07ee101461847a987de0c9c1858e59170a077a33ac435064f0c2c71f405180a2310c1938d7310a90c9e611843b00ba0144016802b188614b418185ad0b2a2b5409e8b37118a118c0a88111087237cc556885505920c9c3fc88090faa1ea44e68f3300b63a22193c675064e12fc3f68f210f851fb679989a8864f1fb43fe8e05163a0c9a33ac7f110021f3475b86750f45318659b84309887014402e8c2306122314618802d005635046b982c698630174016802b08c20bac77583091a8220b2611c051095f00b40158d41086101464628051095e3d2c21d8c231c3e30a641d88390bce1ddc46a8e011be1308e02e8c1182aa2ace624802e895f017468984af0a5a0bfc0efc50d0a0e077c2df44af9aa60144462862700ba39f421a801b184602846f98aaf005e255400a8da1095e356478349558a5e2aca028c95500ba01442968bf385fe36825c2c87707de0b1c216889d152b16fc637405180a20fbc462895508761fcc4ad88030f72207441787e3025e12fc1678e8c94ff208c25f8c3080a30174028852d152101464aa88c5002a017453f84351522174c04f8df30baa014404984af895e1fca4aac95500ba14bc54a83ef05fe2e14286814f0f690fbe2308dc910ee118c42e819307dd2a5654a805c89ef1ff4411847f09ed255602e852f118a2a54231846105d6285c4aa8b8590ee0b142168507113a16fa4aac05d0a5e1ed4163814f05da14242ca87cf1006385c700883b09ef255427b4a1790ba285a54ac52f152310c421a82c5014225f62868d010a0d231602e8527118a0c2c28685070daa36840a7839b069e16fa462c05d0a4e2a543138a91005a2b544be805d118a105479d8150952301742938a950c4e17745bf8b7b04862a54313805d16fe149c5c28b71179e0fcc5484bcf85fe0b743ad4b8580ba149c21a80a1005e053c21882c50a192dfe02e8527118a105479d8b39959e2cf259bc39b072e141a56ac509073e14324d8c9b110ee0b743d74a9580ba149c54a89b100ba149c43b87af159f0b046d04a9580ba149c4f1cbcf136339f42c48bf29323) (ReplayFast.packedGroup 6 0x10646eb4611821628fa0fdc0dd14be16d4281862b186104e60fd8138863b20c440f8569107907ee24d84990f5e13ac4be8137110222ac0eec14f1bbd04e609c81dd0522037424d83df07b210640458087110219d40e88437049e0ad20eec2911b72116c2158a590322220209cc0dd03ba117424c849b01ba04e457e860d005e19d42848249029e159c42441dd8932126c315813983f616dc44040dd8272037424a830b180104e65bf813901ba149c18e82e30f5e139459e8db91a9a0f7c352804c82730774161813901ba18443d48503128305ac3da47a98272077430880dd0537126424d829a8c2317540bc8c130b150a6e160897c83bf053c28541dd8536077c0ee89ac855b040c15641dd81ba04e42eb85d90db607720efc0dd0272077c75083d907ba00ec308887f1d291846215843b1c3e126c24c8139042a03742ea8611005e2acc12c825b1282362a0efc49b093203742eb81de83f729ac017413982720b8c09c87a907a238e416081fa8f53177c2f0861d142d07ee06e88810b6e0a5c74a85d30a0d04e606e81390a4e35243d785dd081e2cf46dc89270c1a377c729849b029e00ba09ccbd103f6375c06e849909361ea406e8139093611cc14d8881052e372c30e85d30cea2acc0e88c1117720f7a608c58b1c3e10ec6dc81bd04b620e42f687810e4e1f3c54ac9ed0f491ea629785dd0c1a00bc0a78d9483f72f4460880dd0536249c54a861d0b16006c09c81fb0a06186c2da87a9005d2a5606e8503152a30c636d802e9823037414d852f182205ac22f8a909823077414c87a981421ea25e8c29b081e26b675083d907ba10ec01d89f7107104460888cf889bb08ac3c940dd89ba187441c80dd092a300417e80dd092a137430e83411822100414d89710e3210ec4d682e31b6a2e5601d89f78d8a1f3a4d6c4011c3e26b43e746c584c20aca06ec0dd0d8a1d0620585331b311b165bf882701ba0a6c3e787411a9a085c4018dfd105e1e94082805b0dae09f413f8b950ade15c44fb86bf0d8a248c3338ac117a22c0a4fbc05b0422052461886770e1a32e401e89f69863248c3ac8ac118173c6c4c94b9580b6085c08286d704fe098442c8c710efa00f44f2870f13ef016c6058e9e8e830a6c3e7821704c2200c3f18dfd105e1ee42618d970e7223fc49187590bd6115452e8201077e114c5ca40dd85361f3c06e84dd0c3a2dfc2058e1f0e82352c4138217103a38943dc40dd85361f3c26e861d01ba27dc5bfcb7f18233d5c5e7c02f093216c427a4111822203045c2c0c307b52dfe0158f5a93ef103c70f89ad84c2209c40e882f042e35dc51289f718e103764d68f570f4a200c082822100b61b5c13d80dc935b209c26e861d1c3e3ccc1308dfb0f4a200c3f1881d105e35dc4258a25135a31c4166877d00822b2432c899302523c6a575c02f1a022baa1f4c77d11fe1c3c1f48b0289bb137436d8f57125a137443f8615166f16c444d49918586159226ec4dd093218644c886148e6b103c61d44dd89ba16f46d786148daf083c36b8cd889bb29ac0f081db0c32125426e840f0e6a2b9e6098ea08e6b103c39a85df007608542ed8c3b15ce2dec70f858b107205e41ec843b0856096412d89410bd92b9e187853f10e60f64462c429164d1cd62ed8bc507ba231450b44dd954613742058a4d0bb6162c0bc8dd689bb00a40f08d0103aa076c30c8495061e004c5518619092a0a6c41c8ae7166e162c40e84dd02f2375c16385d9085e05fc6d9825889bb2a8c70f8dfb002617740c18215024204ec6d9801b04b2013421583df0592137439a86bb0f9e09841004b378a6a0b8c3d78a9e95cf11cc6394aa5999a0962551c45d0bf6304c66748c58bb621cc1ee429b8c420a6c4628a95893224d2462c6210536336c462802e949b14cc4604a178b1605e214dc29b093230b24d0c22505e6170c4d0429b918a351c50b802f047a1884149829b03e62a9430c4a17918a351c310802f05261864239849518e6351c3a0c2db0816375a112c2f3028e089402d87411b2d2316310849b19bd22862d78ce28eb716b476b4675966e19d213ac30b04ea290a1f7c5af0ac9060602e80510302126c14c86db185a2a9c30e80a10532126c0148435118a2dc455141818302014402e862105223a54616418180a21d6c24a806d00ba0604296852f002a1264239802f052e372c30e85d30baa386c75e418180a21d6c24c805d030218740efc02f052e372a0c0c0510eb61254450806d0932017401785b7052e141c30b82c50a122acc0a7801503020fbc0ef4181830210da1f7c09f155e0a3460d83ee914301443ad849900ba00bc3c3c5b715511d6e02e80510a0600bc028805d0b6a0c845298d728a070a5c6c943ef8bae0232146c09f155e044404741df882a29320eec16b114a364c017416b8b6a0c24283416393ca05ea028c051051a03cc0ee805d07de308c0b185270a5a0d3c3c3868d0a062dc477e855c82c701441f7828d01e6077407380f1092e01740ef834f0d1a2f3c0b582c109d6139459e8c1919d608f466882b50aae058a0b5cc230a1a3684163823d05c22ad41368471082a0ad4063816b0119077e028828d092e0fbc0ee805d01e6308c23981df05da0b143468b711dfa15742ca875a83bf0a340ef81dd0f0f0d3c163871d0d191d6e41d87870c051c761b982ea83bf))) (q (q (ReplayFast.packedGroup 6 0x644043829b05ce04446eb84291b72021c17387af06462c9a088c1910536021c20684290936125406e8d99164e14dc19282450221064614d808705ce0f7c5cb840d176a10dc4408235058a037414b82d305ce1ed40e7819107be2e5c2068cc9199a030415a89fb153d0b4e06e862b010e0b9c14b87b503b6185a11ac08705360b9c73183df00762e5c206849510061e943e78a1b046a04143b7867b19710a6e1a0888101ba0a6c2db81db010e1834309859510360b6c4218dfb05a6387c214842b0876096410e825b0b920b1c3b3876d05da23fc39e85ed09f220aa40dc08705b60a6c0ed80870c261ed61ec83df081a0d865da8aa485a711742fb85fb06d606ec2c7429b91020b4c06e82970536185a1adc36106b612c218dc2ff058d0b4e44088290f6a20c4043826d05b603744218dfb0636387c14b831107be332401d80c1013e171c21b8a590ece0cdc0c581cf0e5a1d0c15a82150aa6209440d88331b76248c32e820503460b4a418c01f010e0b9400e8e4c9053037418d8297103f18ac30b47b586360a5c04380dd0c2e18ac16d82ff0a1e0b1c0eb8a7e86370c6c04385fd1b9209c413982e51c990c6e2c58a81052e0c6c043436b85ca0dac6f6843686370b6c7268ded1139021e3da831b010e05545e747b59eae021a3d4c61f16310c6e0438f57110100de28c85c70eca25443b6873d0dde0bcc53c898b06362f6c01b80610b860e0c74343e78a321f8a043c0870683037441b413985da0c5c4d3408983ea2b62043c08901ba021c22e83e708b636e422f843b02720a44547834110721ea41718eeb0f5e00bc28885410b8e04d43b38a091d010f9e06e8139010e36e422e843b07cd1ea64218e1f10990f9e3d4883907ce0b8c3d743e7843a172c3b787270eca21943b381990a221ed4765820d105e23fc2f588270fc6200c3ac814b00c20f9c67047b5843a172c3b6876f0e4e1cf43b388ff105e17ac2f38267104e1f8c401856f13fa2e4465247a9908639721d9c21d1431022606e808708ba04e41e1862b011209ec14b82990f9e08741d985cb0ece1d943b8892310ca191441c882704c233640bd802f0296080c57480ad01fa00c41bd8b568113022430c46db802a0232043c08701121ea21d9c5cb0eca219466a408781120ecc21882c3086a0a4c1ef83d9176a022c04381f11cf90ece06e83b30c56022414b8618876700b41d9808908620b0c21a813901ba311c75080bb009a100c45582971bf6210c2e3876d0e7a209c30d85951d2613e227ac9b5113236ea044c139092a126418784f5118a13d417184f50f6a22041ef849501ba0f6420c80890096022c09c8499061e126c14b86db058e0d0c434862b0042150430b813503de34040bf47b589ea2bf424a80dd05c60f7c1ec8419009622aa27ac0dd0272210c27a843b08ba397a27ac0dd027221fc4218dfb0f6a183427a82c9103e30542fd44f581ba04e443f87b5093216f44218495061e13d470f88370b8e1d9c47f883910b21b6c3e747b581ba04e44218dfb0c2e1ed41648829103f387c40f88369053185c3da8deb013e0b2406e8139108625242b388371bf6207e2e387670e5a135c40e47b59102037427a862b092a04e424c830f0db70b1c217834314b20644665802089eb04e424a8499061e03746238ea10832012c44082c7085e0d0c44e8020827304e436d85ab092a140c27a888f005d1b6e36d8139103e16d42db849506160ff417187b5068600bc03281fb124e14ac418845d1281207e09c849501ba297c22e88308db704e4414849501ba140c40f8a3f0b6a2a446dc845b08ba20dc30886db05320284315826d14b20c2c0d483fd0a1a0154071813d056a08542e58c5b0ec928fe24a850301ba223c52f802f08ba3182414c0dd147e11744144a3f827220c624a88308d4b0b0c27286a510d127166e885ca935b13840bc47ad8b6e338a09ccb7f02711846190802e8a0b0b1c21b850504ae078a09cc13901ba1eb428186110a5620c46dc845b08ba297c2da894181ba0b8c01786db0532028431581d914b2228e0d784ec9063140c21a8e531bfd18463d681390c2205e416189c50b15184609c80dd0a861eb428180dd06421ed401783430db60a6405084351cce1174315826d03ea18423d6c8811062037409c852b15fa16dc14b8dcb05360b8c1ef83d900761064045804b010e22ac31581f1026e13b43d6883683e309ac0f882b48f5b11cc3d6842f0686228c52c47ad8a222eac10e876712461d944a8891d058e10dc176850504ae078c0f8802106a61eb440188391c561ee41f582050246099478d8bd88f5b1f943ec87ad07d60814091812b14ee302a455c909049317f465f8248906304e406e854310620b0457b88809063220406e82971b960a6c09c8543029e16dc57e84730a222bdc17682c5086e027c4188cdd188e092401d825703c607bc2c78353106e08743e7881d0b8e1d9c491876512a21cb432e8c5104be20bc2dd899310063c6c1f548318b1618ac1bc826d03e63aac010429b9b72116c22e842b03222964315413982720a6c40fc5030586250214dc29b027107ee27287af1b5639f209cc1390a0607ec22e87a9886a10c40508d4083f704e406e81fb14be16d428187a91bfe10d23d4c2910272037452f85b50a0636e422d826b005e028452c843903520b146d086118c22) (ReplayFast.packedGroup 6 0xd9e1868de483570bd403a836705ea00ac0888075035639ec180c087083625c20d5c2f5022206ac203830083570bd408881ab1086171c3b28865082e09ec23e88cf00aa3b2a23ec075072e295a20bc2f5022201d40d588430b8e1db439e853b147a37ec0de8a8f0b2a0e7c41384fb119e0fdc4f4813d0106021463687b88357044403a82f5061a233c01581bd00ce0c341fb802b080e06aa17ac1bd005e3d6c17a43e785920f3a17ac3e700ea06f44c4808705ea076a1f3c075037a044401780a108720b14478806500aa021c51e89c50ede19ec777418b91ba248c7a483c8822304440c5807507ce16c452f43e787ce06f44c443e780ea062c0aa81bd12590d9e2d883670c290446088818a878f12f43ab4367869a216c71685ef1ca904460de8075022216c47ac411180ea06f4088861b0c2a00bc1a6885b087217bc7a7418b906e200c043818b0fe620e4417821d089e0edc2e587010ece23fc2f38b6f008e15bc2b88c5917ca194a1a0c21d18b10bae32989930c6a0bac19142f5805e028421a8b71145d0bae02f8bf4831720dc4178803043a062c41382eb098631620eac2f503a9052e0a5827d04190cae04f89088647196c316805f1979075623e8bbe831706f403a818b0532094c6a084388357021c257871d0c21043e41b810f1039062e03a81ab031614a44d8418b835601d430d8619010e06f419180a1086a10e4162843b0be621dc12c81990316075428885311cc21fcc41b882f1c2e20743dc821d0b8e1c0425f82d107ca2dbc0238767132618b409f811e83ab07546d043238b6a00ba0d5c0750c3616d430c81bd064600bc05084350872120416185ef0be613b40d58258864701d40de8087005e028421a843b06460c9641b881d0a3e1f8a191ce610fe63c0c40e41bd810e06040de41db8c5618620dec1bd106d075616183670682105c19541bd852e021c1918f57037a12544018a8f0b2a01d401487f310723a2c41784c3043a172c3b3876d11fe18f439e85eb0bce1164132856f13262d441e383e7154106f624a82eb00ea140c14b8029043a172c3b6873d09322a3c2ca81db03aa126c19283c70902007c13885891d6206f421d81350a822cf416488df0b8614164f487b889370a5c5478595005a01d47ab8503005237ec42184f905da233c1fb82a100ce14ec041808513d22bac3dc44998646200a24ac0750a06209a240c8771cf90f1e17e82a0864720dc1758f570646209c41783c70ece0a32217c48118b90c9641383e70a360c943dc434186ce376a192c53713c50c8e281807591023d5c03a41278a5e2282038c44f0ece1d943b7891d11ba25443938a77137e2efc5b084b1096a0dfc0384075810e049c03a805d0c42336a03ac837092a200c1918087024e0a740df8473064a0c441758341105e3a9441383c70e1a1c8c3b38b61177e12d425885cb05ea033c03a863b004e1bf400b83ac878f0edc3ac4341824e187c149826f046a17ea192c323010e11cc3f987e3104e14644308ec4864712544018837051a0bac043812719ba16dc24a847306461e1c239876512a22efc17681df0a52387c42443238ede1c9c3b289510ece237441c844f049232aa175c0870fe501c60678071004d0a3610e85ca824f021c0c08837024e20bc3e7882712ea1d9c24a84c3010e385c31e4127824e0bac146883685d714a43c3428d824e0a342888786851b021c2db8127062212540df84730b8e1d9c3b2876f0e5a237449189510e4e1fcc70b882f0f9e20743ae8b131e6e08bc2dd82ed1c9e0a340ef87b8851b04bc51c83c717f9077e29881de84931f8c189875c83f71f8c4c6881c824f12542398087024e16dc3f988370f9e25d440187670eca0edc4a888270eb21e120ebc3e7104d049e14b86170c5608d40eb812703f508d643b842b113907ee31581fb086e37ac14b889d092a021c0df8473068637240108eb10b1e029427588370f9e048410e85cb0ece1d943b7892310ca25443938201040a097401d880301961fcc4cd80f7076e2edc537887083f7125424c830f0c56021c217809f049e17f416389091489075e24a849b024e1eb400a80870826141c33a82c1086e01b41468b3d11c1049e14b881f15fa049c0bc8248824f0a5c30b85f1010e049c48481fb0a76007c44e81b505d610bc28241278ace144414b8087092a06fc239809f086e096419b82c50316075c28788370f9e171c10e87670eca1dbc46e89230e8621944a887270f0a1544401899b0fe60edc5b08b8b109e08d402f8b530c6209742638127193e047a11ac9bf0076308406541fb8a2212540438473121200847918375058e0bb441b85c70eca25443ae41118532186a087c5210f71021e5bf808681d714a43d740dd9dd203ac30d408781ba20dc043823505ce043c1ee803b02220b4c6dc81fb0ace08743d7829b89da144409088e883f7044411a808705ce0b4c14d8db908761ebc288884c821f08d4087808705ce2152087c087081a044411a82e705a6037422e81fb1b72117c52f8ee90b7a222c08786190f5e18ac29b824703e107ee04382e70a5207ea11ac0dd046a20da169c435013e332211ac23508ba387c21d82d3043a2832169c2350537117441c4235822210d404f80871c7233220c8c105044232e2088c341032210ac22d8db9010e0a6c1738111052229640d588a28223)) (q (ReplayFast.packedGroup 6 0x28f668b8d90947311045f58aaa946331b40148aea87eb0fec1fa83f6945f3acc017497d89ee25f250cc82308f2202a504c50915aa16fa20dc3fd07f20c1420d490b81e62992477c26d051e0aea0dec4bd0992205c21e83b9078606f478248858e6a202447788850e151ca6485834d092610c405f85ad15ca1ca442e8efc93fb204440187a5107211d40828441173e261a3adc2c308621a342388ca706ea1d6a4fdc479158a27b64e48ce093c70ee46bd400182520004628820101662c8a4f0c7d500ea1f1a4efc51f0b8d152e2a5842093a3006c02649c98c06073430349b58a6a3c5a4d8c5371285269e14885f4934b15f44b4c5f709ca0dcc4b449a18fc61e946fc87b892f30dd41ec49718f46203c1de8a0e928310f454a493f820a1e921c9c3d907b60dd42dc433387260cca496c56f0bcd23a610282010166069c36548e386b60f221c4c94b0b420e2427f48d78b86146c4f486011b81192600f8136841715f45de41418eca21940a382270eda1cf428d8211041a036c27f814112a21904105805b00be305c316864911ad238646e8b6c91bf06d40fc48cf96d6231e01384b4918b10f41dc88e2915714ac28648a394aa13fa44eccb109122cba445c12f1691220623a8a0e90ff0ee44f08d2e90ef051c10c805b14c22682240c281042e1202434c01b03262492430c3d908520b1a42dcc851ea5215631385de90a701541fc484d8c4e30ea419cdd705820fdc1fd849700cd20c61ee837314d120b623a8aba8fef1fdc4034397872e172a3f2c4c50c791f5e3e083c30f2e20ac03a861d0fb61f943eb8f35127e261a1fac3f501e225f2415c7e70f820f0c3cb80510fb620a61dc843d08f235c2412c8c70c051dfe5948d9f0a191d2667580c909da0dcc161877f0041126e47f88dd077232542f383c9034e02cc1b1899300321d2446e83c906c62e3424d862c8ccb3414332481f803611ba40dc2a10f3d1fde3d387f70fa51fe640384410ff51eb63d689588fef210470387b592ae1eb63c589e515e91e1e2448bbe8e6b2de403a836b8e6a0dac3f4478595f221023bac7750ff51d5614087c68e6b0dac542471d8f3627b43e246759aca01f20b1c9570502058c3c5462b8582375a309c4c70c2310042f0823d0c1f189c47c45bd86160fea282c3fb095a0fda263c505038a131a282c5050a6a14bc26385bd14e233b4534804b05be00822dec61d0c4610042de83fb07ee015403284730c1e20ec1d7878b13ca05ee6d4817b0f9d183e00d885d0c1e05e4750460f894e0e6478a45f1887633b22dec61d0a22188c17682c5058233b42f78ae1107637ec7068e0f0aa31e2c39d84f9104d131e20084c68a7711e440644af895e142e2008b088a0b100439a84c79bae2c24257c06701e20b0460043e193923a12049c40f012e024c1f080c31869079e1e1840f181225e2080c4430201050e217805f0c6a197c13e814303ce07a4629865289531fac40a843d0fed128e40583b9087a35c224dcc030aee1266263863c892b2d2c32f448184c22f0a197c52f0bb9061e20e8411081e1f8c3f982cf087a37a20c2c187030a07d409d42dd85fe0b74197447d85fa0bec238c4a300ea12a220bc37708d50e5e4e88b60801b01d4006436586d60d941e5436b87720edc3fd4367902232b440143658fd610f440a434984823202195c2610502261c0588c870f050c06116828115ea0a9e4f280b085430ef463d42358c1a183c07a41df8502269472440d181a220da0cdc13d0a1503460cd82a1107203440ef87650519077e03a883b105e11cc46a8eb90c06181c562826f0b3a167c13d865f03be01d424b8493005e08d4685830b1d760cac12c41df92a2385c401830107da131c15340d18542066c41c8075107620bc14e847308ba0874068851111d601d475c860704de342c13d8909013e09645598ad081a3087422e8075146617243b38765124623545628d0b054a242436480a5013e37ac623865d007609a40d18204819f0344067820e833720dc41c847300ea066c421875483370a842398075033620ec40e83490a22148428f87b90fc60d9424b8493060a00bc0f9814f03be1654301878b123a172c10a8229030e003c3d24365903a20bc25f87f306830d0440143498fe620bc03a883b08e6171c3b387650ede235439386030b3a2b142cf884f0e5a12fc2dd8c4f16a60b3c72243019c2e1d5a0cdc81d0336147c3f1821d00ea20ec23988eb08ba01d43038d0b04f611741b5858f035e0b6c3da419b905e01d441d845d08e60c044018497092600bc5d581bf105e12fc03a883b08ba10743b387650e5a1d0c46a8603158a342c2ce819a860312fc03a841d0b8e1d9c3b2872d0e86235430184911a1616742cf819b8ace213c26c8af30d4e1bc419e85530232066c0c642f58512018476542a188e601d441d88370f9e255c0edc78b04461da20dec7f91dee208a0d5c25b0cb904462b785710ca5021e2db86148107042c5184075810e060441b808701060bd4088807503560a44547839b086210e404f847106e63baa0d5c07501060bd40ed80751c95020e17a811100ea00ac1cb82a1022201d417a81ab072e0fdc4678055037a0d9c73180870602020c0428e530692214c21d821d105a0b244d685cb0b2a0d943b68765148e1cf443289df11be170c2828826872f0e7c1cb8a57151d) (ReplayFast.packedGroup 6 0x18fe200807505b21b04420878503ce18fa360c7ed0f2a1f1402d86c1137129ae29785db190208f416c8a6580ea189a3c2c7d50f0a216252bc4390586375a325cdeb07b10d2620783488aa310240328cb487eb0fd449942bf857e0adc0728cc4894b058c41d42d985b206021bdc30b0a0d0b6622e8c250f9e20bc4fc845d00ea20ec52b881d097e0dec32584010ba6102c4018e0114ca311c6f582c3014210c4252847105b20e7428388271c1a37f475c8d770aa10dee03a883b08ba103c1ec837b1c720b0423983fb00aa058a1bdc0751076200c700845d081e0f646f580a1178a012c1648a57103a309471c894908e2159c1bd8df11b521e2c10b872f13ca2bcc510851109ee209a52bc45d14d6103c1ec8bc50096295a535c0750f4a29ac325c45d0c9529ae41d84010f6b200c70087b494cb01346668eec94af0ba44848eb093f30604573840f15452626120832e810f186449a8087131126de30e894d133a0a441bb89b690fb3714538858919cd1f6617087d91b8913ee3e787b9105e085c3ac81471a62130c35f87391076221c27d861d13f11fae3e7883b0fd610f440847eb90221f7c43d8d2e8e1312a441c87b90fbe207410c86ff0e122374381812f11aa1aec391877d040230144fd46778bb6297c29f432b84560caa1d8c43d08f20ec2224c7eb1a2e261a07fc0ff089221f433b44dd94ae13743ca4a57846208b43d5480f8b6216cc01747f1901e1fc24ecc81108f228d24c0c3f707f603c457784a7073215721bcc40105c6375a170c4c70a6a0de42be8f3109ca0b841618a6a86f3131c3f984c706f2017452b8535038a131c1bc805d13021e9479a881093030de4482495593b2187441d480f8f463cd440745bf8f42376440643798f7a131c29a816b038a0c2c283895506f216fa3dec61d0fcd0de6532857d05c226043de83788b7f2ba42df802b14852ba658382d8902f1e641dc879c895b12b41fd42258b860ef43ed87b30f3a089440646c390120ef440b43158d861cf432086bf0e5a12f40a38d97025e37bc18a8ba0940b3cdc2bc418b85a204bc52e891b040a062c01f869f1409050e5a0814290ff10f443f4ae59696194a0cdc2ed03352b6630b80f30c292ace3e68d2f101d1b6e36d841487eb1014296830510ae0e841fa49f38c4227ca552c61914db0a5401744178bf6105c2fc4a5f94be29b254fc61d16f52a5619983f6952317dc59885f8800b00141964a8f967a0b043bf4a89880a2d9a542c61d0c3229fe30b8ee914f30e8423841d385720afc0e981f694db15f446185f7019200840db874894d7158c38f8dc902d62eb2532c5271e6215f46e484e50bfa0b0c0b58bba94c314bc0e24a5f8b0617dc44f83730415289e2058d9894330b8c59e4a058a2e194c5be8c2a930712f4260814c8737157c1cd8562928316b45364937962e255a48bc0f3005d22f62078885847e1782441c7631d0a36e4676482b847e239a411c2c3140906f641d83ed1c1a22f20b5c7f3030211a40b5861d037a10ec411883b055220ac1dc87cf1ae21e92415c7c70f3a041425a858d0e41208e3f987d9030211a40b5861d037a10ec120846d08122ad441182a91075208e0c0883b10223b343c587030fbf1f8c444881c8a7b14f43ef47d98fe60604234816b0c3a2c2c0de843b10061bd63e78811094620ea1becf2f0962026c1be86f48ccf35c43cd44a39a5e21fc0b1878b0f122c7402f870f059e000a235c7c5184e1e521d8c46b076220aa235c79f09461f221d8c2cf0f4a1f3c022810518660f3a0b7c667195905ae3f987d9030210ec0b5816f187a0dac6fc8c3d048211ac3f1418b91ba0ec40c589be88d72a2440e82cf1bd21bfc4a888031316209a0b7c16b0fe60604234843b02de27643d28a57131e1c2432186bb1aaa096c2fc85670fc6209c4428983118620720b7c7f30fb206f40c0846908760dac0b787a48317159c513818a87631cb446e8d148607220c620416f922e35c43e2416b8fe61f640de8181087614bc19785db0482208c20a8937060605ac30b85b508d20bfc2868b1502de11ac6e483b105ba2a042fc416b85320a5c0b5802e860714bc2d58a41024e30bc0798302926f06041b58e6b14321f3c4ab878f0e4e2502411c181065e09043f987d9037a10ec3f389371b52295c303878b0e06208a50cc7c71ae21e7249bc817077239aa3f3c937113624dc30c8dcb16091f663f98473030210ec3f386150c32078414c802f0b6a16c452f836b143229843ec879d08ea1e6a3ecc36b1bf23cec58f83c9059e1f6c23a87d894c30dac4824a1980de286252fcc3d1432295e1dc88109433208c482c643110b209c63e882e9047263c3d247e790761f860c082a988f220420dec1811022060423487f30c4624144ce837704de0aa4148823d104e1f8423c8b0b151a06f45448a188fc31fcc3f0806f030210ec2348623120a26741bb826f055209ec148823d104e1f9c3c58a57110a2a340de8a891045295e1dc8a5f097a13c23f3c7031e691f863d287f3030210ec2348623120a26741bb826f055209ec14888271bf22adc58587e10f16295c3f389d71076297e305881d118638323f3c6070fcd295e30388088fc31c3c3f083b90cb11f8631184bd0986341c4618b691b6e1f824dbc26d0c4626da52ac479140128fe1378c25133a188c2fa85830551))))) (q (q (q (q (ReplayFast.packedGroup 6 0x98c2a8c4e3024a1fcc2a888391c021f3c1a487b9045604bc41d880300de36a42c6825b04be18bc4088d2f19fa058c3c584c100be1ad43168b2b040918be20782d908ba2f140258eda8b1b04bc6ae858d0d6115460a181250bca189a131c3c3024a138c4018e0100a2204421e86f48287049427182630e5220742a8821504822d943f1895b0285184e1de8704828720ec6d487cf0f7204bc3098839100638044fc8811077a33f465784a509821e2c3c787910d421c3c393864505de050a2a8c2630e5220743e78125107618bc36087f30fc60b3c2a8883910fe27e4408455189c6098c394881d0c5e1fcc36087e3059e1f3c092883b1006256443d8caa84c7049441d84e3100601bc14e823f1636347c3f98e17103a098c36087e3059e20e43f98ea51956137e23f86ff11ba1c0c46a89110e4629dc24889c9118d098e11f89890f7232a42888dcf16361fcc68f881d0fc60b3c4ce894d13f2159c21d88110fbe1cc426f41258aa2049441c8989134e138c2a8812510722624394881d0f9e1ee4401807510220ef43a885670bf2096c131882f097e04bc3ab88a68ea3138c2a8898916ca1ca44ad881d0f72200c03a8811077a098c4178705897e0d5609789c284c716ac6178a4115b20a5c517418798de141a092c4e31006098c3e78d470aa208fc68f881d00ea204422084750bca0ef403783650e1a1c8c656875d085e12d4258805f074a26242ef85dd04aa1ee41aa81870a221f8c38287031682223453b8125020e136c61f868684c7154413187299e76149c547426380ea2044220881d04c6085412083c70f71098e2a880750c5e098c3f946c1882214b42f1462f881e177a131c5e50786098a2a8c0750c4218743e78551102220e42208263130e1df43c0870f0e4e138c220880308ea0ef465683eb00aa0bb41a487b9043e12d425880f7074a18bc00a8cbb05ce0f1c40e462f811e162e01d86c486ab0bb4164831319761f8a131c4e3102220e4220880308ea0ef43f983650e1a1c8c656875d085e334c25a84b100aa017c17680f7074a098c4e682c904922ab465d42638dfe1c0c36f877d0842108c64a835504c5154603a88110c3a20e422084e3100611d431087cf077a104420787e30fe60d943868723195a09242178cd31682017c4e686ff0e061b7c3be8423192a098e04d8263171d0d963f988111072110446e849b06c9138e1fa855100ea204427185270a5e20743dc858b107218bc31087cf043e11041e3c12f078d18be1fa87e70aa1162e1fa87bd0aa1138e1fa85510812138c30e85da89c710242ed81c510720fd42a88075102218843e782170882098438487b9025e138c40e43f58a5a0fd22a8c62f14c21ee4204823f1a92256c00a88e710721b0413a881108821ca213ac409047e17846a488e70aa20c2c13a8e6910c23aec0bc885b0b151ca620485e11a922074097821910721ca4102803b14d236d404b8373018611ba394c6b70d6a22343be8bc70bce20bc2b3830b13011c264a382008d8320ec3f187f300a21c24408462f8f9e102418583f707f611cc02a84a48c2702c41308ac88a4710ec5cd44e386161dfa1e3ca07130d0ec607988a4824f10f416785230ea103ee3f9883b024e1e9427180450a2214bc29c8535104e01743f1881d097a2044167843d07720ec43178567133a03ec41c412788da1fcc0938811077210f42048113103a1f7c37f8a61078e209a093c409022601742a881850e52049c01744e389c61fcc41d87a50c2632a441c8ea50d821f8c07d8051102103ee23c8f350dfe237438188d50e461df425a8c9501f609944f646c189c62a32309c7f30f4a20ec3e78c79030220e440882e1151a0ec2271c83b048208f43d287cf0496184c3f9818110522042125c7b5107506c603a883b0bc20b6403a85df0c4e2ad402e89ad07b20f743b5882f1c1a00ec02e8db9135a144441384c309c61b0439e81210e3e06dc0d8878d04963ae4302847304f60964761804d085a01fc16388af05da22dc3d846c180ea38344d6851100ba138c39e878d1d721814239827b04d6013427681b51d8601fc4578e0089c701d4706805d13760bb451a847308fe30042714569830a14fa0f7cdb907b20f6c6f582e50b71061609d818105b2162c2b485110a7205e403a82d91c3e07bc31f880319da10ec2f3877d0eee1cec46a883b105e209c54e8185137518fe6fd883b1c1a1f8c33288268ad30b6409d80750c7e08f40c086110c4e23042b4463f85b2060409d80750c221784205856980ea0b644018e1f107220ec706847f04961f8c3df878b08761c3c2b4840f07b20b2440e8d83104d15a63d28dfd16050fa66d48ead12bd092e23f8eb883df0b6441c418588e60bb4600413b830229ac297840b0692004c09d823d030a04f416c883900ea20ec0f7821b0f4907be20087a500ea07bc108805b100507be35f89e511fe1e2c56281e7905e38040e8c6510c0504ee0c0834914d6102c200852f05b2079c00981d1030604ec00d80750fee14242868595058201341ef843b1076387c6d482a283a307bc0e881f883df01d40f78a0883cf29ac0c08349027a01d416c84010fee3c3431f81e70faa1f343ca87c508fe016c1f482110ca227943c5849083cf100416c807503ce1afc4f288ff0f1609843c285e912ae0a0412585691c09079e108891503cd) (ReplayFast.packedGroup 6 0x200c70082f3146a306427681210e3e22dc2af85c30b2a228a049cdb5190501460f485d5000a079c00a8d4700a22e5404941e9800a1f8c011882703d201d46a3805110221f3c362898700761df46da822b8e1e081e6db880283d3079c3dc840f107607a421d832b110a1f3a0f4c40f07b1062e01188270f72051c002851d0fc6207409187cf062a062c66a80511b51079e2078c3b081e0f646a6881d0046209c25e83dd007610ec0f48839098e3a8440181e7102107c603a881083d3048c4fb41e78c46187441d8da919f905f641c81230f9e103c0be8ced07ba10ec2c5417d903a142c03287630b2a203c3e7840f0046209c41d86271a6630ec3dc4123903a103c00287e30046209c11f8d47107607a441c88bd0a7e048c025810d07b6025c21d845f019205f44088ec308f209ec303878b0f121c3c47f8db714a2200c41781e71b6907a611f840f11cd048e6a3883b000a008c09188390ad2387c7068811028b110452a4123804600142078d47024605140ad83d903cf1d8c57782c107ed056e237836906ee15744b08980828b008c002840f1a8e048c41c883b104e207425e87e30a2a08fc207834f028a1c641ed83d9086e270428582df0b72094c03f81f0828b220c2ca834f087636e457085671402179c239877d0daa1cec1f041239076209c40e84bd0fc614544018e010c7e19944bf8595077a20443b18e851da10016002815b1022008c02e823f0e9e20744138411024605140cfc4bd0432145c4454123800a08fc011815b102201743a7881d00ea20ec188882700de048c0a2cf4d0f71048e3c487390d7e1a7c0a382190a2e048c0a2838918d62f820adc005047e0a7420883110046209c0378a4f1076067c4d085010bc62adc10c881d0a22200c25e812f077a171431e83550d7636f40ad419f800a067c487881c833f00143118839088208fc208806f0046209c527883b053a12f47a687b90432145c097870904ca099c0ad872d11fe248c31e83c518d20004572415b8a2e051c0ad4123828e086428b8be2800b3d34002405180ea11044084005800a014403a881108821ee4091881d000a1f3c0c5c21f078d048e3e7818b04fa09fc002805100ea20443dc821f0992098422082b3130e1c243be8777024204ac0918bd30d6a1b7c3f983b9123600fc10386350d06197c19c80d8831700143dc8023104e051c3e785e504c2335435f88ff12463574090812f103a2f4c752898680a31ee40118827028e1f3c10f8005107636a4005c2a719a9001641c80050c3a20ec011800b102211e4028880308da1ee43e7822b022720ec4138da91d9a02564f388868017104404a805c800b20e4028880308da1ee43e7822b0822008c413806f0bbe176c5bd8511103a051c25e812f033e27e41648811000a13ec1dc87f3169236d439c8081127a0bb44bb4005828e044c0cf82c9107204bc25e822b0622151409287f305a2002c052891b008e2b4c42e86b7116e37242fb864105da0dbc0028dee8017194c2bc864d1162002c49c41138456297435981e880a320e43e784110622008c413806f07c601443f98e1700ba20440898df91342085c0a381431076176c54f8511103a13ec2a2819f087a0b440c586b70d722234320864313ea07a45024143922a1afc31e8759097a20bc52f881c8227008c02883e31c2e1f3c413861d107638045c48da91d9a085c7a0405187c6014440e84110622008c413806f022637e44d08ae70a2e20441de84fb024b04941388875167504962fd846715a5044e011882707c6014440e84bd0822187441d8da919fa204404acea10c5e0b946e440518f9e1044011882702262a7c3dc8da9107638040a38e970c0d008e0a1812500a20254313829d047e008a04ac0510786050c31186c10aa22072028c4e3024a380402888dd0e461bfc38181431076200c03787f31c2e025441c862304c502564a88b810efa235453b844f127627244888987096a036c01340518286014414e823f0c460924011c40f1a9220741a4875f12b61f8c00a8125107620e43dc85e109c6380440184ef03ce169404a87250e461c8426d872f11fe23540118025178e31a460284550c9e26e204acd49103a138c0928e011076200c277806f167e12d42c680f70129136e09787250e461c84397870f11fe235426d8c69180a11544e485c309820c8c4c945a5907210ec220881107b21d6c50b40959a92207409784e3024a38044018097012a00ec02a83ed0b86236c26d41e7881e352440e83490f7204bc3af895b0fc6005441c81251076138c700880309de01bc166858d0b4a1c8c3c486f501ee034c04b8095043200ec02a806d01e208141b381550d6a1df40f345a580de13bc2718803024a20ec1a487b9081e35243af895b103a1f8c166858d002a0f0c39688ff12462f1c6028455132621bc3a586890e0a1bd439088d5137227242d2821905de000478d470580de03dc0838095019a01b237ac2c91baa12d2251c02309451636386870f0e5a23fc392878b14ee2f1c60289b91392264c1c2874b094700942d2424982860144311883909c6200c3f98cab0492207416782550fc509260a186231d4a1fcc27181251c0220e4401890f0a4e25bc38687230491014609284e30b1a207436080511076200c40884890fe61f3c21e84a280a3049402846c186921a862938a188b1b)) (q (ReplayFast.packedGroup 6 0x10343f980950eca254405b805f07c6385c217807100aa1dbc393886511aa1d9c49188dd00a20c4414e806f1076380407d8f37028610f42268811015208ec007817902fa29bc07b8107011a1a1c344803b06461b8c1e68c5105a905f60138b7482f30a1c5638608815310ec13780050f7205e401d80a90bfa159c76d8909109105e65af820482872efc25a84b1020e0dfc34386e905f103ee1f180950eca009420687f312a2385c21780710ede1c9c432876711ba0c4414e806f03aa0f8c700883b1e6e2884143865b004e1be45db8cfa816f0f8c5c08367014f01d441d4095800a025441b4051804a1034002883707c6014403a83650ece0252028c025081a20e41f187f3000a20dc14e883b1c02014404ac5cb00e3001410e883680a31d9403888d51391009600283e3082602541f180251c0220ec1e18005106e0a7410e80510ece1d943b7892311aa21944a8872705ea029a054c10d19e5029e002883700de27240548e2b040a068c05b82690d921b3432d868f014d02de05780b7096902a64e48b9d015202d405684b481530124334866d0cb61a2c053c107125102561f180251c0220ec3f18005106e0a7403780510ece1d943b7891d124623543938a770922272459f8385043a09945668ada804b1f8c00283e300ea20441de8475004a20e422080510ece1d943b7891d11fe1c4c4a88727155617ac2118367096a069c053867f17b101461468836804b01d400288370c3e1ea4417821d0b9620441de87670c7a12fc43e881c80471f8c6fe8005106e209c28c83e30b8e1d944a88db7102201d441d8e010a32262c1f885c305e2171c3b6873d112a13f2002c06f0046209c00287e300a21fcc02e881107720254204880305e632dc21e84750e1a1c3c4eb88dd0e4a20744e680fb047e0d9425886230632009429a89b51666307a012c7b9104e147414e87f30fc60174408843d05e632dc38688dd139a0b2c38787250e221cf438984750e560ee45f784210fca02a4019862d0c6a1a1c379802502860cfc06b80d50a8a1cdc0de81238b2a27ca012c0250752041c25940fb80a21fcc00287e3012a1024401802300ba204421e882705e632dc38688dd139a0b2c23a89d7103a1c3c3c587250e261cac3e780fb1076048c79d851d0f721fcc4018811087a0bcc65b870d11ba273416584750e1e1c94388873d0e5612c479783a902871c4c1dc8bef08421f940198635168a1bcc32f84ff0b360cfa091c61d06c903ee23a843d07722fbc2108cd3153a00cc1be409582fa20ec07d802300a2017440887f3000a1f8c41381430c4636a409180951005050e0be883b01f601443f9802300ba20441dc882702f2178c10a8241047e1ee43e78147028505e628880fb00a21fcc011805d10220ee400288270bbe30ec0bc417d81f601443f9802300ba20441dc8005104e18742ed85df187614440bcc23f0cee13ea07dc02300a2017440880050fc6209c0be870d040e03ec4b181c5047e05e20bec8dd0046014402e88110fe620e4223815b8772056a07dc051000a1f8c07d88030046209c02e88111b6e0d9438640fb80a21fcc00287e30046209c02e88111072111c1dc80fb0a6a3c2440e40fb81f62fec0bcc023000a1f8c02887f300ba204441c87cf0f72044e10f8447077209844c384490e121df4023803f0e06349c5af40fb8226008c028805d10221fcc41c80050fc6209c0bc80fb100505e641d844705e612243c3872b09361c3207dc23f0046014402e88110fe620e422383b9000a209c07d87b9002a051c10c8e1b00aa084435f88dd02b7126c1e540959076204407d84790f72181c10c80948247122479f8cae82271f3c41d802300a2017440887f31072111c1dc8827130e1df44f281a080a300140118827081e014409187cf042e044c4088075012620ec6d4815b02f221cc40e8569097a079442e872f016220e20adc40f0046209c09187cf0226204403a8da91076085c0ad88390c4e002c2f1814704821ee20adc40f02262044049807500a2008c16c845d10ba208a089c11302461f3c10b8051081e00143f18023104e05f46db88030a16258c0e288f901021ee40ad8a69028e20e421d818b18ed05f6386870f11fe1e2c697883b0bb6187446688388227048c3e780510592103c00287e30046209c2888113107606c429a8c3b103a187441c8261088228942f5882f0efa05f411541b180a2001401182e30a7d062e41387e313ca1c3c1088db700aa142c40141138246014401187cf050217fc10b88270316200c1de8489195e044c3c487b90a6a2c3c40e418b8bfe142c02a84790949048e02882e30245024e025845f07b501462078051107220ac207805110723a8440881e70f72086401180930bbe056e30e883b08f2044a049c0511072079c20780050046056c35f89230125056e3e787b9104e051c66a8da90c3a21f445a409380a220e40f387b90432103c3b583dd00760814090812f103a21f448485d509d101462078b47081e0f7402881e70f7208640118827028e001428e840f0126351c2ef87cf0102098410186b70d621cf44328cd504f6185c2ca84ff05da37f44bb88028127014441d848116361f3a028c1e70316179400280150046209c28e840f0fc607a42ea8051012600ec025883b049233b40ad81b113b1056e60c8d2302b5092641387b9028e) (ReplayFast.packedGroup 6 0x1ee440e88110f9e08dc0828007097e049c55584410fe61df43c086790e4e01ec25a805508e601c445788028087023417b87e31c1a20ec41c80751022110441788270986001409187cf020a088410f8803065a055c003853f06f21fcc1b383b9008615bc2b8854901fe196431c871b01b10d9e22089e30fe50cb604687cf044220bc28887b90a6a387c1b3881c82473834091883a85ef14442ca852d0a6614e47068dfb1072387c40e8005105e20ec3dc88270022166c2cc80751022051c4f98441011a0c443e785e7020a1df43c0872f0e1e1cec39384d7054224f4164880305da0bdc202832d0dda0e9431d847b096d116670f882f10722614684444b87321592224c52709c9111e392877d0f1617ac2f381a7039e11e44f643918a361d64514424b872227940c0807510761f3c130808d02f636a412588ad169a255a20ac95b0c7d0e4603a883b0f9e023411683359b5202c2198c47508fe2782112c2e70a66102c19a833107220892179c2f31605104e2208d78874f11dc21f83a709610f3618283cc87c3007c2c38d66879b14a46d043c7928a101c1828baf0a5201941fb83a119390f1618583f6852f185430b8297160d0ede4088f350119060e09a818286df1ccc1b7878886db0a041b68858875b06bc12c437f887623621bec77d0f162b14328436f8e5a23fc26b85e7059217c21b3c261020a212c42c877d0f061ad456486451b6204a4158862d0d55056e223815a86cb0a14561435d89fa072c27c41e78b46079a19cc6d90bd50c8e5e08766862b112c56542f5921a3552178c3bd08822ae41f540d98d0a0362165c3fb07ee01944be40e981d2028a01cc8d50c0e272432d80d700710ace4a585a1191d0a9e295800c853f171c4808458853308746354283891a0a143034263808a112212ac405060a2a54008823d190109261de88808457102c590422586e2250a10fc475141636da0e2c129038a300a103c8d5092107f628f89df11322bca0fbcc671a8621c20f3c2830c09034e24280d30969073e2428d0e82b723740ad41c58b860f120dec3ff1b3103fe33a83ca8017085c0054043808603fa06ec0ed01b9062e2b4800c82a716ac2ae41078b92146c3dc40b988f610f4796404f8ace15f405480b9009e0234254836b1072179c3f9877d0e06263a027c57d1072013c2b3857d015202e42548535038a179c3be87030fe61e944088045192502e60278535017207141bc40b9809e3534054857d02be15f4054804f047a26d441c8b0b0ace2044555877d0e1e02e440486c30e1502e602780b9104e1f8c6968802817314d4513408d800a1e92027c57d1072041c2be804f0152159c41d808d0172181c3c488ff1556204205cc0a918322c2c200876b09c22862046c4a90f72179c3be877713ca23543038219110e14ea027c153020e15f40548581183215fc2b3827b031606c404681e708d212a413681bd167a0b0c160804f107602e40e782b50196175c5fc83fb161620e412b8a030ac902e61da84a90ace03dc05c810914b206542ab802f074611cc5cf8e50839f16042bf826d05762cf40fb8c57039e26420f3c08d036209ec0a981070152160460c857f09c209b40de8ec30172042452c81950ab200bc16383071c25074e2df87ee837b07dc62b81cf005a00a42b284a700ce3c9c709408d84f6054c2c08c190afe0434046823f04da0ad40e981f7039e174c12c85b9146d02360a9823f183204340d88015031609ec2be80a90b0215fc4b1846904da023415a8aaf03ee073c52c418b8e82041c054857d0ace20e43dc8827000a20440a382191c262aac200877d0316375a0a9c57d020e36a441c87cf1076209c00287b909ba051c0054113906a2102083c1530afa02a408381e7037a0794299800518ea20e43f987d70f721f3c0898810837b02a42c0857f0afa06f40f4c00502bd079e0a985e10bb618840f1c005048505f658383f682a7041c0d88a4702fa102441387f302a6174c0f1874703c62c1c0f2857d015212a460c8567111e0a6404e8b3d058216542ab82c907fa20e412c805504b617b43be87030cf21cec1e48ef10b8627a20f1c5b3167a0b0c646415382fa07942c081fd1ade054c53382970b6606540f141e58c4235b40ea8d6f160905f60d8810702f906f63108d6d03ee06f20eac6211ada185430c85b114d906f63108c2d13e609b45ae8a78836314cc459417d800a10520afc9fd0f9d041e3a08c19020e1004171876a820f15f460c80a9020e18840af840f009600540be80970baa28620bec57d183202a4083862102be103c0258b8482bf200c639815f03621f020afc225037a05f423a87b3101a057c3ce41bd853e1f4a0d8c7cb0f2a21dc3d5417d8fb61e5c3e084411101041e60c8a4d020e05f430b85b10aaa0c3c593417d913616c430a8399073a2c9a046c0cb1be602320a1c48905021f12083c40111f213843b540fb96ca095431340b785922fc2056c3b712ca172a054c0ad01520602056c837015a306410e809f0ace244c21d8a0c8153306404f8581015102b62be8838815336e4489409586ee0ae415b80c3036a0082038c3e308ea07c470040518a421b72012c3e3004a103470b87f306220a7403780950ece1d943b788dd12a21c9c217805100ea204423a843d139632dc4df84b506ba0dfc1d680ad020e1a4437e4051804a))) (q (q (ReplayFast.packedGroup 6 0x9b415b862500ea102c2e9818503b109b607b821504da08f420585d903b336840ec426d84da02a43be8781123a1c9c2e58219096909b641e8e0713a5065e14780a1011610d422d8a591cce06a403a845d08720b0c13580f511de0ad404282a714ad0216042808107b9022e075828f0142039c0cb868d1bd60d0c1ef83d901de09b452c801b0352013404582b4832f01d407580e7051e0284014800d08ba36e422f845b04d629640d488ef056a0a9c0cb8151047a1892153c5d70c4909162b588e8832f039c15a8075092e00a40cb86251d8628220cbc075032e08fc11e83a503b31054401419780ea1892075c28f01420d3c3468d9d1b72064c52c40a995e2179a006c00d015203964368a8b13e1003617180e5001a028407580ef1ccd03ae3d782a701d503be0148db9032e1a341ef8c4106860cb2072c0a1005203946dc8e670d1a0b8c1ef8343069e00840cb80c51881039617180a101ca1ebc29a80eb83b213b40dd83ac81cb01d441d80a104f603cc1478a7b086a1ebc21d845d0a4e388477388391c061ddc73b400d814203cc73382e30f5e003407980a11cce091417187af054e0f74147843501de03941be80eb1c160f440758418848b028414780f3086a399c1e983d70f5e003429484fb054e00541228ebe89f7028421a845f009910be10e8a7485df15c42b78992843320146fb847500ea204a104c21d04321eea08dc3c30816103c3cb844102361c3438788ff0e4a1e2c2f5841313f5046e22084fb077a0bbc656842f02361e243c788ff0e4e11542098b4116c5046e02f893b139212cc104865f0d6a19b431a811b04020814133804889671c9425944c5824e0ef45c484fb098a12f458e86350922272432f44fb877a33f431e865905121c343918789054212ca274c6370d090ab612f82ac88b311643ff44e38902201a270c7ff101a1e8402d889c86630cc43e242f38f161cec38782f313321e7a26ec78b0e1e209c179808c86571ec43e2832b100d136e09788b6896f17742ef84050a7d03a607483fa8967272453b88ce895b0ee421e8700859714c41828407059512a62208aab0bd6108421181a706b202ac66b44a58a2213944214127971a017c09344958302050a178ca9712ce157a091c0050a5e16ac0888509094a04f428382ed00ea048c1788807105a2052178c1230a5e16ac483850705da142409e84a500ea0bc43e387fb0eea041455d849508e609ec55342f1824614bc2d589070a12129409e850705da0bc441687c485e3048c29784a50882092440141238a5e16ac483850705da129408880750f2a1e6c3ce87a708ea0bc2088c5070222048a252c5ab06f5126e5838de088af115c5884495842e1b5a246c61d024911b623c8eb888d3027c48943679b720d9a22cc4bd0ff90ec627b83b0888f08f455a421b8432086c3c94417945a179a1f8c40b15250e9616d804d07b90df618588f086db0f0c0c043678d1a11c4218435589ca1ebc2c843398afa230c3a485f686530ca42fb432d818a00820a1c6030c0a050c3aa4301800a090c57642f78586158a12ac9cd059212c47878bbe84970f6c1ec804b10ba252211bc401095a3002116c2431a3d089623c8b2c802329343a78627047a0044112421f805a00a423885028247294c1d8886282230e745294043808620ec2ca8111107201d44088441011a086c4f987cf04c204144c383390f0209ec3938c548223218c13d807502460362021ce0d011a044441c82d91022010c401805b09120ef41f687150d8e1eb43e78adf04f6308a021c0431c1a16541bd419b8c46090a088c1110fe60234022882f030220441dc8a3d1926151c5f441278dfe25446584111811a17fc0218e0d0222200c7008127105d05765e387b8824f16541be821b00b62794387821103360fc2088c5ff0086383408887cf0bca20bc2ce859f011a001447e84010c2208543dc825506fa1f8c35a89e51582318c328865b0f0223fc39388f30c022cfc4c982651921044614e85e5000a0444200824b02bd0446046822d04c20a74417859f0bfe3834277812702ae36a418084810162002c40180410d6a327c0a6836d0d3a0442093c29d0086078c2f04043824e38340ae8043043e1f3c293881d0a5e144441787b9097e0d542b3899c843f049c706852f0f72023411b852d0fc6001c14e821f00860b644088479020a37c43c5878f0f5a19e4393880300fa148c25a415d80860b6409388111c1a149c40e852f0a22170c1dc83bd0fe605743db8801080208c43e78ab3042e04bc74c42318802395c185850482bb049c02182d910220ee43f983bd0b86383429687e30a4e207429785110b3e167404687b91006001c200812f04622d2434f86bf02ba318c09f8494843f010c17b8623043d0bde0938e0d0a4e010c16c821f133a09bc15fca81082d087e0938e0d0a4e14b43f985ff00860b643f5412790761654021812710c609ec096c2d901b1049e02185951076048e30e829681ff10f43ef40d9811a204440189dd054101ee5388ceb036a0afa021c07b014e20bc021852f0f7220e4293881d0a222f1c397837c80f720bc41c859500f627cc02185270a5e0bdc288881d097e20ec2cf859d011a1f8c3dc8811103a387c2208aab08f2111c22c87810e5e04b439389af039e0404438407b905e010c2938e1f0a5e0bdc04688390fc6) (ReplayFast.packedGroup 6 0x250c16e831b071e0dc2071c52901c510460ca802e880b247406984b2875b187c43e43878ece1c4c47f84411556152c191436d85c622420cdc75f033608aa190c2e306410d6619d8420867f088c14088eb091e255a18cc5b3160d0c4e23a84b485ab242402583dc84c70cec222842081a71dbc393876511aa034a12ac4531259079645d8abe8257303424040318062083a06bc12f156102ae178855d11be062200cc12b01ae006403a8811077202ac5fd81e50f4a241479a41b18ce211dc23d81a7909e018c5fa412b800a117a07fc12b0ff9035e00283c301ae01c422d40d7803202ac31087e68157006400283c300ea20443e782630f4901765df86e1139500661e181b100ba113c1dc80d70032149c68c4019889e20ec06b878911fe179c23c83b90e2610841ac85eb034e108c055878f0e4e1e2c39d805d099203fc00c86e705aa0c4c6ad882709520c644dd40ff81ae1e2c38183b9139d035e41d84790772017422780ff01ae0f24164883b0c06165475c804f09ca13b42af85350e3d035e02e80ff0772113c06b85671456112206bc83b08f2272430186070772113c5558a390eee0e1c36f842301ae213c34083cb006700cc42340ff907611e41dc844f0dfe1c0c36f877d0bce17ac0d38423015610841ac86070c06272406b838710e1017602e836d102203fc41d84790772113c12a878b0f121c0c47f87130bce02a42f5842108460d642a280ab034e0eb466b4255907611e41dc844f0c06165412a86ff0e061b7c3be84210bce346c0544255907611e430185950772113c12a833f0e361df4690433f889e20ec23c860304aa151456289c9077210143ee88191a4e354442786f10e2e0cfc2108a390d2615dc3c081a70bd510161dc83ad911214f212ac5971112369207fc36d10220174277883b08f20ee422782550436151407f86ff158a361a12ac78b0e0603fa10dc04313fe02a20d8c181102106be03480f480bb06bc12a83c300ba20440d880050772113c3d2821b008a13c44628a3d09a2207212ac52d17e606be0d7846910760f0c0c0881108f214e47a684050c06165455441af88d220ec1e18181102211e41dc83ad0a72113c0d7829d1006191c26284df0f4a20642088429099e1c8c12a41af88d23d340d744698786060440884690f161c0c79a8f4d0f4911a641d83c30302204423c85391d9a08f44f7440587861bea0d7c83b089e06ba1d6cf110bca20ec22783ad0c4e2a240d7c07108d6261c63c8777035e1e6a1d6cf11075a101422fc0710786116e2f28ebc88671e5c3cc879f102e10f4784411581820452214c70d0e1e23743c588250795105614189c9109d0e061c0885e875b111c0d84343909e01544d1886e866323ec47c823d0a7d06ce0d982b885df0c246f142a98d4e213a14ac03f008e21aa0e7c65b05dd05060438b0a81070a5404140398a3605042e640239b9a20dc6e687a90686008c1d6826f082a171c3b288d50ede1c9c01c843b14e206643f187a5104e0aa440883311682073c24581010b4621c201cc343075a09bc2e3876f0e4e1d9446a87670e5a10543d48dcd1a163b6c5d68567014a20443f18827055220745a0894b09ea22c4164812902620f7c4c98653007618b45a58038882b11742348eda87a70b344c943ad8f5220ea011c32d0046200a1bec2e90cb90d0e6e68511057e0c92198c83710222a6441d432d96321ea42018183065a29c422e85f303262b84162834b03b20fda196cb1903061ea46e68d0a860f0c1c543431d94960c1424b897c857f15f417184e4856f195c35742b5983a11c2153c2bf0bf10a8e1b4855c835f23544ac4029805a00a423840dd835e01d452c80dd01450a3e30f8291185d09b623984331615086602d89e50e1e2bd465887c68217042c19f420b832629c20eccc41094d06a624e8ae2832f007c40f41838bde3a0c42e407180e2200a0aac02d02a22b52095c81b1015044e3dc8517104d042e378884e81df0b8c1ee40eb836a060a071c2e71679034630f88c90bf21194476409185ce26c4105408f85ca2f2a045c12b04ca29ca006c0eb014200342f2845d05b2034421a400d81d6022c00680a1005201d4071810b02aa11cc07380f101de065c3c488ff0c9610ec05487f702260b6c1eb808f0122090400a40ef81d60284014815500ea038c08584731076022c006840f0fee03bc346843b01521ddc46a8df081df03ac21482c307be274407741558052028407580e3021601d441d808b001a10d421c843b08be0b0c0aa811315e206a4207811501ea09ec02182a2835301d4054877711aa20ec1ee803b032e0cc44ac84e2832f01d477041139076381c3fb81130fa620843038217081e1e2c1ee86b5007608144268d2882ab01a4207808510a9042e4e0892f1801038e075808b001a028401480e3138210d4497843b00ea23c402a8065021627143b3876511fe219405481131d95042e41e87d11cde2922075c155069e1a346dc819315c206ec62040e380ea003404580e31c62028406680eb08e6381c21a843b0ef202a2075c0e302162bc4075410b82261f4c42081db0c0d03ae0718e3111d603ac71187d481d738c43018ec10b961d9c47f865081c720fc10c883d063a39bc70e895e811700340508075051e03ac04584351cce24bc21d845d08b609ac52c81a9032e042c0718a5707fa)) (q (ReplayFast.packedGroup 6 0x25e16f87f50041021620580e5003e01c4034801d0b2a094c21d83d108de065c43c83451c6e0b1c1cf830f0b5620ec04280f71262180a036c04f000a0132032c5f3153629c2027c253003a007c02780c5018e012c060825913e217f403481950ab601b416d82e307aa0192049c9150422253c3e2406580ca021603885951076128407a802f0b5a180c270880305e61f8a036c253003a007c163876b073e102c187802f0b560bea027c253003a013c161855b19a20f7a027c01d003e158c1b0824d009e102c207806d091a054c40785b1061e0b1c1e880cb0212057a036c01f04a60074027840f00d2158c1b08811049a38dc2ca883b09422c2c03685fd019620e407b860305e21e3a040c11b113901b61e880c3058e03d4454404f84a600742b183611c6e006c00f85950ed60f6c07782db087629c40618071009e019441d84a101ea00bc2d68603100613743f1406582a6203c11a85df0bb614fc11e81e8809f204400f801d00aa01b4034802b01e2013c0ea81e8809f165402785e1012e00542978e9c809f20ec11f8241113a0caa00fc01d009e007c200876b05860b0411b8e3707f60fdc049817d00ca0e84253401f809e007c01085090102007416f8345058e0c1c71b8d9d009a0c2c0178065115e0c6407c4081868a3ad200fc04f0802007c3fa83d8803f094c200804f00fe09c40c9801f10da11ba03fc19304b22b8443682c501d1013e200801d04a602ac2ab869904b2013c010885d036a20e403f843b01020f7401d8bb5032e10ac45789f7010a3a6a040c40105820fdc215819680ff10041ec8a6905822ed41fd83f7010201fc18c8ef90bbd013e00d8cd1072500761488193003a100402780ab00421dac160823700962f24538876281570ddc4bc404f8aba21141a2876b00410076148824d06c2013c00e84cf03d10076148825704a60d840ca81f9005e02ac160801d10c6082c42e84a107be09b406081ae803b02ac1608291032a07e4017804f04ae094c1b0819305460f7c1ec840b081e0c3c034804d022a03d400e84a10c2e048c1848592854702ac1608291032a07e4017825704a60d840c9837705460084205840f01860c3c03480f50942185c0918efd0613174c59c40ab8522156416380ab0ec50bee25080f485e31c9c49540ab852215645938193058e0b7c01082db032a07e4017804f04ae094c1b08863024a082c250826d00d2004c07a80c107b6175c2e980ab1b42384a136c40f049507e60fc8567009e0a440c9825304da0b041ce83df0c3610ec5388c2884db0a442ac825306c20b1c16d82df04da17943b1426d9072218c2508e3c83f30a442ac804f04ae094c1b08811032a064c01d83e910c60494105857d10ba160c0fc826d094220ec178804b05f60b1c1d182db07690bee17682fb05820c2400983d9188a37c42eb878b02fe1c3c2818abf08b10fa61488567009e094c1b088390ec62bfc30d883b161a0fa2027c29104ae094c1b081951b9a27cc2508445081e01a428283d5009a007406080f5005e0d2c2ae82c70612013c3b044598ffe1ff43d8845909b51416129829103260d84222840f00d227cc2508257032a14141ef85150aba0d141a580211e2600ba28ac2530a0a0f7c148819306c21114207806913e612846e68257032a15641bb82c70042030c07a802f0612013c77e45059b9a1d8a222cdcd0ec60a8e1ec877306ee0a8a08dc05b02350da61de866107d90d860ca8193001a36e4017825718390a467a983690522094c2b282c307b2103c1b0436984a633441b4855f10ba11ba148c44505220da61bb83690ac10a46129844519a20a42222c99107bd0a46492876308de0f7a129c253088a0a44128851514f614142b282c50696300444d84a68a2b1114285c27b01b10a46148883b1b9a20e471d844510220d2c12885650ac616542b381448a1310044184505901e322a222c5051c76254c1a68db9087211147714505801a01d464589131d0a36e20c5c5350a5e062a281c113103914061d1802e89f720ec2208479043509e6568827904b107960f28cae876f0edc3f944f587b2353c1ef44ed887630942fb85fb0d3213b2278cda901b113b66d4841d01b10cee25f876f0e4e1d9c3a1874d0ca60e9c2b5833b0b5215321caca71072908be1178a5a816b2edc25a8993016a080e12f820286fb17f412d837d1b910e5e1cb8c1689c708bc6df44df94ee2edc4c944bb9a763b1a09cc10513aa12ec239813889a70ffc5d244d18b86134c4b541ab835617f2105c1250bde082a267c5fd0417082c2af44c5816a225a254c1710906213a251c4850946180a0e8c291154d05c63b3876511fe23540e8416d8616143c1bd817102d9127666e8b06891f187c66e893515490c3613d8e3b0b5a0c344a08507027a14444334481852229fc50f430384de187c1488a1f0c2e0c0c53c40dd84de1ea430f8291129a17e4538846508ce037213bc61f04ed11a61438d1c88bf3c6c34a445b88a615bc20b40f987423884253407981f2016403c42ab9236264a005c2610556002a222c3a103c2245a1cbc3bf0c790e3e369828a86e300741748d108637016432d42dd84fe213a08bc11704190ae629b8d9880c3018410780df072d059600c883881c714a417380e309d60bfc16e8165115505d615c817505750b4e2398b0b1b720b4a16ec2e70a52) (ReplayFast.packedGroup 6 0x20e403880030086204404986211076086c30187f915f61dec3c583bd17cd024e03581e8810301ac001801f12b6020403a80291021020600f806b107201c400180431076180c3c5872f0101021e5da82b480d7000c00f801d00d6204403a82d9010e189c0424087803a0034200827500ce16f2042c1e311f501ae001801f00d61ef441c8aab0efa1cbc1fa808192b620bc0ae881c80d7000c035806d89f620e2035c3f51076000c021801f12b601ac23c86030f161e4439789e50c8a20bc04687cf1b5220743dc87e31da616ec0bd8dc304420ab4166865300ae18d2035c231003900a64178803103a184c3dc401f8a5e00741a48003003e0a744d4823d120e23f43af8c811076004c01486a501120194190836680cb000c41c80710086204404088028053007400f852f047a23f4483883b000626a441c80710086180c3c488ff19020a7409d80a9102202043fc401f803e00a4032801d0a5e183a032c01d0052007c41c834900ea204401e803b013900f620084af07b900a60018029027600f2014c01f003a14bc032807104560d2400186a500d620ec014880280d70074001821f010e0b8c1d884f708e2112407682788053004c78685ff1be21e2c4f2870f012604f46ef88ab14122854176802901d62afc1f98e7d1021019600f8a6500ca00f600e8349003e000c41c881115e22aac3c087270efa01c43878811088203fc38e870f0079019600f852f003a0d2400182e308920d541bb8370803f00741a48f0d0a5e000c16c84c70086007c30e883b02861e2c4f28093027a014c0718ddf11562b5400982c11462175c4ae40538c3a20ec001804305b2050c3c5870f102203fc401803d877a0a8432c84bf0f45007e00182d9003a131c1a48f0d003e014c0438803003a17fc263852f00060b64408815709de023402d82a106d21c5433e86c70222083c5fa821114f20474066814d0d361a7431886d1007a0644145405380060b644088043107613b40a1878b0f1e1c9c38e82190119007e2398140803b1fcc00c8839003e26dc3de861d010e11cc00e816b0fb20cbc4c485fb0bee085412d856703022044001843d08d6204421e83b90cce283c4b880530f3e12fc2e28f050d7613541004053902210f41dc8a0f12e21e7c25f87070caa3c1444683e509b1007600f87f3003220e430e80870f7a26dc0018181003a0a9c13980051836090c03580530bba177c29686da803f1fcc00c88390302000c00f80851846188c1378e3b054e149c0aa401f90761fcc00c883913521f3c00180430502007c302401d8e5208b2001c01d0006013e41c803580321fca001c01d000601b441d8065133a013c01a406d8c3a0a5c59b83190c31013e239804f012e20ea027c01d0fc1000e032899d003a0604408800308760ca430e883b009e0a0406c404f887a1f0a001c099003a01944ce800302d60ca430e883b006b37c400fc181003d000e032801d0302013c001861d104e054c44f8a908007026400e818106d6204441d8035003a0604408883b009e02641b58065133a1f0c3e287cb0f56049c62480030e1a1e243c3849505da16540c340038e5a237438989cd1e6e1084164835708922d7c3e48b770852000a01ac21712ae058c49b89210f161e2408e86b50e26108c01a80d50c6a1a0c01982030135013e00e818100ca2674027861d0bf2096c0364099803a06042398b0b012f294c30e8b370c31013e277804e80db01c40028ee480cb217404b8329017e15f443a80650aae09640f08b3700da026401583a1073e0c9a04cc5570aaa00740c085c103b20262036c01d0302019442e8097065202fc43a85570a160962032c097065200740b5818100da019405d804f0c2e294c128844b113502ee2fa82511c760d2c2b2406580da21d400e8097065205ac42e80bf014e060428782c50aca06541288c2310c60192036c875003a025c194816b10ba02fc0538297193201b2053cc391bba0962036c01d012e0ca40b5857d096e01b417e82c50a7e15942ed8251081228fc121406d803a060405380bb121601b205dc4a7064d029e00e818106961594128806d947e01b204cc30b10ae29141634097803a188c30e8085830201b6408883b08f237c400fc01f0f15019641d8811009e061c17688031b4e0792027cb0b06d620ec0028df11e1a1e2c38189e50e1e074c401809307da2e2444a401f8e060eda00ec04f04a6095c0328563058600746688bb2803b013c12b80650ac60b0c1a2833701ca026427a8811003e00742ca843b08de123441d8b0b084a33bc301406584a6013c12b806519a221741bb8567003e00742ca8839087601c42378a01014d0196027806507be0f6405d8d4e80cb159c027824f003e007412982df05b60b8c160896700ca217401081b500da0f6c01d804d010a030c45e8ec301c2025c05140c39072189c03a8811013b11044fb4085809a007c00e859504a6176c61d853f0b5a16bc017800d00e20212036c04f003e00742ca8253081e01c40368085001a025e53c8d12810b20e440880a301da2aac30c877710762354301406d8026175c2e981891b4231ca032c01d0aaa013c00f801b181e027440785931b9a13c2027c01d04a6013c2ab8259037633ac43a806505be0b8c2c9406587be0f640628d4e809f094c027806d012e0f741ef8065081e0212032c0650249)))) (q (q (q (ReplayFast.packedGroup 6 0x3864098876f0e4e19ec3b28443020204e423d84fd0cbe05245a58756818b163c0108a7107b603142fe41b78212062e0c58eda822b044c08a82c31d4502f62fb85fb0376045405e8112836b0e6c087c19315c238ec0878a588367114422686ca836307d413581931de506be078855c81df03bc2ae41a1804e34ea077c0ef0041066e08485fc832f0a1c1448384831b087403d418b813e03c408d418781f204520c2c09f0225060604f811a810f08cc043417b877a200a008c537002105be29b81bc82d70c2c16340ed850e196a051c87d03e2119c23285f3005a2cd4171889b02461c7c12c8a13014603b430d41659b8a17e407f8dc882c70c2c6d0415f828e3bd200cc1c7003105762958ba282ab021443e414d822203fc01040f381f603cc0174145881a247a00ec12305fa007207ec10301fa21c20a1c5cf104d05063dc85250fc504ee61c8cc2826f023c1ff8dc907ee0c642674133811e0ffc6e483950b0a133a098c4c30b32232a096c3bd070d007e2e1801e80bb11d402e402d8b6a00b2095c1dd1bc5049e00d88be814710740514123883a0d4208ec41d0941046e21b8810822b10c44084113886a2042088c4631021043e2168810813f027c40840a181422042084c45d102103fe230881081f7125c40840f9869a2042079c493102103c61a7881081df0d1c408405d887a0172075c21d189500e6113803881d301c475e40e59c5601ea070c31d117103660fd807a81ab0ee41314079844201e2016c02d05dd02566758094818f14dc34b408f88ca023a043c21d010d030e21c88108007000c10440bf8006043a05dc0030835027600184a48133000c192409380062122046c0031c6102260018d0a810f000c3dd4085800618a2040c003048d01ee001883680eb000c312406d80061062035c0030a81019e001854280cb000c4214053897a331a027c3c1077229cc0948b4b0d5a0ac408181050cdd010e1628506807b088c28985c90ece1cb46dd84bd09b21dc4322876510ca1c4c4e38129026218f40a583c1169618c434186ad0ca607ac21f81c906ae265c0d8809b084900d630b80f3145d007e26082ea803b0b6c163401595e22aaa009c5a70c761d4a008c40d1b31003601d804b121217f41eb829b09c9002e0d982bc800b12742474003802620e4001801d002a002c00f8071006a003451a80050f7231cc413851700222072009c00b001a007400182d90a1617d2005c00b0f9d003600587cf001a05ac3f98c2502c90036005801d000600f4207840b0026010c3e7823d003e20ec032800d030a062c04482e31b720f7c0438926808700f4207800b0f9e08f43118c2500f6267201ec00b003a005400187cf047a111c52785e107e2200c288863e803f007400a80030c42120200cc2a90319002e00584c9000600640c28811002a298c00e880300e202040464019802a002c089800300860064531801d100601c43dc808d146a27a402d8075102205bc39f4019802a209a005c01d1006002c41d80751022006441c84410492023200cc01d00ea000c00a850b1509002e00e800300160a04096883880170a0414e801f0f161e243c886b513ca23fc3228019130e085c1308c8919aa357c0ce800b087622b40a481a1026604ac22f8b988033006400e801503021fbc1b581a0803f005400e800300e20eba00ec01d0006007c029883905b20054281803d13b220ea01ec01f007a014c41c804f0c3a0212029c01d103a000c00a801d1bf6013c00f811315e2014c03a8811080200f42208aab0efa1cbc26b82c9172a0f72029c003003a2bc4027803d003e00546fd883b103a044c1b7404f807a007c00e8015000a1fcc00c8839048612dc30e818110220ee400a801f003a140c01e80031bf620ec40e8479126e153a01ec01d007a10040278181000609bc31182a6807b007c00e8003007a0b6472b826f0c4617d41538a7b00cd00f641c80190fe60074029803d10220014419406780ce18ac1fd4053803a00543108c2d1a8e0cc424f806708fa0fea01ec00300d9007e00f84c7107200740018af10802010c0c28811007a08f45278145107500f600e8003003e131c41c8af10f9e085c1308c710076001401e401f8fe6000c4178015104e006441c816b03020054001801d1bf6007c2ff861d12aa30f42fd825b10220ee417a8432803f060440883b9044a20ea00ec01d003e014c002801d0302204400a8003008601ac1dc80191072269c2fa883b04f611e4305878b0f121c0c0e987590fe101ae00e87f280a701ac029801d0302204400a80030086291c41387f3105e1ee41dc88f680d7007400f4053803a0c0400fc2e1009d00760028378802b01ac2b38015003a0b8c2244015812601ac2b3800315e220e44ce85f900a60074001806b15e220e404985670bfa119c2fc899d003e100404c83dd013a14b42ea84af002a30da04ec401159e0f7204cc01d0802024c03585670bfa119400182d907ae0c2c5c383f6812701ac00e800301262bc441c8dc908ca026416f8cec8133000c035809315e220e42b3801d1b9211942fb899d00a70014029409380d6159c00f852709ce06dc09b406b803e0074350806a8103016c1b4406b8006020416c806b003e007404980050335024e408895b0051020600e80810816024c03a81ef01f6025e00d83a481270074040822b00d6) (ReplayFast.packedGroup 6 0x260c0ab8066808701845638662803b00742fe824f022500b641d87cf1b521814152819d055500760c289088003000403d401985c6288a000c0010f9d00362d5855f02a6010c162852b0275000600c808d0002007400680e30afa0b9c04e8ba9024217243b389230122014c21d82c5040a04dc01d8ba5081a078a006c02d0002006400e80e3062221f40f8808d009e10ec53884670be6066400688271006172c3b787270eca25443b3871308ea0ef40818487096220bc1ac8bde801b134c006804c809f0004173808d035500b60008019003a21f404685ef179a172c3b3876f0cf600b2020c2e7081a0b52016c0e305ce07c45cb83df081a00ec0f0802d02f61d62016c7ff03221e8200ec0010032023400e801f0b56013a00fc86914e2014a00ec7e3005a007428c8826803b00040468019005a01ac2e58767124600743b289510082200c4138a71033221f42f9843b05c6172c3b6873d105e04c43b7872703e2007c5a084b51c3203f200fc82f03e2172c3b886450ede1c9c33d876510ca1db439e8767003e1e940068db4803b00742fe406b8fc621f42f785cb0ece1d9449189510082200c17183df0076081409084eb0a2219742e5876712460f7c01d820503461dbc33d87710c8a1c9c3b288650eda1cf44138b4307be052c01d8923105e1e9449f813100d601e432d80b480d707c45a1801f0f4901060f88db7104d00b600c808d0002010400c800110fa17bc016404f80a6013c0358a1880a715f41be404f94e20b8c5ad404b9446355a020c2e30356288c051402d9212161c0f882e3005a23641ef8123009605ac036403d91d634d200fc47b098604140f4892302961d6432d83c1083e224c51d84fd07560c5c03e8041132609744cf8d5c803b096c1b6401982aa000603d8019003e00041ff801d024a04cc30686a2803b023c0d4801d03e1000640e87cf0002023400f83e3003207c40298403007a100c0928183049629c423385f3032601fc17b8307113500f604c8dfb0b921dc4322876712461cb4413882f033e16ec3ac8b490782013c094825f0c5a00f42b5899280a700640468001003e014c2a287e3013207c42ff85c90ede1c9c33d876510ca1db439e876712461cb449f87a5104e052c0f48117097a36fc08d847b06860722029c7e30032023404c81f100020564164801f0bfe17243b787270cf61db439e876707c620bc3d2805302621d6406f89d5020210ec01e85670355037e1e0847b083e224c09c88d0800320743e7801f003200042d5888f06160dec64c8067029e2c1c0be84031485000600c808d0132007c0f885ff01be100c1e2849b08e61f8c0df840300de13bc2e48767124608bc3b886450ede1c9c1e1882f168212fc000863d11162d2c027825f0675037e3f181f109de02642ff80538b921d9c491822f0ede1c9c417893f0f4a12fc0f481150c7a09f413f81bb0782196c318812918a22ff402083d2803f01ec401808d0b961d944a8801900e2007c3b3881d03e20ef41f580df00ca014c41340df903a0bb410f80df164a20ba06fc5ab198626540a8401f80f61f3c40e8019011a026400f88030b921d944a881f11bfa32da00fc019011a02640388803028a17243b787270eca25444328767124607c41de8cad01be300c081822f0c7a017c13e801f0c620e9c42741038206110c18941458b921dc4322876f0e4e1d944a888650ece0ab4401872d03e20ef465b8c0305da05146928cc2828b07c41de87e3105e2d042dd899b05d502f623383a4803320ec03d808d11d6006423c8df0809307344a888d5077a2afc06f89110cbe1bac67a84ef09e63694601839680330064084814500920ffc5e581eb07b5012600c80bd03ba01220a2c1451b920762059c38b0cc5012604685cb0eca254446a87671246006418883c31392180c73c8ec11d9212fc2ce89570f8a124431e884f0cbe0efc33586eb0c620be4628812916060124059820083bb04240ec82711b920b941694019803220ea0e4c47308f60ff417684f906ba004a08dc0b50636301a08bc43f0391045625f87650eae1d9c39685bb0ee2191443282af055a045c66a401980f602344758df108f220ec05e801900f502f604281248033042400c83df03ba093c0ec4019817a042400c8b4303b20b7c6e440198076042408a8473011a172c3b288d50ece248c5da81dd02360cdc7648c51011a172c3b288d51d8200644ab87c0803302342e5876511aa180c2ce84bf0c0e1d9c3a1872d0212147c2dd82890356006463f41c1813e07741ef83d9009601b205ec83b00f6023405e81c1021102f641d808d038202342e5876511aa021441d80bd08e637c20f7c557032a140200dc01b04e20e5200dcedb00360e520f5cbb503b907a61d4847709710796213883a83c71e94038823883c31e8c0c8880083bb0b0c08d41d9810a17ea0eac16b0616048c1cc83f6805705ac091802b0732290a0e0c0990ba21d9446a8803091237c208bc1c10eca21943b3872d06762d2c08b813f0ad60adc0f5404382a616ac02140df81be34aa0e9c4791465071e511815d05d229c470a41bd88f6213a0ddc27d05b905666fd806503e217443b687650ee21cf443289510c8a1f8c417881d104e1e940fe8bfd0ad604c46db856d100638640dd89930cae196c357827f132e0164109815903d506ee2e8876d0e7a)) (q (ReplayFast.packedGroup 6 0x1f8c02781c50b761af4167845113550176417881d00c202fc049805d0ace066a030c82f103a000411d8061021217f42b3806b05920dd40fe858f0fc607d40dc800f031205fc298813d1c1a050a035c10900022d0c1ec8067804a200a030c81d097e017403280990596017e40183230b95017623c84bf00de172451987670eca167431e88d510ca0ef41e08ac51006004c2018129169100f640e801b00ba06342a28001007a0cb402f87f2807b0634401803d0b960ef43b3876500fa23544328207122213bc0758662807f03cc030401b803600fc58080bf00020a742f28bab0ece248c40e882f0f72024c0978244803700fc05f801b0b8e1d9c491881d0f721fcc06b87a4803700fc05f8bab0eca254402587a50542200c000803f0036019c0b18022807f01b401f818d0b961dbc393876510ca23543b3892311ba1fcc03584850906248c0c6881d105e1e9425f80450c7a03ac628808480d7063440e882f0f4a05e40228bed18c627ac0b38603034616745b94069831a172c3b787270eca23543b3871300d211e421e89c901aa01aa048c18d0b961d9443288d5103a209c0758090811f2b745fc804c80f3068c0d9406d8a8a00fc3f9806900b901860c3806080d3063402fc0ad0b9501760298001022203fc42e8021032606d2029c00104de062a024c53101c100fe01f8053009204240448a811a8901260c685cb0eca23543b3831100ba34d447a8049100501761ff808f012e0312029c00104de06dc0c685cb0ede1c9c3b2895111aa1db439e876712461cb4000826f007e0c4400d8d3511ea16540e686010416133c76d8567014a014c032805d103a12f46dd82b31b7e1e941ad89bc80bb1ffc1de8e7e80a70bfc4ca401b87fe02f400d403f807e0004011805304de06342e5876f0e4e1d9443288d50132012c0c684ef0a8a1e94631830d01d6074c3318595125203dc0b64053831a172c3b288d500da0004137804b1a6a23d408e859504f621a410584cf07260f641ed8edb0156096416180c1076a0b0403480f503dd012e000826f036d00fe0c685cb0ede1c9c3b2886511aa1d9c3968099103a20bc3d287e3053216ec075803f087604245b58479109e04045a0886e807f02640448567150225cc579403380be32c2000c00100f500b646e8033171a13a2000c0010f9d004e318805c800300b404685cb0ece248c00088dd03e2028c1dc843d07920b24264804b00a62ea4090820104ba15f404e8545095a00fc3b7872701721d94432876d0e7a17fc413814b00262a8442883a70529004e0098079096a12c41c180fc80a7172c3b384ad007e1dbc393876512a22194029404b80961f3a064c47b019e12d202ec671034d012e01681f1011a172c3b388dd01460ee4000843d07920b2402584ad007e172c3b3876f0e4e1d944a888650992014e029882e80970004016857d0b56012c5d44053817210f446e8f350772126431e86310c6a0174338868300c62fd405d8032800301ec016800103e2014c1dc87f280a707c43f9808d0f9e20742e580530ecd030e14a8205099a1342029c63d124623742608053045e0a5425640bb88ee06f2056c43d014311e41dc87670eca1dbc06988dd0e2623546c3872700f210844e4848b0215004e1c68012812312f428985cb0eca23543b38d51038a331c042c97b109d01e622688e280670ee446e8032809f1cb402784bf038a2d4431e40338e260f2c0198bee80d712c40698380809f1af4050403180aa02ea016c07b010a00b401880430b2a2694288808d1076074c05a40438afa17dc46180c90abe15740d68a7c80631f3c018883b0002023402180650b921d9c3b288d50fe620744138a33097a234c49188dd0e5a071430281e717ee25ec2718f3716262ffa021c83b006200043f98595005a021440e882719d2010a018c02d010a20ec01889a50a2214ac0278595153202d2027c57d0abe157438f82c3175100c601887ce809b03c4061404390d2013c08883288063076c41d8e0f008600043f9806b0ee219143b787270eca21943b686ef0ece165440e802d09de151441d85e51b520234026813d0396143c04882ed0fc6319474880310756198c686848519a615e2026cc5f107500c62ca881d158e00c2021c0010fe600b4277854500e2200c0468975015a1d941c58865008500c646e872d0622325c4c680310b862e0c34d804c805b01ec146876511aa01e441d802d010a11b405a40798f9e20ec0168e0d00ca077a035c08d0b9500b604280791b8a00b42fc8dc906e601aa016c08500f2371421d8001121204443f987cf077202342e5876711ba0f243b886450ede1c9c3b288d5124620ec141883b105e11e41ad802c80f301e441d8001011a1fcc06c881d0b961dc4322876511aa1d9c49187cf105e15ac1b2802c81b3024c3f9808d0b9620743e7876f0cf61d9c49188dd0e5a055c41784bf01b2263416581fe80f3021441d80a301be0ee403c8dc5087602342e587010ece1d943b7871311aa1c9c69a88f50f9e18045b78047050a2dac20a863317dd037e0428079016b37140b28111121101e600080791005028e00087f280a30ee402840a18b76264a048c3050a1d01fe288893300c901f6587882680f320bc3f9881d097e023462c406b94460f82030c02f0142044a029c3b905a22f72027c85d01dd0136106863d12da) (ReplayFast.packedGroup 6 0x1c4138001000e20e441d80650b921d9446a876d0e7a1d9c43288ff180a1154009401b8ae6114c20b40178aea17a40d184d880270a6400d4007903a001c0f880230026005c04c81f115e2132c2d5807f00bd004e011800703e217243b387650ede23fc389886512a21c9c602831508822aac4c380a90ace15cc3e78c4902a6264c0e883370cfe11cc5838425100603245c9809a800f20ec003800110721f3c130833f0765001e40e8007003e004c011802d005e172c27787670eca23fc46a8865180a3a3c22a85e710de10ec56280eb09522464417827b007e16bc0ca8c4c805f00b42b38af10aea15cc02480990b921d9400e88d510ca264c56280eb035e196c2ca8483146500b614e80711006172c56b87670eca1dbc48e88ff11aa25443938a77180a3a3c30389c91326081c0cb865b07162c0a003c81d00020a7400f84ef00260f0c05f88390f72172409787670eda1d943b7872d11fe190446a8727178e30147478455038620bc4c986570ca61d2c35786e50946058432d84830c0616540d785671506001c1c2401f903a20ec00f85ca80530cd43e7401f80461d9c47f8c05062a1dbc393876510ca235422084791d1e2724437829916d6213a00bc7791555004e03d87f3103a005c011818d00ca004a00bc7f3103a0634011800f03e20004011883b0026172c05f80990a3e1d9c00f8ea511fe0b2c0548069002d007e2e58767124623fc46e8023180a007c1a04023800220e2009c5cb0ece237449188e5003e172c3b381c50025007e2e184c108ae030a00ec267098a240a00dc4bd056607da009c5c70ece23fc602872d053e2f544c98b51198d001600285c6801f172c002c15b0ecd000603d80010026187c2ff800f075a001400d8087003a1cd43dc882710060e4401c882f0b2a010a00ec0130036021c0028001001e0eb430f81f1003a1ee441387f3105e0ee41c8401b800a004c000800f04ee10ec1d685ff00361cd441388030fe601c461387a5004a007c41784c313b63c1417680b71bf9007e000861f134a010c407833902ee020a00dc0010026187c0c685cb143e0004009861f001e09dc583829303e611cc21d876f0e4e000425a80f713650016009800f003600042478473075a17fc002873519ba09dc21d81f1031a007c51780cd105e200c3f9802d0e1a1d9c1f585cd05da14446d0401f831a0004009848f08e6003c1d685ff000a1cd466e82770876187c0f8852b076213dc01780e7003e025467582bb02ea05a427588ab05920bb42e587670eca23744a883c9157a1fa200fc0010c3e25a200dc0010c3e16ac021400f8026003c04381f10046006c40e87b9105e014400f87f28047004c0078087000207c400280230052159c06887f3103a1ee4028882e805302fc01440238002123c66e861f0b5600d2007c01303e206340078065103a209c25e802319ca1fca011c013001e007e06e80008037007c009400f802620740c6800103e20014247801b00e2200c41783bd097e18f44ed83690ece0bb402d85cd0f4a144404c800f004a0cca00fc0010c3e0c0c00ecd6f1ada2c1c552401b851e0002009c0131075005e0478531060a03ec4be40138046007c00e806f0036000414e818d00661fcc2e587670eda1d943b789230e7a23544328727158a03ac05a803b087605342f78b6f16d6197c339803d0f72004c188801700e211fc03183c71762084200bcb6b096212d41c08017004d004e000801b003a008c01987f3031a172c3b3876d0e7a1d9446a8ac5003e248c3b7872710ca03ac037803b0876053405a85ef16d600f43dc865f0ce6196c0cc8b6f0fc6010423f8063042204fc0094041969e12d44c98047015e039201ec135018e0574470882703ae0eec0f2403b958a01bc000829d011200ec4848b6b014a009c02784b480770634000829d0bca09bc0448909021a027c065803b01ca01e41024033803e006c2be80530001008e00f801d003604245d3801f00360074084808911b2242420181c0803f007c3f98023105e10f41dc8479031a172c3b380d3005b12640164023803e1fcc21e854501420a3200fc0230036021c00f801d08f200cc071804105ce027451a40338036007c41787b90002007402284790fc6050450e8a35146637d43b387650b3e167414489510cbe00f44018033077a126431a403d91b20b8c23281d48047000400e80450036008c0c685cb0eca235401e846c808b100c033401d8f4a007402582290b961d9446a882f158a1dbc39388650ece1d0c49188dd0fe6006c2648d55156203ac0d180451e6a000414e85e50366263c5c68b6b079e170c32d865f0c761b243a286350dee09a408c833d002e15ec2a9404b803a1e9411485cb0ece248c46e87f3003601146aa8ab104b6017200ec01b0f4a08a400f800114361d9446a826f009604242fe801d121211cc04f81811d72180c16285950256029c287404b8f4a286c3b2895111aa08a400f82a108da11e440186030b2a0dec171852b07c200aa00fc2bf0a22012c00f859503a5014e029814d01fe043c07c812680bb2eb4090843b07ce2ea2027c473003900f600d8001038e16246d588d8804715f400089b1038e008a00dc81d007a20bc25f800104de006c0c6805d0fe631642e588030ece1d9446a8ac50122013c16580bf02e61ee2027c81d0b961d9c46e872d0132))) (q (q (ReplayFast.packedGroup 5 0x8444018059006a20ec0f8815b15561fcc2b3803708b60d8c1af882f16b200543f1403799ae195c70c838e806b051c432821100ae016446a8dc10a360e241438b550cb607b446b807309bd004601b81f10006087400984c9104e1e942e587670eda1d943b788ff1246056c377873d10ca2544393845508262aac3f982a10ace200c0088519006a335c69d835f06c62cd418f812100ee081201ace19026200d201bc83b043a172c3b388ff08aa1dbc393876511aa004c41384691aa2007c562882f109e008443784530bce0d7c6ad8008804309942f481a5085d00261a984530bce159c1af81b109620084239809f009900160ad87f28007008c14e800900de00dc0f884410bfe000c00984c9104e1ee4083851b0116051c6e0876d0eca1dbc20b801d0e7a2194393821100aa036c0028071007a12c41af8cd6800b07c4220806f000a1fcc201897707f20bb42398b0709fe12d425881bf0706009a01bc83b0006209c3dc81070a36051c6e087670eda1d943b7808b003a0a2414388ff0e7a23543938389004e213c25d886e80371d9446a801b00e21012004c023001207c4220818d002601bc14e88270b96003c3b387650ede1fcc47f886512a21c9c02283151556104c2f580c905721f8c6db8803004a06fc5fa8b0710a500962208ce108ee02ec0138d3b10dd00463f1816f0fe50026011829d00de20ec020883b053a01bc004818d0b961d9446a80130022209c03888030fc6009401b8de7080900260ab806f053a010c01f87f3031a004c1e181d70b961d9c47f84550ede1c9c3b288d50eda1bbc264806f104e1f8c6a88ac508d2197c32d80270c9a1b94004804709760e1416b826509562842023c5cb0eca235448e806f080a2f6421d82651d522f22021c18d002601bc14e8407057201063f9803f831a113c50882650b961d9446a876f0e4e2dac069876711fe34fc22a80130992209c00f84690342335a01ec5cd0ede1c9c3b288650eda1cf43b388ff0986110422d8413062a0c8c43787b10d9e3864064828b110d00ee23a812c807311043b787270eca235423c86031392034c5b581710cc5007e3b3876511fe235422a8bd704aa007c4c940359556110406481ce806710ec384402f955600b40ca80f107dd00b62f38aab087600fa00fcac50ca2180c302848301d9000600080e8803700047524017800201d2009c013103900561ff81a9002a0c643514015911e10442af4013800e209c00088390a2617243b3801303e200542a281f10a2617243b388ff062a12f439680170eca21943b6873d0036194c32b86a9161e2d2c09481491542083408f81cd031d005647f80148027) (ReplayFast.packedGroup 4 0x140f88aab0ace07c4006801905c62cd4324802a8003063400380e30b961d9443280010a52038c5d783050b6e1434583813d00620842005c00903e2000c005818d000e132400885cb002b1d9c47f83150ede1c9c3f180711006104c5558b410076335a008c0030016002414e81f1031a172c3b388ff062a1dbc393876510ca01bc3f1800f0882104c55587f30bd603242018025037e126a005c00903e2000c0c6800701c6172c0028766801306340048003001620ec27785cb0eca254443288d50f4a01c44018c4b0532007c58180b30c05002e00485cb10760a740378003000e1d9446a891d003601c44018491008a0dfc2594009831a172c008800901021dbc3b288d5002a050439388650ece23fc00180070992005c41d84ef0f7211546258299003e022c48c882f04f600bc2b38cd7189212ec07b800a802b000c0038009079900460018007001220ec00885c9078e0502008c06f0006001c14e87670eca1dbc47f88d510ca1c9c1e381410f7211540458ac518960e1422984bb16d6009a004c18d1076172c00180070ece1dbc39388ff0a561324277801f08aa00e44178021114200b40048cd68007008c0088003053a087400984c9104e1ee43d2851b020e051c6e0808b0ece1db43b2876f123a007447f86410dde1cf4432872702be)) (q (ReplayFast.packedGroup 2 0x984000808d0026000c28882e309d60484019865c800b17fc0038001011a36a43b480b08007000c00382610002023400281f0800f00043e740058882240a001c07b1076000404680230b962474014800180f6008c001800903e2002c0c68007099200042e58015031a002c00180090b961d9c47f800703e2) (ReplayFast.packedGroup 0 0x1ec0118003000202343f980051076003c0f84003800e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2312686 : (runProg 6 (evenMask 217) (s2312686,get4 s2312686 0) p2312686).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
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
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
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
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h44 h48 h56 h58 h59 h61 h64 h89 h93 h120
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u25 := (R u89 Z1216 89)
  have u29 := (R u93 Z1428 93)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u89 Z2934 89) 121)
  have u123 := (R u121 (R u89 Z2938 89) 121)
  have u125 := (R u121 (R u89 Z2941 89) 121)
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u105 := (R u121 (R u89 Z2944 89) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3931 u56 56) u120 120)
  have u66 := (R (R Z3932 u56 56) u120 120)
  have u3 := (R (R Z3971 u56 56) u120 120)
  have u67 := (R (R Z3972 u56 56) u120 120)
  have u8 := (R (R Z4007 u56 56) u120 120)
  have u72 := (R (R Z4008 u56 56) u120 120)
  have u90 := (R u121 (R u93 (R u89 Z1249 89) 93) 121)
  have u91 := (R u121 (R u93 (R u89 Z1255 89) 93) 121)
  have u81 := (R u121 (R u93 (R u89 Z1260 89) 93) 121)
  have u73 := (R u121 (R u93 (R u89 Z1261 89) 93) 121)
  have u26 := (R (R (R Z4059 u56 56) u90 90) u120 120)
  have u27 := (R (R (R Z4073 u56 56) u91 91) u120 120)
  have u97 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73) u81 81)
  have u33 := (R u97 Z1640 97)
  have good : Claims4 f s2312686 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4127,(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R u26 (R Z1291 u25 25) 26) u58 58),Z2252,Z3231⟩,⟨Z556,(R u27 Z1541 27),(R u48 Z2389 48),Z3443⟩,⟨(R u48 Z752 48),Z1777,(R Z2620 u59 59),Z3708⟩,⟨Z999,(R u7 Z1967 7),Z2786,Z3878⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4151,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u27 Z1381 27),(R Z2297 u61 61),Z3297⟩,⟨(R u93 Z622 93),Z1589,(R Z2429 u112 112),Z3510⟩,⟨Z845,Z1828,Z2662,Z3758⟩,⟨(R u6 Z1073 6),(R u71 Z2004 71),Z2823,Z4026⟩⟩,⟨⟨⟨(R u26 Z433 26),Z4167,(R u26 Z433 26),(R u26 Z433 26)⟩,Z1421,(R u48 Z2332 48),Z3335⟩,⟨(R u70 Z670 70),(R u97 (R u65 Z1670 65) 97),(R u57 Z2497 57),Z3575⟩,⟨Z902,(R u97 Z1879 97),(R Z2698 u120 120),Z3792⟩,⟨(R u7 Z1116 7),(R u57 Z2083 57),(R Z2857 u120 120),Z4090⟩⟩,⟨⟨(R u27 Z493 27),(R u26 Z1494 26),Z2363,Z3386⟩,⟨(R u71 Z714 71),(R u97 Z1725 97),Z2579,Z3632⟩,⟨Z977,(R u6 Z1923 6),(R Z2750 u125 125),Z3841⟩,⟨(R u71 Z1156 71),(R Z2169 u122 122),(R (R Z3102 u122 122) u123 123),Z4108⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z4131,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R u27 Z1328 27),Z2259,(R (R Z3236 u59 59) u64 64)⟩,⟨Z568,(R u27 Z1553 27),Z2394,Z3470⟩,⟨Z768,(R u97 Z1784 97),(R (R Z2642 u113 113) u123 123),Z3715⟩,⟨Z1003,(R u7 Z1976 7),Z2797,Z3882⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4155,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u27 Z1385 27),Z2304,(R (R Z3315 u112 112) u120 120)⟩,⟨(R u6 Z638 6),Z1599,(R Z2433 u112 112),Z3524⟩,⟨(R u26 Z854 26),Z1839,Z2676,Z3763⟩,⟨(R u70 Z1086 70),(R u48 Z2016 48),(R Z2831 u56 56),Z4031⟩⟩,⟨⟨(R Z443 u2 2),(R u93 (R u89 Z1455 89) 93),Z2336,Z3351⟩,⟨(R u70 Z679 70),Z1693,Z2541,Z3598⟩,⟨(R u27 Z913 27),(R u97 Z1889 97),Z2703,Z3817⟩,⟨(R u7 Z1127 7),(R (R Z2138 u44 44) u58 58),(R (R (R Z3074 u58 58) u59 59) u64 64),Z4095⟩⟩,⟨⟨(R (R (R Z524 u67 67) u73 73) u91 91),(R Z1505 u29 29),(R Z2376 u112 112),Z3412⟩,⟨(R u71 Z723 71),Z1736,(R Z2590 u113 113),Z3642⟩,⟨Z982,(R u70 Z1940 70),Z2758,Z3860⟩,⟨Z1174,Z2185,(R (R (R Z3180 u58 58) u61 61) u64 64),Z4113⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R (R Z4136 u56 56) u120 120),(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R (R u27 (R Z1346 u25 25) 27) u59 59),Z2269,Z3247⟩,⟨Z576,(R u93 Z1564 93),Z2401,Z3475⟩,⟨(R (R Z789 u72 72) u112 112),Z1799,Z2647,Z3721⟩,⟨(R u93 Z1032 93),(R u71 Z1991 71),(R Z2803 u120 120),Z3886⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4159,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u26 Z1389 26),(R (R Z2323 u105 105) u125 125),Z3319⟩,⟨(R u6 Z648 6),(R Z1613 u64 64),(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3563⟩,⟨(R u26 Z863 26),Z1849,Z2683,Z3780⟩,⟨(R u70 Z1095 70),(R (R (R Z2061 u72 72) u112 112) u120 120),Z2846,Z4038⟩⟩,⟨⟨(R (R (R Z472 u66 66) u73 73) u90 90),(R u93 (R u89 Z1465 89) 93),(R u48 Z2342 48),Z3373⟩,⟨(R u7 Z694 7),Z1710,Z2548,Z3609⟩,⟨(R (R (R Z945 u67 67) u81 81) u91 91),(R Z1902 u69 69),(R Z2724 u61 61),Z3824⟩,⟨(R u71 Z1142 71),Z2154,(R (R (R Z3078 u44 44) u58 58) u64 64),Z4099⟩⟩,⟨⟨Z528,(R u93 Z1516 93),(R Z2381 u112 112),Z3424⟩,⟨(R u71 Z730 71),Z1752,Z2600,Z3663⟩,⟨Z986,(R u70 Z1947 70),Z2762,Z3864⟩,⟨Z1191,(R (R Z2195 u44 44) u59 59),Z3199,Z4118⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4147,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u27 (R u26 Z1377 26) 27),(R Z2274 u112 112),(R (R Z3260 u123 123) u125 125)⟩,⟨Z580,(R u93 Z1576 93),Z2422,Z3498⟩,⟨(R u1 Z798 1),Z1811,Z2655,Z3735⟩,⟨Z1057,(R u71 Z1999 71),Z2818,Z4021⟩⟩,⟨⟨⟨(R Z391 u25 25),(R (R Z4163 u56 56) u120 120),(R Z391 u25 25),(R Z391 u25 25)⟩,Z1394,(R (R Z2328 u105 105) u125 125),Z3327⟩,⟨(R u70 Z661 70),Z1636,(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3569⟩,⟨(R (R (R Z895 u66 66) u81 81) u90 90),Z1854,Z2693,Z3786⟩,⟨(R u70 Z1102 70),(R u57 Z2070 57),(R Z2853 u120 120),(R (R Z4044 u56 56) u120 120)⟩⟩,⟨⟨(R u27 Z480 27),(R (R u93 Z1478 93) u125 125),Z2348,Z3380⟩,⟨(R u7 Z701 7),(R u97 Z1720 97),(R Z2563 u58 58),Z3615⟩,⟨Z952,(R u6 Z1915 6),Z2736,Z3835⟩,⟨(R u71 Z1150 71),(R (R Z2164 u105 105) u122 122),Z3098,Z4103⟩⟩,⟨⟨(R Z550 u44 44),(R Z1533 u90 90),(R u48 Z2385 48),Z3434⟩,⟨Z745,(R (R Z1769 u3 3) u33 33),(R Z2615 u59 59),Z3689⟩,⟨Z992,Z1952,(R Z2777 u56 56),Z3874⟩,⟨(R (R Z1213 u72 72) u120 120),(R (R Z2219 u105 105) u123 123),(R (R Z3206 u122 122) u125 125),Z4122⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u33 33),(R (R Z4128 u56 56) u120 120),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u33 33)⟩,(R (R u26 (R Z1292 u25 25) 26) u58 58),Z2253,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨Z562,Z1543,(R u48 Z2390 48),Z3445⟩,⟨(R u48 Z755 48),Z1778,Z2626,Z3710⟩,⟨Z1000,(R u7 Z1968 7),Z2787,Z3879⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4152,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u27 Z1382 27),(R Z2299 u61 61),Z3303⟩,⟨(R (R Z628 u69 69) u73 73),Z1590,(R Z2430 u112 112),Z3512⟩,⟨(R u26 Z847 26),Z1833,Z2663,Z3759⟩,⟨(R u6 Z1074 6),Z2005,Z2824,Z4027⟩⟩,⟨⟨Z434,(R (R Z1422 u90 90) u91 91),(R u48 Z2333 48),Z3337⟩,⟨(R u70 Z674 70),(R u97 (R u65 Z1673 65) 97),(R u57 Z2499 57),Z3577⟩,⟨(R u27 Z903 27),(R u97 Z1883 97),(R Z2699 u120 120),Z3803⟩,⟨(R u7 Z1118 7),Z2117,(R u57 Z2926 57),Z4091⟩⟩,⟨⟨(R Z496 u3 3),Z1496,Z2365,Z3388⟩,⟨(R u71 Z717 71),(R u97 Z1727 97),Z2583,Z3633⟩,⟨Z978,(R u6 Z1924 6),(R (R Z2751 u113 113) u125 125),Z3854⟩,⟨Z1158,Z2170,(R Z3103 u123 123),(R (R Z4109 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z4133,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u27 Z1339 27),Z2263,(R (R Z3237 u59 59) u61 61)⟩,⟨Z569,(R Z1558 u29 29),Z2396,Z3471⟩,⟨Z771,(R u97 Z1786 97),(R Z2643 u113 113),Z3716⟩,⟨Z1004,(R u7 Z1977 7),(R Z2800 u120 120),Z3883⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4156,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u26 Z1386 26),Z2306,(R (R Z3316 u112 112) u120 120)⟩,⟨(R u6 Z641 6),(R Z1609 u64 64),(R u48 Z2437 48),Z3545⟩,⟨(R u26 Z856 26),Z1846,Z2677,Z3775⟩,⟨(R u70 Z1089 70),(R u48 Z2022 48),Z2843,Z4035⟩⟩,⟨⟨Z460,(R u93 Z1457 93),Z2339,Z3352⟩,⟨Z682,Z1704,Z2542,Z3602⟩,⟨(R u27 Z916 27),(R u97 Z1890 97),Z2706,Z3818⟩,⟨(R u7 Z1129 7),(R (R Z2140 u44 44) u58 58),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z4096⟩⟩,⟨⟨(R (R Z525 u67 67) u91 91),(R u93 Z1509 93),(R Z2377 u112 112),Z3413⟩,⟨(R u71 Z726 71),(R Z1745 u66 66),(R (R Z2591 u113 113) u122 122),Z3645⟩,⟨Z983,(R u70 Z1941 70),Z2759,Z3861⟩,⟨(R (R Z1186 u8 8) u56 56),(R (R Z2191 u44 44) u59 59),(R (R (R Z3181 u58 58) u61 61) u64 64),Z4114⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z4137,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R (R u27 Z1347 27) u59 59),(R Z2270 u112 112),Z3257⟩,⟨Z577,Z1569,Z2419,Z3479⟩,⟨(R (R Z790 u72 72) u112 112),Z1800,Z2649,Z3722⟩,⟨(R u93 Z1039 93),(R u71 Z1993 71),(R Z2805 u120 120),Z4015⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4160,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u26 Z1390 26),(R Z2324 u105 105),Z3320⟩,⟨(R u6 Z650 6),Z1622,(R u48 (R Z2457 u44 44) 48),Z3564⟩,⟨(R Z868 u2 2),Z1850,Z2687,Z3782⟩,⟨(R u70 Z1097 70),(R (R (R Z2062 u72 72) u112 112) u120 120),Z2847,Z4039⟩⟩,⟨⟨(R (R Z473 u66 66) u90 90),(R u93 (R u89 Z1466 89) 93),(R u48 Z2343 48),Z3375⟩,⟨(R u7 Z695 7),(R (R Z1715 u2 2) u33 33),Z2551,Z3611⟩,⟨(R (R (R Z948 u67 67) u81 81) u91 91),Z1905,(R Z2725 u61 61),Z3825⟩,⟨(R u71 Z1144 71),Z2156,Z3095,Z4100⟩⟩,⟨⟨Z532,(R u93 Z1517 93),Z2382,Z3425⟩,⟨(R u71 Z732 71),Z1754,Z2606,Z3665⟩,⟨Z987,(R u70 Z1949 70),Z2770,Z3866⟩,⟨Z1194,Z2201,Z3200,(R (R Z4119 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z4148,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u27 (R u26 Z1378 26) 27),(R Z2275 u112 112),(R (R Z3263 u123 123) u125 125)⟩,⟨(R (R Z601 u5 5) u29 29),(R Z1585 u91 91),Z2424,Z3500⟩,⟨(R u1 Z802 1),(R Z1820 u44 44),Z2656,Z3737⟩,⟨(R u6 Z1063 6),(R u71 Z2000 71),Z2819,Z4022⟩⟩,⟨⟨⟨Z421,(R (R Z4164 u56 56) u120 120),Z421,Z421⟩,Z1418,Z2329,Z3328⟩,⟨(R u70 Z664 70),Z1637,(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3570⟩,⟨(R (R (R Z896 u66 66) u81 81) u90 90),Z1860,(R Z2694 u120 120),Z3787⟩,⟨(R u70 Z1103 70),(R u57 Z2074 57),(R Z2854 u120 120),Z4045⟩⟩,⟨⟨(R u27 Z484 27),Z1481,Z2360,Z3382⟩,⟨(R u7 Z703 7),(R u97 Z1721 97),(R Z2565 u58 58),Z3616⟩,⟨Z973,(R u6 Z1918 6),Z2742,Z3837⟩,⟨(R u71 Z1152 71),(R (R Z2166 u105 105) u122 122),(R (R Z3099 u122 122) u123 123),Z4104⟩⟩,⟨⟨(R Z552 u44 44),Z1534,(R u48 Z2386 48),Z3437⟩,⟨(R u48 Z746 48),(R u97 Z1773 97),(R Z2616 u59 59),Z3690⟩,⟨Z993,Z1958,(R Z2779 u56 56),Z3875⟩,⟨(R (R Z1214 u72 72) u120 120),(R (R Z2220 u105 105) u123 123),(R (R Z3207 u122 122) u125 125),Z4123⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z141,Z4129,Z141,Z141⟩,(R (R u26 (R Z1293 u25 25) 26) u58 58),Z2257,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨Z563,Z1544,(R u48 Z2392 48),Z3446⟩,⟨(R u48 Z758 48),Z1780,Z2630,Z3712⟩,⟨Z1001,(R u7 Z1971 7),Z2788,Z3880⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4153,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u27 Z1383 27),(R Z2300 u61 61),(R (R Z3311 u112 112) u120 120)⟩,⟨Z633,Z1593,(R Z2431 u112 112),Z3515⟩,⟨Z849,Z1835,Z2667,Z3760⟩,⟨(R u6 Z1076 6),Z2011,(R Z2829 u56 56),(R (R Z4028 u56 56) u120 120)⟩⟩,⟨⟨(R u26 Z437 26),(R (R Z1423 u90 90) u91 91),Z2334,Z3339⟩,⟨(R u70 Z676 70),(R u97 (R u65 Z1679 65) 97),(R u57 Z2503 57),Z3578⟩,⟨Z905,(R u97 Z1884 97),Z2700,Z3810⟩,⟨(R u7 Z1120 7),Z2126,(R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u61 61),Z4092⟩⟩,⟨⟨Z507,(R u26 Z1499 26),Z2372,Z3390⟩,⟨(R u71 Z720 71),Z1730,(R (R Z2588 u113 113) u122 122),Z3635⟩,⟨Z980,(R u6 Z1925 6),(R (R Z2752 u113 113) u125 125),Z3858⟩,⟨Z1163,Z2181,Z3158,Z4111⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z4134,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,(R (R u27 (R Z1344 u25 25) 27) u59 59),Z2264,Z3245⟩,⟨Z574,(R u93 Z1562 93),Z2398,Z3472⟩,⟨Z777,Z1789,(R (R Z2644 u113 113) u123 123),Z3718⟩,⟨(R (R Z1025 u5 5) u29 29),(R u7 Z1978 7),(R Z2801 u120 120),Z3884⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4157,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u26 Z1387 26),Z2311,Z3317⟩,⟨(R u6 Z644 6),(R Z1610 u64 64),(R u48 Z2439 48),Z3547⟩,⟨Z858,Z1847,Z2681,Z3776⟩,⟨(R u70 Z1091 70),(R (R Z2034 u8 8) u56 56),Z2844,Z4036⟩⟩,⟨⟨(R (R (R Z468 u66 66) u73 73) u90 90),(R u93 (R u89 Z1459 89) 93),(R u48 Z2340 48),Z3353⟩,⟨Z686,Z1705,Z2545,Z3603⟩,⟨(R Z921 u3 3),Z1892,(R Z2721 u61 61),Z3821⟩,⟨(R u7 Z1130 7),(R (R Z2141 u44 44) u58 58),(R (R (R Z3076 u44 44) u58 58) u59 59),Z4097⟩⟩,⟨⟨(R (R (R Z526 u67 67) u73 73) u91 91),(R u93 Z1510 93),(R Z2378 u112 112),Z3415⟩,⟨(R u71 Z727 71),Z1746,(R (R Z2592 u113 113) u122 122),Z3651⟩,⟨Z984,(R u70 Z1944 70),Z2760,Z3862⟩,⟨(R (R Z1187 u8 8) u56 56),(R (R Z2193 u44 44) u59 59),(R (R Z3184 u58 58) u64 64),Z4116⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z4138,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,Z1375,(R Z2271 u112 112),(R (R Z3258 u123 123) u125 125)⟩,⟨Z578,Z1570,Z2420,Z3488⟩,⟨(R (R Z791 u72 72) u112 112),Z1803,Z2650,Z3724⟩,⟨(R u93 Z1045 93),(R u71 Z1994 71),Z2806,Z4019⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4161,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u26 Z1391 26),(R (R Z2325 u105 105) u125 125),Z3321⟩,⟨(R u6 Z651 6),Z1634,(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3566⟩,⟨Z884,Z1851,Z2688,Z3783⟩,⟨(R u70 Z1099 70),(R (R (R Z2063 u72 72) u112 112) u120 120),Z2849,Z4041⟩⟩,⟨⟨Z474,(R u93 Z1468 93),(R u48 Z2345 48),Z3376⟩,⟨(R u7 Z697 7),(R (R Z1716 u2 2) u33 33),Z2557,Z3613⟩,⟨(R (R (R Z950 u67 67) u81 81) u91 91),(R u6 Z1909 6),Z2729,Z3830⟩,⟨(R u71 Z1146 71),Z2158,Z3096,Z4101⟩⟩,⟨⟨Z533,Z1522,(R u48 Z2383 48),Z3432⟩,⟨Z735,Z1763,Z2607,Z3666⟩,⟨Z988,(R u70 Z1950 70),Z2771,Z3868⟩,⟨Z1200,Z2214,Z3204,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),(R (R Z4149 u56 56) u120 120),(R u70 Z278 70),(R u70 Z278 70)⟩,(R u27 (R u26 Z1379 26) 27),Z2276,Z3291⟩,⟨(R u93 Z609 93),Z1587,Z2425,Z3501⟩,⟨(R u1 Z808 1),(R Z1823 u44 44),Z2657,Z3739⟩,⟨(R u6 Z1069 6),(R u71 Z2002 71),Z2820,Z4023⟩⟩,⟨⟨⟨(R u26 Z424 26),Z4165,(R u26 Z424 26),(R u26 Z424 26)⟩,Z1419,(R u48 Z2330 48),Z3331⟩,⟨(R u70 Z667 70),Z1638,(R u57 Z2490 57),Z3572⟩,⟨Z898,(R (R Z1874 u5 5) u33 33),(R Z2695 u120 120),Z3789⟩,⟨Z1105,(R u57 Z2076 57),(R Z2855 u120 120),Z4046⟩⟩,⟨⟨Z487,(R u26 Z1492 26),Z2361,Z3384⟩,⟨(R u7 Z704 7),(R u97 Z1722 97),(R Z2566 u58 58),Z3619⟩,⟨Z975,(R u6 Z1920 6),(R (R Z2747 u113 113) u125 125),Z3839⟩,⟨(R u71 Z1153 71),(R (R Z2167 u105 105) u122 122),(R (R Z3100 u122 122) u123 123),Z4106⟩⟩,⟨⟨(R Z553 u44 44),(R u27 Z1539 27),(R u48 Z2387 48),Z3439⟩,⟨(R u48 Z749 48),(R u97 Z1774 97),(R Z2618 u59 59),Z3696⟩,⟨Z996,(R u7 Z1962 7),Z2784,Z3876⟩,⟨(R (R Z1215 u72 72) u120 120),(R (R Z2222 u105 105) u123 123),(R (R Z3209 u122 122) u125 125),Z4125⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z161,Z4130,Z161,Z161⟩,(R (R u26 (R Z1294 u25 25) 26) u58 58),Z2258,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨Z566,(R u27 Z1552 27),Z2393,Z3469⟩,⟨(R Z760 u8 8),(R u97 Z1783 97),(R (R Z2641 u113 113) u123 123),Z3713⟩,⟨Z1002,(R u7 Z1974 7),Z2796,Z3881⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R Z4154 u56 56) u120 120),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u27 Z1384 27),(R Z2301 u61 61),(R (R Z3314 u112 112) u120 120)⟩,⟨(R u6 Z635 6),Z1595,(R Z2432 u112 112),Z3519⟩,⟨(R u26 Z850 26),Z1837,Z2675,Z3762⟩,⟨(R u6 Z1077 6),(R u48 Z2013 48),(R Z2830 u56 56),Z4030⟩⟩,⟨⟨(R u26 Z440 26),(R (R Z1425 u90 90) u91 91),Z2335,Z3341⟩,⟨(R u70 Z677 70),(R (R (R u97 Z1687 97) u105 105) u113 113),(R u57 Z2506 57),Z3579⟩,⟨(R u27 Z907 27),Z1886,Z2701,Z3811⟩,⟨(R u7 Z1124 7),Z2135,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z4093⟩⟩,⟨⟨(R (R (R Z521 u67 67) u73 73) u91 91),(R u26 Z1500 26),Z2374,Z3401⟩,⟨(R u71 Z721 71),Z1733,(R (R Z2589 u113 113) u122 122),Z3641⟩,⟨Z981,(R u70 Z1935 70),Z2753,Z3859⟩,⟨Z1168,Z2183,(R (R (R Z3179 u58 58) u61 61) u64 64),Z4112⟩⟩⟩,⟨⟨⟨⟨Z187,Z4135,Z187,Z187⟩,(R (R u27 (R Z1345 u25 25) 27) u59 59),Z2265,Z3246⟩,⟨Z575,(R u93 Z1563 93),Z2399,Z3473⟩,⟨(R (R Z787 u72 72) u112 112),(R Z1797 u67 67),(R (R Z2646 u113 113) u123 123),Z3719⟩,⟨(R (R Z1028 u5 5) u29 29),(R u71 Z1988 71),(R Z2802 u120 120),Z3885⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R Z4158 u56 56) u120 120),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u26 Z1388 26),Z2317,Z3318⟩,⟨(R u6 Z647 6),(R Z1612 u64 64),(R u48 Z2450 48),Z3550⟩,⟨(R u26 Z860 26),Z1848,Z2682,Z3778⟩,⟨(R u70 Z1093 70),Z2038,Z2845,Z4037⟩⟩,⟨⟨(R (R (R Z471 u66 66) u73 73) u90 90),(R u93 (R u89 Z1460 89) 93),(R u48 Z2341 48),Z3372⟩,⟨(R u7 Z691 7),Z1707,Z2547,Z3608⟩,⟨Z931,(R u97 Z1895 97),(R Z2722 u61 61),Z3823⟩,⟨(R u71 Z1139 71),(R (R Z2143 u44 44) u58 58),(R (R (R Z3077 u44 44) u59 59) u64 64),(R (R Z4098 u56 56) u120 120)⟩⟩,⟨⟨Z527,(R u93 Z1511 93),(R Z2379 u112 112),Z3417⟩,⟨(R u71 Z729 71),Z1751,Z2594,Z3656⟩,⟨Z985,(R u70 Z1946 70),Z2761,Z3863⟩,⟨Z1190,(R (R Z2194 u44 44) u59 59),Z3198,Z4117⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z4139,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u27 (R u26 Z1376 26) 27),(R Z2272 u112 112),(R (R Z3259 u123 123) u125 125)⟩,⟨Z579,(R u93 Z1575 93),Z2421,Z3491⟩,⟨(R u1 Z795 1),Z1806,Z2651,Z3733⟩,⟨(R (R Z1053 u69 69) u81 81),(R u71 Z1997 71),Z2817,Z4020⟩⟩,⟨⟨⟨(R u1 Z383 1),(R (R Z4162 u56 56) u120 120),(R u1 Z383 1),(R u1 Z383 1)⟩,Z1392,(R (R Z2327 u105 105) u125 125),Z3323⟩,⟨(R u6 Z653 6),Z1635,(R (R u48 Z2459 48) u64 64),Z3568⟩,⟨(R (R (R Z892 u66 66) u81 81) u90 90),Z1852,Z2689,Z3784⟩,⟨(R u70 Z1100 70),(R u57 Z2067 57),Z2850,Z4043⟩⟩,⟨⟨(R u27 Z477 27),(R u93 (R u89 Z1471 89) 93),Z2346,Z3378⟩,⟨(R u7 Z700 7),(R (R Z1718 u2 2) u33 33),(R Z2562 u58 58),Z3614⟩,⟨Z951,(R u6 Z1912 6),Z2730,Z3833⟩,⟨(R u71 Z1148 71),Z2161,Z3097,Z4102⟩⟩,⟨⟨Z538,Z1523,(R u48 Z2384 48),Z3433⟩,⟨Z739,(R (R Z1768 u3 3) u33 33),Z2613,Z3670⟩,⟨Z990,(R u70 Z1951 70),(R Z2776 u56 56),Z3873⟩,⟨(R (R Z1212 u72 72) u120 120),(R (R Z2217 u105 105) u123 123),(R (R Z3205 u122 122) u125 125),Z4121⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z4150,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u27 Z1380 27),Z2277,Z3294⟩,⟨(R u93 Z616 93),Z1588,Z2427,Z3509⟩,⟨(R Z814 u25 25),(R Z1825 u44 44),Z2661,Z3756⟩,⟨(R u6 Z1071 6),(R u71 Z2003 71),Z2821,Z4025⟩⟩,⟨⟨⟨(R u26 Z431 26),Z4166,(R u26 Z431 26),(R u26 Z431 26)⟩,Z1420,(R u48 Z2331 48),Z3333⟩,⟨(R u70 Z668 70),Z1639,(R u57 Z2493 57),Z3574⟩,⟨(R u27 Z900 27),(R (R Z1875 u5 5) u33 33),(R Z2696 u120 120),Z3791⟩,⟨Z1110,(R u57 Z2080 57),(R Z2856 u120 120),Z4047⟩⟩,⟨⟨(R u27 Z490 27),(R u26 Z1493 26),Z2362,Z3385⟩,⟨(R u7 Z706 7),(R u97 Z1724 97),(R Z2567 u58 58),Z3620⟩,⟨Z976,(R u6 Z1921 6),(R (R Z2748 u113 113) u125 125),Z3840⟩,⟨(R u71 Z1155 71),(R (R Z2168 u105 105) u122 122),(R (R Z3101 u122 122) u123 123),Z4107⟩⟩,⟨⟨Z554,(R u27 Z1540 27),(R u48 Z2388 48),Z3441⟩,⟨Z751,(R u97 Z1775 97),(R Z2619 u59 59),Z3707⟩,⟨Z998,(R u7 Z1965 7),Z2785,Z3877⟩,⟨(R u26 (R Z1290 u25 25) 26),Z2251,Z3211,Z4126⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2312686 ok2312686)
