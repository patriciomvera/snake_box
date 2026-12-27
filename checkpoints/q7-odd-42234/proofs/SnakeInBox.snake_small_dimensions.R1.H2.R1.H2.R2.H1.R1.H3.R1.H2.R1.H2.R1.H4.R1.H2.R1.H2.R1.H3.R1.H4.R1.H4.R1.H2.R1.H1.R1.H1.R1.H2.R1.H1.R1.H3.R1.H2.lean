import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2466246 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 17114718439) (lf 155653) (lf 155653)) (node (lf 125905692565667) (lf 3506533) (lf 125905692565667) (lf 125905692565667)) (node (lf 139100905971869) (lf 131956697071716) (lf 139100905971869) (lf 139100905971869)) (lf 14430150857)) (node (node (lf 9961593105864873607174) (lf 8389615707) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 12684992677) (lf 14227767301) (lf 12684992677) (lf 12684992677)) (lf 5033730115) (lf 139103053717709)) (node (node (lf 47832447049751) (lf 3260685) (lf 47832447049751) (lf 47832447049751)) (node (lf 11363464596172608782356) (lf 12885426193) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 57729259970569) (lf 13134568224772871192612)) (node (node (lf 12684861589) (lf 3391803) (lf 12684861589) (lf 12684861589)) (node (lf 106115288703129) (lf 102266795671606) (lf 106115288703129) (lf 106115288703129)) (lf 16040714443) (lf 132506789404873))) (node (node (node (lf 1089541) (lf 132507192107241) (lf 1089541) (lf 1089541)) (node (lf 88859811120685952352403462) (lf 3408241) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 69823216672799) (lf 16711753881)) (node (node (lf 1187977) (lf 139104060407996) (lf 1187977) (lf 1187977)) (node (lf 11879702695) (lf 17046683653) (lf 11879702695) (lf 11879702695)) (lf 46734143692867) (lf 14967038159)) (node (node (lf 18143619768329) (lf 3375385) (lf 18143619768329) (lf 18143619768329)) (node (lf 34638307680279) (lf 16643981329) (lf 34638307680279) (lf 34638307680279)) (lf 1486230763086635074) (lf 1892455)) (node (node (lf 12819112095) (lf 3195205) (lf 12819112095) (lf 12819112095)) (node (lf 94905178124558541550665754) (lf 119859250413626) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 6107603027) (lf 15235375275))) (node (node (node (lf 1368199) (lf 1007735) (lf 1368199) (lf 1368199)) (node (lf 89464347826474012186542088) (lf 3187075) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 140200551866527) (lf 122610245001371)) (node (node (lf 14161207443) (lf 8523849793) (lf 14161207443) (lf 14161207443)) (node (lf 132504104607919) (lf 12885426183) (lf 132504104607919) (lf 132504104607919)) (lf 7822338331541218279556) (lf 1826977)) (node (node (lf 87421711769747) (lf 3211559) (lf 87421711769747) (lf 87421711769747)) (node (lf 855785096552530086) (lf 126454038577176) (lf 855785096552530086) (lf 855785096552530086)) (lf 5436448837) (lf 127008828350631)) (node (node (lf 12953329823) (lf 3359055) (lf 12953329823) (lf 12953329823)) (node (lf 846779546229620890) (lf 139650862661696) (lf 846779546229620890) (lf 846779546229620890)) (lf 14698569875) (lf 16980517101))) (node (node (node (lf 9887797121271134814212) (lf 8121147495) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1417261) (lf 1187845) (lf 1417261) (lf 1417261)) (lf 96716463925156082222497824) (lf 12839492372788972978204)) (node (node (lf 117110136283283) (lf 3285391) (lf 117110136283283) (lf 117110136283283)) (node (lf 12550840499) (lf 16643981319) (lf 12550840499) (lf 12550840499)) (lf 113812943986883) (lf 15369789635)) (node (node (lf 2214830107) (lf 3244337) (lf 2214830107) (lf 2214830107)) (node (lf 35737953542185) (lf 16643981352) (lf 35737953542185) (lf 35737953542185)) (lf 1695823) (lf 66527500754985)) (node (node (lf 12013854883) (lf 3539287) (lf 12013854883) (lf 12013854883)) (node (lf 95509714830349899919622172) (lf 138552693194836) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 1761367) (lf 1957999)))) (node (node (node (node (lf 548899) (lf 17114718383) (lf 548899) (lf 548899)) (node (lf 1026915284114751620) (lf 3424615) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1564735) (lf 131956831289446) (lf 1564735) (lf 1564735)) (lf 1761433)) (node (node (lf 1302663) (lf 8255135803) (lf 1302663) (lf 1302663)) (node (lf 1433647) (lf 14630469637) (lf 1433647) (lf 1433647)) (lf 97322144410151951708749891) (lf 52232909938767)) (node (node (lf 100615985504407) (lf 3211535) (lf 100615985504407) (lf 100615985504407)) (node (lf 103916265447603) (lf 14227767313) (lf 103916265447603) (lf 103916265447603)) (lf 12101532526851584983048) (lf 128108474425509)) (node (node (lf 1302559) (lf 3195197) (lf 1302559) (lf 1302559)) (node (lf 864792845495992472) (lf 117659958689846) (lf 864792845495992472) (lf 864792845495992472)) (lf 8781650092566125297862) (lf 136904835899593))) (node (node (node (lf 565253) (lf 132507192074417) (lf 565253) (lf 565253)) (node (lf 127005875364007) (lf 3391859) (lf 127005875364007) (lf 127005875364007)) (lf 106115691405487) (lf 52233044189211)) (node (node (lf 1204243) (lf 8523735103) (lf 1204243) (lf 1204243)) (node (lf 12819226795) (lf 1105937) (lf 12819226795) (lf 12819226795)) (lf 46734412161093) (lf 17114587295)) (node (node (lf 10330428900450345598984) (lf 3490073) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 93696104730989123407855654) (lf 17046683665) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 13893214411) (lf 57731273252903)) (node (node (lf 14966579355) (lf 3227975) (lf 14966579355) (lf 14966579355)) (node (lf 105016045559979) (lf 136351925076026) (lf 105016045559979) (lf 105016045559979)) (lf 5839151171) (lf 129757540335786))) (node (node (node (lf 79791760533807327459983364) (lf 1007715) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 10994520702001000833058) (lf 3416479) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 9371810785588751483038) (lf 999920078253801626)) (node (node (lf 29138736029715) (lf 8389599345) (lf 29138736029715) (lf 29138736029715)) (node (lf 1080969475564880016) (lf 14227767303) (lf 1080969475564880016) (lf 1080969475564880016)) (lf 8412670172896167501956) (lf 14832771233)) (node (node (lf 120407060603027) (lf 3408169) (lf 120407060603027) (lf 120407060603027)) (node (lf 855784546461073558) (lf 139648178307096) (lf 855784546461073558) (lf 855784546461073558)) (lf 7315497029) (lf 1044962122311188646)) (node (node (lf 7084274890716363292816) (lf 3342673) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 68723839311931) (lf 125357748158536) (lf 68723839311931) (lf 68723839311931)) (lf 46734814781461) (lf 15906676941))) (node (node (node (lf 1286277) (lf 8523800663) (lf 1286277) (lf 1286277)) (node (lf 4094042157) (lf 327685) (lf 4094042157) (lf 4094042157)) (lf 106115691323553) (lf 16980353243)) (node (node (lf 6641530511650192507012) (lf 3416479) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12282388643) (lf 17046683655) (lf 12282388643) (lf 12282388643)) (lf 127008023060679) (lf 15504007331)) (node (node (lf 4093911069) (lf 3391797) (lf 4093911069) (lf 4093911069)) (node (lf 66524279119913) (lf 102266661453876) (lf 66524279119913) (lf 66524279119913)) (lf 7449747535) (lf 62129454227497)) (node (node (lf 8338730055520019054755) (lf 3195229) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 139101174472891) (lf 126458199326806) (lf 139101174472891) (lf 139101174472891)) (lf 12618104419007622332438) (lf 69826438291535)))) (node (node (node (node (lf 1597573) (lf 1974385) (lf 1597573) (lf 1597573)) (node (lf 30239321546787) (lf 3178861) (lf 30239321546787) (lf 30239321546787)) (node (lf 35738356211743) (lf 136355548954736) (lf 35738356211743) (lf 35738356211743)) (lf 1745097)) (node (node (lf 1695903) (lf 8389369917) (lf 1695903) (lf 1695903)) (node (lf 7449485359) (lf 15435874309) (lf 7449485359) (lf 7449485359)) (lf 15235326147) (lf 69825364418639)) (node (node (lf 118209782145171) (lf 3326223) (lf 118209782145171) (lf 118209782145171)) (node (lf 846777897163571348) (lf 14630469649) (lf 846777897163571348) (lf 846777897163571348)) (lf 128106595147973) (lf 130307766132901)) (node (node (lf 6375612447) (lf 3277119) (lf 6375612447) (lf 6375612447)) (node (lf 1116998273120764056) (lf 131953610063926) (lf 1116998273120764056) (lf 1116998273120764056)) (lf 12396716465226540220432) (lf 1080992019110461640))) (node (node (node (lf 1613957) (lf 132507057660081) (lf 1613957) (lf 1613957)) (node (lf 1035927981531652230) (lf 3539315) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 106115691372703) (lf 104576584825607806998102042)) (node (node (lf 1812127763) (lf 140203773386943) (lf 1812127763) (lf 1812127763)) (node (lf 16040583343) (lf 327687) (lf 16040583343) (lf 16040583343)) (lf 97926090784102505085681668) (lf 140202699612367)) (node (node (lf 1269787) (lf 3277083) (lf 1269787) (lf 1269787)) (node (lf 93696104730988573316399126) (lf 100065759117336) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 120410416439491) (lf 108203214782563847118798886)) (node (node (lf 8191210140627843104918) (lf 3424585) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 103916399583387) (lf 116561118134336) (lf 103916399583387) (lf 103916399583387)) (lf 14430150867) (lf 62129722662989))) (node (node (node (lf 237585) (lf 811059) (lf 237585) (lf 237585)) (node (lf 102815948431523) (lf 3408255) (lf 102815948431523) (lf 102815948431523)) (lf 35738356260913) (lf 51133398294605)) (node (node (lf 46731190542357) (lf 1729451534465237056) (lf 46731190542357) (lf 46731190542357)) (node (lf 3557187619) (lf 14630469639) (lf 3557187619) (lf 3557187619)) (lf 47834058006599) (lf 6913040483)) (node (node (lf 120409073901723) (lf 3522857) (lf 120409073901723) (lf 120409073901723)) (node (lf 31339772813337) (lf 12885426216) (lf 31339772813337) (lf 31339772813337)) (lf 14832738507) (lf 62129454243941)) (node (node (lf 2886000675) (lf 3473749) (lf 2886000675) (lf 2886000675)) (node (lf 68723570860077) (lf 138551887888456) (lf 68723570860077) (lf 68723570860077)) (lf 1531270608053633044) (lf 139104396091621))) (node (node (node (lf 1679517) (lf 7986667575) (lf 1679517) (lf 1679517)) (node (lf 7315365933) (lf 12214255621) (lf 7315365933) (lf 7315365933)) (lf 7121298999747529801888) (lf 121510733455517)) (node (node (lf 7822230220957885309060) (lf 3547567) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 6863008549520194945170) (lf 327697) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 127008023109831) (lf 59930162520133)) (node (node (lf 6241624093) (lf 3522869) (lf 6241624093) (lf 6241624093)) (node (lf 66524816023577) (lf 117659824472116) (lf 66524816023577) (lf 66524816023577)) (lf 7449862223) (lf 66528037642313)) (node (node (lf 29140078338083) (lf 3318163) (lf 29140078338083) (lf 29140078338083)) (node (lf 139100906021037) (lf 139652339056726) (lf 139100906021037) (lf 139100906021037)) (lf 14430134423) (lf 17114734831)))) (node (node (node (node (lf 1335443) (lf 7584194641) (lf 1335443) (lf 1335443)) (node (lf 56628540153895) (lf 3244399) (lf 56628540153895) (lf 56628540153895)) (node (lf 69823216705591) (lf 139654620758136) (lf 69823216705591) (lf 69823216705591)) (lf 16711852185)) (node (node (lf 139273) (lf 16980476124) (lf 139273) (lf 139273)) (node (lf 4228243495) (lf 16643981317) (lf 4228243495) (lf 4228243495)) (lf 14161633475) (lf 14967070935)) (node (node (lf 7896026205551489900678) (lf 3162391) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1499191) (lf 15435874321) (lf 1499191) (lf 1499191)) (lf 15638012101) (lf 1062977070778040484)) (node (node (lf 6375596055) (lf 3473729) (lf 6375596055) (lf 6375596055)) (node (lf 33539064422427) (lf 105565599039546) (lf 33539064422427) (lf 33539064422427)) (lf 16174948553) (lf 16040960227))) (node (node (node (lf 319495) (lf 8892402629997261095088) (lf 319495) (lf 319495)) (node (lf 26940786647049) (lf 3449251) (lf 26940786647049) (lf 26940786647049)) (lf 105015911309487) (lf 121510733439131)) (node (node (lf 10403094675) (lf 140203706269886) (lf 10403094675) (lf 10403094675)) (node (lf 62126769446953) (lf 12214255623) (lf 62126769446953) (lf 62126769446953)) (lf 125908377182403) (lf 9371950412022486253726)) (node (node (lf 50031738740763) (lf 3277089) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015777091735) (lf 116558433779736) (lf 105015777091735) (lf 105015777091735)) (lf 981897982156300482) (lf 128108608643271)) (node (node (lf 10625612834976808796176) (lf 3162443) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 102816351084699) (lf 126456722931776) (lf 102816351084699) (lf 102816351084699)) (lf 14698602707) (lf 68726792429613))) (node (node (node (lf 368645) (lf 1859763) (lf 368645) (lf 368645)) (node (lf 11745452195) (lf 1105925) (lf 11745452195) (lf 11745452195)) (lf 4362592289) (lf 68725718605853)) (node (node (lf 83418980732527781374738436) (lf 3219847) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3691405331) (lf 15435874311) (lf 3691405331) (lf 3691405331)) (lf 56630687948871) (lf 6913024035)) (node (node (lf 981886983952629915) (lf 3260715) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 66524816023607) (lf 14630469672) (lf 66524816023607) (lf 66524816023607)) (lf 14832738501) (lf 66528037642343)) (node (node (lf 11476967587) (lf 3408215) (lf 11476967587) (lf 11476967587)) (node (lf 68723839311925) (lf 125358553464916) (lf 68723839311925) (lf 68723839311925)) (lf 14832803989) (lf 139104396091565))) (node (node (node (lf 385041) (lf 1693419988264484920) (lf 385041) (lf 385041)) (node (lf 15906218155) (lf 12885426181) (lf 15906218155) (lf 15906218155)) (lf 869299194036617376) (lf 16980353237)) (node (node (lf 30238650343447) (lf 3227913) (lf 30238650343447) (lf 30238650343447)) (node (lf 29140480991253) (lf 12214255633) (lf 29140480991253) (lf 29140480991253)) (lf 8486466157489772093574) (lf 59930162274341)) (node (node (lf 14832345243) (lf 3473719) (lf 14832345243) (lf 14832345243)) (node (lf 136901614297269) (lf 131953475846196) (lf 136901614297269) (lf 136901614297269)) (lf 14966989007) (lf 132506789404901)) (node (node (lf 55528894308389) (lf 3375461) (lf 55528894308389) (lf 55528894308389)) (node (lf 139101174472885) (lf 136354072559706) (lf 139101174472885) (lf 139101174472885)) (lf 118211661586583) (lf 132507192058063))))) (node (node (node (node (node (lf 286725) (lf 16040911055) (lf 286725) (lf 286725)) (node (lf 125906229436579) (lf 3539301) (lf 125906229436579) (lf 125906229436579)) (node (lf 7084401006900703232156) (lf 136354743648356) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 16711868629)) (node (node (lf 1302673) (lf 8389615675) (lf 1302673) (lf 1302673)) (node (lf 15906218149) (lf 14228168788) (lf 15906218149) (lf 15906218149)) (lf 5570601027) (lf 139103053717661)) (node (node (lf 84022336846697872777953286) (lf 3293453) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11363446580124630417428) (lf 12886089792) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 12101532530700077023300) (lf 13134568226422339960868)) (node (node (lf 14832345237) (lf 3440955) (lf 14832345237) (lf 14832345237)) (node (lf 136902151184565) (lf 105565330604086) (lf 136902151184565) (lf 136902151184565)) (lf 14966972615) (lf 136904835915977))) (node (node (node (lf 73733) (lf 132507192107217) (lf 73733) (lf 73733)) (node (lf 100617059360931) (lf 3441009) (lf 100617059360931) (lf 100617059360931)) (lf 96114251527134608856825886) (lf 1117010369560772760)) (node (node (lf 1319057) (lf 139104060407996) (lf 1319057) (lf 1319057)) (node (lf 12819243183) (lf 17046741118) (lf 12819243183) (lf 12819243183)) (lf 55530236715075) (lf 17114587351)) (node (node (lf 31338296188951) (lf 3408153) (lf 31338296188951) (lf 31338296188951)) (node (lf 30239992635415) (lf 16644186232) (lf 30239992635415) (lf 30239992635415)) (lf 1486237360290627659) (lf 57731273482311)) (node (node (lf 14966595743) (lf 3342661) (lf 14966595743) (lf 14966595743)) (node (lf 94905178115550791936065562) (lf 125356808634426) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 5704933443) (lf 130857723248842))) (node (node (node (lf 1630343) (lf 974947) (lf 1630343) (lf 1630343)) (node (lf 89464347826477860678582280) (lf 3219847) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 140200551833775) (lf 120410684874907)) (node (node (lf 12013756563) (lf 8523817073) (lf 12013756563) (lf 12013756563)) (node (lf 132504104607917) (lf 12886007872) (lf 132504104607917) (lf 132504104607917)) (lf 8412634141899923931268) (lf 14966988961)) (node (node (lf 102815008792731) (lf 3227943) (lf 102815008792731) (lf 102815008792731)) (node (lf 855785096552530070) (lf 131951596797976) (lf 855785096552530070) (lf 855785096552530070)) (lf 6241787981) (lf 1071984270166999238)) (node (node (lf 106113677893785) (lf 3178833) (lf 106113677893785) (lf 106113677893785)) (node (lf 855786745484361882) (lf 116561655005256) (lf 855786745484361882) (lf 855786745484361882)) (lf 8043744303020015894674) (lf 16175177933))) (node (node (node (lf 1286289) (lf 8121147479) (lf 1286289) (lf 1286289)) (node (lf 3020251173) (lf 1089553) (lf 3020251173) (lf 3020251173)) (lf 106115691421873) (lf 12839492372788570325020)) (node (node (lf 99516339658901) (lf 3318163) (lf 99516339658901) (lf 99516339658901)) (node (lf 12148170915) (lf 16644104312) (lf 12148170915) (lf 12148170915)) (lf 127007083520195) (lf 15369789603)) (node (node (lf 1946378261) (lf 3260721) (lf 1946378261) (lf 1946378261)) (node (lf 35737953542169) (lf 16912449576) (lf 35737953542169) (lf 35737953542169)) (lf 5436465227) (lf 57731273269289)) (node (node (lf 15235080355) (lf 3359067) (lf 15235080355) (lf 15235080355)) (node (lf 106115557187765) (lf 139652204838996) (lf 106115557187765) (lf 106115557187765)) (lf 52232641470487) (lf 69826572574823)))) (node (node (node (node (lf 9518817198302440767492) (lf 140203773452495) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1026919682161262724) (lf 3457383) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 35738356244535) (lf 136354877866086) (lf 35738356244535) (lf 35738356244535)) (lf 16711868617)) (node (node (lf 1433735) (lf 2072701) (lf 1433735) (lf 1433735)) (node (lf 3288719403) (lf 14630821978) (lf 3288719403) (lf 3288719403)) (lf 13356277955) (lf 69825364451415)) (node (node (lf 118208171548823) (lf 3244303) (lf 118208171548823) (lf 118208171548823)) (node (lf 103916265447589) (lf 14228267092) (lf 103916265447589) (lf 103916265447589)) (lf 12101532530700077023240) (lf 130307497681093)) (node (node (lf 2214846491) (lf 3277117) (lf 2214846491) (lf 2214846491)) (node (lf 1116998273120780468) (lf 119858981978166) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 1712209) (lf 136905372803273))) (node (node (node (lf 1122437) (lf 132507191877809) (lf 1122437) (lf 1122437)) (node (lf 819750800901554310) (lf 3424627) (lf 819750800901554310) (lf 819750800901554310)) (lf 106115691405471) (lf 104576584825608357357961290)) (node (node (lf 1543675923) (lf 8523604031) (lf 1543675923) (lf 1543675923)) (node (lf 16040452267) (lf 1187975) (lf 16040452267) (lf 16040452267)) (lf 55530505183301) (lf 122610245099727)) (node (node (lf 10330428900450345582600) (lf 3522841) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 93696104730989123407855638) (lf 17046839422) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 120410282221763) (lf 61029808365607)) (node (node (lf 12819095703) (lf 3260743) (lf 12819095703) (lf 12819095703)) (node (lf 105016045559963) (lf 138550948364346) (lf 105016045559963) (lf 105016045559963)) (lf 5839151123) (lf 130857051963562))) (node (node (node (lf 79791760605864921497911300) (lf 1007699) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1342097980676988962) (lf 3441021) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 9371810785588483047582) (lf 990912328639266970)) (node (node (lf 46730922074131) (lf 8389599297) (lf 46730922074131) (lf 46730922074131)) (node (lf 1466419) (lf 14228185172) (lf 1466419) (lf 1466419)) (lf 1630279) (lf 1712289)) (node (node (lf 120409073885339) (lf 3424553) (lf 120409073885339) (lf 120409073885339)) (node (lf 1515577) (lf 12080021544) (lf 1515577) (lf 1515577)) (lf 7315628109) (lf 1071984270166769830)) (node (node (lf 1335331) (lf 3375445) (lf 1335331) (lf 1335331)) (node (lf 33539064504365) (lf 126457259802696) (lf 33539064504365) (lf 33539064504365)) (lf 51132995510293) (lf 15906676909))) (node (node (node (lf 1417349) (lf 8523800631) (lf 1417349) (lf 1417349)) (node (lf 7315267629) (lf 1089576) (lf 7315267629) (lf 7315267629)) (lf 106115557171377) (lf 14832853149)) (node (node (lf 7822122132367603810436) (lf 3449251) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12282388627) (lf 17046757502) (lf 12282388627) (lf 12282388627)) (lf 118211393151171) (lf 1859779)) (node (node (lf 6241394717) (lf 3424565) (lf 6241394717) (lf 6241394717)) (node (lf 66524279119897) (lf 105565196386356) (lf 66524279119897) (lf 66524279119897)) (lf 5302214727) (lf 66527500738633)) (node (node (lf 1351717) (lf 3277149) (lf 1351717) (lf 1351717)) (node (lf 103916399665325) (lf 131955757547606) (lf 103916399665325) (lf 103916399665325)) (lf 12618104422856248573974) (lf 69826438291503)))) (node (node (node (node (lf 1204359) (lf 62129856946257) (lf 1204359) (lf 1204359)) (node (lf 56627600613411) (lf 3244397) (lf 56627600613411) (lf 56627600613411)) (node (lf 69823350956087) (lf 138554572243056) (lf 69823350956087) (lf 69823350956087)) (lf 2040021)) (node (node (lf 1695919) (lf 68726792364093) (lf 1695919) (lf 1695919)) (node (lf 3154468903) (lf 15436128358) (lf 3154468903) (lf 3154468903)) (lf 13624729795) (lf 69825364418591)) (node (node (lf 118209782210711) (lf 3391763) (lf 118209782210711) (lf 118209782210711)) (node (lf 828761849185206420) (lf 14630920282) (lf 828761849185206420) (lf 828761849185206420)) (lf 15638012103) (lf 128108474179749)) (node (node (lf 2080595991) (lf 3350935) (lf 2080595991) (lf 2080595991)) (node (lf 1531963) (lf 136351656640566) (lf 1531963) (lf 1531963)) (lf 132505178595529) (lf 1117020816129425608))) (node (node (node (lf 1105927) (lf 132506789224625) (lf 1105927) (lf 1105927)) (node (lf 31338833174565) (lf 3252619) (lf 31338833174565) (lf 31338833174565)) (lf 140200686117047) (lf 122610379350219)) (node (node (lf 3422740499) (lf 17114710238) (lf 3422740499) (lf 3422740499)) (node (lf 8781505959783715651750) (lf 1105960) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 117111478853827) (lf 140202699612319)) (node (node (lf 32437673631771) (lf 3178785) (lf 32437673631771) (lf 32437673631771)) (node (lf 105015777091763) (lf 102264782405656) (lf 105015777091763) (lf 105015777091763)) (lf 13893198019) (lf 108203214755541699262988326)) (node (node (lf 1318945) (lf 3457353) (lf 1318945) (lf 1318945)) (node (lf 105015911276715) (lf 117660629778496) (lf 105015911276715) (lf 105015911276715)) (lf 14698586323) (lf 62129722662957))) (node (node (node (lf 368657) (lf 679987) (lf 368657) (lf 368657)) (node (lf 11611234467) (lf 3441023) (lf 11611234467) (lf 11611234467)) (lf 35738356260897) (lf 68725718605909)) (node (node (lf 46732801155093) (lf 3162371) (lf 46732801155093) (lf 46732801155093)) (node (lf 3557187603) (lf 14630838362) (lf 3557187603) (lf 3557187603)) (lf 56630151028807) (lf 6778806339)) (node (node (lf 120409073868947) (lf 3162411) (lf 120409073868947) (lf 120409073868947)) (node (lf 66524279136309) (lf 13422362664) (lf 66524279136309) (lf 66524279136309)) (lf 15906480331) (lf 66527500755045)) (node (node (lf 3422871587) (lf 3490133) (lf 3422871587) (lf 3422871587)) (node (lf 68723570860061) (lf 139651399532616) (lf 68723570860061) (lf 68723570860061)) (lf 1531274456545656852) (lf 132507057823949))) (node (node (node (lf 1679533) (lf 2039929) (lf 1679533) (lf 1679533)) (node (lf 11879686315) (lf 12214902838) (lf 11879686315) (lf 11879686315)) (lf 869299194305118384) (lf 139103053766861)) (node (node (lf 1237015) (lf 3383707) (lf 1237015) (lf 1237015)) (node (lf 1482805) (lf 1187880) (lf 1482805) (lf 1482805)) (lf 7896134315035445444742) (lf 59930162520101)) (node (node (lf 10805813403) (lf 3359031) (lf 10805813403) (lf 10805813403)) (node (lf 66524279021593) (lf 119858847760436) (lf 66524279021593) (lf 66524279021593)) (lf 100949364644900102929465414) (lf 66528037642281)) (node (node (lf 55528894275619) (lf 3342687) (lf 55528894275619) (lf 55528894275619)) (node (lf 139100906021021) (lf 125358956118106) (lf 139100906021021) (lf 139100906021021)) (lf 14967038151) (lf 16175194319)))) (node (node (node (node (lf 1597587) (lf 62129722499121) (lf 1597587) (lf 1597587)) (node (lf 56628540137507) (lf 3285391) (lf 56628540137507) (lf 56628540137507)) (node (lf 69823216705583) (lf 139654889193596) (lf 69823216705583) (lf 69823216705583)) (lf 2040009)) (node (node (lf 270353) (lf 16980476092) (lf 270353) (lf 270353)) (node (lf 7449468967) (lf 16644087928) (lf 7449468967) (lf 7449468967)) (lf 15235375299) (lf 14967070927)) (node (node (lf 7896026205551422750854) (lf 3211543) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 34638441930775) (lf 15436226662) (lf 34638441930775) (lf 34638441930775)) (lf 15638077641) (lf 1044961022799544484)) (node (node (lf 6375858207) (lf 3522881) (lf 6375858207) (lf 6375858207)) (node (lf 32439015923739) (lf 109963645616186) (lf 32439015923739) (lf 32439015923739)) (lf 8855378520966094717072) (lf 16040960203))) (node (node (node (lf 581639) (lf 1085498367919390896) (lf 581639) (lf 581639)) (node (lf 89462576903014139050622984) (lf 3473785) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 105015911309471) (lf 121510733373595)) (node (node (lf 14161191059) (lf 140203706269886) (lf 14161191059) (lf 14161191059)) (node (lf 91882494649641645491191824) (lf 12214919222) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 125907840344261) (lf 1827037)) (node (node (lf 50031738707987) (lf 3293473) (lf 50031738707987) (lf 50031738707987)) (node (lf 101717107859607) (lf 117657945423896) (lf 101717107859607) (lf 101717107859607)) (lf 1679437) (lf 131407277777095)) (node (node (lf 10805829789) (lf 3195211) (lf 10805829789) (lf 10805829789)) (node (lf 855787295844221098) (lf 131954281152576) (lf 855787295844221098) (lf 855787295844221098)) (lf 14430134467) (lf 13429734148748914294828))) (node (node (node (lf 630789) (lf 1728691) (lf 630789) (lf 630789)) (node (lf 12550791339) (lf 1089543) (lf 12550791339) (lf 12550791339)) (lf 35738221944865) (lf 68725718556749)) (node (node (lf 86321931657363) (lf 3227907) (lf 86321931657363) (lf 86321931657363)) (node (lf 3959840803) (lf 15436144742) (lf 3959840803) (lf 3959840803)) (lf 98530627489893313900199942) (lf 13060754226330580041762)) (node (node (lf 981886983818403986) (lf 3309867) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 31339772715033) (lf 15301640232) (lf 31339772715033) (lf 31339772715033)) (lf 15906480325) (lf 62129454243913)) (node (node (lf 12013838499) (lf 3424599) (lf 12013838499) (lf 12013838499)) (node (lf 68723570810925) (lf 126458065109076) (lf 68723570810925) (lf 68723570810925)) (lf 14295802005) (lf 139104127590605))) (node (node (node (lf 647185) (lf 16712016057) (lf 647185) (lf 647185)) (node (lf 11879686309) (lf 12885991488) (lf 11879686309) (lf 11879686309)) (lf 869298094524989600) (lf 14832803997)) (node (node (lf 47830836387863) (lf 3178765) (lf 47830836387863) (lf 47830836387863)) (node (lf 31339638464533) (lf 12215001142) (lf 31339638464533) (lf 31339638464533)) (lf 1646665) (lf 13134568226422340206660)) (node (node (lf 10805813397) (lf 3506487) (lf 10805813397) (lf 10805813397)) (node (lf 106115288719513) (lf 136351522422836) (lf 106115288719513) (lf 106115288719513)) (lf 16040730831) (lf 136904835916005)) (node (node (lf 55528894341157) (lf 3391845) (lf 55528894341157) (lf 55528894341157)) (node (lf 139101174472877) (lf 138553095848026) (lf 139101174472877) (lf 139101174472877)) (lf 122609976533143) (lf 132507192058031))))) (node (node (node (node (node (lf 548869) (lf 16040911023) (lf 548869) (lf 548869)) (node (lf 125906229502117) (lf 3359079) (lf 125906229502117) (lf 125906229502117)) (node (lf 9298010295745849426076) (lf 138553766936676) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 1761481)) (node (node (lf 1433745) (lf 8523833435) (lf 1433745) (lf 1433745)) (node (lf 15906349229) (lf 14362001413) (lf 15906349229) (lf 15906349229)) (lf 6644342851) (lf 9298154428528259072156)) (node (node (lf 84023517546408279781031942) (lf 3326221) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11363464594523139899412) (lf 13422362641) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 12101424440460528091144) (lf 130307766132963)) (node (node (lf 14832607389) (lf 3522875) (lf 14832607389) (lf 14832607389)) (node (lf 136901614280857) (lf 109963377180726) (lf 136901614280857) (lf 136901614280857)) (lf 16040714439) (lf 136905372803301))) (node (node (node (lf 172037) (lf 132507192107185) (lf 172037) (lf 172037)) (node (lf 127005338427555) (lf 3482023) (lf 127005338427555) (lf 127005338427555)) (lf 96114251527134608588390430) (lf 1794139)) (node (node (lf 1450129) (lf 2089087) (lf 1450129) (lf 1450129)) (node (lf 16040468655) (lf 139271) (lf 16040468655) (lf 16040468655)) (lf 55530505150531) (lf 14967038111)) (node (node (lf 10330428900450345598996) (lf 3424537) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 34638307581975) (lf 16912449553) (lf 34638307581975) (lf 34638307581975)) (lf 113813212455107) (lf 57731273482279)) (node (node (lf 10671579287) (lf 3162439) (lf 10671579287) (lf 10671579287)) (node (lf 94905178124557991190806554) (lf 126456320278586) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 5704933395) (lf 130857723248810))) (node (node (node (lf 40134926082057) (lf 974931) (lf 40134926082057) (lf 40134926082057)) (node (lf 89464347826477860678565896) (lf 3375485) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 140200551833759) (lf 999920078253867210)) (node (node (lf 7748434236364146507923) (lf 8523817025) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 864788446912544912) (lf 13422362631) (lf 864788446912544912) (lf 864788446912544912)) (lf 8412670170696942895236) (lf 1810641)) (node (node (lf 120407194837147) (lf 3260711) (lf 120407194837147) (lf 120407194837147)) (node (lf 828762948696850582) (lf 136349643374616) (lf 828762948696850582) (lf 828762948696850582)) (lf 7315529805) (lf 1071984270166999206)) (node (node (lf 12953329821) (lf 3211601) (lf 12953329821) (lf 12953329821)) (node (lf 1548349) (lf 117661166649416) (lf 1548349) (lf 1548349)) (lf 1744981) (lf 16175177901))) (node (node (node (lf 1417361) (lf 8121147447) (lf 1417361) (lf 1417361)) (node (lf 7315234859) (lf 1187973) (lf 7315234859) (lf 7315234859)) (lf 106115691389105) (lf 14832853205)) (node (node (lf 117110136316053) (lf 3326211) (lf 117110136316053) (lf 117110136316053)) (node (lf 12148170899) (lf 16912449543) (lf 12148170899) (lf 12148170899)) (lf 118211393167559) (lf 1892579)) (node (node (lf 4093878299) (lf 3309873) (lf 4093878299) (lf 4093878299)) (node (lf 66524816023605) (lf 17046683688) (lf 66524816023605) (lf 66524816023605)) (lf 5436465223) (lf 66528037642341)) (node (node (lf 12013887651) (lf 3391835) (lf 12013887651) (lf 12013887651)) (node (lf 106115557187757) (lf 119861129461846) (lf 106115557187757) (lf 106115557187757)) (lf 12618104422856248672326) (lf 62129856897103)))) (node (node (node (node (lf 1204357) (lf 140203773452463) (lf 1204357) (lf 1204357)) (node (lf 1026919682631049348) (lf 3506535) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 69823350956091) (lf 138553901154406) (lf 69823350956091) (lf 69823350956091)) (lf 14430052505)) (node (node (lf 1695879) (lf 8389501021) (lf 1695879) (lf 1695879)) (node (lf 3288719399) (lf 15301640197) (lf 3288719399) (lf 3288719399)) (lf 13624713411) (lf 52232909938719)) (node (node (lf 118209782161559) (lf 3260687) (lf 118209782161559) (lf 118209782161559)) (node (lf 103915996881045) (lf 14362001425) (lf 103915996881045) (lf 103915996881045)) (lf 12101532530700077006856) (lf 125909316706469)) (node (node (lf 2214846487) (lf 3162431) (lf 2214846487) (lf 2214846487)) (node (lf 1116994424628740248) (lf 125356540198966) (lf 1116994424628740248) (lf 1116994424628740248)) (lf 62127843434569) (lf 9150666052579048063176))) (node (node (node (lf 1220741) (lf 132507057856721) (lf 1220741) (lf 1220741)) (node (lf 1035923583015338118) (lf 3473779) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 140200686117051) (lf 104576584825608357357961242)) (node (node (lf 1812111379) (lf 69827243663423) (lf 1812111379) (lf 1812111379)) (node (lf 12819226791) (lf 10200743943) (lf 12819226791) (lf 12819226791)) (lf 55531042054213) (lf 140202699612375)) (node (node (lf 10268893333) (lf 3162395) (lf 10268893333) (lf 10268893333)) (node (lf 93696104703966975552176150) (lf 10200875032) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 13758980291) (lf 56631493189671)) (node (node (lf 14966579351) (lf 3375433) (lf 14966579351) (lf 14966579351)) (node (lf 103916399648939) (lf 139650460008506) (lf 103916399648939) (lf 103916399648939)) (lf 6107586627) (lf 1941613))) (node (node (node (lf 684626317392527492) (lf 1007667) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 102816082665643) (lf 3359103) (lf 102816082665643) (lf 102816082665643)) (lf 9371806279240076607646) (lf 999919527894007962)) (node (node (lf 46732801122323) (lf 8389533761) (lf 46732801122323) (lf 46732801122323)) (node (lf 3691421747) (lf 14362001415) (lf 3691421747) (lf 3691421747)) (lf 47833655337027) (lf 122060556337312)) (node (node (lf 102815008776339) (lf 3457321) (lf 102815008776339) (lf 102815008776339)) (node (lf 35737953558581) (lf 12214255656) (lf 35737953558581) (lf 35737953558581)) (lf 14027432139) (lf 1071983720075411622)) (node (node (lf 2885984291) (lf 3391829) (lf 2885984291) (lf 2885984291)) (node (lf 33539064504349) (lf 131954818023496) (lf 33539064504349) (lf 33539064504349)) (lf 1531274456545771588) (lf 16980484301))) (node (node (node (lf 1679493) (lf 7986798679) (lf 1679493) (lf 1679493)) (node (lf 4094009381) (lf 12080021509) (lf 4094009381) (lf 4094009381)) (lf 106115557105825) (lf 121510733455565)) (node (node (lf 7822230218758660702340) (lf 3482023) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12550824099) (lf 10200743953) (lf 12550824099) (lf 12550824099)) (lf 127007486173379) (lf 1859747)) (node (node (lf 4093878293) (lf 3473717) (lf 4093878293) (lf 4093878293)) (node (lf 35737953443865) (lf 109963242962996) (lf 35737953443865) (lf 35737953443865)) (lf 6375989319) (lf 66527500738601)) (node (node (lf 29139809902627) (lf 3342685) (lf 29139809902627) (lf 29139809902627)) (node (lf 103916399665309) (lf 136353804124246) (lf 103916399665309) (lf 103916399665309)) (lf 103367511432038389123694614) (lf 13503584177088541343790)))) (node (node (node (node (lf 1335431) (lf 7584211025) (lf 1335431) (lf 1335431)) (node (lf 30239724216359) (lf 3309933) (lf 30239724216359) (lf 30239724216359)) (node (lf 34638576148527) (lf 139654083887216) (lf 34638576148527) (lf 34638576148527)) (lf 1745049)) (node (node (lf 927837191354318982) (lf 14020088513050138345532) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 4228243499) (lf 16107044869) (lf 4228243499) (lf 4228243499)) (lf 14161600707) (lf 12913148743045081579550)) (node (node (lf 6715326495144419672198) (lf 3178773) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 846776247694688404) (lf 15301640209) (lf 846776247694688404) (lf 846776247694688404)) (lf 14027399365) (lf 130307497435301)) (node (node (lf 6375596059) (lf 3408193) (lf 6375596059) (lf 6375596059)) (node (lf 34638710399003) (lf 138550679928886) (lf 34638710399003) (lf 34638710399003)) (lf 16174948559) (lf 1117024664621465800))) (node (node (node (lf 73735) (lf 1085498367919587536) (lf 73735) (lf 73735)) (node (lf 57727112241189) (lf 3375481) (lf 57727112241189) (lf 57727112241189)) (lf 140200686117039) (lf 122610379350171)) (node (node (lf 82814444134824463330082835) (lf 17114710206) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1450033) (lf 12080021511) (lf 1450033) (lf 1450033)) (lf 125907571876035) (lf 140202699579599)) (node (node (lf 50031738724379) (lf 3211553) (lf 50031738724379) (lf 50031738724379)) (node (lf 101717107957927) (lf 105563317338136) (lf 101717107957927) (lf 101717107957927)) (lf 14698537163) (lf 108203214782563847118569510)) (node (node (lf 35736342749209) (lf 3490121) (lf 35736342749209) (lf 35736342749209)) (node (lf 105015911276699) (lf 119859653066816) (lf 105015911276699) (lf 105015911276699)) (lf 14295916739) (lf 68727060930605))) (node (node (node (lf 630801) (lf 13651140118577370775602) (lf 630801) (lf 630801)) (node (lf 12550774955) (lf 3309953) (lf 12550774955) (lf 12550774955)) (lf 4362592317) (lf 51133398294557)) (node (node (lf 46732801187861) (lf 3187075) (lf 46732801187861) (lf 46732801187861)) (node (lf 3959873587) (lf 15301640199) (lf 3959873587) (lf 3959873587)) (lf 56630687899719) (lf 6778806307)) (node (node (lf 837756402579759250) (lf 3195179) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 35737953558569) (lf 14227767336) (lf 35737953558569) (lf 35737953558569)) (lf 14027432133) (lf 57731273498697)) (node (node (lf 6644129827) (lf 3539285) (lf 6644129827) (lf 6644129827)) (node (lf 35738221977645) (lf 117661971955796) (lf 35738221977645) (lf 35738221977645)) (lf 14295916693) (lf 132507057823917))) (node (node (node (lf 918828892453732484) (lf 8121147497) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 11611234469) (lf 12482723845) (lf 11611234469) (lf 11611234469)) (lf 869299194305118368) (lf 139103053766813)) (node (node (lf 30238247673875) (lf 3178761) (lf 30238247673875) (lf 30238247673875)) (node (lf 31339638579237) (lf 12080021521) (lf 31339638579237) (lf 31339638579237)) (lf 8486430125394151096454) (lf 55531981545509)) (node (node (lf 10537361557) (lf 3408183) (lf 10537361557) (lf 10537361557)) (node (lf 106115288719541) (lf 125356405981236) (lf 106115288719541) (lf 106115288719541)) (lf 14027448523) (lf 62129453998121)) (node (node (lf 29140078370853) (lf 3514795) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115557138605) (lf 126458467762266) (lf 106115557138605) (lf 106115557138605)) (lf 14430036119) (lf 16175194287)))) (node (node (node (node (lf 1597603) (lf 7583965233) (lf 1597603) (lf 1597603)) (node (lf 56628540203047) (lf 3309935) (lf 56628540203047) (lf 56628540203047)) (lf 69823216705567) (lf 1646745)) (node (node (lf 401425) (lf 16980345020) (lf 401425) (lf 401425)) (node (lf 7449600047) (lf 16912449541) (lf 7449600047) (lf 7449600047)) (lf 8338874188302428700867) (lf 17114587355)) (node (node (lf 1253401) (lf 3227927) (lf 1253401) (lf 1253401)) (node (lf 31339772698647) (lf 16107044881) (lf 31339772698647) (lf 31339772698647)) (lf 8560226109437932765320) (lf 1062975421309026468)) (node (node (lf 10805829787) (lf 3547567) (lf 10805829787) (lf 10805829787)) (node (lf 67623924883483) (lf 116560715481146) (lf 67623924883483) (lf 67623924883483)) (lf 1728595) (lf 15906463915))) (node (node (node (lf 1122439) (lf 1085498367650955440) (lf 1122439) (lf 1122439)) (node (lf 89464347826477860678582308) (lf 3506553) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 140200551866551) (lf 122610245066955)) (node (node (lf 10403111059) (lf 8523849849) (lf 10403111059) (lf 10403111059)) (node (lf 106114751783085) (lf 12482723847) (lf 106114751783085) (lf 106114751783085)) (lf 125908377215173) (lf 14967087265)) (node (node (lf 10404224882845128286226) (lf 3309861) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 105015642841255) (lf 119856968712216) (lf 105015642841255) (lf 105015642841255)) (lf 5436448843) (lf 131407277777063)) (node (node (lf 106113677910169) (lf 3244363) (lf 106113677910169) (lf 106113677910169)) (node (lf 855787295844221082) (lf 136352327729216) (lf 855787295844221082) (lf 855787295844221082)) (lf 14430134419) (lf 13429788193594314162220))) (node (node (node (lf 368669) (lf 15168323762) (lf 368669) (lf 368669)) (node (lf 12550758563) (lf 1106053) (lf 12550758563) (lf 12550758563)) (lf 4362575905) (lf 68725718556701)) (node (node (lf 99516071190675) (lf 3252619) (lf 99516071190675) (lf 99516071190675)) (node (lf 3959840787) (lf 16107044871) (lf 3959840787) (lf 3959840787)) (lf 98531217785703672605851654) (lf 15504023779)) (node (node (lf 981886983952621714) (lf 3178801) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 66524279136297) (lf 15435874344) (lf 66524279136297) (lf 66524279136297)) (lf 15906611405) (lf 62129454243881)) (node (node (lf 15235063971) (lf 3473751) (lf 15235063971) (lf 15235063971)) (node (lf 68723570810909) (lf 131955623329876) (lf 68723570810909) (lf 68723570810909)) (lf 121510330671253) (lf 139104127590573))) (node (node (node (lf 385055) (lf 16712007864) (lf 385055) (lf 385055)) (node (lf 12685025453) (lf 13422362629) (lf 12685025453) (lf 12685025453)) (lf 1597507) (lf 16980353229)) (node (node (lf 47832447000599) (lf 3195149) (lf 47832447000599) (lf 47832447000599)) (node (lf 93089501971846011145191444) (lf 12482723857) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 40136939708425) (lf 13134568226422340206628)) (node (node (lf 12684894365) (lf 3522871) (lf 12684894365) (lf 12684894365)) (node (lf 136902151184567) (lf 138550545711156) (lf 136902151184567) (lf 136902151184567)) (lf 13893198023) (lf 128108608659657)) (node (node (lf 88255274378863047984037892) (lf 3424613) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 139101174472861) (lf 139652607492186) (lf 139101174472861) (lf 139101174472861)) (lf 999917328870719638) (lf 140203907735759))))) (node (node (node (node (node (lf 286739) (lf 17114718415) (lf 286739) (lf 286739)) (node (lf 810742502000967812) (lf 3408231) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 9298023808193998979228) (lf 139653278580836) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 2040023)) (node (node (lf 1695889) (lf 8523833403) (lf 1695889) (lf 1695889)) (node (lf 8707709976289488486564) (lf 14362386518) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 6644392003) (lf 1826911)) (node (node (lf 100615582834835) (lf 3162383) (lf 100615582834835) (lf 100615582834835)) (node (lf 11363464596172608667668) (lf 13422960712) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 99135754491495030974873608) (lf 128108474425541)) (node (node (lf 8117414157133615939732) (lf 3178813) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 136902151184537) (lf 116560447045686) (lf 136902151184537) (lf 136902151184537)) (lf 16040845519) (lf 132506789388489))) (node (node (node (lf 303109) (lf 132507192074449) (lf 303109) (lf 303109)) (node (lf 127005875298467) (lf 3359091) (lf 127005875298467) (lf 127005875298467)) (lf 106115691405495) (lf 67626341212251)) (node (node (lf 1712273) (lf 8523735135) (lf 1712273) (lf 1712273)) (node (lf 11745452199) (lf 1187847) (lf 11745452199) (lf 11745452199)) (lf 55531042021443) (lf 17114587343)) (node (node (lf 10330428896601853558792) (lf 3473689) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 65424633159703) (lf 16912621692) (lf 65424633159703) (lf 65424633159703)) (lf 120410416455883) (lf 65427989127207)) (node (node (lf 12819095707) (lf 3211591) (lf 12819095707) (lf 12819095707)) (node (lf 105016045559987) (lf 131953878499386) (lf 105016045559987) (lf 105016045559987)) (lf 6107619411) (lf 130857723052202))) (node (node (node (lf 79790579942186610048679940) (lf 974899) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1400875) (lf 3391869) (lf 1400875) (lf 1400875)) (lf 7084410014100092207262) (lf 999920078253867162)) (node (node (lf 1220629) (lf 8523751489) (lf 1220629) (lf 1220629)) (node (lf 1080961229026328720) (lf 13422878792) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 8412670172895966150788) (lf 1810593)) (node (node (lf 102814874558611) (lf 3375401) (lf 102814874558611) (lf 102814874558611)) (node (lf 855785096552431766) (lf 138548666662936) (lf 855785096552431766) (lf 855785096552431766)) (lf 6241755205) (lf 8781695141208057757862)) (node (node (lf 12953329817) (lf 3244369) (lf 12953329817) (lf 12953329817)) (node (lf 35738222026805) (lf 119860189937736) (lf 35738222026805) (lf 35738222026805)) (lf 51132995625029) (lf 16980484325))) (node (node (node (lf 1679505) (lf 8523800679) (lf 1679505) (lf 1679505)) (node (lf 3288703013) (lf 10201636888) (lf 3288703013) (lf 3288703013)) (lf 106115691389089) (lf 14832853197)) (node (node (lf 117110136348821) (lf 3350935) (lf 117110136348821) (lf 117110136348821)) (node (lf 12550856883) (lf 16912539772) (lf 12550856883) (lf 12550856883)) (lf 127007486189767) (lf 15504007363)) (node (node (lf 2214830101) (lf 3375413) (lf 2214830101) (lf 2214830101)) (node (lf 31339638497305) (lf 100067638165556) (lf 31339638497305) (lf 31339638497305)) (lf 6376005711) (lf 62129454227529)) (node (node (lf 15235113123) (lf 3440987) (lf 15235113123) (lf 15235113123)) (node (lf 106115557187741) (lf 125358687682646) (lf 106115557187741) (lf 106115557187741)) (lf 12618104422856248672278) (lf 62129856897071)))) (node (node (node (node (lf 1335429) (lf 9372026984762097385646) (lf 1335429) (lf 1335429)) (node (lf 1368103) (lf 3539303) (lf 1368103) (lf 1368103)) (node (lf 35738356211759) (lf 139653412798566) (lf 35738356211759) (lf 35738356211759)) (lf 16711868569)) (node (node (lf 1433759) (lf 8389500989) (lf 1433759) (lf 1433759)) (node (lf 4228259887) (lf 15301910628) (lf 4228259887) (lf 4228259887)) (lf 14161584323) (lf 69825364451407)) (node (node (lf 100615985488019) (lf 3293455) (lf 100615985488019) (lf 100615985488019)) (node (lf 846777897163571364) (lf 14362484822) (lf 846777897163571364) (lf 846777897163571364)) (lf 114912455614661) (lf 130307766132933)) (node (node (lf 4228128799) (lf 3244351) (lf 4228128799) (lf 4228128799)) (node (lf 1116998273120780440) (lf 126456051843126) (lf 1116998273120780440) (lf 1116998273120780440)) (lf 62127843418185) (lf 1117024664621465828))) (node (node (node (lf 1351813) (lf 132507057856689) (lf 1351813) (lf 1351813)) (node (lf 1035927981061849222) (lf 3506547) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 106115691372719) (lf 104576584816600607743361050)) (node (node (lf 3422724115) (lf 115457101795695841518534718) (lf 3422724115) (lf 3422724115)) (node (lf 16040452263) (lf 10201653272) (lf 16040452263) (lf 16040452263)) (lf 55531042086981) (lf 122610245099679)) (node (node (lf 6789122479188201341064) (lf 3195163) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 93696104730989123407757334) (lf 98966247473176) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 14698520779) (lf 108203214782563847118798918)) (node (node (lf 14966841503) (lf 3408201) (lf 14966841503) (lf 14966841503)) (node (lf 103916399648923) (lf 109964048269376) (lf 103916399648923) (lf 103916399648923)) (lf 6107586579) (lf 68727060930661))) (node (node (node (lf 900799099506311300) (lf 811091) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11745468587) (lf 3383707) (lf 11745468587) (lf 11745468587)) (lf 1581121) (lf 1810525)) (node (node (lf 29139004497941) (lf 8121098305) (lf 29139004497941) (lf 29139004497941)) (node (lf 3959857203) (lf 14362402902) (lf 3959857203) (lf 3959857203)) (lf 56629748359235) (lf 1859683)) (node (node (lf 120407194820755) (lf 3506473) (lf 120407194820755) (lf 120407194820755)) (node (lf 31339772813353) (lf 12482723880) (lf 31339772813353) (lf 31339772813353)) (lf 13758980293) (lf 1908841)) (node (node (lf 3422855203) (lf 3424597) (lf 3422855203) (lf 3422855203)) (node (lf 68723570860085) (lf 136352864600136) (lf 68723570860085) (lf 68723570860085)) (lf 1531274456545771540) (lf 16980484269))) (node (node (node (lf 1417373) (lf 7986798647) (lf 1417373) (lf 1417373)) (node (lf 7315234853) (lf 12080685108) (lf 7315234853) (lf 7315234853)) (lf 106115288670369) (lf 139103053766869)) (node (node (lf 7822230220957683957892) (lf 3514795) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12550824083) (lf 10201735192) (lf 12550824083) (lf 12550824083)) (lf 127008023044291) (lf 1876069)) (node (node (lf 6241361941) (lf 3506485) (lf 6241361941) (lf 6241361941)) (node (lf 66524816023593) (lf 116560312827956) (lf 66524816023593) (lf 66524816023593)) (lf 7449731143) (lf 57731139051561)) (node (node (lf 55528088969251) (lf 3277151) (lf 55528088969251) (lf 55528088969251)) (node (lf 139100906021045) (lf 138552827412566) (lf 139100906021045) (lf 139100906021045)) (lf 14967038163) (lf 16175194343)))) (node (node (node (node (lf 1597575) (lf 7584210993) (lf 1597575) (lf 1597575)) (node (lf 56628003282983) (lf 3342701) (lf 56628003282983) (lf 56628003282983)) (node (lf 34638576148511) (lf 138555109113976) (lf 34638576148511) (lf 34638576148511)) (lf 16711852233)) (node (node (lf 1187857) (lf 139104127525053) (lf 1187857) (lf 1187857)) (node (lf 7449468971) (lf 16107217008) (lf 7449468971) (lf 7449468971)) (lf 15235342531) (lf 12913288357382577569822)) (node (node (lf 7895918115861830975622) (lf 3227925) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 846777897163456660) (lf 15302008932) (lf 846777897163456660) (lf 846777897163456660)) (lf 128107132035269) (lf 1062977070778040516)) (node (node (lf 4228112407) (lf 3440961) (lf 4228112407) (lf 4228112407)) (node (lf 33539064487963) (lf 139650191573046) (lf 33539064487963) (lf 33539064487963)) (lf 16174948557) (lf 1117024664621449416))) (node (node (node (lf 188423) (lf 1085498367919587504) (lf 188423) (lf 188423)) (node (lf 31338833174537) (lf 3408249) (lf 31338833174537) (lf 31338833174537)) (lf 140200686117023) (lf 121510733439179)) (node (node (lf 10134659219) (lf 17114579134) (lf 10134659219) (lf 10134659219)) (node (lf 26941189365801) (lf 12080701492) (lf 26941189365801) (lf 26941189365801)) (lf 125907840311491) (lf 140202699579551)) (node (node (lf 32437673615379) (lf 3244321) (lf 32437673615379) (lf 32437673615379)) (node (lf 105015777091751) (lf 109961363914776) (lf 105015777091751) (lf 105015777091751)) (lf 14698504387) (lf 108203214782563297027211302)) (node (node (lf 10625473221738958618640) (lf 3539273) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 105015911211163) (lf 125357211287616) (lf 105015911211163) (lf 105015911211163)) (lf 14295916691) (lf 68726792429645))) (node (node (node (lf 237573) (lf 1859795) (lf 237573) (lf 237573)) (node (lf 102816082649251) (lf 57349) (lf 102816082649251) (lf 102816082649251)) (lf 35738356162593) (lf 68725718605901)) (node (node (lf 83417800140907063963435012) (lf 3195139) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3691405347) (lf 15301927012) (lf 3691405347) (lf 3691405347)) (lf 56630687883331) (lf 6913024067)) (node (node (lf 981871590655615122) (lf 3244331) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 35737953558553) (lf 14362001448) (lf 35737953558553) (lf 35737953558553)) (lf 15906513101) (lf 57731273498665)) (node (node (lf 11208532131) (lf 3359063) (lf 11208532131) (lf 11208532131)) (node (lf 35738221977629) (lf 119860995244116) (lf 35738221977629) (lf 35738221977629)) (lf 14832804037) (lf 139104396091597))) (node (node (node (lf 253969) (lf 8121147449) (lf 253969) (lf 253969)) (node (lf 12684992683) (lf 12483338298) (lf 12684992683) (lf 12684992683)) (lf 869299194305052832) (lf 14832804045)) (node (node (lf 47830433718291) (lf 3211529) (lf 47830433718291) (lf 47830433718291)) (node (lf 31339638579221) (lf 12080783412) (lf 31339638579221) (lf 31339638579221)) (lf 8486466154191170060422) (lf 57731139018789)) (node (node (lf 12684861595) (lf 3424567) (lf 12684861595) (lf 12684861595)) (node (lf 101717107974297) (lf 126455917625396) (lf 101717107974297) (lf 101717107974297)) (lf 14027448519) (lf 66527500509225)) (node (node (lf 55528357437477) (lf 3342691) (lf 55528357437477) (lf 55528357437477)) (node (lf 106115557138589) (lf 131956025983066) (lf 106115557138589) (lf 106115557138589)) (lf 122609976631495) (lf 140203907735783)))) (node (node (node (node (lf 873787397950718084) (lf 111225344864161882050265136) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88858040197222780681601030) (lf 3342703) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 69823216672815) (lf 2039961)) (node (node (lf 663569) (lf 139104060407996) (lf 663569) (lf 663569)) (node (lf 11879702699) (lf 16912523388) (lf 11879702699) (lf 11879702699)) (lf 1613893) (lf 14967070879)) (node (node (lf 13745439023113) (lf 3277079) (lf 13745439023113) (lf 13745439023113)) (node (lf 65424767508503) (lf 16107315312) (lf 65424767508503) (lf 65424767508503)) (lf 1663051) (lf 1062977070777794724)) (node (node (lf 10805829783) (lf 3490115) (lf 10805829783) (lf 10805829783)) (node (lf 94905178124558541550665770) (lf 117660227125306) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 5839167571) (lf 16040681643))) (node (node (node (lf 1237127) (lf 1085497268139327664) (lf 1237127) (lf 1237127)) (node (lf 89464347790445215167578120) (lf 3539321) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 140200551866543) (lf 122610245066907)) (node (node (lf 12013723795) (lf 8523849841) (lf 12013723795) (lf 12013723795)) (node (lf 132503030849709) (lf 12483354682) (lf 132503030849709) (lf 132503030849709)) (lf 125908377247941) (lf 1827025)) (node (node (lf 10404368998033204142098) (lf 3162407) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 105015642742935) (lf 125354526933016) (lf 105015642742935) (lf 105015642742935)) (lf 7315497035) (lf 128108608413863)) (node (node (lf 10805829785) (lf 3342667) (lf 10805829785) (lf 10805829785)) (node (lf 855787295844155546) (lf 138551351017536) (lf 855787295844155546) (lf 855787295844155546)) (lf 14698569923) (lf 16175177957))) (node (node (node (lf 630829) (lf 8523817079) (lf 630829) (lf 630829)) (node (lf 837765199746654370) (lf 139269) (lf 837765199746654370) (lf 837765199746654370)) (lf 4362477601) (lf 12839352759550854397980)) (node (node (lf 99516339626131) (lf 3260675) (lf 99516339626131) (lf 99516339626131)) (node (lf 12282405043) (lf 16107233392) (lf 12282405043) (lf 12282405043)) (lf 98531217821735768159698950) (lf 1876195)) (node (node (lf 1286173) (lf 3211569) (lf 1286173) (lf 1286173)) (node (lf 66524279136281) (lf 16107044904) (lf 66524279136281) (lf 66524279136281)) (lf 8707854109071898132676) (lf 66527500755017)) (node (node (lf 11476983971) (lf 3490135) (lf 11476983971) (lf 11476983971)) (node (lf 95507501207548606221221916) (lf 136353669906516) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 990909030104334484) (lf 9298240007367613317292))) (node (node (node (lf 647215) (lf 8523849851) (lf 647215) (lf 647215)) (node (lf 15906250925) (lf 13422862408) (lf 15906250925) (lf 15906250925)) (lf 4765294659) (lf 16980353181)) (node (node (lf 47832446984211) (lf 3244301) (lf 47832446984211) (lf 47832446984211)) (node (lf 11363464596172608782372) (lf 12483436602) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 44535120453641) (lf 13134550210374361710628)) (node (node (lf 14832378013) (lf 3359035) (lf 14832378013) (lf 14832378013)) (node (lf 136901614297241) (lf 139650057355316) (lf 136901614297241) (lf 136901614297241)) (lf 14966972619) (lf 136905372803303)) (node (node (lf 99517413499043) (lf 3457381) (lf 99517413499043) (lf 99517413499043)) (node (lf 139100905971885) (lf 126459138850916) (lf 139100905971885) (lf 139100905971885)) (lf 1761493) (lf 140203907735727))))))
set_option maxRecDepth 524288 in
private def p2466246 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23bc4bf89d3044229e41e38943073d1c9e64d8a6d00520094393893f14f229d41e38941059e259c4b788f311de25fc4e98943073e212c4d5c5d1128b184c540494380520094204840d154222dc34e861315122a042d385d0923b1d3c10787730ec21db454a8a9113562a3246eca331285000e149874f0492083c091819301e6015c52f800114ae2a1422d8a99195229c40828c9b1236247448f8a6d11b22374470892f1216251409e813f059e32cc444896711e625fc001808105320e7c1e38a7904430df443e4003841e116c54c800314ae01fc11087630c1629f2654c20f08b62a643a782191522182c53e876f0eea2a3454a89ab8dba1c963f7874488b71d846608a90852709241078123032603cc013802500460a4c07e8a710e4a2a6464d8a6d08b609144a488e912d2250453a82e7068a0df453c845d88ba0c1a4a0cc9b196629b2420c2cf0605116e538820f00ae297c001800114ae0a344a088411356088422d808112122364497813d111204fa4a0c20f14e232a41468c9b14da015c01380250006000452b8cab108e21b4181822112ce250447988d912fe24bc09e8959073d32ae1078a7119520a3464d8a6d00ae297c001800114ae26ac110845b0102242446c892f027a0b3c4ac8cb9073e3266479897e88b7326c53685610e4e29e422d893f14ea0b3c64c8cb91092212c47989d7140a332249fc2e7127e0d2264cc5610e4e29e422d8457193629b41678cb9149e32624d5c0570002250446c892f027a04fc4448cac8e4f298452c837d068e10c421780948e4b0a4c09180270046218c3938724927f298452c843b08720252393c28d052603f4091819314be295c65881930e4e117c431893f131f23cc51a8878927f064c02b8a5f0002275c65d813f193e24b2393c28d0006295c1108cab127d0a4e124820f0246064c0798057004e008c001800114ae0a4c53881051232246c48e891f11aa236446e88e1125e263c4a289ab027a04fc44487271532326c53682cf1966259c4b488f311d225fc4a48245051a25646568221073e219c22b842499670b3c0138025060532b61078c9b14da0b3c4ac8cb911e63264654c40908ae0d1c1be8a7892b30ad40d9895899330ad40d9897f073e25661e2845b14f20df423d4727950a00a40138025004600140018a570e4e2114430822100fe0a3426f82451292253c47488ef139a26d42e8850915021ca63008a7c8e4f009c0118c990e4b09141ccc39912990a4e14985e3864e2a621cdc9cd0ba2180c54043278c0e2a12149c1930246083c10a8327043232fc5488a85052629f41cd8a5f14ae32c21cec8ef13690e6e193812312b226cc1ccc8ed147621e217ec7c711350a4e0148027004a32dc2748a370c0223a454089cd13f6174442786ff195109261078123032603cc0138025052609241cd8399073a32b4659821914e2333439287630ec21ca43938a7d1532326c53682fd12ce23cc4eb8a270c162a1466785e310a9333e2f2859f0c2e2a02666ca71032609241cc839b024603cc0138025004609144a4894d11d223b44b48a3b05fa29b464d8a991997218443c4cc989b217942b8872e996732b40c9829300b2000c52b8cb3198f2a44107812301fa0c9c5428cbf198233163038a9899870e0c43e4cc18e9e1db43bb8a8d14fa1b742748748997f2a1452f8029004e008c0028a57048a25344a788ed11de28ec4da8cb714fa2564284808109be242c4d4ca33135132de3058cb6997b29f426a8508997721b42d3868909b2179265cc027004a259c51a82fd14da326c65bc879153132d61ba8c9c996708844a088d912aa092a656c193195932c60408cab120d32be2d085d0995b0a4c02c80030496254c655c8d5193132a654686dd194f1df43a44ca58fee20f2651c027004a0bf4650c87918df31bc4b44c9f91aa24cc0dc49598052008c4ac4c9d87f211ea64dc2df06f20d1264cc93300ae297c22f81b892b314242b2850c8493016402b8003000204f412489311436256264bc2cf079e0bfa64aca4f1409324e2ac8074992312b437f4c8f8da21bf2646c4bf0bb60c541fb83f500e931de2a88c7699171c6c38c855b0faa01d2644c71b0e32156c2604c818b0a3202643c25d0f55321615887f90129320e3f787aa99030ac404a4c7f84f201d263ec5530c9531ee1a687511092210415c821903f21cc411e8a0518f3293c4a34c778aa622621d7c85b075e191a63ac6e310b931ce3fe88b298e327ec637ca49146d31b608080ff185531ae4bc8c69944a282a633c1eb0e3931961de81af0c8d318e0a9864698c3193c44e4c5f91da27fa62ec0fd0655316e10c8328989f313c4eb4c598766217262bc6b30d62025262ac8e912d20c02629c6e510b931463f888b4989f23cc4e54c39801607ec61c4c4d8ce601d2625c3f3186131263d287ab050a154c03a4c479862226a622c2ad03d1310e4048807012931064848c3f80c223f646c88fc91a7234c0054c3d8dd614dc3d44c3b801630e603088d3148223ea61bca35186b293c4b94c33937229044e14c318f9e1f3403a4c2f8a6a1ac43224c2d85c20f8c1de4c2b84360874614c00b0102235c5218908984f24240404c2591d6292a611c491091a1e8a610c5bb0b7a007a60fcb8306de2d3260ecc1d1806302c3a88c10983b30745ff8759180130763a987651811) (q (ReplayFast.packedGroup 6 0x4c44a24c218d6a210640588b289cb298452c805b14be00a4011802105be33b41ba83f9068a10bc218830f012a075c2b086a1184216442fe84cb09ca141453e432189d21d0a18ec84114d90c6e0138025004604ac183831f1245048e1568094800b2a140018131004a008c538800514f20c74204831b064204ac49188e912d2048c204841914ea009c0128303185a29b2496c05900ae000409e892d11aa0e6e4c383e0863f29244b4431d80060094011831f19460c74095892911de28f4303839b1531116e3af88788737083c43c845b14d10c7e01480250046211418f8865153204ac1cd89229947000c0988ca306be33124fdca4913f5328e0148025004604ac490892311e623a44b989cd0652214c16682d50ba229b453a8a8107c6180c54c8ca319ca2a82651c023004a04ac49088f312e60ca416a8a75059622f44a18a9c98af1f6403a4c43986a251a52aca3d135727d44944005800a2a124c6c8c515310016538835700060094011812b0262001449188e9139a251601480250d4617fc5408caf0ba2174c544859d0c9e191a471c3ef0779048e67d8aa0800b2a844628cc48007064c09880f30246000c4d580fd14e2310c53c800511c610cc213893b9542221c53a48e394c229644718a9d1102220c43f8a8914ea2a8417383c3116e0d241538c5691c7298452c88e314ea221c4448aa1151222d445b880918ad238e17383e90779234601380230e47343443e46638f5e1d4464744dd86fa21f4530802107f20b7c64d830f08f6075c13d82c70f0a0822212c77f0459001653c8a710366015c52f8001037224cc49a893b11aa23644718907125a26344d289e914aa04f409f85a7000a10cc550868b084a2a6426e8a9d004e25146878c9714d913760138025072a29b41678d14884b10cc5508cf3036610cc55088690812009c0128723072b298452c842f0862025401083f905be0dd423d830f068a09ec0eb8209058e08b43e885950ef2321441a400594f229c40138025000a2a641be8d0308ea29b41e28945060d00160028a9d19d601fe45e8aa0800b218c2d38a7914e2016c02b8a5f004e009452b888b1a3229b41678d1706060e544b3896f194623cc47789d713c6274c6888663000a1a2c20d862b0bca15ac04040059116218c0028a571542109446888b700fe1d643b8868709ba179268cc3f906ea11d268bc5a719d62a843458863004e0094676872394da0b3c181896712d223cc47489d7144e293451b85e510aa22bc43c84cb0d9e1c8c3f0874f0e862a4268ac9450605344e11d8a689a0b0b9c1a14c43935603f45388003024604c4013802518862a646828a9d1a1e29b44a283d9060d25164b788ef13a634444a24d0d8e9e3432688c029004a341a682c027004a34146878a6d06060c1c16582cf078a29d44a1ca610042250a687c029004e0094011837910fa184c3a78a810b3e17444e688e9129234361208a689887310c4d580fd14e2298452c88c51542110c22280951a171a9c684c8071165310e4d581310246000c07e8a7118862a844628a9901e6340c5368027004a34141838303078a0f1c16583bd14e934166828a689a0f167c2e84d0592d223a44a480270046117c11d4d0385be0de41a14d0192da090467fc8ed1299310e5308a59116e22d43548c4299fb21544b38a4f144d33ae5308a59116e22d435386a9012a20346758a9099f71a8c45b4cf58fba01d24d5ca850c0e26ac54280030246064c02b8a5f0002295c67a8a9108b233ec64fc105193e246267dca99081206cc09880f314c229644328a6907321d3c3b9876d0eee2a545468a7d0dba13a43a187fb0ff2025435281b099f31fdc45a4cf789de17f267aca990006048c6754cf3917a2a72674c86119d133c6340889899df292452349ab950a26ac6624caf805200946574c7f860625bc47789d318fd0e6e474839a99cb10b461649ab950a000c091819301e6000452b8ce5020a246446a893319d626ac5484ced85be0dd41a149ab80ae297c4d54ceb90c229a4674c76107313396534886500ae297c0008ce911e625cc19482d5027a24b446a893307321d846724399804e008c1cc8240849309244a64ce994c229640148027004a008c4a389cb04821d3c3b987610eda1ddc54a8a91151a29f436e84e90c021d0c54087fb0ff217442d080950b3a2a24673c6af0bf9339654889ab837226ac671c6a319c3233c6698a9499bf1d7c66ec60514f933562d98cd499b71fc44594cd98a6e193266bc67f00e93356332864692e323c44b84003800629a2669c7f7116533461fd8074999f1744666c8ef13a5330637f8cbf8ba232e64ff8a2513a132de4e98cb193ea25ba656ca49139932ae62f896c98ff17442ff8a80935723145504941949e293249fcc7110f1247651c8a229213134c39747278da21bfa149c9b30493289451d4003841e048c0c980f30052009c012824905261d3c00180fd14e2247454c8c9b14da1c9c484884b109a0c0c4b788ef13a626aa484c561041e326c53681b30262298402b8a5f004e0094010800114ae24fc53a813d05ce24bc1a2834911b20df4204843d121229e455080810536250452688f312ce0c1c1e283d9153a250e44e83c1113619fc2ae8c7e928321a445786870d16231c4608a89152a2a7433485950d9924fe64d8a6d12820b3c4b3896f11e6) (ReplayFast.packedGroup 6 0x29b40138025004628dc51d8a3d11d223b44778969129a24a4181830702560b2c1e281b30692083c534823b056a11da02bca7900b2015c52f8027004a008c46188bd152a2a741ca8a6d0a0a2a0468889cd13a623a4477892312de04ac1838cb303720f8449a88d994862622282c72915390e56012802319da0e540d9812b124e23b4534894d1909117600080031532009c01280231196233c54e8a950a0a29b43948a811a2227344e988e911de248c4b7845d02551ca633c87238f822262282ca610042141433e867f00ea178e3ec83ff113514165308021113a226420083ff1275139626a872e87331f04334889e80032a140018a9901e6178c2728a710a0a29e40008aa1086633ea000c0f300062a6454285e309ca29c42828a7906d6015c52f80250046000452b885f073223a4491812b031a327a1ccc029004e00944b489cd19660c0c53a82cb10a6109c2e88349150229a41078723073114161b5802500462314550872911ce1412394c029004e0094422884718fd13960018a9906d6009c012802310ca0b34181896712d225bc47988e911de25cc4918a3713a604ac43c80031532219407c872909ca2a8467d8409065232a453444e580b6015c52f8029004a22f40dc893511b227a42ff84e515011ca64628cdf12222a822f1c003153225142f147018f7e1c622f1c0031532178c538870114f203cc5368a8519da10cc5508025004622f44a18a9d025606cc1ca47238eee1ca2380c00315320dc454280f3004a008c3808aa10e46141609581b30d4614144708ce1152123864308cdf10f11c8e473886112211c06001898c8bc7000c54c872314f20d7c5428a6114b2178c550870115221a8c45988b70562202c21b80948a0b17fc54086a3005200940118a37147623a447689cd136614122f1c003153229b407c872314f20d7c4328a8500b2015c52f80250046250c09588c3037224e4470896314d2178c4ac8399042a0aec66349598eee33724a1c029004a248c47489cd117a2a741fc85ff150231842e9493b8fae01d2391ca85118a2a84391891199c62a42473c92911de28f443c8ce30c0a2a443af8a7c8a0b18142e885d314fa167432785fd0d9a132c2c5850491a30b841f1830e8e470d7c380ca690bc7086467444e58ba632bc33044dd93e60c9e04088e71221000e079832701fa29c400184dd14da32f453884dd14da213401380251a29137668183790bc6139453c8cc5086624ea001c00319d603cc19380fd14e2000c1a584e514f200846818c9b05be21f42178701153a0fe426e830f0d8e075c45187111a1d1c06079832701fa29c4001834b09ca29e408e86131502340c2198aa110fa1d3c21782df193634444e688e9135e1c8a18ec3cf0741000e011802501e60c9c07e8a7100061c0453c837d198a29d418e812b128629b41be8cc514ea0b3c43e874f004e0094011830312ce25a447988e912fe2524468820f14d20d1c122840912b20e824a1c32701fa29c4079870114f20df443e874f004600946628a75063a04ac0d9811d004e33b464d82df086610bc1078aa109ba2a745348241129e23bc4da872399462a443bf88bf15290c7601380251246249c47488ed12d22534391831c8e03009c01286131502178c5368d1113a2274c47688ef13fe25bc1838303078a0f641e382cb10a22a7453a8a610052009c0108943113622740bc87ad0aba01d438087dd1519347642c87a49a33054c1e149518fa601d24a5c3f9113924be51f8241072f23c44a8407f9472252a002ccbf1921000e001819301e6001407e8a71072e01fc54c47278052009c393492d897a1c5a03fc94500fd0c6e3e9883e80ff346453c8131004a008c0958923124e23a44768969129a29a46428a6d19660c6c53a83c5125a24bc03f4c8586ea0b7c5308a59004e008c6768345085e10c41078095048208ec3a787610ee60ad45488a950b2a321441e4c578fae315a68dc43319d93466431802500460dc40958927125223b4477894d147a2314550887914d21d3c01380230ec21ddc3b9876d152229f454a8a8d0fee1b743a2820f04760ad4686c59910790e5e00280fd14e2000c07983971a1a2a842728a790866340c6754d17984a273a686c0f30006001407e8a71072e0d2c08e84e514f234346754d138da21cba686c0f300420b7c64d8d03085e21f46868a910ef61dfc1138a95117e2a7426e83f90d8e0c3c4518d0f85060822686ca5900421c84116801903ae0c3c18983f70c2603aa682c4d519e71b443994ceb94da32f61b38a6899472964014802300421c84116801903ae0c3c18983f701d6185c65e44e586da29a21cbc027004a008c095892711da25343918a6d06360f141cb8aa1194629e41be843308e60d1c15a820f1a250e5e01180250256249c476894d0e4629b418d892311d225a401384e514f20df46628a75072e0c0a662c4271a091c8e013802319360de41078722994704c41e2892f14ea0f1c2f18a6c925f0b9c21e83bc89cb04c44608a9d09ca29d42f18a6d078e0c6a2f1cc9b041e343a272c2e712860f141f7831b14d90016001819301e6015c0008a57150a001418c81051232246c46a88d9138624bc09e85e309ca25161b98a6889cb0094011812b1246249c47488ed12d227344d98cb314da251453c8ced08662a8445e88c309ca2a724a2c8c51542))) (q (ReplayFast.packedGroup 6 0x28dc51a8a49149e27344eb85cd0bca127c25684d5162e2c6c36e87d11bfb1de438b4df59bde2cac05280a3069636744628b0308f60fe457b836915e50dc61b8835f06d62c0c57d8cb515ed37be05380a500c6019c6f78df50e9e37f459386851192184458f8b07196720f43af8cb29bfb23cc58f8dfb8ee62bca6f7c6bb0696353c57b8df91b622bec69c8dee9bdb2c0c4678dec9bf3018c0338b270d0a232c30a8b031a7e2bba6fac8631626169c35d806300ce21e451a8a4f13ae17946fa8b270d0a232446586110c2a2c7c5818b0715de13546c48b1b15f61fdc6fbc433117137d62d3886310f228d452789d70bce03cc2f286bb0c9e19e45858df5160e187457788e91bdf2c0c4678dee9beb135458d8df3900222ca479c0a7014a1d3c4794df18fc220ea4c7c98f12e532963a7875f0ee22c6c6528b1e9bdf22cc6f6c7f1163d37ae12e83c29bd3169c6c44de7814a028c2198de586fa11e26edc0a7014a376a6f1c43318a137863d687f11075377e6728afe9bbb1e043c38b1b0da22c5a6edc7f1107931e642a824118f2289a6ecc80f0f45375e17083bc9bab109c57f4d39814a028c69c4dd385ce0eea6e8c3c50f5a226a6e7c409116937360fc8c8e9b97029c052883c9b93029c0528dc78efe20f26e2c77b101d370e3d686fa9b83034c1814dbf84321cc24bbca3912ed36f65298a09947228226ddc1f905fe32ac6484db9918e2c0a6dbc7c11b6b230c58f4d6b90be029c05288790e9e230c58f883f0fa235ac58b4d3b81a634ec43c4db38f82226a6d8c0a501460d2c1ac8c9d160536be4628b02996b02940518cb49b5b019453281db040d36ae4ef89f512f536a64ec8a491451369e0698da586f22bda627c86d0b3e135425685e5189e17326d1c7511b43360c58f4d9f85be1b7442e48f3907a20fc3fb87d116361d4c58b48e98b3e02940518a35146e23cc47489d7139a36246ba8afb01a62bdc1ba8d1b08f62cac1fc8d9d917a2c9a69fc0a501460d2c1af8d3e9b37167c3c4877b160e2c6c26a85058a0a35d26ccc1f9060d36264388d889b2f0ae41214d95900222d26c9c8790bce364622e8a349b1f1ddc43c4d8d818e034c1888af69b17097c3d44d8981fa179a6c3c0831556030408b4d85939621c407e88f313ae179a6bdcd7b0601126e24d85389b07029c05287f11b031f0441d4d7f8d3a1b326bec59f0b9935ee22e896691d717040aa48d58b3e029c0508a4d14a623cc47589cb13b623526bcc7e1116535de1be8afa9aeb167c2e74d7398e21bf26afc2270e99345e1138748933719a444e48f18d721b32212c8f1133508e668b889482432c0c5798aff1aea031c3038b0f03d60214555806314ca04741b68d731abe03cc07e830f15f60f1464d8343041e102443e874f047204841218613057203ac58f8019084908e61b6812b047211826bac1eb0146028418982cb05be2bec1aa840b065603cc0978aef1abe331a6b9c127008a35c630d8b069adf03f46b6c2d50655309644a8c2513f935ae3b68af29ad313543994d6786ea11ea6b2c4ab0df5358e25184cd0a1135862d488d29abf0b2c16f8afb01fa102c1954d5d8b46169461d4d5b80c62994187831705ca03aa6acc77f10f9355e0948d5592e6293c4904925954e298404b80cb01a230ea48ec91d1249354e2f484fd024d235e52188d6988331040404d5181fa0cb26a7c0a501460d941a98d3f1605353606783009a0f034c6834ca5814e029465248fb91f601826a5c6870d9935262cf80d30b9d351e3b58d45895a1bea6a1ccbf0df523562f285d10996127c28e48d391aa234a6a0c4d50bc934fe69c8afa9a7734ec51e4d3d8eca2c7a69dcccd0b9d34e621984789a6f034c1804d35895a1bec65c85cc9a67217424c8d1f0c6e22624dcca41137134c6246854f098d34be2d9864699e334b466887d719e134b644e889b0d06315a695c6d10fde302a18dc597063502fe05f811499a30ff46684d298aae155438b4d278b7216c43424d258ff608943a24d239a4619f43ed88989a4733d4690c899113619fc6684d1f98ee14e268ac8b3116e10dc640494389e2250a687c559098133ae2dd84ef19d61d0c2fe87fb0ff2044c04a4ceb803a13bc3a187490ff608aa674c60717cd338e30d8607178933863b1875d0eae30042cc8bc899bf15642634a5794ae337c5a987691791337e3ba876716b533763fd883c998f181c5874cbd97ce1d445f44cb38fee2c6a52bca571801321662687db0fba3212657c74f005e00c453f87630ede32a65498a8f19471b7438d4c9f989a1f643eb8c85932201d463fc3fd1139313644c889b07f62642536c36714d301140954a57979a1dbc5af49e9936a2f2c3b78b5c936b1d543ab8b529367067c0d58476932319d4626498d886a1ffc45c4989886622da4bfc3f9062125a6273874292c71fbc3a14959907e25361528834928b28944d949438ff21d0a49dccad146d24e6140807492530e1443e4911995a174a477c20f068923b61a5887c91cf23cc502873291c328e44ed4505989e179222eca4f13ad0e5615c824480b332544fc400380b22a42000c0031532251400040598e4e2a3202bc90d14362642000c00101fa29c40018a9910c603ec0798a6114b2117453c8057154210cc02c8879116e22d435486a7012a1ffc4068a950eb22a4202cc43319da) (q (ReplayFast.packedGroup 6 0x29044d24e2385aa10641d04e219c4221ac4388bf09c432e244348b969c3f2e044388b9e9c3b218c4328b889c37303c4348be89c33089c1a44e178b6619bc44e8d2f1c2b1914142817718ee01d268bc6e91a2d384e07e85e89c2310ec6404e0f8d061a0403a4cd78cfa335a706c07100e6100a705c313061e06040754e09886204241a14c899912381e018871a9a6b1b4469a49ff87f227fa702c35505aa102c1944e0385962172514ca2910a9048e02081229c031fc46f74dff8ffe10fc45a4dfb8d6a31ca6fcc7850e3d37d622288b69bdf1a8c4594ded859e0b345c04de583f236bc6e64dcb835617f26dac1770c95241e52089069b5f32ac17f40598e5e016437d4da990aa36a42f24da3805a00c42ef4d9d899635c2486c0810206243450d891e9a9f0b3c17f4d398696353c69c8afa9b37173465c86fe9ae303cc2f44a4d887a0d22523c86d1499289650285e48f6b019c33480670cca1ed2505c3cf149622524e6c2cd18b9225e3a886fa8f6b2c9c6638897163621b435d864f1616167c30f861b15de2c1c26a8d71162e366c58f875b1416289439788490dae1b643da8a4913b217a445f8d9d16551ed605280a3139a291c2e685cf119a12a4069892516062bdc3da838308f60f1444a4d9d81fa2bec6f388cd160528963f087e311662caa505c59f163621b40428aab140e282c5248a25139a27742e785e9018e034c07980fd15ee2bec64d82df06f20c4c101822c9b372c6c2cf84d51ae22c5c05380a50f0a1efc41f4d71895a1d542e689cd149226bc284804515e5225e6b88cc70d76019c6f98b2b0cd22c9c44b85e1010a0194555808709f6366c3f788bf163d273e51c89ce9b371b943a184f3003a16fc29b87ab0c9a097c1dc885c912f1aec3bf8b1f194a2c9c45f88969b1b0b9c42e49fd947227f26adc3831605331e6ad8cc7164526c651c89b09ab7356c5958ca51b3925f64ce897c9b171fbc6e54d5b9ab62c7c35d8cda8f431e841e140c3818605526c3c2df10b935de36887af1a89356e65288c9164d32c625685d2994b19a40334a4d8bca1cbc502cc6913b927fe1f7844693af35dc23c49958a721e8a471c6df10b9235649d85cc82430b9442e406796261aec03180670c9e04845878cc70bfe18143048b2316161a145838aef0b420dc446a8b1711c6360c32785ff16161814583860915de1aec2d0837111aa2c5c47187c70c0a2c1c652860915de0dc42ff8b0b11360f144ca8af701a634ec2e7884713a7274c6588300932b226c58f83f9119e2c0a471c5a1165636d442f8371014e02943e8883f11361d3c69d8af707f236ba46ac76b095a17344e68a49146e332c43c8b1b10be225e6f98b2a82432c4c35d806500c62994033864f0b4e235459186130c3e186c585868515de2c1c0908b17095a17344e589d1149e28944eb89e3140a29344ff88e316562214434868b0bca36243158c4f09962bec28f8b1b132a372458f87670dca1d0c3a6887b044e2bcc10487a30f5a225c38181f91ab62bda4cacd8915f621a405280a30fc222bc20487ef163e231c6f28b0291c722cc3f08801163621b426a8da31a251c266d5832a82432354591806700c6184c342861b160e187c5778b0b1626169c04280830c9e0484595888510d21a2c4ca8af7193a2c0c3848afb089603f41ab8d89082627644ef8a4913ea27944bd862d065604c416582d511c62bfa384cc9d165621a457785e1010a020c327837905be21f46cd80c71b1a0c4c1f7870910ba11246c38d02932b21a40698d751b36272c4e68a4f1492275c52689231b12179457d84cb09aa2c6c43e86dd06fa1d0c5798b030fc229b422c88ae82432354591861f15de019c03186130d0a2c2c35d864f116e10240908de715f6327457b83511329327605280a307063272090c06700c6235459186130d0a1aec45b84090c362c1c30f8aef1616193c581812115fe10f457d8357132a2bdc6b5c3ef05f9276e00c801d0b85265607e887101a60b346ba832b12e730d44e5412196061aec45b80850106193c1c9844713b635d44e589cd13a6293c52489f512e6248c4a4899512de048457b8363078e34ce167830082432c0c1bc887d0e9e1e143bd8b1f16362bcc436836d05720114090824493b702140328087018e034c57b837905be0c44189887d112e080c3848d331b15235658986bb00c6019c32788d50d162cac6b589db0d0936c63c3883e9b430c9439a49db93b622ca6b7c8f30eb22c7a6a7c34b1a9e36c457b49db9616169c4ed861d1ade0d2c6a78af71b622bec69c8dec9adf2c1c652886310e621e451b8a49139a173424f84ad162e1fc44008d6e9217242c0404d6f8f8e1b7c3ca871693b72c2c2d38aef13b62c0c4678da093b7360c58f8dfb06e2218c05280a31a7621e457b8a3507f2293c23b897313b535ae58988d50d162cac35d80a7014a184430a8679160e2bbc5938df91192232c58f8b031ad632ce3a78cb29ad7218c43c8a35149e25cc4ed8cb58fe222e24edc409086610b457d8d6f15fd23a626a85e891ab2c4c2d38def165622146fa88630bc2020c555864f1186231445e8b1f16062c9c33c8b0b1ad6187457788d50e9e21e469d88e915ee32d408c48d5814e0294051883f1b96225c3f08477081222bc52988d51472034c4ed8af71b1232d457d4d6b9616218c3278b071ad6) (ReplayFast.packedGroup 6 0x3b4626a8a469d9f10641954ecd8b0a13ca765c6dd0ef61d0a764c41d08363102763c13b18753b1675d86830d0234866188d2096272c4c00b8013002a27c2761c97d06513b0616789de9d7f2f8c4348bd4937b26f42904ebd910e22245fe4ebb913222741fe8c309d730ba41164eb78b9a1eb432788989d6b12bc2e64eb38a423ac646d89bc9d5f1b444ef4ead9d5a0dbc1b28b4a9d5b2d441b48b6a9d573aac1ae836916cd3aae5a5835316992aae1e38aaa9d530b541944ea7849e1e9a752c6b50d6e005a751c25d1c493a8607383f706213a7e07e85ea9d3b3a745a6837316613a761af835d16593a6e0d481569d330dcc02282449d2f301c74ac76d16c93a4e4a88075097e1c72748c2ab055e07a2747c2250e993a3612e8e650f493a2e73287a29d13024c2bf8e878f562a7c12f4e858f021d0a08cc1ad02313a0e0d481549c0f00bc7034e81805e00b41894e7f8dda39f6171885c9cf7220c43f8bac9cd316d4375885c9bcb06b408b4ceb9b560cb208dc1ad02352bae373874295cf1da43b98c0295c70c4418b82e3041100f6050803c95bf2b7c5a6835716592b7e1b6835516612b6e006800f05e12b5e5c68ab316cd2b4e59e80fd17152b3e440888317412b2e163827f158f09cc3d24ac380e2055255fc02f005a0c5a55dc04300821d3255bc7a3153e1f7a545c1d915152ace0fc8c96955f0c4c188828104112aae167836103f20bfa554c53709392a7e3d182790f552a2e13a8206932b308c36f84bf132929760fb8c8e94b31d5c6f24a4f8dce33aa00fca97003d29265438a4894872a0c5214a4194f6290251cca73147128ce54f8a3294632a6c5184a2f954628ba516ca7f145928ae5378a2a9453299c5144a279526289a50dca8f143527de53589f693eb29dc4fa49f1951627c204aca650129279653289e493c7298c4f1403394b600ca4c9c021132500f6015803c809b00ac02640238132008a023c099008d012e04c804a804700d40114047806a011a025c0350095025652e8094802f005c04a4015802a0252009c0130129007e56f801e94932b3c00f4a439596007a520cac3003d28e655d801e94672b9c00f4a3195c6007a517caeb003d28b6563801e94572adc00f4a29955e007a513cadb003d286e56b801e93ef2acc00f49f5957e007a4f8cad3003d2796555801e93c72aa400f408b8116007a044c089003d010e021801e8083010400f40338066007a4c9ca59003d0236046801e807f00fc00f406193260182005c993001502064f8808091cb286c47248df9436237a46dca3311b5245e519891691f328cc47c49bb948626ea4aaca4312a9254e52089529233290448c490f9472243a4efca49145102d652480b4938329244f2498194922602482ca4f120915ce5278572933b293c4f14985933a2612495c99d125512264fa8488933f27d44ef485594622152489ca2f10a9243e5158854920b289c42a4901945a215236dc9f70db515ce4e085728913267c24440b5922602d2040c90f01010186482806091ff23fc03048e592020182005c8e50015237e46f800a91b7236c0054c878dda321a646c0311919015e3f180569c5321b47144dbb8ede36ea02cc6d100b134d63aa8d3499d7005c6754cc990da3322636c03718d930ae01c8c2a9aef1d6c6bb4d3b86d634ea68ac0431a29386636f8e689c2721c47094e1180863842704c2e91c3137361bd8e089a4b1d5c6e64c838dd2349215dc09d0575137e3728c828373026c0dc41b7813606da06cc02501b107f601381fc820b00dc0824103806e040a10fc039043d136e01d84da896300ec26f4049805212c2011c0230091011e01180468b23027c2c8404b8046012a06bc02501ad343e1c188d099bf00c468744f98062337a05fc03f017d13ce02184f289ef010c27b44f5808613e2262c04309e9013e01884c4807b00f4027459b814e166a074c02d01d103b601680ec81d700b407540ef805a03ba163c0a5058d0b1605282c48593029416441c981460722026c03d009932060218c80822b00fc08a4117807e045a08cc03f023108c6020823084570104115411b807e046a260c031098103c601680f0841b00bc106422f808208ba116c0410459131e01884c6898700c426144c980621322104c02f0411082e017820a840f00bc1034d31806234c273cc5350c8939de278874c9ceb1b340e386229ce714d43d14e71906e15ec41f4e6f89161d22736c20f09961d224b5ca3912d539ae0b984749cd31f243d1854f0e2d399e2d38bd49ccb1f0c3e280749cc709541dd4907920e0202730c5290f45397e35388b69cbb1a7445b4e5b8d4e22e272cc68711710a7614e829b0651395e06783dd06013956429832c920701844f889029ca71a2c728c5a70bc9393e42786fa9c9b216c1de4e4b906e155c41e4e49834611e2723c2cd10e203f41a8832d1b5617aa722c1c508ed235e46b800a91fb018447e895e9c8734741dd4e41851e0a3419441c387ce070c23a4e3f99ae22724d0ca43134138f61f4889a9c7707840ef83ba9c731eb436f87189c6f03f459c4e3584ea0eea3f2c8011175108e437821b0db21cc202bc7e50fce020402b84229c6709741dd4e31896a1c5a714ce290e5d38be45f8be09c5b14cc24e4e2b8b4e2f5a714c84f0bd1389e25d87169c4b0f0c1dd8177189125463ea8950934b)))) (q (q (ReplayFast.packedGroup 6 0x27dc00f8a2b008a3c041b381f91c2e206c12250358022003c0068d891a82179451c8a93099640d281ec1f913ed40ee008806d005e1bbc78a8f86a0732a3c3e38f86a06f12b40fc8d9aa06b216419a887b0e9140ce10c89f6a06322dc45982b1088240964038094a04310b42198adb20424092817c42d116d40b639980fb1dbd40ae3d7801ea05312bc2538c3aa04f202404a502587062afa811c57f0c954086008800f001a2b6c184861f203228a280fc00f001a0fe41f482f0a03b202445a501995b629dc53982cb0022003c0068abf07f229ec205835720321a1c80d86a31491406e5328011001e003443880fd065625ec4cf8d891e1e169c5218db513e140665398adb157e0fe453d835714ee102c16588b30c0e184c30d8a87150629fc2cf887101fa0cac4bd899f1c2613544008a92a02f072436081a1116d35064368d40a02b1f2c3e48074a027086436b832d01fe236a808c86d0bd228143994457843203f443684d50ec6011470989dd13c233fc495897d048604a422b832ea01f13540228e131f02142a806c4d709b230a2805c3ff080201d2649c89b11320ffc2008c929273226c44c8719030a24e2229c9cb13aa30d4495832b08a60492802c3f107e64012804c32b200f25f442a50059c1e01d42ad8898a0071efc41a50018b3e034c4e985d09fff05e41e04ffd8656315662a89749ff70ef413b83c29ff30b343a886d11a4a296410c89f907b2325461a8731065a0ca40cb80569fef23345e04ff587b20d840fc89fd93fa25ac7f9c6fd1fe3214417f4fef895a16847dacfb50df530e60f98c3892c71b944b14fed8daa0b444ef4feb86f20d027f4c86f186a241419583290dae03d407c8c2a9fcf0f3c3298fe5860232dc2e748d1870223427f1c6b5101622ea08ac1a50229066e2b6819b184d0a66195829906593f862d484cd0bd13f7e06482d306013f7638887130abd3a1e42c8e869fb7005400b803e9fb306042024fd7897e37f27eac09f013214345824fd38d162f9a7e8c2c308ed3f3e2d0862c9f9b0b0c41d4fcb8c122d1a44fc7c1113d1d963b28b5a9f93034c0934fc782523f1649589e083a3074411e4a15920628527e1c5d11f8333344894fbf86c634da288c5110916130a0b5c16b0371137626e86949f7b124c2be84f29f7732dc2e84fa9926a06e275dcebb0cfe3ea27dcc6a50d423c1a7dbc0c70ba13ed662f89009f6700d401c8ad51f6307e41204cc78146029c66386cc99eb1f6c67a4faf9e4207e458a4fad838e0dec23a4fab8952140a7cecf9d1f4f1b7c7d34fa99d76311c1fd8cd69f4f00bc0188ef49f4b00ec01b85e89f4723d40114fa1848a090414682ba9f3f18c4315813b026a194461d4f3d859e0f3479e4f9d85fa0ff46914f9b838211da125c6510b9902c64ad80b104953e661b4836117793e5e397884f0bc93d961748f6485230a4414d82429f2b08647544f938db2084c3984f91891a3e3e2a784c29eab1df47aa4f8d9f02140a7c5c5a10b993e0e2668f82851f0a3c1214f898a9e192a7c3c7190e3a1e242604f8586ce34da7c1c5a90bc9285650a87ba9f0311744d64f7f8b3e17927bec3671a9a3b5c61f4f6d9eda19127bdc4bd0f0e3de63df87169eef1c747baca8b0f513dce2e082eb10b93dc63bc86dd0fa21c627b7c0450a113db60d4864a9ed70ba47b4c6ed10b93d9e114874c9ecb088c1a040e982ea02e40744f638996142a7b0c1ed0605353616783cd1a993d7e63487348497092c1d24f5d883a106c6134f5b8f722972767c2d51d9d3d66254850c9eaf2bdc0098017002a28aa7aac6dd12593d4e29089bf00c22a940054f51832602c409f418f832e063c0944f4f8da21d5c37f4295852a092a32fc65f11ca27aa7a6c01513ed3d2e00a8a30839b0734131824a9e93031c1824f47815616ac2f34f458f0a08827a1c96f1356049a7a0c1ed18753cfe2d580b10bcd3cf606a83049e77169406685ce9e7331a44804f378da236ea79ac56f0bc93cce3dc87b718753cc65bc87e316ed1f7644e889b0fba2642190c78106413cbe36a86d311ad041605881049e5b077c12f4f2b8b3e2fc2794c9d31ae93c9e48289f90df93c9617482eb145d3c8e11384f11e0d3c8604c809d04893c7e256876f0b9a213c6484f1d85220a6c11e4f1b890a277a78cc5cd0d9e127c38e4f17895a1c0a63fc67518fd3c563e38a8e9e271f1c44c4f118dda094c3d24f0f8b3e179a786c59f121d3c2e16783cd1e1303541804f07802e004c0204f05808a090a77ec6dd0f7e3bf2781c6df0f961c72780c0450a193bfe36e8efd8ef21c6277dc7c7180d285e0fc86d11a4a1fac50b4e838f8e2c5a70bc1f90e05385644e88991c2a191a690cebb0ce619d46904db58cde22643e3866f113a226414285b31b46385c6da818100ea31dc32580b91d0536d614285b30cde368c2ef86170ab6130c03a848d1b693be636b8ef78db230a277ac7c70e393bce1b48ed7859e3b5a778c3030b93213c2e486fe9ddf32ac1814eed8ef6328a775c5a30b4a234a774c76f19213b9e0698b2c8b5f16bc46d4a178dfe309c2a48c3e8d071a0c61847bd8f7a018450b4ee596322b646204ee38eee2f22770c5ad13bd3b7e10b821318513b762c5883a9db71c6c38b8283040d3b6608683429daf0f2c0fa82fe9dab127c0f58ca29da708ac00e81d71911) (q (ReplayFast.packedGroup 6 0x44007800d0236007c0368a31119228ca190c25b0f49046e5328aa3064229ec008800f001a01b451888cb02361f045194adb919628ca532c32120951bc64628aa282370c8453d811b0022003c006806d146201ac03488cb1466226c82d8309074e100a199c011001e003445988b50d0e06bc2048333152610d45398381012a28a435a9047150d0c86008800f001a0c84551811b0de20b7c1c08a7314521fc445988b50d0e06bc2048435208e025435a8a488de30c845518a9318a10c86008800f001a01b4518904d0e460044007800d00da28c442f864f117a28cc33c8669150627c42d0811b0022003c006806d146229943e08f9d11362a3c184901f14560dec51489f70eda34ea0dfc7ef0641068e65689df0de2173208dc011001e00340368a3102362a8c826800f002200340d18a43006200b442d86790bbd046e08d8c5120aa417c018802d10b60034008800f0346290c2ef87fd0d7622ca0d1c11b037e419c55181a3152622d445b87ff0ffa20947248094952710b42198ada834706fc8338aa303460044007800d00da28c4432886114722a4c703c43319f1068e0d18859006200bc38e8a8f001e0034008811b145601b45188e0706d229aa703ce070022003c006806d14620b2c43c8a37063e40e417f41a3a0ce2a8c0df800f001a004408d8a2b078a226c51983cf13ea10b46ff88b5116e11d43fe81a30129419e7038011001e00340368a31023628ac1658859006200bc42f88bd146627dc1b487c10e3a226c54783c503f2328665082fea0cb28dc43c50638fa22a3a703c011001e00340368a3110b21d3c7039061951e414e3b68a6a837f0044007800d023628ac53d81bf078a0f646d98a32a09f06bc0d483be837f0044007800d00da28c408d8a2b14f60d948278aa320b6414c53381bf20ba417e04a8dff08862b6a82ec6a718e506fe016802b037e06ac097505b916a22dc82cc7ff0ffa415e3548094a0a7003c006801114560b2c82988b318e61ffc04a90558882111456d50538022003c00686870d461a9c3548a87012a35ec2218a38a0a34124459504f8022003c006806d118a28c208dc11b1546412c08d8aa30022003c006806d14622afc1fc904d917a28ca825c011001e00340368a31208b231453d411b9c02336c543904505be29cc016802b001a1a1c08d904714ce1b0409750498ffe1ff404a50478022003c006806d14622194165885b006200b407e835f065625ec4cf8d891e1e169c52189f10cca177a822c2df14e60b8453b84090832314455150438e8641063a487fb045537c6368821910de3aa44ba897913f633fc4a28c690df6090c28687310f5a0ad42c58df0a07f1b4c36a88d29f7712b46488303109e3eea81ec9d30ba536be6d78e16a07307e453542f1917e007a0cdc6d30daa30ea036c60705960044007800d150e0bc43098a830b3e066c515861f1452034c0368a8f0c3629fc25685d113aa25c481e830280db003c0068011033628ac3098a830c3e28a40698a8700da28cc2cf82f105962164018802f0e361e243bd8a7f144e27dc02284d520623e141e789f505ce29cc07e8e131f8b3f14093503189aa01143a780d30b3e25b44b3896f128a117466689ab0a1635042e78a6d2033162c343864f03661b327a1cf430605066e81d861315060b2c54382df14e603f443882f105c229dc0cd838314f6102c195897b133e167c2f484cb0022003c00689f714e60bc4543885910f6186c53f845715263c563a1881d8e922014115419b801a003c008806d14660b8453b888305be29cc1788a87059621f43a786130c362a0c53f859f2032272c4a3819b151e1dec3c28a2713ee007c0228219201e2074121419b8b3e1d3c4388a6314b600440078021001a12b478a8a930efe27dc00f87af1f6a1b4c36a819b0e0607dc2e88d7d01a2032c32d8c3aa0330b7c53980fd10e20b8453b82cb186a11741958d890812106434388b71545066e2cf80fd10e2298c52d802113f2280461a845d199a0cac14c8d891c2617440cd80cb11ad3c5643886d109aa0ebe489899f1c250bc6006800f00220bc453782df14e6187c514835b14d50bc678a903a80db2a1c165885b0022003c006806d1b46226444e8a83078a40e430f861b145229fc1788a3905be28ac1d78f1586ce29aa1d7d001095a3c52178c89d078a0b2c42d8011001e003418c887101fa407c53d835705e229bc1708a772032102c551901b06561a2c443868712ea27c44c086470262388a178c319203e29ec1ab83c510b6368c54182cb0022003c00682f31af60bc434383af206227c43458aa2a077187c5334d7b8b3e034c6bd8d88a07301b444e9039061201ac03482e706fa100a81cc06d113a0c2480f90218c3e0e22036c011001e0034036881b8c3628b2036c67915062a1c0068011001e19a44f8806d10362a3c1a5859f0c9e0b2c25685cd139630d422e861f0d7628a4810868b154622dc204833314e640d64388c5ca0430044007800d206a36244348a3915460ccc45b481b90b240ea036ca870cf22a0c0068011001e19a44f8864f10b201b4017861f0c361aec5148a7f207221f41658011001e0034256881b0d162a8c45b9031204229dc80c8a7b05be28ac1b183c72001206e2cf84ad0b9a27444a28cff18be272c22e874f0022003c0068c4f1b122a4c51c877f05be) (ReplayFast.packedGroup 6 0xf545198c3f095231846be4ca994fe00c4017874f0ed61d7c654501789e63ff635388b28de321e451b8a3b063e251418082ff019a298c52d80211ffa235c0f681f1008e1bc27feca63004212842668d7d0a0614242a19071008d3d66008800f001a409256dc69109a21792378cc3f20963d6222ac2350c2a299a229c8cd003d08d61998011001e00342298a31046a193c1798a7b00d601a4008800f001a233c46288cb152e2a8c519889f08060e6682e8dff012a110482f42358022003c0068453146229cc4328333059a29ec1a686f11506034c1cc89f10b4234ec2e789cb13aa30d44b8830106061154194823514d50e66006800f00220ccc53d8a73069a0b342298a310de22a0c4658a3305e601ac0348669119e231454b8aa30d3a0e641e2840313a629242dc8cfb0756191a378c011001e00342298a31066629ec37889f120722b6a378c33314f629cc378841315460034008800f081627d42048453146204741798ffd0c4a003403680690d4e1aa474d80950e13096c1e146f194e60044007800d08a628c443282cd066629ec1a686f1208a2a8c80b86a3150e03f42d38708a08b0044007800d08a64096518833320891bc6008800f001a114c518833314f61a1c37890178022003c006845314620474179833314f63ff656d806b00d219e444e88b30806405c45b86cd087e11042bd80949e673a6c04a82ab0785114e53982cd066629ec1a68011001e00343038a8710e203f483b84531aa6206a229c607150e3ff483b80d314e603f443882cd066629ec1a68f3308a641327feca730c0e2a1c07e8871059a0ccc53d834d0022003c0068a3307b2184c30d8a8314fe354e069859f20020c044b3896f08ba26ac6a949d381a6274c6a44f338022003c0068d85878a0f6444e8a32866729cc008800f001a00bc8128aa30666414c54d8d0f14563ccc51983e9113a193c83b899b0c3e27c451490790b4235243458d849e67003c006801120a62a6c7998ffca0df1e2c1784f33801e0034008802f0666414c54d8d0f145640945518a73059a21ac7998a8f20de28a41a880d30c3629fc83e877b13ee289c02282191aaa03f483c4d55824e3554196507d8c361714008802f20f9391e10c84d51c8d41f636f8c88a0df414c8374f33801e0034008802f0666414c54d8d0f145629cc1668f33140625c44fb834f03f20c0c069903a9e67003c0068011005e0ccc8298a9b1a1e28ac539907d14ce188453f8a6b095a0b345318a5b00420d3c0fc876f19223eec70b86d50da603540668f32a0fb29cc007800d002200bc19990531536343c51582cd06a2034c4fb881b1f7707e43b78fbaa0e307d461f5063815a04f2829d025154622f4199902515460044007800d14660fa44618db3152d1bde489885513be33344b88a370ba20c0c37b8878a07300c4016866f1b4716cc2ef498b87c223944c5433394e6409453b833320e2368c5338aa30022003c0068a3114662a4c51583532066221c16a886b207225d44be8a3f20a641863048a48a0a700c4017859f10f2277c3a786cf0e36418281cc00f001a00445498a2b06a6221c20c82d510d6298c52d802106560ca430e8a7f0c1227dc5438caf042208542cf810101fe21e451b8a3513be250422e88c3152e40e445785e50ade1334614503994c6296c008800f00420034345869113e2309c3348f2f20c62262819c00d0022003c30a8a429b470044007800d146228cc551841905aa21ac1af9033148619e42ff8da3150e16742d980fd13e20cac345897b133e3622819caa3001a003c0088a3314620d7c5498a2b08320b54435802f01a6414c194907d20722a3c3e88eff2066289a83ec011001e00345188aa31186007a829c975195a0c7c18083c5209a227281cd03906060c7c51b905310f141c6006800f00220ccc5199025154629cc007800d00222a4c5158a7708320b54435907120ee181c30f907d150e28a44f880fd01a6266c19583c518a941f653b841905aa0044007800d0c0e187c5438a290d16406a83dc4ad200141e63038a48a0ef0044007800d1ffb184c521433394ee40945398ffd14de41dc1998a9aa0ef409445e8aa29ffb2a8c008800f001a3ff483ac8bd14613ff683883cf1546106416a886b0022003c00686070c26187c5438a83145203f40698ffca0e30d441a98a6720df187c54d5025a0de41c481288b4a0e725f419647098e123622838c435086e1a9c04a506fa04a22ca82dc5a120b541b6367885ca0d71cbc39a86d718d940968339024a0d313547095067886e417e35488b6a0b7034c7f3433380da00b40178332a04f10dc45b50259012409280fc90514693926008800f001a16842cf8e48952701b4016802f07f20c52532cc6b1d510cce1c1831282370f8c1dd406d8022003c006806d1462046c00f88cf118629045518a930666299421a843720492a4e008800f001a01b4518811b003e230c55188cf14820b7c4c48a930d4e1aa48134a65866629940078011001a01b4518811b003e233c520901f113a230c55188b70d4e1aa435e8095054a11da199c011001e00340368a310236007c4618aa3119e290419988b4a0ab0a941634a93952622d2826c011001e0034327866913e216842e7504b8a82150c6be504782e205b46ba4abf875a097a199ca651526407c1998abe9c93292435689f094cb))) (q (ReplayFast.packedGroup 6 0x2a3c535859f01a627dc1b3906080d3003c0068011146601a453d88c11546233454b806d8fe2025445a406b81a64182034c00d001e00445198a6b005e2a3c0da8069154622f454d861306fa187c5418e8113ee28a42cf8a2b06ce034c830881a80d306d4008800f001a01ac00f8e4915360df4740806880d706d4219800d001e00445198a6b005e2a3c2088a2b1dda28c44318069069627dc3b681f910f228dc18f8c9713ea37fc72088b680d306d42198a6b0bc201b40358069001a0d0c80b840508ea3eb40cf81169ddb29ac2f081b500da0df430f8221068241141a14a6b8022003c0068a49001e00340088a6b003e392483e4a6b94d60044006800f20fe29043048a29005e2a3c3038a310eda0dcc7768aa3117a217c51988790bfe18145498a37150629fc51589fb01a63eea83fceed1546231483ec60715353bb667d905d1dd941e63728805064141de0228f01132e1422838c1a5022d41b641186cca0c31dbc2568cbf1f75415e26285fca0a703ec3468f0ea0a31d5c26a84ad1edd40660229018a09b0f7406783069eb306d4036843313123d640d68342a0930a8423c4f59836a01b42198989068222d41578f58a04b169c8125045836a01ac007800d022e0cfc047819f045a11e43bf82c69f7707e47dd8851192140e625186d30dfd40ce52d802105a60b444694eed9dda06d2812c68b0bcd406e2ca8834a033133c2845017836a01b421e88b5068222dc1578e409f4f03cc2048342812b06d42228443012a39046844f598b0e0252740c06d1d013cce2cf85e89deb232400f4ca98c8a23e62c387a28e9708b415788f880630dec0868cc4805f00c4008800f001a00bc6548a311f4e28cc4648a97036e0044007800d195228c47d38a3311922a5c4658a41036a22f455184330e953bb62218445012939260da806d0022003c00688cf1186290455189890866390435486a3116a0abc1a0834906f6045a654cfa70022003c0068e49003e32a40da806d1466233445f8a4115460df430f84330c0e0d041a1822d011e045a724cca9036a00c4008800f001a00bc7a28df914f61f4451988c115461d2c22184451c8241426c2c2ad045932a6018802f1dd929de157822c94e706d4036802d005e29be1bc831294cf097c3d5474b836a01b400788b5116e41243ff81ad045a0d22208c1b500da00b4017837506250e660698a2886671b7c77a41b78ef2328a0dac74b152e10445398011001e00340da8a3110ca36140db8a6f066629ec46588c514662a8c7248a7705aa3ccc533861d206627dc6548879146e28d41cc8c351f2a289a799c1b500da00b401781b714de0c4c199811d071d32be6d585e8950f0b642d289de932f15942c8474b8022003c00681b514620ccc4678a7a842b128461d4211895a351c42785d0836b1044008800f001a41e41998a7b0022003c00681b714de01b4016802f062627dc3a5801f05720e145148315078a36145398a6314b6008443880fd150e0cac4bc897b12ee33fc4d5899f132e11840da88cd1466186c83b83ef203629fc657859f008a3f847098243024e15b41088215019630a2543c33314f60044007800d036e29bc3a5801f14e60b544fa8e49119a28ca3a5c011001a003c0db8a6f00da00b40178313070a28a418a8d85066629ec539874b1546104c7998a3307de29dc16a8607150e406c34589f11e8319a43914f338666230453d474b80220034007907900220034007874b144e06dc537806d005a00bc1898385145227dc6c2833314f629cc309861b150629fc2cf84569d871a1c66d474b8022003400781b714de01b4016802f06260e1451489f710f63614539803119461fdc5478607150e21c407e8ec30c26186c5418a7f195e12b4784832f041e405c3a54f09808a25d44bc897b195a25144d5899f1afa3c0409490191e1d352e0d98d4a9d87102467c4e9b8d4637ca724c06d005a00bc1f78314882329cc1998a7b082610445514e418d4e415a1ccc5c500da00440068cd30d461a7472483990b8641b44ef4d85836e29bc036834b1d011d1e2d086530b9d08d63728746836f08d45338011001e00340db906098c3215410c8ec291f30a9c3d246f18562112a22ac8cf003d10461998a7b14e601b40348011001e0034204840b116e22d44fa86a70d521a74799439980da01a4008800f001a1a9c354869d1d3602544f8888913ea07c612d843f078506de0db8235207506de22a8a8314e621c411a8a67059a0ccc53d834d0022003c0068a310c3a29fc7ac8aa3195221e451b8a35147e0c7c61a842507ae10440f8840f1c820e640db8935126e23e437843998022003c0068461119e0f1c54b839913e9104643882cd069a1044080832a83e30ccc53d8a73069a0b3422a8a8310e20044007800d146208d4533861d195221e451b831f07ae28d422e8a3b128a29fc2cf82f314c6296c016802b03e223dc61384d10bca17a42b380f301fe140c28584a90942011c1c5812f0d8e31846c282fe98c3298c52d802107ab07d47a041f1866629ec539834d059a115454188710022003c0068a31046a299c30e8ca910f228dc18f83d7146a117451d894514fe167c5318a5b00421bc447a88f9120e13442f285e90ace03fc28184a9094223fc46b83d503e20bfa1ebc3d71e111bc643c8a37195a298c008800f0042003437883c507b2) (q (ReplayFast.packedGroup 6 0x2412382c1191b062c9a08cc6e513ae2cac3678b1b02322c7c46688c916062c8c6f386130c3e186c5478afb16162bbc58380fd0b3e13543ad901104322bca08ccb1b13ae2cac08c8b2311962c0c54789e515de185430e8b0b160e1d7c66d8a8f09aa167c36780a7014a021404180870d0e1a745238b130fc2194c41e883b189e1c1458b4a8f961e1a8c66349e590c2029405180850106021c4f28b070c222c2c2cf8a8f15f610cc23c88b706ea1a747ab8af316261d843298d3a951f2a3c66d508b85aa377e4ef897518b92a3e3088b0b0b3e1b3c0428083010e1a1c34e8d89162627644408653195a27044ef8a8f1f9e0b5457b81311bbd279669f88610d9e1d7c26a8879147628d4634845d0e5e1f8445988b50d0e10cc74f8afa82332c6c4eb8b2b10b2215c05380a3010a020c04387b515261b3430986070c36187c589868716162c3c5838aef1102194c2d38d41189e276458b8cad13821b8437187851a9235d47e789e510fa2bdc063813106f2046406249d78d9e029c05280a3010a020c043887f117a22fc4608b23163e2c0c3da86cd0c26181c30d861f0d0e2c2c5878b0715de167c434908b1eae1b9458d84d51b520b344eb8dd5859a0b3c6ea8afaa117167c1c1887d15e61e143bf8b17163635047c090509ec30b447b050898f9212dc3d185850939421e213908502ea30b2842c37506213e3e6118f8e9b0b0d146c28342a107006c075508184ba1ea2823c313061e0604823507f85c20c3c83ec3eb07da01d282cc2e30dc60c4c18787190e3606042ad9047850a01d2622c6ed0f360a0c6228cf0a08b0bb41778a38a05b325422e8f970bca17ac3f4884f0b5216ac8164f97992a11747cb503b8dc61c72819c5c10b7e28e22d7c55d030a01d22d6c5ad0b5d408e3fc86a10b11405e80a867f19ae315c1f8889aa02b227444c83f318ad402e2d0881a88032a6c200889ca00b3fc437f4d658f6e35927fccc211fb63ee435b90269fb7203421a88b49f732bec00a8013002e28e27d6cf95177e231460d4f95917a232c5e04f5988020c4c16f8f591536020c0428b2b13fe36527acc2e505c60ffc1f786e51eb220044028b2b145e097c740852d0f513d6617282e30dca1e8c3d28abb0a5a298c0428e809e4703941884f1d8de63fc2783c0e101ce055a776c5b3204634ba6f2c0c11bc928a65778015002e004c5144ec590b60d041a281ab022d3aee05d80ec9d473a4c43883290656086407e8b409d272fa45cf886f1f293a3628c8cde80c701940318433087a100a2f7c4ad1a8517563d5885d093202ec2ea863d0bde170a69ec313192702ec64f48f391e634f2006c00d19253a2e00690049d0300348054e65801a3ee2724c00d1fb533d60068cf49c83003480a4c47801a311a71fc00d1d8924e600689389c2b003470a47dd801a1f72690c00d1a4131360068c4c9c4b00347914e0f801a3c1a705c00d1d2535fe0068e8c9a970034751408b801a022a696c00d1d1502260068088807f003401f408d801a0232020c00d0081010e00680429577003455d4d23801a383a4a8c00d12a1335e0068cd699e300347124c85801a3212668c00d1cc9327e0068e0a991700346964c57801a315a625c00d19e131260068d22987300346684c31801a327a4c8c00d13212afe0068c8a80eb003403a4aa3801a312254dc00d18612a5e0068c4a9527029c0518d7e951f184430e8b0b15de194c6a44a83869e3fe2341c6110d062274006885b0d0629cc53d8a7f0bbe27940c08c3094ff156c2614a7b8f8e29ca341c00d14e627943414a738cf22262535c54f0a71298e13b8abe94b709dc3d449eb84ea097a40dc9df20c9148e00683f913ca148c0378c468a470fe4291889c8adb05ec23b4523801a279466b448982f2055a208c00d13ca30c420087cf1c7d0e661048314836b1b943a6419f801a3aea04ac4af094e30e2036ccc909ae148c24440698bd215b42f34011991e2974008402f842e3c74398402b8bce352c092402183ee00460f78c3a801f0034020803f05960b341678a39149a27d2006c00f001a00444fb800f001a0044034806d1546067c51888c514822a4c515802f151e0254513875306d2332c51b89fb1a4a07e47a78549063e32b40158a6b14c60084308861d150628a406984a706060c1c819904704e223ea0cfc61b0055025601580950056392454b87810fde01a40158e49152e16643e0883480db00ac03680958c362a6a036c1b50022003c0068e4900da2a5c52089890866067a015c00f001a00440158a430c2628c4008800d001e01a40158a431c921ca454b402b94fe00bc5478011001e003404a8a310ed629ac43184ad0b3e01a40da802b069621e451b8cad0ba201b45208a9306f60e64515406d9c9201b454b402b8022003c00680951462392454b802b14f601b6462806d1545067e82c88b480570044007800d012a28c40178a8f0ed629ac43184ad0b3e01a45498f5914562a8c0158a2906d6034c43c802d92761742015c00f001a00440348a9314560254518802f151e1dac5358863005a00ac0e3812f01e627dc1b4893f005e2a3c008800f001a0254518876b14d6218c256859f00d2222c52d802103f20da470b90391922418443c884910a21b5406680d5146e28d446f81a308ba27ac2a590250cc1025681d800f001a00445398a2b005e) (ReplayFast.packedGroup 6 0x7641044b0387de228257dc0c7062d2bde12e87a494bb32b44fd8a5c81df00640774af3881635b2577c9fb063e3fca549c42d11692a3e00c81d7193d297672785cc93af0de443e4925859a0cb2262c32d1886090219bc6d10e61029e16f8fea814b1ecc47d40a38926131204bc5bd10b9021e170885c810b169c3458d40810713547144067901e1e92031c067012e2c2c0318b27014e028c0428083010e184c30a85ff0c222c8c5778b0f160e22f4465886311922cac5818b1f1a7e029443c8a3508ba2a4c3668b130d0e169c19b4067812e2c2c3328066866f36246a08afb1c0e2c6a052c0a7014a32ca04bc063164e025c19b8b2b117a187c59147b58cb612a42e6479986863ae41a34337812e018c593861f16460cdc4648b1e866f1e6454780970c3e2c8c431861d160e018c5938ddb0e9e0cdc58d8779162e2bcc2568d951afa32b44658a37160621e4219835d15f50cde3cc80970c3a2c1c54787f1066d1e660318b27014e028c327908d0d990cde05280a710761eb42cf8d350f7e2c5a04bc5c500c62c9c05283370bc2025c5918623119222f458f8b2b0f322c6c3c087f71a191e665778063164e025c59188bd1656232c5818d3f11922c7c19b88630b8a178431180850106021c3da874f0f0e377443c8b1715e628dc3cc89fb195a323c37d8a5d03de129c25789250e8e35d4589864f15251ed60318b27012e2c8c45e8b2b11922c7c2e283370bc2188c05287f11a19025e19b859f15de018c59380a7014a028c3da861b0d9a2c1c34389d7165622fc58f8097107e1eb46c58b1b1a821efc4ec8b1713f61b443aa8d44954f24ac09349d78d0e167c8468aa718ea2bec6c489d913ba32b463485cd1a9212b457b8b1719262c6c4eb877b163e21f44668d5a99271354649874f0f0a2c7c5798219201e205439a4c9390fa0d2c1c18af308ae2c0a63ac59f1bce2c0c4668b1f13ae2c6c6278d41162e27643c28cad10fa35246d24aa7814e0294436887116362bec6f38b03119a2c7c3fb8dc694c31dec43e40978e9e0cdc4348aef154e025c530861b0f0a1dfc5838b1715e62c6c82884d5205a26b2631c77f12c527ce2df885c81430d5c06983d9059a31540504697864e27cc34b4c5d81a60c1a57fc0fb0d26179a4ffc5711e6923ce2e08c628bab080c18a43958eea0dc6022836d07290cde58783370c0e2c8a19ec1eb04810cde0318b27151e22f4595430990b616f408cc0eb062902862098c5c80cb14dc322406380c62cac1848b231b6e424a031cca5113a2a3c0418085010e32945498b130b4e029c05186cd06122c8c050837100c634e4581836f15e5018e58b88f310c61a1c43c8a35186a11742f284cb023202140328d95100206d410789ff00c610f41138337067a3cb410485d5062527fe20480850106021c57d89ff06520b347ab43718f8e424a050d0931d060c245918b1b1ade2a3c0418085010e32945498b130b4e029c05186cd0d0e028430a861115de2c1c1b88d411b22332a050cb1b0da22a3c0418085010e32945498b130b4e0c2459190930f5a029c05186cd0d0e2c2c050861d160e350453f8d4681432c6c368830916461bbc6b78a8f010602140438ca515262c4c2d38863014e028c36686a321261eb434380a115de188c1b88ccb146e28d44fd845d0df6179424f84cb1b061e3c28e4309a1261eb405380a3194a1b3434386070c26186c30f8b0715de3274549889d19260c2458d87c7162e1d5457f4309878a2c1c08c89d7163e31d46a18b170ef60c2443e4d4393ae2c7c5858b0f0b3e1eb408c808501061bbc25687670df636545008da713fe333416f85d110ba031c4ed8aae98eb2c2c587859f160e1eb40428083010e3d5c0698c75162e12b43b38d4298eb2c2c043808501063d5c58781190ef621f41a58c750e36322424f848f1c06400263ac77b0e2a31d2649cb07161e1eb46498e8298eb046476d8dad13b631d2184c30b06121c6c644848f10b9324e42188a51616167c57786ef095a1b4458d8d831b2a200458f8767192627e45008da708ba33342f28d890ba2132c57d80c7036a018c16f8227155d324e08c808501061c0c0f58af31c2e2bdc4ff837905be3d64649885c993b184c5858607161e187c577861b160e424c3d680a70146329436686870106021c59586b913361f1c58b84ad0f822c7c3b38c9d0df636e45794c9d965621a42cf8085010627e4500845d199a179c6c485d101e62bec0698af7193a0fbc2248d029b730f140428083010e21446dc8f57212b0d9c8004db9993a36e26d3c59f13f2280422e8ccd1b1217446d38afaa127329444c5091862602dc64f508f82a60f02846c0850106021c329869d1625378624884c69b93054c3254a838d0e11746a04799814e02946f0470590de2a0a08cc6df162e0464593870516461ed444c87c1163e1b9458d87510f321eb43678dc911661a1c57f4dd5869e296257fc6130c362a3c5858b0710da167c26a8afe9b932c7c3da80a701462cac3f186130c0e186c3668b0b161e2c1c3438cc78b3e3b4257fc4ad0bca1bec53fc9fb13b127962488a7e93af1fdc6e447058e0a2cac4618b1f02322c9c65287228e0b046459386cf010a020c0438705163e233c5818d39151e218c36f8b17194a23cc44e889912962a4c43c83e90f323d5c5898a3515fe22d46ea85a71112))))) (q (q (q (ReplayFast.packedGroup 6 0x16cc69791398c8a052c2978074a26f215c3d58a9f13c944d62df85c1144d44ce33c889ca26321844328b8ea24f322c893889b11321a04740512f821206c2896c2470f4944ae2a787a8a253227444c91278fae3a02892caab0da233f2766c7451d9a1d22890c2030e39442e2d8912122162fc2890c5b122422fbc2db85b5149244944648beb223f447c3ff87fd20ce0052892c5b12242448e5f788cb1765096612c8014a24316c471f8bb3119e1ca45f5511f916622d40d786a7086a005288ec85b03fe0ffc18a511b8e9a1d143be84f2a233203445a511787ce0f9403a51158efa25a2889c8a122230fcc1f880749e0f3c1c18a510f84ba07a2886c4270681442e2d888bd118623145f78beb18962eca884c4d50d162f1a883c68b1da1441626a8da8a2071fcc3fa8012a20344045ad876117fd44063a9876d16b916be602876d16c5018e03185aea08f018c823507f80c641fa200c0630801405e0319016a02b018c80a505980c641620cfc063033d0036031800c9d17018c7454e8180c63a02732c0631cc939260318e4899eb018c67a4e4180c63902623c063188d38fe0318e3e9f3b018c7ce493980c624e270ac0631c291f7603187dc9b6b018c6da4d2180c63482626c063189938960318e249c17018c7054d7f80c635fa6a5c0631a9534b60318d2c802b018c00a401380c6004a00bc063002d3a960318ea49a47018c691495180c62542708c0631c21335e0318cd699e3018c6784c8580c63212668c06319a1293e0318a4e9917018c6454c5780c6315a625c063189531260318c489a2b018c68a4c3980c630e2618c063186126460318990991b018c6464abf80c62afa640c063190101d603180749547018c5514a9b80c62a6a54bc063152d12261e083bb034e122287fc7810ff2139c11a50fd80c635b40098017002a010c11a50fb8da21d4c37d50f980c619c433680749e97018c00b8f4aa1ef22d47968348a1eb21bc64a8c35219e2144196507d80c641f2879c0e307022b8a7a6c06315361e9279ac063002e3d32228c063068a1d2479a8744873723244658bba84d30d3c10c886f0eae1b440fc86ff13f2280c64a8c35072e25c419b873306520cb4017823d05fe0c0c2b7819704d211440b68907073543c642c874915d60abc1154f8d9f1a17a2877c5df0c22130a876c0630cee19ec03a50eba1d6306c4408bfca1d721fc4428bfaa1d3304c43f8c148823018c00980170821439e3d487a30556097a872c063002a004c00b89f4a1bf018c86c90df07fe335a871c7a30f4e1bb4870c2a904bd437e03190d90cfe311a86ecba711122fda86dc0630ce619d47408c46a1b3018c2008898a1af3eb460b50d5973223145d450d380c622f40cf8b7ca1a3018c3e88e271271433e10c87630e6543362be84930a71432e031852f00ea19ac0a28646a19304441a450c785de0bb451550c58036045a861c80d11753fce0d28ff2a1830edc3d4502389e2165481150bf82f6072285ec2b105521e9285dc7790e8942e63b584ad0a0542de0a583c0a16b11142218f56a0c7254c47d41958c5e18ac0ca9062a16710dc21a8f56a1630b0c23d501f85aa407a49dc93b10f142be0318837106a0b0c2cb8cd71872228a856c1ab018942ae3d6858b10690136031804ca153106416a8330a14f23045bf50a584e60b12851c0630d860714668883aa14322fc5bc5081895a420284fc2290e8942764ef8a51115d426e14083ba988b018c29b852f0296054c03a8c4501154266256859f0da2350484689d8a12f2de445f8b7ea12714d429b84f2a12312b4434859f0da213543aa908d13b2281c6a088a70e5d42364fd8cad0df622342e65089895a1354840c75500b141c62cf8d34a0b72da416a8b66a04b2e8c0fc8b4e95af2b5c5a6500d974e1ebc5d14ff3817a05527f5c7550ea22f327f3cb7916de2ddc6bb8b6c9faf018c0098e48912f1b4444b4fbb8786077c1164f9f888640727cbc2cd0b3e03f40698351206a25d44bd8cad1356267c2e7864f0055315662a90349eb7018c00a8017002628ca7acc6b51a113cd60d58c809e5b0abc6b6c0631ad93b7e4448ede8e0b1ebc3824e998b423a62741c6eb1d050c262d883089af70b346bd49cd86a22732772c06302ea01d276fc5a11f3d3ae63b78fba8043009c0104095804e025222bc35508ad3a7e01d900c9d330b3c7f34e8f80723b7a744c86d1f2d3a0e29290889c9f0b3c82d4d7b86a235ea714ca911dc92bfe4348afe939b21c44e64adb90d22b6a711c7d31fad383e2c38e889c071ddc74c4de790e23a7a6eec7571eb5376e43490249b8f218c7874db98dd23a3a6dbc8871c4536b6376908094c720040da4105832604124f2c2a71e59028e2be80a28e171c2c4f241e583ca298a4f5c1d913d5045605e81149b4f23345dc4da5900e362e03180150026005c5134a4180c600540098017148125a64b48d6e9b0702f48384d6f80c6004c00b80151575048e03181229adb00547074d5b925627526a2c3e91139350e0f5849f0e3d34fe51b831f1a9d34e616a832c9a0310647544cb38032080c64f4ca585da217264ec0c90605324e022836d048931d624c853896570b9c21e8340964f075c6c24b2385be04341bb8344963f01146808dc096370b7c64f90910032361258bc78519852c3e069835106012c2e8398a0e960f) (q (ReplayFast.packedGroup 6 0x1140938923195a0c7c2e785d11a9a3b5c7b08651094223ec469813b0169031643b809710be2dfc4308c0f10c62fc443980c510b20ba41738f25175a13bc2fe85d90e9a1d244a5834707fa18241c843fd8b0e21cc1bd8b490d321a942ff86c10c0a2ff400b8be30ff60a94727879708ee306c1fe8c488bb30ba474840c590be2184607886317e2025c43980c5229617641c883450452089c7328cf7145d176642f8861181e218c5f885f3044e1ba47048431085e005427885d90bf917ce42f80c510c2303c4318bf1145e13bc2fe8eb710c6217c5f88431085e1a8400b4449854620ea062c85f10c62fc406286090032217c4308c0f10c62fc404b84490be643240d3842f0bf7004c8ad86a1067117ce42f809710c62fc44308c0f1692006c43b887516fe211c422820f0be617f4274873f0e822f4c2ff8be301a62c7c83081eb1912301a2f9c22900323992224c87307220d0c1a281a7045239947f1409790be218c2fd8bf1012e17cc42f85fb10c62fc4224809710c2303c16f8d17221628bc74890c8a21717ec42f8861181e218c5f880970dce442c0d6911d0d423f5a88ecc0f045245aa885c85f10c217ec607886317e2112468b809705be3ade1a48e918452399268bc5fb012e06bc68b812310be218c3508bf09a2f217c2fd80970892252c4308c0f10c62fc416f874d0dce28bc088834506ea2f044678c151f5a1aec894494b835e161c15888ef8026005c51745d987fe1d32224c85f10c217ec607809710c62fc443984490be61ba411382df1a2e1d342c383ff1c1206b47eb91631d22080c3cb444990be17ec4318bf110c2303c3748227012e13a43a683ff1c1206b48b243ff8b0e06bc1588014867304442de85fc82b345ac1a2409790be17ec5b2885f0bf6218c5f88861181e025c8b6887710ea05645a482df07fe1b7419c84cb09e213bc2748bd3008a45c45e088cf182a1de43e887170e32127c0f58203040a14245178cd7136e04444518397061623bc12043398dba45b416f85d90bfa36340d5811106720cfc228874d05623f5c224858107f217fc1878cb30e26127451745d985be16c42de85bb145e345c659877906ea45821ffc85f0bf6218c5f88861181e025c8b6815905be21cc75b85d910ae16f42dd8a2f044e345c3a683ff129622645e0882122bd0ffe43982df17e245b42ec85bd0b7628bc1ff867f19ae03ac88e45d98bfa06ac0888339067e45a48aa84510c0a1e5a1ffc2df2216348c2fe85d907fe0ce41885171886245c275bc8630bf6217c0ac8b4910ea2fc44308c0f012e45b46038eb70bfe2f8a75bc85f10c2303c4318bf109d22f4c02284cb108a210c2568509135e27ec6568eb71a8d45c609182df06ea10bc7eb8344a2db0b7c60d8fad11920dd4218842f182a45b4278916f802a456a8b6d1690bfa0d142de85bb044e28ba8b4c111067e458c8aa874c812f217c43085fb181e218c5f882df012e45a4088915510ba04448aa81130b7628bc113916ba2ca1d328b4ce090bfa459e2de85bb145d025e16f84ef22ce0d247048741012e28ba8b3c2df022217e48aa885ca2cb20144018fd6a2c71fe43fd8fd6a2c32f048afc8cf1829457641e883504fe0b122fdc5fb20bf111482f511591922faa752c7f7117117ee4308863222a110c2fd8be9229239264058ffc8bf7445422185fb1a3605643518e4922b2456c75285fd10ae16f44008abaa2b713bc27880130085456611386e9002a202c73b4e498d4621845dc8d8b22b617f48ac85bd11963034459857b1c92447466b86cd113a05f40e4515b8d46320445951599d4a17f42de8a26a293005c009801514911ce687e8d6f0e72215c2fe51158bf60b7c43088630692452467d8be8a17f232c6064fe3845238942fe4b2b8ee62d722fdd11502221a8c2fd8b2b1165392685f86cd0bfe060c0754b2b8ffe1ff472449978a12265c28645fb90c217ec6049115165621847f1843322af233c5dc4fe38d46201c45d4b2ba22a3f5c2218cfa9083232460645fba22a04445958fe322aa1d3427885fb1081455637486e7007d3f8e88a8111067e08a47f18e48a2a7327c075915180de082252aca55024d0926124823ca29b1d141148968a22b05644318117018221845f490c385be314a72dc27b058d21067eb8443218515de2bb84f282b30b7c1bb914b02b244544208109165645347248e5b011a089c374874d0b0622ca8a7c2030625396e420810902b20b7c1bb914b222a45347248b2b0dce13b43a6833f1cb54536114844306812cae405880d1fad21068a5911506ee0b7c1a28159044e01041a1844502461b9c5958e0f2296210488a4ea59d4a16ec2fe511590c2218c3048be882b30ddc16f8019020e36141bb82df020e0d141a1914b088a048c22180dd00322cac405815910ae2abc88a803d025e367e36088b282b30ddc16f8107068a0d0c22281231016037400c80c5116611143588d9f02b201bc0bb8209062d210616f8377068a0d0c22288410245452e42f886322952cae430885f10c62cac8a5c60917e12cae1bb82df087a2cac1a18ed902122fa48a4c2291ada202c45a50cb8d3e432a8a3c2e505c628ba8a2c75306a621e2825c59f10d236a20f3c7a70f46079c12f4faba0963eaa8a1cdff116a1ff47eb514181c60c4289fc6530c5d44f61fb83f500e944e689c8646a277) (ReplayFast.packedGroup 6 0xac48ce85191f1d438e60c916f182d2b0e6989163233a2b0c8bd86451c1e161c6f0807321c52b0e6988ac3002e192c2638857233f01cc873519d85623a9c871519b802615fc6e4c5c11b91457e04b915f1831466634d88ef002e004c83ad0751eb5465e2ec8c1b182e230c60951958a9e12342604e9397123a4c5ab5193a27a0c5285bcba916f60b3c1d04ff7a16e45ac7fb5191859e0f1c1d0518f8126111a8c6c2df062540968128b6880b3135402c518b86ea2aba8c4c6bf1075461e24584f2a30b2de44668b6aa307082c14351818026007a8bfc03f1b0945f616f897ea2f716fc2e0808c9587005c0098ac3098d45de04b9177183145e604b8c0b10ce30622ecc5d922de3062898c0b9226145de4348beca2eb16fc2e0808aa2df22fc60845178a2e155426451659836304c4638bbe9f2b45945cb886f181d07fe0ff828691f323e47ca917322de0052723cc0916be2f345c88b431c8e2faa2ecc8bd0bb145ce0d781a71a5d45be37690bca2bf025c4358b929f2b23e400e915f1f2a1b8c389916d22de00540a881af0c9214bc12e84c10f4a1df43c3880ea2df0bb415681e984ae07a28b6c43f088200527cacf9522bd45ae45f90b6a2d3215c45083ab0c95457e47c851922bd459e73d888717554596433886b171d457e00e804f09821b8c38980710a9e457c8b1c1af034e19228afc019002a048c0aa82a90c96216c0f45141888a110c00a48f991f216cc37685350f460ffc322513182ea055218ec2cf063923e629a88f8a153025c8988beca0bf2f742cf8bea91f3417c85486e311f245028acd13d22ab0dd4187514b973e167c5ce51418122007400c864902aa01c428c84c0a263025c4368c0aa153417c0488d3100320074263807102aa01cc324858721c5386e8548e1b17e13c8e1c08f22a1af21d486b511d980a2b945928c0d16c62e545be8269859a09a2885c6e910b9432660484d51799386e4338e1aa16f30544608bbaa15321b470d505f8a6a36b27fccff910e221bc5f44ff9971221b45c74fe9803a13042a78dac9fc70b341944f959a6236b2792c097172621c45f645158a2a3be62aa84c09d8f0d2c1a983451f713ade0a581810781107e7f48905083e3be2748cc2b065134b603a852f1a59387617087a50f863344708d07d216d349e0d581a50785345e43590a899ef30343298bf499a713542cf8503073a244a653c07100e61012496c7871259312617783c298430d2c553c09710f101962df80649297105420b8c2688b7025c1b5845a91df00544774865885e11e222ac8cf11922f046428c1a812f025c432845490ef20ec14f90a490eb3e545de88c11831218e6be85cd0b422f92430c075227a45020adc5b90b7a05e4693815b0aba15446d6485f85ba2412406c85d05c60b9402144559c3a217c5cb91311ff211543a08b90901723245ca47ff8d4622e23a0c8cf17051ce609a8ec688ab217c4328097172e44c422a8e1c8bef0ab411544558d46334a04bc863012e17dc22a87391016203482f91488e7322d44598443088a1a9c8a44455812e17dc3518c21131222dc45984e9088611143fb9159002611522fbc5f710c2218c5f4809719f626242218bb90e72233c6044739916e31cc2228d8a8c030dec1a345fb8ffe22d22fcc809117517de430809710c61a8c5f444e98886111400b445588aa29021c8c0d317323a645df40b589de010a04bc85f16ca025c42f8b7f10c62fc44308c0f016a459c113885b0bf20d241c883fd178217dc2fd8bad078e13a45e98345069616c45f18857108e210c6dd8c07119e3eb460a87d10ef224e4706889a8723217c4318bf1072214c63048b48872321cc08e886310be2fc42fc8861181e02d48b3822710b60d2442b874d0bea16c43008bd3012e2dfc5f180d305620d141a585b917fa21145b2839120c214c42138467180e00545d6857b1c9e1b3460d867f18911806431885f0c0a2fc22fcc85f10c2303c4318bf1016a459c1138857022617e48b545fb89e2384421c843b0e7117d61ff894a8be73cb43a44531822610c41a443fd89e210c4217916e836f13bc3a640b590be2184607886317e2025c05a83fd036e30544678bc10a62006430480f100de05ec0c085f3058e11dc21885fa8be70bac114842f219106de1fe80b510ee217c4308c0f10c62fc404b81b70a63182407641b7818e211400c801b0c1203c4038806f0c0a13045e98be316fe2d941039061036e301a22fc42707790ff642f8863067717fc5f840c59872228a05ac85f16ca21dc43a809710be2dfc4308c0f10c62fc406280f3021a044c088915516920ff4107833f067608a41138d6d1c4a28bc22f8c070bfe2f8c0698531016917664648c148a63211424f84b50ba22f4c4ea8045154d02d642f8ae91652025c5bf8861181e2a8476d849d0efa14c45e98bfd016a36345d6445f908607e422f89fb0dfe127c716445f92462524120823d008a0ad45e9860117c6034c09281b308be11e45e043fd90be218c5f880c502222184607915502260ff460a91630bea1d321fec85f10c62fc4062810d169204444308c0f22aa044c0798877012e2dfc42288cf11922f0460d85ff17c6034c1fe8c0720c22f4c274916503690ff642f8ae91652025c5bf8861181e2a844318bf1190a36345fe8bad016a2f4c2748ca6816b034c43b8847108a))) (q (ReplayFast.packedGroup 6 0x1cd28e9d1d30c26093a723ce4716f137668ea8ca91bb1474e12787890ef61e1438391dd19be474a8fcd03123ef0f3c7c251f597fe2d745dc8aab16ed47ae16f8379231a21740ee8aaea35b0c54187838501d5030e42d864b1eda030a127c24f0cd246b28f2ccad1af946b612791ad23ba465c332878719bd476e175808a9c0b086470251a5958647945b4519f82123f5a1cdc39b2349093e44c824ea31335b47eb8346a0eb0a4c78040bd817a00fa673c5b919cd3cae0d681a50c913c467958be2849f46b4383919f23ba47ac38982c91e2216cc65490d71c161e948de824f1a5e41d47e682770586440e3618476a0eb097c16091889c171fd48819074849f476c705824f23513c468d6919f097e3c448f551f390ee1e92788c69f1a5e3c440ce88270d99467e8d691eb0f0e1c1c8ca84c1233e1e8c3d485550fe609648f8c69f0c92067436651ef82e6030a654c535195147b612782bd050d0d965bf8365178147ae8ee9196a3a74654260919f0f461ea48ea80710032474c048880ea3d314d434d8644a3cf2fa46c48b4087472d0c5c890c91c250a561d182950741470644191c0a3cb0f645cc4e6b82ee39aa8f1cc69219d0e2e1c5812ea3c32e7c5c48bb308163a4a8efcb851a822e3a8eec2c91cb915b60c0856ca3b701bc0a4808b04bd47665dd840b1721475e16a8b92a37f35bc6dc8abaa35b46b48df51c7816e00fa8d6d1ad113146fe8e391bea3a7055412c85870c9146fe8df91d3232d47563d182ab0f510d4e1a9836b1661474e34e851909850bc60098f5b002a0bc447751d197de2f845be8d07168d473e1a58478a39b202412787a4829f053c04451cb917e2e428e4c59f1f69471e2d991c58a32013a8e1c8bd175947061e783a2a0eb005483a88eea37f14648dc51bd8dda09643d251bb8dda094c3d44f11828a053c7888074a3733e443c987ef0dca1e8a788cf11011146de5f78c0d1a822f4282dcded20b5379642d834906820ddc6f251b588322e1a8d9c1a9226146ae3fd91aa9d3b2eac20c8b94931f2eac60b8b9517de2d1c16a84191d3a263c81a44c39f22130c2ac8644a3632eac2068bbea35f07e45be51ad8cde13e28d5c2c1107546a60098154a34f102c5db519b87060c426e2c69b0b1123e6170919a876f1e143c584c2859323e41648491091a16fc3d490bd18460edc32681af1b89469660988cf177d468612a87a889672f8c73c8bf0859312cc33282c8a3370bb41054e8d97de2df45ca89cd168d17d617085f4859312cc47c855909f2337c383877d0f0e0b2433580751c1f42f412a83b38f4a1ea429a880e874f26441f887dc859312cc27c8cdf0f0e1c4c38388f90ab210fc21682c90cd601d412a83a70f5218dc47143a787660e9c14348f98966156447c87070e2642f4707919b1d19383e00e84bd1c1e06bc00b4e8d896619942598e8d11f2337c3c38669232d462e31987a30b0e203a746c8f90e0e12cc8c58e8ca33719947c3518b8c6622c43d14e8d896612f43328e8c897b16fc25e517390ba39fc17280888baf175c74644bd803614dc25e516f96ca2dfc7c28b48a2d323144618bbaa2cb19ac03a515997c2167c5f7512b9fee4592860c183030a0c52837cb9f01fa2cca7c4c2df22b139e649d8d7c9bc337841cd8c11119a2ef26f0cbbf182e233c6094dc58b0e005a47cc4b311f218cc8ce81af0cca156427c8de1003a383c00b48f98966199447c4c5985be462a561c3cf07922daa47ccd3109f2006c2df84bc88930ac422444bd8c9a05e40d38154896723e425e84b30e0e42f46e28ac3097216cc8b98c591cf2466c04691990f0a1dec4078f890f4931662d98e79116231643d24e798b6634bc1da88e29b8b22741f883f3075244ac03a4ac389661c1c85e88f91cf22b0c0d78dc50f1246626e2cac3035e12f42598707217a39e447c91952182161c6e29198958739e425987070e2612f40328ac30a5e46547c38787232d39e62598707097a39e445890c10f4a18f47c4c3b311c539e625e8441085a12cc38390bd0e2623e403288f315860234519852f232a3e1c3c3839b1e9517d683e8314896712f473c85b3096622841f883f307563e2403a44b3a34239e48b984bd22d245bc8cd88f90e9e17d42598a2f146641bc8cc45f5a2e6466c34385b308123e44860864b0fc2161c2fa83b7002e3d6c43f87a9145a466436786e51b16219c4578a53141213943019148a3431a748b4516f897a0ac48b790c0a2d3468473cc4bd11f234c48b18dc9158639e486088b10b0e005c8d291690f520ea445051a5809e02348cc878b0f06203a860c7a30f4e215c1db864a9cf30ac4611808a958719143248857218112f644c8ac3234e12e447c84bd22e61c1c85e84bf1cf246948d3917315861c1c47c84b9097a12fc34e8e798b6642f469786451cf2055429a806f02ee05cc87088a10f4a28cc8d48a2f117a28c46e2c7851b8946a632285350fe2166c36651a795861c1c85e88f9234e06bc70780170026467c3c48787003e46a444c8f5aa35306bc00988c91e95469e5618707217a23e4032919f0f121e1c8d18e7911323e3a73cc5c11cf2004a8d1c1a7011217043234f8f9f1e28ca8cfd195233e13027c7cef514612b0e44c88f9158646847c788f9158645cc8d191a58c2646628d1c8f915861a748d0c5b30c8a45be28c8f909f1f) (q (ReplayFast.packedGroup 6 0x22f48698c0d16c62f447ad836902a210ac0e08cd503622f840798d8f0e0e28d4085845d17de474e2cf88e8a2d30d2451c516590b60f0a822c2e720890c863fa8320a137199c8b25057a136081a7e8c0a30bf9295600b8fd720ad28ae29a87f30f451806213860092bb10a47c747e5920e257415d4707917a2f846068b6317a22d1c1b4804508b6034c52a449198162f7c5b08bcf16f62e4c5a2834f059a086458f42c99f9a01d2128c281077d04660aa82510232156433291ae84a3055424882c90fca094228cc5bf002e05443264251823219a40aa82511456465a128c1550ef2465a0aac1190ab245a40aa8519099105561648e5d02321564248916904a2474c2df848d02aa469c00d87070c9a05e48ff41558232055412891d3132230f413b889a871700f41c543ad8cd61b1c7e8807482ab09448e9848d0b7e006c24881190ab20b24326817902aa01d40ce83ad187a09dc13984771bc10eb612891d3075a09448e9848d0b7e1244326801b023205e40aa80910e0e480c12891d3091a16fc248864d003604640bc8155033a156403a82c9184630f4414827708ee435a128c491059222dc128520f90b618e47fd5207812e302c4378b9284a31c4c3839169092204642ac82510f123e1c8ca85bf0c9a05e49034b039e222c0a905d07d05c246b2128d20b0e0e45a408c82c924222644128920ea423482c8cb4251896a0942907d195234148363648476a41745a408c85590f0e465424884c10b7e19340bc8707240f468403a520196aa08645c34dc58b2a37128ffc1550122480a60fc5f505c209d460f51b98da213921d6c7f1184509468d082550c7614d41288ffb075a0efa143c2c3222e0a1a8d7c77b0f0613228d3c7850f1613228b4c665023145866358e04a227445c1df45d797362d4c5e58b851c0a2eba248c5d70922046431991d520d512ce8bb84b31831094617682510785175e2eb8118a0d71a6c34f80169fd30b841f1838307760a7c2394f8f858211da772c8c1176e2ec45d98bb921322eba763d091175d3a2e45e887917562df46028a491a7d38d65ef859f17d9046608c8491091a093a6a8cb871aa22ce26f5d1a7174534c66548c19196b30444638bbc995345a48b04c9f96de07e45aa4c1fa0fa0eea2bcc59f1a81131e0fc8b60876f307c1ac835d16a10ec62bc85871075093e2df8f6d1952475400b41198592093c08c83b11132131c4798645193e22dc127854f076e0b248958deb07ca38ca263c89905923974164824f1c6a0ec47458cb5098e34c2745c7850f16184c0274deb8a9e0edc8e24cb58592093c71a8cb51a6337248e24cb5996a0b241278e35076204642bf87a11f221e0c1d6885c996b0b241278e3507620464383877b19520eb447144c78c820ef417791c48763046412782c9076232d46989139098e0f946f04d3191321a748cb4cb5914639748cb43b18232093c1648ec7076244e426383e5196a435a1d8c2c9049e04647638e351bd634c46e4864b1eda022c1d887a711321fc48cc4d318a9e34c474591170d3a435a6f5c2c9049e0464763870711321a746f590d70a9e445a763ce3311463b1c4798a31146622f465a8a2e9d8f38cc7638dc91eda022c34e91989d8f38cc32083bd077e0bbc12d879f011222d48cc4e359b5a190469647a190b219043d04e3385da38ca1d6c2ef075a019e04580669bd748043254d2d85da37aa64fc6450c8e153c0a5807494571e048dc44c78232093c89c83f11141130e1a7804501fa131208cc24f07260464164849f10ae216c2d985c10986131c64f804f1a621e2c6d691d51456010401f8a1b0066278c0468089226a007c4fb83491f721c141344c9f8b66130c26385c110ae093c16487850f1246549034b03981e2d945e98bf1172e2f0422b8b488bbb302445f8c0e898f1dec3c1804e898722642d984c31a62170412785dd098e482a524d1af16c5131e2d984c700e601c442b8d2c8bbb17742d984c31a62170442b824f0592481a2eec899098616cc0278781241a465a261c5c10bba1de444c84c31f1d177612785b30a3246542dc92090b82216c2ce885702320b2424f874f2152130c5188a2b008228b401f808b1326278c046913514923b1c26a834910f240cc51d8a35128a31a422e85031a8223a42b387a30fc241aa261c5b3049e130c7f445dba3be2e22261c24f0976444c3c385c11f1e093c1648dad10b6190c6f54119849e0b241708119098615642ee90f920fa38d42fa44c38232184c26144f985c20f8c79144c3859204642d9824f0a32176c64f8f911b92130c7b68b031cba36b427c4c9f8e261e5625f85f489f3022c8cc4119849e0b2408c84f91dca337a08cc2c9049e47fc5818dc90a32013c260871300e204643ca877b0ef237246d6839b14611e5628c804f0e26093c16491ff1b920b843ca887b0c3e327a3cac2c9049e47fc28c804f098201c438980730e0e1e545818dc9023234b486b520d85923652905cdad146228cc45e8a2ea413054434f8648a40f397490241e983d2005208cc2e107c6234408c4d2d8fe234b2902cdad011a480e3d191d5101d48061d887a89dcb1c4c17084bb20fa3b928ffc2e10a9e34c483e87131dcb0eec6eb85f504aa3b92795cf2b022d4716045808d01120bc2127c24f0c2647128fec229068147ee8e38d84a38b474c8e251dd8fc6) (ReplayFast.packedGroup 6 0x11da164c0b10f2619a416443ad93f60c7c77889de85930b2445e917921ae2f84333864f117a1d3c12887f30fea3d6c30e8b470c0a263c5f784310b3e0eb469d913d21a50b2645e82c89a4f0064075491188b6034c4888a36859302c43c9866921ae1664650866b21360b2466882550fe61fd41438f5b11f2054421581c11a4e06c2023c8f7008d489e04f8099161a1354285522585ce109c61ed117187942e62b78569217148866b2884f0f690be617c85d09943165c6504d5d8ba6173406a8d5ca43b1bb451591bda37a005257dc1eb15f546f63fa91bc808f011c286521b838e11ea90bc6eb0a6e2a7a8fdc14b2136485c89dc17d0d9942b62978dac87170bbc1c590ad002544d6375853714560c8428c512f82961932708c2e11c2201d231bc8570c6e4682583c597160d352e37682ed1a95411e6d68e330a5e445a819c2ef07153d263f484d90e5d3ade11683469c1710a42158f4a9b4343e489d41ff84a607fa673c2e120fa30f266ac0131e690b2666882c8996b1fd41608429214611da61ec3bd0776052c61e4ca18f8604645834aa98dd62aa2633c2170fd60cda128c59904a21f147e6425180ea07141284c3d84aa01d2583c7c30a5e199c2af427584ea2c1a518c4af0f6e1bea513c6692251285e0ce8a0982e607224d1c9a3009127be3f48a1692cb172c183474b81e604a2383c6871ce91a568b8834288ab165c03a40b181621c1c60c84550d2a3052383c0b1190a1a546548cb48d2b1f4433488988acf1b7c29b8eb700ca19340bc8e40820f041c01f451385be1c7418986e10dc647ea1d9c7110f92411a144c6d70e5d02c6058919684471d2c91282230765042e28985fc810713546d080828163042c0aa86df0f7e02c4144871d040a080c8738537228e28bc2e0885c8513306c5d687bf0dbe05548bc8b7f059e0f3c38e8c1916ca2dfc1b4874f03d63282058c7bf0dbe042c0aa80b10e3a081410190e70a6e0a243838a308513055405887bf0dbe1c74102810b0406439c29780750a6e0a2416f90d7117a0dd489e8a3301be0c42144d0e70a6e45e414483a50ace1a544fb87078b82048234ac4190e9e0d7410c8ea912fa28fc6654567a26a048451343398b660ce21d2d033024228e219cc0e70e0d0a2645e8baa8163042c8b387bf0dbe1e1c01e815522f21d3c0588c0b182e2d845e78b7b17520f3c16790d7074a0a242b38bed0d2a25ac4708a0906720d9c5a281c712ca1f843d28a8b0e3925961a584d501061cd407982331e9204ba34acb7b17520b3c515898314a642dc1cf8131048e1e943f087f5115e3d2c3438431038206c466a81090c450a265bd8ba9182e2d843df86df1456102445588a90d2a2fb4144834b06ce2d140e3847908ea0b0416184051e9605dc34f912e85131354744896705111a563df85678b721b7c38e885d1516076c1758c3d1461137619389c924350e968bc8ba916f60b3c60b83cf16c2302c5708a9922ce28ac3128b93043210641a78ea912ea25e44bb831f130231a45298c97060242dc1cf81ed015a091c61e87a50fc2382c39a88af0312135426984cf0d2a237c4f7433992d60a266338c968163042c8b387bf0dbe28ac3c3881122f21d3c86b90d3118a22f454e8ae5164a30345d58b6317a20b3c1b48879146e28ec51a831f130231a461a845d1dae489c1448bef09aa02c43f088a9114e1fa43d291b70bd63e0c123884f0b560e9439981931d1d02c626a845d1d123e4c27280830e6a22ac34986910dae085c04080b11d1d0a261b48879146e0c7c76b8bd1181a2c945728a9d0b721a643048b471a9a0a243f087e90fd61e8c4b28537014606242fe833924410a2602285e106d221e451e89ab146a250451d8c69128a2c945728a9d0c4a487445782890322137426985670a1506460cc819085130a2410b8f5b0e6a044c2658ce6a43b0da443c8a3b18d23e4c51b831f1a9a011476b8a3d1356251420d841d12ca134c284850b0e5e150436b8f7d11fe236c49a80c9037204aa4b2c04506d221e451e89ab147633fc1938081120e27244b28933243a0aec0dc84cf048629b40648e8ea44f2e5474e8c5aa44b077c3a55223879e0b3c1cf5221a37a00fa90fc36906e62cba147c217051d06460c88128a43b0dcc02288791476251490dc5090a1615042c841558e1e0552085c10b232d486688b845ea42f44e4324885b0f3a0f0290ac3e504f20eea085c7bf0215117e173845ea427167c22b43a797a213545f7410b82160e9c44c521187e226428ffc43b08720052847c2ef211d46662df8eb68217042c8cb4eb78a6e12743d1858524051c1e87c85de8a3716fc3238645029614ac03a438b82a623cc7fd909a84a3426c100c51b0d99042e08c810b0dbe28ac19088ef07161b7c515832111de05441288d2d04021c72128c42b21ad08065458251040d042e100810a89230e0443042018dbe28ac190869f002a4662085c6df064228ac3c381190e9e042c7a5820107170b8438e82030e0d080636f8a2b06423d2c38e81510dbe07ac5458c3d0f520804297820700ea47fc1768d2d1d6e44ec693843b085606841c58490a3ff2a2c100820700ea0bb40c283c084030a0410083c105de28c27a5c0131e95042e36f811902161c741028203117a426c479806514651c1e47185bf0b820222085c6df064228ac3c3917921ae)))) (q (q (ReplayFast.packedGroup 6 0x324292fcb3716a62f0c5e28b8501fa167c16a8219200e345a57dc4ad1be100162568005059624144fc89cb19222bec2e84005895a0c4418780c703d6001292ec38323d63e2430f85c10b7e3b1676281d7008147ae1bc8e7f05be47ac42e8d850dd6471a92dcbc123522e5a6f8c04508320d6c6f85251878e36ea8ddccad237635f2927d0110bd2083c4ec83410596277a8dad1b5173946ee92785d0964f2c9c64d513197562f445b18bbf23762e523c6c01124a2336c33491311e261e3292cc8072489495613d828108ed494600892511bc2342492a9257a48a397292ac01124a23424929cde11cba3bd621a8437243a005400980171de9494666d8010927724ec6ba4e158b6619bc70a47db8fb619cc44c524f82de0a1a926c597227921064208c08a4970d3c5bd524981fa0d6c1964eb19e763ac2923ccad1a91491621a84371e953c368548f0d17d9490e102871ca48330245dd8b911c0a2d7a8c7c091231d44c633482011166201c40491310c9248fe3cd8898a47b102c81a523b8b0a160424e808ca46f39043cd866b246d39ce4038e72a473426c8658644a46f051432450f78dbe43dc3d2523584060222919c535153d48c6158843721ca362c00b80152292004c7dc88831486286c16a859f0da22412356c8b705621ab2917c535156d48b660088cd176d40ae00980152056286a911d05f21b62e4290ec435086e3d6a8e7c0710aba23aa8ddc4d52353381463590cea28711048198088a277191c3669131833a05cc8d44da39eae0f3c8724d2f9106488a0d3cd2f1b46069c89850f793d61c721e9c53507a5375616a83cf1ba928ae6688a2aa1b70b544ef501f85ce407a869c36915652c6658c92271609407e21e914321ed3f4600a801714353a2e7458bc89d831ccc19189049d172ffc5ec857917cd38be5e18bc516da167c9144da1974a2e7c5cd914b1a8130865ed8bd523722f0a554c44311691ab62228f5a82171ab40d581a70c9a042c7e84a2f8d3a19ac513c1c50d9927b621f8d4b0115093e3758537049d263e3d2885907850ce603783388f1f16fc55440b1888245b400b80131485004605880110f1d24fe368893e8ceb2a6c33a8a97113924fe64780950df521e64298dc08cc30954847463382a602322e3c8871d8112ce86d90d887a72a7c6d0428780c227b433042519c5e2f72036cbeb117e2fba008c25122f202c460c801116ca301c3a78a2716fe0da443c8a3700da30c45e0406d944e2dfc18f8aab22762eb2008c25118360a1c0588c1922f21e4c5b284b31cf62eb486b8c070e9e1a6434d869f0b3223bc16085c700da18445f88c0f15d22a84594862517c63c44008887880db0dcc1ae8b49172e071c21791ce80231b4451b8a3b146a28f44fd8cef13be31a422e8ddd146243ec16e806d094e22541e980108967435c12880b10f260a1c60c91790d361a7c2cc88ef0582171c5b28c07181e1d3c2598b7f06d224fc69245c785821eb43fa883a89671a6c34f88ef08520f8c4c74287850e30c486942879d1618cc1288287175a306c73d90d3016218945f18c07181e1b4460c8ae915422ca48bc874f0f262d9410081c7169218141b98bf11e2221e451b8a3b146a28f44fd8cad13be31a422e8a311bba0b6c03684b31aea129c068885f11f501b636889df05b60b744fd8a310cba23ec4dc85c700da234a319c25117c60a1c5d68c1b1cf602c46038c0f0da230648bc874f145e2dfc167863316c9217e775885f11a528be869909b0586199c89e8251050e2eb460d8e7b0162301c60786d1183245e43a787930d8e359c23d8605172e3084788901e850f09448698a2f04a2434c0588667050e426a517c8f3243a019488b8a2f11f31f0c856428787ca1f1412a9135050e46ec47c83c0a1a7435c869922c8b8f129c2e389df05ba0b6c469522d9336435a8ddc63b02a646ec517521d91e60194517825d05da38cc1e081a70296334490e522b85da0f02128cf4104a144ee3349014a1a719a444c8c61905a44ec62b42c985520ef2128c0b10592300c86b8c6104a21e4c8698c0aa4530b3c48250d396c2166434f869b1e960b041e28ca10fea445c89e883b17522dec3d682cf14b218741b38b4484a3435c05891790592300c63082510f2541960bb906484a3305c43f8c0b0da20942845c5272116157a128c61117be328488b913d04a22ea45bd87f30fea0b3c3028f4b17da07042cf82010c3a24143278b4513963522851c2c10fea428a630ce8b18c123ae32288eb0c91422e41085889c1725f41974c6185922f7c60b887f21ae02c46018c0b0da245e46508e0b0d321a6c34f8bed1e96167c16087f5214611ec23b8ef116c20d2c204842f17522e4c16a8c609c170b245ef8c1710fe435c0588c0318161b448bc8e0b0f2541967f985fc9c17328412888290fe61fd43028f4b17da07042cf847b08ee18741a584091c1610c45a28ba921162e4a753c66f0e450b261648e8b816218443c9463383f20da41d6906485930b24319498f8d8211da319d0d70c661a6c45e869f1eb60b0434c80b122f232843fa90a30f260b0477888bd0e9e2d8c30e8b47131e0dcc2178477078a44f474546338c660b2616487228c6722f405890d7059232843c9820104a207043f987f51eb50b2633482c90c6622f4335869b0d3e426c7ad8cd10fea3a9a778d1170852) (q (ReplayFast.packedGroup 6 0x458c4754155896602fe0aa80bf181a38bc6048e5d11660ac44038d8b086e369a0aace2f017e042e2ee8c0c817f1e34309878d24be1e242b3810b02aa02fc3a78e5d081222cc3f08f651ff227dc5d58bd116c62fbc5be8b9509aa0d3c10c8a650e6927de717878d24be1e242b3810b017e05547b2878d0f12042c7fc88b30fc205543a7880714aa13d43c789f71736187c50249f79cba22cc40390b50dbe416c15884090f120f3c4fb8447246e1c74545861f0f5214bc2cd926122e62d5c5a68f97165945ce1e788cd175e2ecc9378b34a2c30d3c1b38b3093ef409c30f9149002a004c4fb8a28a16b42cc8c24f658c3e1ab44598e5d088a320415888071eca1e3c8a490b52282368c0098a29059e27de5218a2d24de27da356c6ad11653d9645b88b31f3e11148fb45678ace181c3c645678f1a184c70d878d24be1e2405f8e2f1eca2eac5f08bd116c6306c5f78b7d059e13542cf912b0446159c5ca422396fa2d8c3c48bd102aa187c1be8223168d3d9671780bf24be1e343c4861f212e3d9445f8bad17c62fc45e98b6523f22d22111c0d320620d9c9378303078a07ac1118f031c82071423a847b085e0b1a7b2cba717d62f745af8bcd23f22d0a111c6df0e3a46641118a8b0f521e9429a880f085e3d948ed8340a28f3ce4272410b8b72042a87bcd7924d130966128d769417220c368859f20e2243c5058b6c9843220c5b78c21079e281c67788948d5b201c35643a58fc20e94222844321ee201c27491410026286a87bc7e12102451c87b508990da42228a3c7e124d221b44039148a1ef1b445d38beb20be2f345bc888310da46e41678f38a10349845ee4fe780da22fc1288bcd2192420279ace7b24e21b4445f87af17c62f4c78884ad1f6939f65f58bdd180241c45e64d15953a2c946098c0517a22fbc02c861798261f8c60d43a5953a2c946098c0517c22f4402c8bee834f3f9c5ba41218aba1f7a05fc0bf074a055409081a7074a055405f90f9067308147814121817e0e940aa83391c5e0482289c6e31cf904860aa8e410241069e0d388b6874b02fc717878d0c2e1e4205fc513017e1e3492f878902aa1b7c3038e5d1ff222cc404880709ea1e3c1d28447246e45cc38e85c124690e9672e8409089e187c81383a5002a004c8a48f351452290c51684d50b3e2c0e10c8e0a94ab3fe43a78ba717d62d7c8648b9114aa086439a91611775295668a88b711661e3c21b8435100e203600a91808a271e3492f837905be055436f83b31b0e144c2e085bf040645fa05fc78d24be1e240aa8e2f14aa3e5405f8b0317c22fbc5e88b6318362e542cf84d50acf086474e8e0b0c3e2d1a05fc6df0b72159c8b9885d0c1e203405f85fc96071e34717925f14aa1e240aa81210f96426c032861f21ee2c0c8a38383076543de3c687890c3e29547ca88bf21ed28165cf914b169e2e0459984d50432384c5028734874b2e0c1d2838319670b8c65950f7974e2fac82f8b5f21922e445a182190832382a090c6df0e3a4664102820321ce14d487b91750242022a87bc80f21ed295636f815506f20b7c6c383b30b8216fc38e8223040600fc64d410b916e22cc0858f5905622952939c4ad17a546ee30d8bd080b3167c43684ad2372016450387b30f6246ea938c8bf180d49a693488cd175d49a63d784ad00b223345d952239ff22e9c5f5905f21922d0c5c888831c26488c4ec52319ff2409c9188017002a004c4fc801f145a35dc521523980e201cc2978667247223aa931cba7119a2e62930c8cd1761497e3c68e2f0c361e4292ed0951759487645b88b3100e487292dc8b7116610d421b88071fa3004c7e851f7900e43928c6c1eb018e463284ac8bf174d38be3c686131c5e30343c691f70c0e2e945bb83cf059e1e343c28bff0f162f2c5ed84ad16ba2fa484a861f168147de3c687851c5e2ffc3c58bcb17b612b466d8c0f16ba2e943a786071d8a386c5c784190c3e3b1a898c8c117713b1e5d282d517d22d041ad80fd1e123a8a717c78d0c261e343c28cdb1c5e301c3688c1b1cf62eb43c58bd316ca1d3c5f18ca10c0e386c7888ec724c62dfa763cbf109aa3c4470d8be3180e1b445b28ec524d2496a717c78d0c261e343c28e2f180a1b443c58bd11756336c8b388670e9e2f84650860717de167c7638ec524d244c2763cb7d14920b3c9304e2f8f1a184c3c68cdb22ce1e143c58607118238bc5db8bb11d8e2eca717c78d0f16181c65087851c5e2f245ec8ba316b62f9c2cf91f724ba187c5ba8b3f23f30b3c8fc51f78f161e145e48be709aa2d6c4338b8d0c3e106410c8e0b167d38be3c6878b0c0e38bc5cf8b9d21222e6a717c6d11942219c3c2878b0e9e497c92e861f24ca2d4c5e18e2f16da2cdc4b382cf23ed4996368926524cf219c26a909115022c245648b5516de2ce41b38ab312da259c634902d114e46e292fc6d110ce1e2c3a7861f24be354693386d110ce13548488b55170e480459c82d5219e0d6c6358d50a4df40c47c24e0b9c2603f41ad8e0b13c149b65ab8bb316e20d841678dbaa4d723045d84fb7995a3eda1d7c2d5075d47ae4cf89129d8b0de48f5861f0b8216fc7628b1aa4d30e0c89e8004a4cf2d5c5ea8b8915f62cea261cb55170e48045b78c9f09862ce2932cb5717aa2cec5b882cf079e0d9c6dd5263859e07e4930c90513f2) (ReplayFast.packedGroup 6 0x41c6440913ea0b321bc8675027803a43c2208c015082123a604b88e89a77025c69d49ed901227b27e0c7d91f993dd616791c0897b12f40324e0590de381218ec8830639357e3748d5e99971d4c6654ecf90d63b3a7b0c3691ec13ce616f90869c4b08a47124d7f8dda35fa79ac69d116539f61ba917c9c6f22948b54e2385c6453a6fcc6dd1c45369e4529166833b06748f74a6b85c2431a3edc48d14d5018e14280628f1b221c66d8c1882ef02b414a40eb81d61f6c69086690f1a266c44c8e0d153605dc0be86490d9a186c29a859a9b4b130c38c4991a3ce2e3a3eecbd517622ce41ab8b868fb73d0407545158fba1f443ed88990dc22644140827d1bf2145441f47db8fb61f4449c4da39c6e2f52075c60701d5358663587349aa7354c3b1875b16bd354e5e6875d16a5315670d8b9d17b62f545f18b39170e46d45e18b55240203f426a8d171c1625e442791e2984b16ac6b0445384064162075c0bf08a6330c0754c218ab21c5a075c453017e088422980eb0c4a3fe482d861f18422eac54e8b2517c22fbc5be8b95168e0d4407e921d18363a7476784e912ea0f2c1e68cad1a9247442a382869843187c82d8c21184a2f545cf8beb17122dc459d83cf01a60d441808967186a315445f8bf098ab39742048e92984b30847fc8c5524ba425c30f8da320b60f3c6a988bf1849354e1e7861f172e2d241a880fd1aa6186c5e94da397c6318645f8bdc984b2e446128b4298ab187c82d8e5d204e22cc2048435100e42cc00a80131b46005c5148fb909d2290a612c41909d3034c1a88c5488a702fc2298be117de167c2748bbf17de303430d89d712521ab65e88b95168e115c5b144e988a6309427486ad225513a60758c612255114e075845309d244ac05f8a0b8c36282a274c0bf13ae3182229cc25225603ac72e88b3056231842228453100e2902229c0eb184a318472e88b30dbe201c7b984e92282114a504c6cd14121922630c0bf0c36397445982b1088e1b7c91b87170e3246547e04c2581d6308605f8ad78c362b0e36f87bf145f1c5c38c91951ee9282e36f87bf0e2e1c648ca82050406439a2b3c2031911130e8ca83a5a3aa3f02075c60701d630145f08c0d175602fc3128bef074a487460d91670c362f443aa8d15075e0b541108b94874b03ac5f08bef175602fc1d28c1b22ce44ac5f78c05181a186c5e883af05aa0b3c5ca89d716f90ebe2cf886d0da23ce21d2c0eb181a30145f08b25153a189445987e10c362f443aa805919b6304a075c60701d602fc1d283af17fe186c1108be7179230043ad886d17462e3416a925b1e690ebe07583af174a2b0c5ce43af875e03ac1d285dd1cba22cc81384351b490ebe1d280bf04420e94075861b1fd63fe43688883017e187c91188bf0f5e0ebc72e88b3086a1f8491885810af628bc2b3864f1986416c6308c2114160f3c6128ce2874b03ac91684c301d60e945d28ac3a01a49745cf88b30fc242248ed43a581d62b0c30d80eb15ae3fac075912b017e275c3128e5d074a22ca56bc61b098603ac30f8ff90da2220c91188bf0ea243dc1d74ac39b4e30221abc2d506ae48f24dac8cd1685130e84080eb817e03ac1a584c315860df430d8383070e181c82d8ff9136a2e8c5c68be716ea2cfc5e480fd079e354a4dad05b160626d48a58b69169e2ccc8cc8b9a936b1b444da8bc516e239f45ab49b58da2220c4f48ff90b3e24144ef917313f2259c4d689d9140e26d4518872715ae2c647d28cc920e2252c5a98f7d16d92c0e5f48b7716ba2d048e78bca9587181c07584c316060de41bf8ac31746452c5b48b4f166646648ed4ac381d62c0c1bf837909862b0c5ff8be916ee2d745a0859f2332186c5e54ac3a30a1b440758b0306f22b0c261907b24da338a83dc0eb1606186c1bc837f09860d2c4368cdb20f6429c5b54b039606452c5c0861f17322e7c5d28b332262476e30d8b9aa263115c5a74b03960644c466d8c0ea30b2edc4608cdb180d2c0e7fc861b0c3e336c58149b58b3e1b444ef8975140e40d48388b8489872f6c5ec918506fa186c1c18387170e416c5e189b510de130c3038bd4a39f167c8ccc36700d540261e782cf110626d4763917320122fc49328ce2a0131b442cf890513be259c5038f8520e22d4a763c9b517862f549338be29aa3181c70d861f0c363b1c581cb0311061b444da83af1aa22f0c6718b37170a2d4c2cf82d5083203f41ad90089d8f2d745ed8bff171e2f2c607876f083212b47634b0397b233a45c68b3f1792301c5ad859f0832135458143af9e222f4c5f88b49172e13541d751859762230466d8be2a3032304607517f976e230460351738da22cdc59d859f1e733ce4838507b859e2b0c8b98bb3166a41ec5d751738da20b3c441917301a60c044b3890511823c428b9c8c1169142d61a68351166942ae16a90071c0941c62cf86d11202317c25687552372334c37d87e1215503ae05f887c817302e40ba80ea9f8327ac3d44f658da212b45024e7d879e36ea63fc76316b531865bb8b6f16ea2dc48388b6c94cb39f460442018cd23c4a0aac7dd0fb63a0205fc0bf02aa19a44cd889918c20a1452a8e0d080605dc0be86490d9a14d4100859a94ab266c3348c7f187231dc2ab91f111d528167e085cc93ef12b46cd478d8cd2266c44c8e810aa6155c8f891ce8acf))) (q (q (ReplayFast.packedGroup 6 0x22bc74e8223044143de1e788bf22622f342bc89d9063e412e5af8f851e83187c5a14da78da2369a77dc2f30c3e3c4c6028be717922cfc1e7857913b20c7c7c28b5a9b4f301445f8c0094a30bcc6908ec717e2306c1e7861b17a615e44ec831f10a20bcc30f916e92b31a744ac866911321c8c5288c09181e231c5dc4a518da23bec3e386d1176e231c60049598d3a25646078bb9118230324acc69d05e61b444ac912b14a23c4c6d34a519e26301a4acc69d0d361a7c89586d10d9e0bcc5288f410f7e1e2c2cc8959107e1c6400a827b040d3d063688da7980a2b5e4608bb694a323bc60387bf12b1145605f869d1c3629445ed8be9174a303c2cf82cf110e24144b3851515ae34846064ad797b62fa42cf8e1b174a303c44382cf120a259c1e7861f16823e145ae451585e62ee446388c11812303428a91f494a302fc34e8e1b0d361a7c3438a51173e2eb456b8d21173a43948a58b9f05e6369c30d8b9b09aa412c165905b06fa10bc1a180f3249e1d8c5a74ad7975a2e7474586691132186c5cd857913ba31a43e08ba70fc62b5a745cb9914ab23045d54a51817e1a743438a511a4219a444e83c5059e3d04745861b0c3e451c8a2888717a6295487b514797e22ecc4638beaa28b0b3c70d859f1b5213548648baf118e2f4a745cbb117c6231c5ee4ad78eb61392528c2cf017e1a7470d869b0d3e1a1c1798a511d8e2b5c5f78c1b0b3e221c489899f0af246ea56bc2f30d3e1a6c34e868714a23b1c1678e1b11062b5c898859f1226267c2bc861b1d162f32898cbf1117e2faa804c59f1b5213548648e8b917e2f4a56bc88305e6294476382cf1c36187c56b874f0f0a1e2c8048e8b17cd402644183cf059e0bcc8048bf124ca2f12804c59f2132241459b8b5312ce3e1256bc883059e386c179861b20123a2c56b8be69d17167c4898da9133e13547458f0f166e3d1407e8b84a013386c17990089d8f2f8c5f08d43117e2f748a28be3117e2f74898861f1d8d45165ec91418f0a2b5a898c2c10f161fd46864a51a03a2944894cbf1218f2ecc4608bee94a3386c2cf912b226244a45df8c1b180a221c20685c713b229442bc88af17a21f842cc90c6a253167c16783cf1106244c482899f12ce15e430f9128a263187c898513f95562d92898c59f059e44c45df8c1b168e0f1c4438cfd1f7d44c62cf82cf079e220c84c890512ce44a687b88c10c362eba87bcbc11f7e2d2287ac8ef118229024acc78b0b322562879cbb71f7e2cfa80ecbb117c623045f04f138f0a2b0a76ec435203939ce6a48b489beb2d246c48b969a87004c00b8d42945b004c00b80151459350e00a8a42989b26144e94a5592ce11742bc49858c9e1c8a3c6c3c7059e3efc5558b2c8d2f0ad476e45158f0a145209bc5a909ae36a205fc0bf01d642a46058ba9059e1e3409b86cf0da2300c7ce8c17079e1a5c8cb8989172629540e389850d9a187462687c90b3615ec4594c4da32e39cc92b4a5597da2f7c2cf8b45161e03f41a88967186a1174492872d0bd12616335909b1c82473473990671e951a5e3688c030d9e2f7c17987bf0d2e25bc666898517da2d146838a45893e1c5a34bcc0317523e7460b83cf059e2f7c17989851be904de3c680eb026e300c64280eb0f1a2fb45ef8c0b2152305c522919718222ea4167859f1106277c4ec890512ce0f3c5708b210c4a22944c48b93161e2d1430e8bcf0af21d6c34b4a4581d62f7c8548ba9059e2fb42cf8883120a259c4e583cf026e300c05f82f30f7e29140698d071a860c12522cb45130b187456141378f1a03ac5d480bf026e295462641378dde0b3c5f68bdf0b3e302c57090a916422a6460b8883079e241442a890113be27e4522897d130a31a44ec8f131822438c60e87af1462323c44a89890cba2e4c61f893f1992252c07f8331043a0c7409b8c269e272f7c5f6859f120a259c1d78bcf0c3a37d65a28f8516c11e360758c0b21e619a43c686d11be91e36879866901d62ef48548bed17be02fc3c68df59e26300a3c6c88b17520f1c1678c0b16422a64312878d1822231c60c8f350fc2202440380591e962f3c30e8b451f7e259c61a83571bea2e4a3c6c3c7059e167c3c683af120a2f3c4b38fbf0c3a2d12879c0eb21ae43c666d8de09ea324c47a8469793be276426a85e9033224046348cc921e21ccc14d8696a1a303542e74c8f8f6607ec64749ef8eae27ba669c86d19a5404e36c901281071d7c04150c78f7e431a84cc755213113a616684e89cf3025c73c50978f0e4342843c3f7212d41c63aa908698cf219c6334d8f812e363a79cc5a120e10fb61f68f388bc7178c66b91289adf2004459869d0dca1a9c45a81af02461d346b782a90f5642f42a990cc9d2321b4195810101fe3a4220fc86f083d01663b38058a05b21b4816501390e2404a37bc0970ded43c64369146810721c4041438b82a60e2a7cbc8711f2d402e04b900a9c1721c470550cf80de47ea863c6df23e52c7e1b38b1ea16721bc8d4493b812e24ea3f2c09d0fc90bc600b82f0988b21bc8a2479d8f3a3112853c21921e9425e03790f2814321c405050198ec64062807c763201d40ae00b902a9deb3bd41cd4f4990d23d227f4c4291fd1421e43691b89b7f21bc6df508190da474a633c75718cd307e0398c1ea0f706bc8d141e985da07a2272c86d09c9) (ReplayFast.packedGroup 6 0x343c1c18fe9040a396c1888075160705ec23d40ed8756019c34d869f14ca1a1c70d80ed181e2fc47888b7f0c3e33aa076c3ab1a8a1b7c033869b0d3e2994343861f1c8e03b431e853710ba329417788bf146503b674191170dbe1a6c6e48dd9240603b431f8e4114ff07140c34a65884e0df4360847921420a848c446758dbe095472087a888cf303c5f88f1117a630546038d4114fe35da1dccb0317fd0eae33a912a80cf3cac2ab8067075618941288d150c9e199c84d91170cc2119c215842905e20ee442b86ed22fd0ee61288e0f245e1eb43f08a65117e0ee2233d09b0cc238cc907917e875718942ab806704a2345479588f300ca471417686ed1c3a32147f38409085610a41788535240a192464387ad07561f842bd83b90d9a071c23380b9215a0c440368f9716da2dd48448b769fcf23cc03291c504ba1bb4176862504a2345470d904719e21eb43f083b90bba22fc7f38c00961f0b3458750ad917e2d0a70ec7910441019e795918b215a14d47418e1d0c3e019c2ce885b187a1024215842922923ee45168d8b19aa28a48d1c4d50432382a856c06511e61b7c90290ad0c91462e74186df0cd6426c72082551c1e468431d9112a30b08149055181a13644e28bfd1c50dd614dc032866709922adc3c7923b09e90ee66078bf117a64224603406780ca23cc36f91e90c8e44e465288e307721f2c0334d15981a30147f58d14990b32145cb4d159a2a3032795c55722551ab65f786ad1819369e28c8151206634b40444519811e024428c49ed82a2023c173843b1b4e0f0c7fd90330212426c62a8f2a8aaf19a44cd89ed1a8a0fcc888855718ee1b34904861f039131060fc83ac901f350c8728a2d1f7223bc66a8a291b162bec7e8444d889a203a565c2af0f552a365468ad5162a3102407c80f159611ca8bec3511b8145ae6068c050da245aa652c6e319490b2616483c0a2e720fc41a82a5058944765f08c0517a212b488e516f82263f5a8b5c75519213da61768f68a2cf49045d3514f9936048c6814d539aa630245ae877517951d2e3a585fca28f0d341aa8b4aa28b01140698d54a2870a041064407850a101a090c2850241450601f80410689376636f8dd9215a192a84ec27507753dce3c58cc299d742746754e839ee63a0a856c14b1c813a0e36f87c90a5e3a0c8bd92029ee71f248564e1d8dbe109c173837d13e63dcc6628341007e38ec82383e71c8131f616c88da91f30b84376825d0fbe38743f9801502a20f0447c907c8a0b167c28247df8fea096c70e41218fbe048463e4e278fa6389a897c6df05c2080c887512980de081455f5105870a41fa741c6df0f9214bc8ea92031bb2462c741864d02a6481283fc2e120fa41fc188820501c601d287bc71d02321c62526cd6d002e3f5c7dc9045149942861738340851321b426b8288a13b0b345cb5049893e40763c28df4a013127c6fa46758cea27b27ddc03b006e00e480849ed9132484444d46b388821aca0f8c9ed05de054c0f846b382a234b404786b30a32450a798c43f088229026bac65d1ae9146629b851893db202412d89ed0dd614dc3d540b1887e02c26d3c2e71f760d224f9c6eb13e528ae29a912f1455315629b825d01111cae075869f0d363bec690869d0d0e1cac0858d2118aa01b4642841905aa094484a8e1b0b3e3cc430d8da720113cc660286170da24272642d1cb1729315669090951c362fc4788861b190909461288be28e5703ac34f869b07061cac6a88d8a8e5703ac34f869b1df61a743958c549df70e0c16f917106821b0482491888e5703ac34d83830d3e1cac8a48d5185821fd4851847b227a3284725472b81d6186c690869d212a386c343859f190a35442bc89d913c22384656897d14a6344477d82d50832277c45786d10dae1b6439587e90fd62c5456a8d17020203fc6144efb972a42645c64d519a4203ac34e8d5117a13b1e668883a990b301c5e98b970da23bea62ac61b0706350c1608c5522e21b0423c4c558c3e315252ac15501d61a745bf8a55190a2df48a090a094ab03ac34e8b7f02aa1a1c52a8b79117e34845be4a5596ea2dbc5b88b771862186c5be909916d905560aa8b69173203ac34e84b314aa2eb20aacf311d8e0554075869d2256282e3c28a0a9d8f3cc47638bb9203a12cc606501d81d61a748c04ec79e6212cc075869d225203ac34e9095203a1b4476350959106221c60d501d81d61a74895901d01d61a7470d86871d8a167c84a90f7177e2e5416a89df12ea38145b150f78b3e23045db8b8321322ebc3c589290bf62cd284acbc1172e0b544ef89751c0a2d9280ec4b301d61a7480e4f3181d61a745bf8b711e6208045b588c116f93cc6075869d16fe2dbc5bb8b75212a2df433488990f5a3cc4844861b16d93cc65bf87231e6142564608b6a9ef322dc92c88b29beb1b7c7bc4ceb972e2d945a48df504320d6c07e8cea9df70b548824ec7a2fe3012528cb3f171a25666c48dab06ad035e48a80d68bf70b548f58d888a2b110c2fd422385821efc3fa8836817f02fc179869d0a2a088c5d28bad0da22e8c1008bab22824252111c69d0d361a7c34389591a42088c60683cf0bba362c5f48bdb0d0e187c1608b411af62e3c1be842f214611e2111cd2110a2212470d82f30da23b1c528861b1df6369c87b8bef0c2e2f442bc88e114a6)) (q (ReplayFast.packedGroup 6 0x3d5c0588f31149a3d6c8a481e914510ace039866722710936303804f8c36013a0f4c3d909d1069e164908f05da022a0aac59f1b1102fe37086e3011901b61778d1880cf1a7c6d3404f90e6019c02780bf01d6055452a869b0d3e0e0c505872b1aa24392027c067009e01b41708d0f07c60e0c1888b170c3e068605c80ed84ea0f02036c04f00ce386c076842b084e10a40d0861f142e01b42ca87f3158607a412641a18f0a187c0d085950d3609340d38e710faa254484d81c520d906860d08d42849b165434d883d058611a484d86cc834328a48a48a2d1b163d5c7dc8cd501fa034c1a88045059a08646aa40ed80ce03b43fa81a0839327a40e48bc88343019c02780ed1e26024c27a81a10582392c41e86cb1de103b603380ed1e26187c0368da71299069e161909b0d9a11bc43e40ed80ce013c78981a701d907a62ca8fcd0232426c28d86cd09ee07148458074834f328461e861f10b2216c0368a2b1b4e285a076cf130c3e01b46d38a170b2a2b0c41a406d8d361a7c50b404f80ce013c3fa806700da03b402781a705460aa40f487df11f23284375907d211e022a0f4ce4b106e41f4708908f00de1bd20d3c09309ea06840f4907d0b2e069a0f4c2e11bae0eec0a5815304ea46b20d3c09309ea069a0e4cc7f17fd03b602780670fea013c033901700da0e4c0768687039210e4151911d194a07a43a78ee483d30e4c80b911d0d0e20f44608ee5177233845a841c981da1afc027809309ea019c03681a70343096c65081a1234e263c0a98496834f20f441a829f03431f0c66884c90296312424b40ed809e019c80b806d072606843a781a708720aa488e8ca5039220b4076858b0f4a1b3c935887f0c722b5c25688c117722ecc6428b6a83932b0c22441a78342013c04984f500ce01b481981a70a2e125a0d3c08f034e426c12682bf10760acc0318e3b07760b9c11741a1809e024c27a806700da07242cb84c903420a8c156883719a21f140f4866b0b8244e20f4c08f01261e3c3e2808b041a1bb40f441a18392165c0d090170d8a0af418d814b00ea0afc41b82b3080e38ec11744979a961e3c04541c9811e20f415182bf2136069a0d0c08f202e0b9c30f84392066045c1a482a705420eec1e188370296101a027c06d00ce405c35e804f03920b847628497104e06842259033034e199c335907d213a482a0d0c8210232209c0488da709ea068447c8ca10f1e1b3483e80890cc2426a24bc06700da072476290170d7a013c31b8597105a125c2258ce6892f41f41708151092e0f0412a909a8deb0a0c905463791f23284561907d19ce20ec89a844b058a198404441c980ce405c35e804f0dea0724413882113da112c04881a10d9a1464335909b0c3e03c431b8f69071602224f6c067202e01b435e81c90c3e27b44a6c7f3142d072637a8067202e01b435e81c9089605440d0894d0d9a2c1c84d827f04fa09cc68e83c0929b01b403390170d7a013c0e486f5089620b436284968c7323045d7449782a223cc904864718aa215c3d241c985ce187c4f68a170b2a125c41d82c504fa01bc13981c8892f165456141c983920f04366863b0c7237146c6849709ed1bd6033901700da1af4027839320661bd44138da7034e426c907894d223a1fcc87a494d85ce187c6c681170692078c11646f580ce405c03686bd009e1d3c1c986f5223a32944a68c1f058a09fc13e82731c8532966078be317a62f046038b9716fe2d941ec9147059a3cda60fc393223a21fc60f858b0b2a3f448a48a2d1a86362c7dc8f570da212b4642c2cd19a5307e35e8b07958620ea0d3c61f034d2b0e8678cd0929b019c80b86bd1b4d1bd681982e70c3e27b44a68a17022e16541a481a7107608b40318e3a8d7b1a6c34f86f4809f01b403386bd13ae2b0c225851911f2013c83d8089160e426c83e86609587019c35e892913ae0b844a68ac31b4e1fcc1284ac39c96339a35ec61f0d7a019c036861f13da285c2ca87f322b929965f78be1180a2f445be8b63239e2d1a50bca2919aa3f448a48a2d1a86473c7ab494d858a09cc13e83ba8deb29047ad88c111dd119e84d851a86370af48b2864681db2e544608b8280db019c3c2806d01da1a6c34f846704a21bd44a686f105460aa418d88370faa38424a6ca17029602e44a88c1f00ea165c4a6831a942f0b846eb83c320fa0a7c18d46f58f0a1af61c4887c88cf019c3c289291585113600e8eda85e32f8c5f88b9716fe35ec5a441a78d9a285c0e4864702fa3932076c06701da069a15ec8f304ae093428d808a84a329048a48a2d1a86362c7dc8a29242633520d3d01d0f7e465489a8cdf0982165c30f8a0881db407428c8da7232a337c8b1406d80ce1e144eb8ac280cf21cc03380bf01d6055434d869f14aa3bec036872b1a422eb45d388bf175501b643980bf02aa29541c180eb0d3e1a6c30f8cb30dbe01b422680ed054642f423d81c51c8103b636f847508e60714152829f1c821e92036c6df227a0fd429787c921cd019e033869b0d3e0eac03686bd0cce19a484d82f1057a3bc2036c0670d361a7c1d58a6509ea1a1c70d86251a8a03b41788251190a10a47f48d1508ce21fc036859f0c3e42b46c489d913f632b418f81a71a0e0b340698d7b06a2127c4ef8303078a1bd412d878f1c66423c50d40ed87563a0c88b80ed05c2) (ReplayFast.packedGroup 6 0x114709876f1f0214222bbc77f1986181c30d8c6309e615dc0498d449a3b34746528bd49b4f22bc34590c695a72b4c5f24d7b8e8e17446a8cbd1095a30126a2c7f922b9346668c82031df934766528e2a9a3334743bf89d71a32122c80e4d43977e194c5d84d2196662e7c5a7914b1c15347636e877f0c0e275c68c861b0aee13cc66e822b017d33761508cdc9a331b748208ac28f632b0c3fc8250814b1ec40524d15913a1f3c66b4d09840a01d2682c4cf09a630a2675c2cd13f2280c61a839712e22494120811f0605339e44d889907e2335a670d18d0ba12b2e4f28aca99a7138c25a851c995f216442d849c995323245ee401180ce0042652c5a10b3e2f9264ec36b05a63272650c1eb074a1b3c37f4c859f5a178c6544c81815e05b461d4c558b422ff261ec89b113219f474049ed8dba1dec05f89ec983f0d8c1ec865313a507860f0885b10b202fc3a288050f363db400a4a198dbe390438e82050406439c2a8807487a72f8c9398c0683e328645ef406783e2019c1e9469da4c62eaa1e9c69d1a120f4c34e8f79116622dc40487f11e9630f46f043d38d3a342434e8c55183e336c34e83d320ce203260fc69d183e43c263fc7f110192b1e3e28ac7106d315634e8c1f10223bd445b4c4984fe0a1423b4c1f8d3a336c60f88b7187a2034467819f148130f63348f35247e458a406c017101930be5998b0f16d1307e34e8f35056222da585d0c123592c1e24984f28fbb2f545ce8b871b461f744388cae95af267c2f447d58faa20e2561c6dd0ef21d0a50ec7e714392aee0ef822a956f08641214a558dd22aba515cbdd116e31cc2228d42943b087419b48bb807600dc7998acc8ee31dc43b98b528ecb1d9460888bb18011d96573876516c128665e784ad1805282e36e90ba941328743f64661901219824f6c6dd223509463bd86dd04a127a66b68a62931f00dc486496991b628623c7c78f17961dac5ff494d965a25645a642bf857e20da47ccaf51f5e2bc20f8c61103e122ee3b68b5e90ff13245ba4821946e2a9a359c203207513265c68deb09911906026851c8bf31b9c374808a83e319040f8869d0c2616cc91c86651c2a30bc2cd8de122760f4e21a85f883e3208430981f107a61acc7a548218d3a336c34e8e150c2616cc3328c2f24a51f7e5e88bef1a0a30121e9c8070a6a321c1e941378dae04da3a5d0bf177113fe26584ff0e951e3e3a9875f17911cae07283168e17048c53146f58dce1ba404446cb8ed61db45a946bd89262baa358c4f30e85198622188ba8c670d8459643d38b661ac4403853507a6193437586328c7f3e4431f87a68c831a7466d463f9f221c2c3d546398aae214c22b463797722cd45d98baf16a2155c5c145f3a3ea2e92090c017002635b400a81208b0b155c26a884f1c25155e26a886d04320d6c07e8b0b20b10eae3bf83aa8a3713cc128451999123b6c1038073098113a65cd8ba70eea2d3a08cc0b109d2046227ad153155d0ed640287aa87571fdc87e42ab885a3652090c04314c501b602080679ade02c2020c0b10dca019c34f80b100ce04843bf804100d9095e6418014808313d412b80150081095e3fd82c119ba392c3618ef08243019c34f806d00ce048431f85b90b7e216c058869b0556095c3bd878322ea187c50b8d0f07c603b2090c06700da02c40438d210d321a6c155877b0f06048422442ab8d3610f412883b50d360aaa0d3cf11080d01b603380b107561dfc27a806d1906069c00a45178f5a3bfa036c0b100ce0eac3bf84f50fde258c34f806c89ef2efc2098b9480db10f403690fc89eb160c2c3874289d3156c8d74257802a095c1e1843d05621e0c2798db8834f05440d78d2c824341e4402825b0f56190429b8121034d0aae020806d900a096c3d5806d0a6e010a020c69f20d6004c02042a1854a0a843a240f1854e0aac3a2406781621b9405880f100cd13265f38b8d139a2cfa1c5cc0116862d7c8cc8bcc86372f8c7398bf081e3132429a8803246645ec84d864480cf02c4033877f0fde258c159918108ce16e407842b384aa1f143d240f18c3613ca033c0b100ce006400e82b30f060e2c2dc84f301e2005440291be81e302c4033855701e20c6a1c5c2ed22150ace058855700ce0acc18dcda707690ace21e80f1885644aa033c55700ce16fc2e091c480cf02c403387830ef6155c1599181010e03c41c5831b100a181c224c61f142d0e2e47986610026018c83c431b957614dc55b40f1a30201bc043808f0a3202241c5861f01e1019e2ab80b108920acc8c0831b00ce10ac795431b887a40cc18d80410f9614dc00b8805156d132629a8803190d125e2c0857d1abd11262df85c1008110f6128812319021d12020c04100861d22203cbe317a62dfc5b28b492332301a18dd0331b4e41e400b801500860c6a1dacd4b100a005218dc5f3237d0af6271902684a31d24796874283d3200c4b440eb8b0215f43a140bf8e8a16143a440b18c36093434e8cdb049a1a740758557017e22cc3f08e5d0c0e201c220843f145a45b405880171fa2004c6c58f5b2292007c3d79088817f07a4126869d01d63974220843d087e40bc45986070c3e09442c0857b141202fc333866b213617048c241e9849a1a7407585571cba40bc45986070c3e201c0f440bf8c9a054c1da80bf10b907a6220843f0812)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d8404b800f1a76277c51486cf0f7e1fc43d1861d0c12147c29c854d0aa21c1c315470599aa007c7a587610ce63e74520467380ce2c4c66a801f1e96025c00b80150026113c1b788cb119e28cc4068e0b0fa2405c22d864f19ae19e444d89f51eae290c1408889001e2a9c2d08a370b8732b478c89de88b7290400f8f4b002e005400988cb119e28cc2f1880c8757117461a903501fa214c16c82d71d3e17a21d2c7cd0ce622821aac017002a004c00782d51eae33944fa402d88b6034c016424d99761d642d380971a821354474868d18d907966c88cca81db007c45e8f4a803f005c00a801301da007c0f2824d11dd079630380150026005c076801f1fae35b403383ab1eae0e9451c835514822334519861b0c26187c68f85c303c90eae0908d8b002a004c00b80ed003e15543ae8cd4874b0c641d28607229204846c5886d05e621f466a9021070e28a46ea8e1c874b181c8a481211b1621b400a8013002e03b400f8fd71ada1d3c2aa8f57001e0e941aa8fb9075628b43c48cd5143608641a781f90e0a28cc11e89fb063e203e6928dd105fd08f64a48a07047a205c19b4705802e00540098a1b0242362c076801f13c600cc8158704875735b47eb83a506aa3ee43a785551eae181c8a480671626169c0908d8b002a004c00b84d507563d6c30f8a290c26384c52189d90ca6491a1d5c19f074b005c00a801300ce0484076801f148223345198d1f07560c64526861b0f221f1c36f8a7b11320e948738cdf1e050eae00a8017002603b400f8a41119a28cc1d587b199ce2a5c68a43ab94823ee400a801700260484303914900ce2c4c2d38d8b10da27d422388b70d0e3354702897b075618e64cf85e68823104461e45559fae453c7dc86072292019c58985a70242362c43680150026005c076801f0c3e186c5148a2d01fa135466a85e90432403c4ee88151ebd04862aa812111dd155600a8017002603b400f824d918e09320f2c607142e1b7c17e87c710ba07943d444f5859e4492224c86d144a1cd21d5c6072292040400a8013002e03b400f875d10da019c58989e3132600cc4bc897b18d2267c65d861b145a135482c86d718d90d561be826988660d1a126ca41117e3722076c0ed1c39073e31c884f08ad03b630987b11f72005c00a8013132600cc52183ab143612b41aa874f0efe362c0588cd510de1b4458985a1089203b444086531a6a366c2e68f650f6e073c4e582d9192a267466d90590d0e134c2678eb30c5503b62248017002a004c1d58a1b06aa1dfc6c586d119aa290c256824d14821ec47dc89e3006628cc700914909aa42cc4fa826901da3d5a224c015002e004c52183550efe02c458985a10756286c6c586d10f623ee44378cd5049a2904477888521ea28cc224864f202a42ac4fa4449910a16844378017002a004c7b282d51b890d5600b801500260eac50d8a43049a29043d88fb9008633541aa844913e2019c05880410aee410c4fa8f5720b61b3c9284449802a005c0098a430b4233542248a3309ea178c7ab44f5802e005400983ab1436290c8cc84f48893005400b8013148616841d58a1b19aa1dbc1268a410f623ee41aa84ad0ca617344e889d518be25c42248f5703f20f64802444993a225144e58c95002e005400983ab143633543b78a43095a09343d88fb90aee24a46c58a2910de086419b8f010fc2162c8ae43ab89f6407400b824d0f0a13042aa855b00e645ca126cc4d1c3a09342248cc31eae1ec47dc83ab1b1621bc66a8dd509e9112600b8015002633543d88fb9049a0eac6c5821900ce2c4c3a7878b0f0a28b450d86d10892452426a85a7202203f427ac61f14511126700824d802e00540098cd50f623ee42248f5707063564715874f0f161e145168a1b049a45243078603101e29ac27a424d9b161b443a7821911de21ac00b8015002613546798a0d133e02144f8824d0c3228a42ab88531c2538ae2248cc31ead11261798015002e184c30d860708923f443c286df0a31112617986ef0891375610c834f059a03f42c28dab12491c063c287008f633f5c00b80151ada004c64d8f570f620df47a28cc522820d1c50d89f5059610cc11088ef0e9e1e2c3bf8cd5110e28b46c581f90da2219c3098a43192209344fc8b130b4224123d8c6130f62313630391488f63005400b80131486313430f8a291fae35b464d8f57008617846ea87b10c36285a6eac8ef002a005c0098a431b1602c4589868b1baa21a4069850509aa387630d8a2c9bab02c45898015002e004c521864f0ca61c8c5194c4d9fae35b464d8f571482187c5148363002e00540098067203e003c58989f51c9e0f1c5198e01189a4522382cdd50e0938561e38f369c2344cc33c82851131383e4658a409c17232c51987d1113137663c38df49b93067c5194dc5a02e27d20bacc2d02ae01c40ba85390bea09d43df87a298db03fc63687350e661f9c77b4db996fa23245bc4a5b830a1a1240ec5550ab21b3237ac6dd103a3b2a35ec85306d60c02246c063030a1bac38e8559091a296c03a46b19622019c59445f98d7a17e407586b08bf31ba437a85f9011a43f205bcaaf016e13d2076c2e1202a0fbc44d8c57218205e407645778efe275c2bb801d0dce410c24987ef0e8a08ac07887aa9a8b3c440338d1c98c72f445a38b63172a2f845f78c051aa2) (q (ReplayFast.packedGroup 6 0xb7c6c281170be2361a526c2df06f2361404781ab045a029a10ac5a10e8e17343da80d101960852521c5bf19b1290612e922a94731b5c7704033886e10d40194a338e321c5c10284bf00e928b614182089453216c69e47078dca20043838a62944b1b94049880314cd286e05a84f100260f8c215814d1bad278e3728553219a278a11ccc1317ee2f7486e87470ca608e250bc42b077527d687082a913e310ac00949e98b8216fc044408b835e372a044c0890115023649981b881170234045801293c71e6c3a149958ca6218a4c9c7c30b2e20d24c5cc37154d25a688b842b08ed25561fc845a90f32f8c5b28b4916fe101c1b388789273034c0fc834f059a37046558eb8925f2f7c3298bf88ff71fec3fc801292531b342cc862291df39942fe48ad8d162fea450cc3908e9139e2738e848e4b1b943924849925e2a9a243c88711122fc40338be484cb22044c189e714960e841cf862b112a0754243853f04ca1ce240bcba517722e3c1ab8b40902b2cec5ab8bc517aa46645f3427384e60b1a407cb9f05aa2e22406c3771db11e3607e90351b56376a3aec88711122f040338bb48e0f27943d54705806e00e44928ab88d07255446b813b052919ce8338edd0cdf342c00943f399ce33d433f83f31139198e3ba8cff128a365c73685088a471b7c3e388990e2e156449c449b916a3062244c61b033e116c1e287b11bda148c4b78ccd12ce30d44b68c5f01a612245cd849b175d12262e284ad1962122432785d10ece1c8c303905e8a473efc5878b8289372e141ab8ce2891312b4658864f0ba222644278dc288ff1114009445b913a19fc623441185e60f1c17f84110f1a327a208d0f317b10e963918cd70f82226c13b86690fe241741aac8990f4a1e9c33e849a84f32f9c5db8a51174507668c78e5e83430de4188418383420c42020c3ef113a060c0ec80670cde01020c1c3ef113a35ac1708019188e01bc0c1839883b30fbc44d889d0aba35ac170848904f2348c03a8b0b030607641cc40ed9d9a12543a4404397362f1459b89591709004e1a488ef002a005c009804301da27a46c54349803e3d2c461880d01da362c00a80170026010c37287ef237d0a3e18182ff02da09c44c54269808a1372076c01f1e9600cc520800f118a23ba019c00f11de335400f8f4b0ec2025c00b8015002603b451985231eae0da45538a3b146a31a461a8033109221341348fb91b7e22b462d42698026005400b800f11de00cc44289f101da28cc14789f507d20e949124033802a005c00980ed14660a3c4fa801f1e9633543b085231eae0da45538a35186a025c7eb8d6d04d200cc10c8fe284d3007c7a58cd50ec2004c00b801501da28cc2918f5706d22a9c51b80971fae35b4204834904d100ce0198a3886930b2c1669168851f007c7a58cd50ec2004c00b801501da28cc2918f5706d22a9c51b800f11de025c44382cf04d338fc7ce8a4314361b4462040ed801e03b44774197812e0d7410c8d0082bb214416882d311b63a3c48587eb0e6100ce21390450691003e66a801f1e961d8400b80150026019c5898033154e28dc00785a70b4245242ff8a428067335400f8f4b1fae005c00a8d6d00260dbc019400f803e3d2c00b8015002633543b08fd71ada065c7ad800f14762a9c465803384d22902007c017002a004c00f8f4b02ba286c368809700ce2c4c0cb8f5b1102277c0078f5713f6229466a899300663f5c67f8c69051e3d3c33183551472346c22d43558da21d8404b835d043236fc16c82d7005e33cc2b7847f12d21fb2147c017002a004c00f8f4b02ba286c368809700ce2c4c0cb8f5b1102277c0078f5713f633546ee8cef195a1d844f18993006607ac0f7828f1486104422d80170026005416a89f5001e3d5c165806706aa0f8c7834411803e3d2c7eb8017002a004c51c8d1b1c1d0a3e44086530e8e28c42e684a70df2320444a4197863e27ec00b80150026057450d801f1e9633542088f5706d2003c0fc880e82eb1f1c36f8f76810728d461a809704320d7451d8c690ec21cc4428832d0652065c36b87351f26117467f808301fa03fc74f88d31f460a3a0aeccd5003e3d2c3b08fd7002e00546b680130ce62904134870502ba38fc519415d99aa007c7a587610ce629040098d6d002a005c7eb82690e0a1a0c7dc8aa7147631a4033817510a20d546df815d0fc22a4a0bac7071eae019c5898fd7002635b400a8017003e3d2c66a87610ce6290413487050bfe45242d388c9101a05d43df87f113291c1e0338b13003e3d2c66a87610ce629040098d6d002a005c7eb8269154e28d422e87050bfe452465d85a71192203444086831f72086461a8a3b18d228dc04b89e3132600cc00789250652277c0cb86cf2026242c3df829d125a020c5164683803e3d2c0098d6d002a005c7eb843306921a0c45a8f5b119231fa134c34b06ba09a451c4705803e3d2c00a80170026290c3828f5b119220340338b130ca622042d08cd50ec219cc5208fd7154e28dc51d8cad138231a42e6849f0e0e3d5c68d8fb902ea21441aa8dbf026205743f08fcf085a39620baccd51fae346c7dc8219003e3d2c3b08aa7146a30d451b80671626220404b80170026277c19486cf08121efc3f8871d0f4a05d44f54707802a005c0098a4300ce2c4c4e086531102168466a801f1e96) (ReplayFast.packedGroup 6 0x324c34b850a8d030ee48938b9c8be7010c02083b91c7609e4362877f0e9e362c3948bd917ae2f6c5ea86d1111221b42f98bd50d52342c8838be28c6f0b3c4894043877238ec13c86c50f161dfc6c58bc717962f0c5cd8bc5111221b4893894c8083010c0cf863700820ee4362878b1b162f645e18b55170e2ec436886810c1e2f52340c4d52166405c5ce463787721b143bf8bdb00871864020c0410d8a1dfc02183b9224e2f6a020c043224e010228acbf10aae2d22020c04300820ee471d82790d8a1e2c6c58bd917862f5c5aa8b8716722e7490086d110de0d6c44482d50aae311c5ea8e011c1d010e1dc8e3b04f21b143c5877f0e9e362c28a80430d022f0c5eb8b5517b62e1c59c8b6f193e4804368886f06ce01141668241098a25246d1831f13be3804442887880870ee413c86c50efe18dc5ed86031c2a37146078c4b008518de82d8515077238ec13c86c50f161d3c368863717862f5c5aa8b8716722dbc5ce8c9f240221bc1b38045111231e231bc5150da2416c71d82790d8a1e2c3bf86031ff231cc5a68b8b170218dc5b34c738d8a1dfc3c586031ff21454368905b1c7609e46398b5916a62d5c5968b4f09aa03f4444874898e71b143bf878b0c063fe428a86d120b638ec13c821918e62f1c5e28b9b16da2cdc07e8889069e401c1964c738c061454368905b18e62cbc2ab8b7098e71b143bf878b0c063fe428a86d120b638ec13c874f03f20d3c6398b3d166618de44484f5189618da639c219008a155c1208b9f090e0e5c42a451587721b143c5877f1b162dd45ad8bc917fe2f645c68b3f0c0621bc6ea8be68773067c1dc440797fe101c5e5447f8d8e0a921dcc3b908fe178c021447f8772145464588b718e611fa645c3b90a2a3202021cec3008531fe2058c4687731b143c583b904f22f1c5e988850efe2f2c4338d8b1c76405c2f1894c8773178c1dc49858c9e4362203cb7716ba46645a043b98c0e171471d82790d8a1e2c3bf874f1b1626141dc8b7f180e2f045b28c0f080e0f4c0fc83610da231fa4c2cbf316b22dcc8cc84118c3e2cf21dcd017110a1b143bf8e1b1c761e2c6c58c8b0d16187c1dc85c51a82276418f898516ea2e8c59f8bb7059e0d8c2084e3b84f2184c3038d1c9c572fd42d08bda9c4f2d642d08b548a2314442c44e1d9712169c5c54e15833e010a707d1b517c5382e3fa883a9bfb1f0471e40438c0e010a4c2c985189d010e13c861f008537965bf8c07175a2f045b28c0f1d7a13d2645cbe7173e2dc45d98b5709ea2fa24a6cbc916da2e6c5a98baf09ea2f2a2f9cbd9173a2d545ed8b6f09ea2ec213cc6c50efe3a9c05840438d8a1e2c3bf8d8b0c26347480b827900862eba13cc27915f6416c40a85f3165e2ce45998b2d166a2d0485a8e148be7416c13c8d8913b20c7c2f986d10aae18dc4a68b4e95f72d9c5a68b87166246645c246818d02322a0e4c1c917fa2fcc5e38b59167a2e845eb8b8b15f62fd240ac81516e1374620c903480d72da45ce8ba3169e01ac5cd46c58f821b12628d05d18a2145423f4dcb966a2dac8cc8bb0985f2e046178b9c9b9322d40d788b2821f2e945cd8d35173900fe087803e98ab31545f14dc597d21a2c5fa4dc39fa62fca362c8991136061433e807504fa1b1441f4d8b8f0a148a6b6c5b910b935ae3c38e269a7b0b7c21983411a7a320445c8ea50ffa3cb411681c103ae11e47c48b1b105619dc3664d3d931a1b0443248a184fe335a1d8c2c1086a11e20bcc55d00c605e2152c8a119ad079e5a5836b165a3ab40e38eab06960a945b288bd11862d8c5af88651a7a004c2ca81e71142335c1d886cc91430fec85843b18b2a161c7e08cd70f82228c23183b083cf0d2c7558ead16960dac59682a516ca230c5af81c710ca22f45b18d3d0026165423a88a107d20fec33e87d70d9a15fc2c381e69a7b071c21888a10cfa1f5c44c48658582219217dc90513f2272c64882fb0ba10a960e38433054a11e2581c98920ce2c0a152c4331312419c45a86a7054a004a68fc1c707020fe423d90870586315c66b8d1e83a71b644ef81d30e6519866c386610b76379268fc3f91145144e591851296071a9c0094ae381fa0d6c6c48dab1d9d05d60ba8cd48acf007437185668a27276c2894959803a3222417c95917d51f661fc8c570fb220bc5818ae29a371b746fe4d1585c60b940444d0b97c61f8c2f18bdc9433335c44c400d9ad61f1c86c82fd001a061450c40df81be0222287c50f1df132063538c809457083c22646a99022417428a80130d5228aa673c48b0de91c0636f870082f705ec66cc47508f60a8c1634cd58dbe1f1c17e8899030a01d4140848d1f0d05d63e6889918ee15640ba4c818d52004a177c2ef01112b5e2c181ad00251d2656b8912889b02fc3a48ecd230e11323fac7f30fea004a63fc6ff18be28ec553861f18310bc6110861f05e131764608bb4894b235c2528c3e989b0b841e04c4785aa401c7544c4190ae30de3d285810f512c4e4018e768aa71e943d585530a7116f67ac80128b7716f42dd8088961f0f6462e470988721c22340d1110d0240522fdcb3700822e6c44482d50bf6277c345897517a60d5c3398bae943b21bc50e4b0b888210fc0094a6b8d6e004a0bcc3bd242a05e403a4a67859a45f2479c06511e60222528cfc51e1d17c61bc8453149a))) (q (ReplayFast.packedGroup 6 0x22fc5fe410b82fa05cc520400f8c2615ec0bf81bb001e01943e58e410f921f1c3df87ad2256042c110861f038a0df43c4860719b20f1488b85d7117e2de45a18bdd01a608e22ebcb7d16c62f845a38bd117de2eac0698367206234ca2bdc17f0f8e01940dd800f1c821f2c3e487bf0c262f8c5b28bfd16fe306c7fb861f06fa07145a48cd906ce445c3ec417f8c3605fa178cd1d17f62e547468b4717de25ec07e868b0c7105fe0bf85d703763e543e3806521d6003c3e58e410f7e1eb46a981c50c26042c1788c1b16fa2e545b18617059a0d3c10c8c5b12f225dc6348a530e6a22bc88485758c0e2fba178c2f1117e187c5bc8b5f16862e445ee8bf722c2034c16685f30e8d0bc65748aa116522dfc5fe8b65172e31545f18bd30ca60b341a78c5b12ea32b467789df112a1b641e283db19b208541c38b4882ff17c430f861b0c2610242eb81bb001e019472087c70f7e07143308e0f05e2018c2fc817e85e31efc3e38065001e06ec309861f0bae17c430384090c3639040e286610f961f2436f869d078a19bc17886870d9a166c2ba857b0f5627ac4ac825e85e3181c68e8e4703c222fc178469d88ee0b1c337c093011e166c47846618f961f243df86df222e38cc23b8edb058e415414f91950f5517c630f861b0c26175c0dd800f00ca1f2c72087c90f8e1efc2f89117038a21ec66c45f18812383c2f881c519b217e61a585f918361f645fe45f98d8a3a722f8ca5b02fa17c443d84788be30b1c049808f0b361b3430386b88baf1f1c0dd85f889ef13dc60d45c1976a16845d8448f8a32123c76d44579dba22cc45b8807086e007a222cff91322477c2f38d4101fa2cda0ddc5550792184c0dd43c99f3e111433741bb8c3e11042aa84090ce6019472087c90f8e1efc3d686070375003e0328e410f921f1c3df87ad0b82003c16f82e10ce6187c2aa86070812184c0ddc3c90376111c4048d9e879322946a28ff903b2186c2cd84990d5a0f245258977119a459a1e4c6ad159e115c34386cd0c9e22541e4869c88af1ab4466869d168620bc5c8444395be2cd45a8835b1705003e2e0800f08831554220843f0cdd003e007887b0765003e30d887d0706187c22186df0b82217403287cb1c821f243e387bf0f5a181c0ec86130b36159c63a855521c2115c3d5864f0646202445886cd0376003a2aac8b7116a20246404457870607641a5885d0b3a102487084990d5a1eac40488b108ae004c0f581bb21821b3222bcacf08ad12665dc8bb3166a2d445c191a3175d115e4da8499174a2d3c5cf8b9b08ae2e0224ccff91aa60f2444a8a4b00fe25dc2eb91e122ce0d5c1b88b4c88871b7c2e0885d0f961f243df83790766114c5268d85018217c404491050c4212646a9855508862b2c330455584be155440387aa8bf31efc89545c18f8e1efc89587c9227a0e0c3e58e410f7e330c388817b062d0c8e67b8bda83c3306c5d58b9517de2d8c5718b46829311ec1918474828b052404440df88a6037c1884121a12a39ec5d540658f8e1efc0338065232d0056691801480cb1f2c84d8e410dbe019400d85c10292191c8f486130d321a7c058877b0c36146a032c7cb21361b7c090808900ca14dc835861301621dec07883b4824317e43e5909b13fe390436f81450c2602c43bd81e110ba190c0908803226e02fa2fcc7cb21361b7c4f685b30b7202c43bd8d8b0c921e6c30d85f89b171a7c34d863d02430484691c259076927b63e5909b0c96191c8f490cb0f361a6400989ed1a17184c05849ed803a08944f649ff9a1627fc0364d0b80ce1f1c3df919687ff34b41ff8c8693ff39040a587cb0b6643e4325853711c60bbe17682ee83d307a4009427f9b222a9a0bfc55d08ea11cc0bf827f00e91c1e3728a9f0e0d078e42c834503c63612486c0e31cf90c8e1518e5a853b0d7404b8a3b146a020c6348c3508ba429c82c8101109e214480989ff053a242a059c85109aa21b42d089d9140e15e465d85e909ca1ccc34680b306460a6c4864cb798262204874806717ed30ee10c834f0eae3ec254bc62d0c56058c2408c3a87e344cc1f88a971a462262649c0f31bb5322e65c8e1698f30b340fc8f2698e710b423a4b4b982a21a45f580970c0e30424b9c1af0879253665b8d48816b0b8c05a48fd8882004a156c2ad046121e65ce8b3317362d3c8cc8ba28d532d1c5f086a917a11f663628b4916fe393c5d646c5917e2fdc5a18b791c9e2e9a319c6c5166a18cc59746c58d8a0d9c1b18b508d8b2dac1b68b4a8d532df45b1919918091a5e3688fee87232ec459a8b6b07222ed2340c8071012004a2dec5bd0d6e1ad476e80128b7b22dc21b84350b7917ce4b98c5a87733d6401942e594f609e60068174816b0b7c17280b51e29010e5e08869176501060218e3f0c3e09e41dc8bd70d022e7444485f31b162f643628c9f16de1dfc5ed8b550f162f0c5848a810082010c2278e3b0e9e204459c86970d522f8a34bc367008a0b3c36888670b8e24144a48a0713f2259c1228c670dfe3b5c6a682bb095623f2340cdfd008517ce020804306fa1b146c583f90fb211fc45140438c0e405c02083b91c7609e4362877f0e9e362c02185f317322e8c5a78ba1174a2e745cf86d10c3221b45998681204a1a5c6288de48d2f011426a8a75157a2bf43458ed1205a1f844a389ad0f82) (q (ReplayFast.packedGroup 6 0x1a5223ed17105d5114689e847508e607141618074869b320445c41a58fee2a4a05ec0bd034a006205ec0bd034a006a02fc4510681011e02f854b0a86129470b8046831f1fa4484417586f6486a035c8cb1731015e02b8b990e2211f45d640578912015c035818f174d01ae30d861f0c26015c2bb860716d2452c43c80570aee2da40ba8b330c262e743038b9f1a92273c52589d512e201041a68bab00d62e648d285f1112a07ac28b406b8c0e2e7c02b85770efe184c5ce806b1e8a387a274c20f0e49063e45f818e88fb35bc02b436d8cf2436215cc37905be089c1a08c9b022f06ac08b419b9cfe02220c7cd6f175905d60ba8613173905d630d819b0912015c0ba8577174e194c5d08067031d066e3038b9b173e17145cc805702ea15dc5d38b4f09d20ae40cd877b0dba187c2b38b33008a0db423e858f072a090c0f5820f191239bc38d458f80ae2d3c3bd861f166601144a7839d0a12132c4eb86f488fb015c0ba8577174e2e645a7877b0c3e2ccc200892706da01142e5812701fa275c5c0440186da011436e8cff0cc63b541ca419b97322e8c256805702ea15dc5d38b4f05722e7c2e2914b0c3e2ccc022836d033603cc07e8b8106f20b7c64d820f044e090c5578fb71291066e0ba858f173e17148a584ad00ae187c599804506da0d542bb8ba714ea2bf455e81cf018e05bc20089dd08fa0e544a489fb0f66066c37f447d973e2bf455e81eb004211f47f08d1514de387a2c7c64f0cb643645d54401808a33fc4a283951ac63c042c7802086ab03dc06581cf8ba2356c09341758b8a015c5b481750ef61e0c303914b0c3e21e20bac4010c36187c0ba8b99033e2eac3298ba100ce2eb4434806b84422da459980d30b3e17842e28b8120b603f45b483511736015c5a7806b008a1b745158d5482eb187c599861b0b3e17140e78bab16d20d8c0ba806a839f194c5d0806706a9043e2eb88511b7d015e30d80571732166c30f860700ae2e645c08b3317362e945cf81cf169d015e5cd8613173a02c45d085a1021e2e9402b8ba700823d145d58b810ca621bc303861f173e41bc26a85e913b232b48248d7c8fcf07ac38040578fce187c5c08ba50c0e113c3098b9d01622e842d080568fcf043c7ce83c91756063e45f8bac80af2e6c5998b4f008a2e7c26a886d0eb62bf455e821906b641bc8538e131a4224844ee818f00ae3d7a384c6e10111043e309810e8d6f13542d3886d135e27642f48cbb01f61372200c607173d043e058810f174a2e845d68401173912260cf8baa88032e8c3038b9f0c361c245cd410f8c3602c45d08b9d17462e945cd86b7021e2eac30f8b330fce193c44c83c9080212245b447e7973a12b42d08d350b9a1eb44ea889b12e20f141e48c3d185d043e5ce85a117464034329810e8d6f2e8c0588ba1173a01045d58653069a2e6c25685a1174a34d42e687ad139611744ce8cdb0fe21a1c45a862b1b42147c8ce86b68e131a2c3688755189e331c32987e30e122eaa396c86f10a21cb419647cf83e61e247f647cd838e0dec23c417d82fa0d365d5812100ce2b3a0bec17d033e2e643e68bad074a0f2486f8ba717022da43e78ba9113235bc1a6867d0cf22e943f08cd5174631ec5a747cf8f9a2eb40cf83a5174e233c5cc47cd833e1c445cc417d833e2e640be859b87920d563888bac82fb2e643e78cd70f822e9c3e68a9b118e233c5d68ba90aaa116c1a681d9116205f4366861b0b350d360338acf1756116c1e290df16d22e6442683550f5a1f1c5d183c917020d346b78ba514b22d3a1aac45b00ce286413b8ffd06a9130e3bd90f709861c5a3d9c7670f6607dc78b46b78d6a1adc87247d9895a29723e4c2d3019a0c0a3c4c84b109e214c1d643c987923e7c3a8cc81116d1c462278e8b21aa231c384c041174d129679786fd0df607cc252470782ae2172362c025152d04060808c6c82bb211c0ae469d8eaa37c2337c86f1d8119868ac8c62847b1d4411e463986b633aa247c157091d11162f084448c4f16ec477413790da04da2fcc8010e0d17ce16a8dd08be30d8c58745d790de316a2dbc86f1ba916d63a88c8e87571d4450e404f80ce013a0adc15b0b750e6e173870885d70b7c40641578b6a0baa070c2e902ad02260708088828f051c0444141828202220a6c14d01110446088808881b7036c04440dd81ba02220a9c153011102ee05d808885d716dc044415785d60222060c0c1011102a605480888037006c0ab40198032055a08bc019022d0dc66098b63177e0dc45e842399a862ed20bfc17f0f8e003c60b87bf232e3d6477a8cfa82ff1f1c3df8c13001e305c6068759012e01945fd8b2515ca2a745f785a702fe2d1c1cd91970af62e541af83ab17c22a9c51a845d1b12414c343823901062d8a1d5c0fd06be1efc3e3806517f6169c6098759012e39041d586871b250eae33d839b038a1b34308858b17a2403c5b142398fc21f9c45c8409075505fe3e3806517f630340078c170f7e0e6c11c86150c3a05fc5ca857b8376465a0bfcbe1182630343ac857b02fe2a9a2bdcbef181a2f4426a85a70eb2025c5928ae5153a28dc51d8a35195a31a422e824d236e1b5c2508ec10c4e173211cc7c717de1efc6098c170eb2185430e8be117a242044cf8a3d232e2a9c0bf8b9503773e7c581417f86ba2d8a0b9cbf717f6) (ReplayFast.packedGroup 6 0x386c05884d521d62ff4329858d16fe0b7c6598a4d1b0a431407991c70bd206844ec89dd078a33bc4a288951032142a2c6c65306fa0d9c7278d4900ae272c662845d1ae116066a2861b17a6187c5a48395180e1b7c5b287750a2a303c3bd8cc3089a20bc38d82a7232a0ed228acbf1172e03f426a82191c2640444f0885112fa204a1cac61b17a62d9428a8c1b0f62067c86f805717822dfc0fc8aab12da33fc1ca861f16911456303861f10220e8c37785150b020b8468783e3233609d462686130171160630d86ef0b01145630d86ef00ae14542c0c613034d145637788110c362f4c5b28581181e1e4436889d7172e0b5428a45818c362f4c5a48b650f5e160437786e50c2621c45f18d4501762fc4022877516522a845748b971c420b541ad80fd1f6a0d54784832b0da61b5446b894b09a216347c640bb86f20b7c15c80ba90f307044b44581911639ec875861300d910e63d287a90b0214e21ddc3bb087610e400948718c26186c1e9484d81f603dc614484b9efe47944ec471b8e36075c76d481397e22e5c71092488fbb330c71b47a18996163a3adcfc71bb51d464fd8cad19c21bfa3a4cdab20691c9e17389f30e4d185e30b8c0c8e4f16cc6c68f6b11e6054c1cd864b1dda004c83d87a0823310bc8fe8012816b1b946b68d15016a14dc2778119195d0b1e16382c90c8e192c2bf8012858f0544632427d88660dec0e387cd08ea09f4163905515511c263bb8373154d1ab67ed87508d2f0e8c6f0448586e6011442443a39116115a0bbc0d9000e05da08fc4cd090a3f8408f850880870bcc452804316a2183c422860b0c060e8a31bc06d0b6621722fdc0f1214a20e20d0c2df034117be37187088aab33d4451451b99021eca24cc8cf16f1121e68a885c88af016489544438b4e040221fc8b5116610fc640444191662aa464043a39b962eba198c1c1002501666b78058817721745578a2901764544841410190e2377a02cc44100ae229430386131a8a186c30f806700b22f145f28bd516762fa424383c91ff22e240808b7106a2393c0698bef04f20b9467442798da212b466786368203181c02c84410792203c7fc8057090e2fa430f8b3b0c262f540338be50c362f142aa8409114a35140808bef0082003461e8beb19d232f43d6869682032e247fc8057090e2fa45668a85161a2d5c022876306b608647498c4712ea25e436c8cad19fe08541208267048501661e484410aaa102445286070c26351430d861f1ff201644ba89af13b2281c2228687020222946a2827916a62cb48348b5c84f3015c16a8ea308ae110a080c4450d0e019c5c38b8517162cc457c8a71171e135434686890bd203dc5a68763008a14242508e8f1af21cd202cc0590aaa184c080800f0dbe19cc85e8b831902336c5c888cd04f22e52080c6130c0e3fe4220805705aa22946a2806702022fd444489df0d9e01642aa861b0c3e003c33990bd1772320466d8c0904f22334356410180b21554309861b001e1b7c0808673217a2ebc6408cdb179a233413c8bd082031354220805705aa32b402c86071ff2155445286131a8a186c30f8067001e1b7c33990bd0fba32046888cdb06620e8c7d285e91c261d6c5698aed166a222451c8cbb0202283c4be8498866315543038613114a3514220861f0ce6015c204861b13c225f41988b3509333814596433186ae126202cc6070882015c45286131a8a186c30f805917922ffc5c68b3f09aa384c4f0897d06ae19cc5db40598c0e3fe42208057114a184c6a2861b0c3e019c02c804106621b442f78cad0bf6146c5c38b8b172a12b44ca451b8c0e184c30f861b00b20cc43688ff9114a3514425851a8bf72f1c5c2888921b517be4528d450bdd0cc64528d4500ce2f2c5ed8b41095a0cc42f7c9d90a37336c343844480b3181c22088a50c26351430d861f00ce01645e58bdb168212b4198897513b2205c222868708ad0cc65ed8cad10c6341c327832321b22dda02cc0670c0e187c30d8613114a351422080570a363fe47f586d1109a111434385ef05aa0cc44fd89df0e4e2b3c44488b316222f1c5eb87e100b10cc6220805700ce181c309861f0c3622946a28ff90a363fac42685ef05aa111434386d10aaa10244ba89af140e2c64664881314fa2f0c5e38b3711121a3407e89cd12261d241988b6d199a135c2fd8c2b019635ea409cd7920e117be3688b87170a2e2c59884ad09aa22242f48879135e281c281850920e2047c40985ee90f312b436889fb195a277c6bb886320b626145ca484d8da2181c7fc86130c3627644ee89fb128a31a44258b87170a12b426a90710a06204c37d484b93c225f44ec844100ae229430386131a8a187c03382d513be22243398b3d06ae2ed228dcff921ba30245c883a30da20b548f543a387462faa128d161165e0d6c5b34225889a20bc049808f044a146c128848b1db520be769844c9057070423a847907ea0b1a10ac6530429206e59e80d317ad203610c8c7e901330cc2c847b391fa22da388c5a70d1a03ec2f3429b8e660a6c39746b58d6a29aa37ac0970b4e206a34ac757059a07e417f896d12ce31a461a8dbf1152175a331cdff0be33204459459b838220ac2cb89688b1f21a472945178ca6141219fcd5f02220cfc373874c894b1fec80d87fb00260b0441b442f885e10c4009448985be)))) (q (q (ReplayFast.packedGroup 6 0x15b22ecc12f0c3a00f22b6cbf917be3474379455b838e187436686150d362f7c0f88d1d125e173224dc2f306d2079a223c7f50f49110619880430bb110f61988043111620448cb43318086222c19886731bc10d4e40089588663019c0218353066225a44f685a70bfe26145074437939a2b82198c35319de0f3c44186b10f5a22543278067114a010c4458d45125e1a8c4658239131a10dc3fe833120d910de45283531bde35121a9c7f11bde220c358843d119633bc1e787ad112a1fc4033888b06a6256411c435391060b3c358843d012e277c465839319de0f3c3d688950fe2193c18f84410936111c2ad898d117210dc21983528ab7111c44582f30d0e320421a86bf058220f43a790a308ee31241d886150c22329c03a834b0ada2a9c51a845d0bbe1c3c7cf8445132214463688be689372ee436887bf176d111e88f81568883220c16786b1087a025c4ef86cf11960c7c66d86a7190236544b984350ef22d448698bb686a7004c2ca86150d9a18442238353144e11a41808951107a031c2ef8f910ab6144221ec2cf0086220c3f88def0882126c6e4843c8937302c85489df0f7e1b44601443d9c92010c0098b610936337421e86bf1171126e4528043063e1de46018ab31f32491424d44418d9e277c2208f24941f27b42d38bb293ff2b8454c8c2893db2fe44658bb4939b232c560498591962fb2358c06700860f3c16789690fe237bc3588bf917da2ef42d384410086260444182cf1e4a2e4c4ef840b0d9e44b469746b18fe237bc441898100ce025c4658bb51766169c4ef86cf0f4a091c6e7839e8087010c1d1c05906690d4643785d704323582021c61300850c8e5da8f451715010e191804301620bcc1a883a317b2186c3bd86dd0442181c11243a386a20c7c30f8b39130a0d9c5aa43518646010c05888bf063e0d4416783cf10fa1dfc8254351879e0b3c1a5838706fa325c180898503d6034c4f68b3e8647010c4608bb101620c7c1e782cf0746356430f834b1a6e2cd2021c8c119de220c1e7888b06460d442e08239176a2ec444a83a30086273436e8bb68087230453c8ac100861bca1a8c323063e0f3c167861f06a20d2c1be8c9703d6261435889ed8ef61b74651861b191200746734985879e0b3c1808c9705e62acc7738c9e86a30c8c1a883cf059e298435888bf1ab222946778883079e2f744c28a9515ba2d2c32986f311291ac64f68bd886a30c7c30f8bd7079e0b3c1a84323863e0f3c167832317ae187c1a8cb3d1f0a2d62191c32311820c7c4ff8bb117b231847a28b870c3e2ce41a886b093ff23044528cad0ca6168445f85c90b8e1b3c4e68f411a9227ce3039130939b0f3c2d08653059e27344f6c31f16b63e1430f8b3e939b33bc1e78883112a1eb465687850e2e127c2e645c9914a219c5a58f9517fe3d145dc4323914a33bc44183cf111617245488bdb15b22fd41918e2b112a1bcc3038e1a8de71edc3dc81a313020c7c44183cf059e171c7f686d30de61ce414a8f3d20c5172644183cf059e219c36889df130a2f5c713831f13f607e43ab85c90609261668e831f079e0bcc2d08c9f16aa353c1b3860916711f9e5ee8fbf1e811c0646089948d631f9c64b41a383462c243588b21063e27344c28c9703d62bc40fc8701162927363588b21136b2c7445f899580b22ca24c2c619130a2bb24b4d0670fea256676e85f08d630c7c02a805100f201ec02980770d622a348698af08d631ac44ac494b8dbe43da358c6b10b4e2c340d185ff16111ac60d18b09012e0c7c44182cf13be1b3c4648b1d0d62325c0f586110bfe1efc38c8eff0e9e2a9c1498b188d630da457841a399de220c1e782cf12d222544ca8b21117a232435885a103462c544a58b15012e16844ef8b1d154a01ec03c807700aa297c0288053195a1de47148a390db23cec3dd88db1425068e04b81a292972654590809711060b3c6778969117a1ac42d089df0d9e0f3c44a87ad0e2e127c4a54995863e26524b4c31f12d22c844cac9b501a626524dac3cf059e0c044c289958c3e2bb24c2c36715e125a63298959917a1ac24a5ccad0b9a22f42d086b08907120c78d49278a92151c44a4543808a3c044cb85450a862252489c2df210924266ab892491fb1d843bb8bd31eaa303a479c335183123c619a8b6506d23062477cb9706ba2d92458c779002121ee16f915489031b5416d8904832b239447f893111b612040ca4871a3fa467c1a1416982d205b40954439803a1bb421c4819a1d601b4090435796862eec5c8835717d51dd64f4885c8d6f0bbc42e42bd85be0af468a458d951e02da172c76305c9160638d844c866b184c19a451589aa25b418f8c6905361ada19acbe3034230540208c1b0c362f4c5b286070c3e2fc46a28b49066a303c0588e1b0ec60b945fe86530a2a2dfc4eb83790f0a2c6c60383d303d61b446cd4515982a010460d865309aa1d8c0228b2915d216346a48bc1139632b460f8c950d6e214414d433596ca186c5e9861f169201143038d4517e22f8c0d08c150efe15dc5bf81a701a60d9c36e8a61089a1c6c24f81cf01fa2e5c1138335091e21721cac7ad1129068630981a085cb2e5c5f88515109e214c2ab41a18c0e20441ca8c0705ca44ac6a28bf10c362f4c5f1861f16922d940228395180e0b9460d87750b0208841be877b181e) (q (ReplayFast.packedGroup 6 0xe865828fd5095a2c241b688cd1649039658286e5013a026404d809f018e03947ea850b095a1be42658b090e9a18643f08aed103e247409540e5818e026404d89af136e32b4495812b15da039458484ad074104b604c809b013e0b7c0538379193606ac18980f302b2132c28589b7125604a40968aec84230ecc51d8cff04210ece3a78aa6872b0d4c5944211818221cc3a7809d013223e41218f21041e07ac1088aa71476251421e8b1d0f2e0e541d98314872b34542718a63072910f63a786e50132027c3f787810e9a3d8c58243b3919e2c041fc848284231d3c79080c111f2014c02a807700f201ec0288a8d07663454063874f0132026c5538a37147a27ec65689ab02562bb40728b0904221eb437c85d30ba2193c2d0824f16210ece063874f1e42026406088f900a6015403b807900f6014454686e501362a9c51b8a3d13f632b44d5812b15da039458482110df20e862e8859d10b908461088b050f022c7446488cf164a0cce0cf8b00845322f459240c181821df458287790ef62c843a7822915ea0da4199439591862ca2114c0c10ef61df458287790e9e0ccc3bd8b2106e608a457643339642027404c809f154e28ec67f894504863c84286820f03d6127c5318333232d08a6060877b16420d2c1b7835d16022be416f83b31b9a056439e822704520a4c0098313062208141f1913d04be14a43d341598dca0562149c6e50e7a089c11480dd002614cc3d140c18efa2c143bd8b210e9e1b94265873f0526110457a843d0996021c1ca849506de0dcc1ae80c116022bb43008af885271cfc39d84cb0efa2c143bd8b210e9e1b942208af5087a0e842658099013e0b7c57c835d052510f659082e30879110626584411641120e4648b24887b1d3c21e8af508830da404c809f0527142c1498aa6887b1d3c04c809f0406142c4a28a3b154e0d2c1b9835d1c460ecc5768af901ca43dc28943a190ba16ec24a84f30afa2a7c51243958132027c6c782930a150cc65fd858f17dd0a562ef849f19410a2e36f82050e3107b67c9821319e615bc26d41bf8dca06fa0bbc1c10d92382a09fc3812435047e12a83c0804f0c7c198813f11e2009c6a68f0b169218545f14027863e0f3c1678331027e23c4180804318322d948698c07088207b47798097087a2ba401381a3130233bc656888305160e5448188ff12b6245c2d689df142a22543298be30c222f4c2ff877717e22a9c51d8a35128a117414a8177023e1ce21cac625124e195c44a87ad0a8a0e545f18c550b990e565b2861111fa2f4c18e83498c2a2d2218ed0750e110a2e18f8331027e010c60c8b6521a6301c21e8c15088207ac2ad8bfc827f0cc40218875008622f409f8b6083eb18543048e34827f0cc4021843d117a2b841458441004e068c4c0831f195a220c1e782cf03ea134c18e834b06f60c045c98db70832058c0568d2f0c3a2f3c30a860917be2fb42cf87b511ca240c1ea893112b6120c0e6834900fa194c09f434983da07d46088ae1004e32b46ae8542863b010c1988441051622f426981c70346260418f8cad079e0b3c18e8b931b6e0d3c18080c702c602b42ec80f31d9e25ec4cf861d0bb203cc5708027179e18543048bdf17da167c7f087b507a90c76021833108820a2c21e88bd1822222c0fc8c0309a607b40fa8ae1004e068c4e0898119de220c1e782cf05e60e4c3048bed072a131c3c3877917f200f460585a70d160d2451c86830ac23d741d0831d112a18ac29f8738872b0f3c1458043087a22f4608888b0c120bcc1c9861d007a0d2430a83948693071c432842f06921f3423a810905863f6409744d38c1245da145c3310086222c8cb8441087a0cc402181a3063e220c1e782cf051622f45a284d31f0a2f7c2b685ff22ed15b65a28cef03d607e4601831f1f0a0d9c7ef8e570a8638e444a865717f2156e3df894a8a8707e460181f515c2009c0f58cef07aa150c32f8a151129150e51c8efd1815134e02188bd16c10a2e45e8043168a2d840218441098e2fe43a7833103460c7c6778883079e0b3c0fc83671806395c7ef87870ef2156c5e78c0b124e195c02288950a8a14fc14584d30d1e1fa42b989ad0a0d0a2e0218441098e0c7c16783cf03f2300c677888317f2068c19883671cae3f7c2ad81f5004e2b840f6877922f2302c51c88db12ae260414a813911a6270c46b8787179e0114493874f087a3d7474789ff1a5e0a2c121894f073a150a263c8b1098e300a1d0c04315c2110401381a31302220c1e782cf0cb2195c2b683a11eea098c764456d8cae196402184410662068c44182cf02762d842adcae1004e07e41ea8c030ef245e451c8c0a8883010c18f83cf1a9e126c2208b4506ce2d82220c55b0662010c1678883079e0c7c6a78305018e110424d8c1915c221d4012834b138233bc65681c716c217641a78b930c122194084917717da0d242b0861517be167c4ef839511621de45fc892f18161a2c31588950dae1b6429f8eb10a410e56441859519de18741ca8e750c9e22543d687f310690e562ca869b0b0e24bc1ca88348ab7010c1e7831f1a9e126c2ad8b93069e2d822adc2cf1106010c19883cf063e353c18280c70882126c6018c1915c221d4012834b19de32b45b08367168a071c304886522ee176408483490b2a156c32788950f5a1fd47e6909b21da) (ReplayFast.packedGroup 6 0x1045fc409b915a2fba04cc65b1d6901ee42b80ec80f3198c6ff87fd0a3501de0a3807480ab194c6be40438ed62a9a00fcaf1003e026c59080430451014e173910c80a30b7c1fc91548087026c590801f118a0cca00fc09b1642010c57a809916022ca405f8b1d013a2c9403b807900a601ec0288055003e38a43b08c51202e2be457e81a518863812021c09b164202640218b008133027459280bf163a2ca403b807900a601ec0288055003e38a404d8b210ec202642f18c511f3a2bd457c8eab151a08640fc8848813b01dc03c805300f6014402a801f1c52026c5908761013a2bd41b48aa7013a2bd404d8b2111962c0405f8b1d165201dc03c805300f6014402a801f1c521d8451d8cff034a378c57c409d81362c844658b01017e2c74594807700f2014c03d805100aa007c7148761013a02640d18af906ba08640ac824283470dd469e89891902071c43240bf81362c84241809b164202fc4678b00817f255403b807900a601ec0288055003e38a404d8b210ec22bd41b480bf11f2056667f8a3b154d026e02c8b2901362c940208b1d118e0cca04dc09b1369027e0698a6c81371c04580807700f2014c03d805100aa007c714809b02b22bd40d18b050ec6027c58c860f0c062bb458480b101a62c445368d5b0e8d027e03b807900a601ec0288055003e38a43808b0102b22bd40d18b050ec626bc4db8027072e2bf40d28af906fa3d1421390a1151a083c04f41a580ee01e4029807b00a2015400f8e29013a02641a78ab6834701dc03c805300f6014402a801f1c52026404d878b0c42182c1108aed22c22c347fc8af901fa086448441598e022c047b98b1700ee01e4029807b00a2015400f8e29151a1b443ab81a315f20864582860702b1068e3808b01111601dc03c805300f6014402a801f1c5208847a2874f0f162a3458286d10346109c2198b2910ce181c586922702b213544d6820f08ba326c2c780f3162217ac3438e2e834701dc03c805300f6014402a801f1c523d1454686d104421e2c582874f05be0e0c0538d03041e056417586030b190566586922710da135447389ac8183495410340bf9192233c5928f9d160101fe3b68aa68087232c59288cf0bc62c7200fc07f0182007c592804316021a5c46585771641010e661839d1641007e0608b25003e2c7445f83950d2d007e00f80431dfa2c52021c0bf00862bd43f780c1164a01fc372872501e2083c0ef822b013e068c58083d902b1068e0608b2500fe1c94107809f1292068c57e82e70dca0694213845f165222f4590863706fa33140ebce6b0179056667f8999013a026c1b084611182102445a8b28817f010c13b807f0e4a27941d480bf19f22ca205fc07f01822c943f788c11602264c88b40438fde2bd40608b2500fe1b9403d807900ee0154028805305262a3405f804302b213a404f4159878a027404d894919fe068c4cc8afd19e22a8c20483e716020d8423040bf80a6015403b807900f6014403f8293151a030459289630e4a137c249820f05de027c57e80271291010e029805500ee01e403d805100fe0a4c54687ef15ea030459286e50086083c04f894903462bf41e084df0f4a33440a589e2813f07e404e8099047608fc1b483670ede2c8457686211609010e03f8724803f2bd4372807b00f201dc02a805100a62a2c1928a8d041608348a181db03ae0a0c00f81591639007e0608b2500fe1b9404e809f0f5e1da44648b210e8a02fc3f08805103e007c5118a211fea010c5808a1715f90a4e3df8292864b2a2c03f8325070a37d458e438595160c940608b2500fe1b944648b210e361d144008210864b0304592871505260e1458e42938dca05663f787a48183030458e819f1602233c46389951641030603f86e50fde1f043d287a3106e20d4563829f0a9a0b1461c8db280ff01fc19280c11642067c86f861f0c650306192807f06960304372836f06e60d741b48b0115da2be457a83f91cfa421c16f830f1536373413a829302b21cec7a64325964a01fc1928b2106de2c041cec353117a2ca2192c77f1369084645f8334825b0164463833481cb09dc66b407f84222c843c18b050efe2c74029805500ee01e403d805101822a343a780e515ea23e44a4894f00fe0c7c1ce8a231faa12b4584812d164a38fc5808aab07e22bf2096c09d013e2acc3d78afd103e1f8445f843f165103961088b210f062c14029805500ee01e403d805101822a343a7809d013203941078243129e0e741d040e584222c843c18b050efe2c74029805500ee01e403d805101822a343a786e5013a026404f80e5129e01fc1ce8a231faa142c25684cb16121d343f0881f0f5e0db459240e584222c843c1877f163a014c02a807700f201ec02880c1151a1d3c04e809904863c84096832503d6039418a43258f062c143bf8b1d0e9e0c944d78385164a226c1b6889d0f5a2c2432787d8870b233458088bf0ce62ca2192cd1510b62c143728099013e3f54285849f09961d34531849d066a1e6c45f889b164904b63a78783160a07ac0968af90efe2c741e2832505c22bf41c283a19faa12b43098b08870b0f144db8425070a2c041fc8b25117e19cc19a4385813a026c2058460864b1d3c3c18b0503d604b457c877f163a027404c809b01ca0c4c1c1838516022bb41d089b712561094094832508c1))) (q (q (ReplayFast.packedGroup 6 0x3400f8ede8867007c74f4425801a3baa209c01f1ef910060068f2e87f3007c00689ee87df003400f8f5c87b3007c0068ec88017003400543b9801a237a1d9c00d11ad0ea600688da8747003446943a1801a007c613439d801a007c4854397803e00344834327801a007c1934081801a007c0404395803e23921c2c01f1205018600f806086df007c47f4361803e30fa199c01f11f50cb600f8e8e864b135428242eb8ec61392027c665009d0a961f18a1684fb1b2c7718b5a84e71874320420b8416302a08bc345022e0d02121cc9b014e187c08b423b8b4e1a2c571420b97522ef45b090ab172508268eb8ba8840f420c8e341df8ec230220eec429077d06860ee80dd0dc2082206fc06707020f8c1708ce5085a037c73581bd0036006406e8310821b0a7c13940df87c631ca01dcbf70ca62f7201bcbef12762f82018c6a10d4a004a006c03b15c200c457280371582003456c88bd06a62ba2028cd1501bd00c6018823b006f113c01d820700762b840288ab906b200c404b8037021a25e467f80310cf22ac401d8ae100a22ae41ac913303422af480a83ef07e62b7455a8ae71f6506860188679113225d418f8ab100762b844678add0bc61f4455a8aab15a904363828af3156a2af41f7913280a30bac574803b064a2b82018cab104162ba401d8ae1048600c43a7803b15c21ddc562876d15aa1dcc56e800d15b21b741058ae91ad622f457287d118721664451883f0586335a01ccdcd006b1fec8a6403184162ba4564803b15c2025c0188acd0b3e077c46188bd118a0d2c1ae837306d22b745728ac115722ab455a890d07f2071c68f82a50aa900c601d8ae1001a2b64018835d06e60da41b78ab9155a2ad4560810d08fa2c8c04984f1044e189a018c03b15c22a9c1058ae9159200ec5708039006a28dc51d8a3d19fe26ac12081eb04fa2ae40288ab51f6606845568243001a2b641058ae900762b840188abd004e230c5728f7115b9068601a80371f91014613e8ab9006a00e451d8cff048207ac1058ae900762b841968ac100a20682196c20b15d20bae01d88c515c109f601a8039147633fc1208a3d135628d461a820b15d200ec5708097006e345c492832d065e2ad4165841303d62af456083e3006a00dc18a88d1018e049c556420b84162b340068e9b15b1082e564803b15c209f455c82eb0bc200ec5708097117627844be800d15b200e401b832f0416102488c8c8084fb00ec570827d15820c964678c5115b909f60068ad908661ab2105c5e100762b8404b88bb13c225f401c8037065e102445b40bf834609f201dc03b0c362b1201dc6130076187c556403b801a2b6405f834b14c202fc56a803b156a0d9c558403b959212b405f834b0c0e2b342cf800d15b200d401d8324817f181c5668ac90b3e003456c8035006e00ec05f8ac104162b5425681cf01a62ad41c183259ab22b743b38509135e26b422e8fa51c26210c3a88ab884172b243038acd001a2b643bd832519862ad205fc607159a2b242cf800d15b202fc56a877b064a2ad468c8add156210044ee8fa510d2082a192c59f001a2b6401a803701a6049c0e789231242127c18f845d19463e940f588471b8102fe3038acd1592167c01a8037095a073c0698ab515622b24256800d15b200e401a803b0ede14244db83971b2e15dc56e403381a63ae2006c00d159a181c57080bf15d20c940198437074a2b92019c0bf15d20c940068acd0fe200ca192c0bf15d200345668add119e2b0467d800d07722b32019cf59006622d2175c35d15610a0e3f98d4a817f00345668609017d090e4628ac0845316643c39002817f2ab455883730ec2025c01c803500762a9c51d8cff128a31a412180bf19e61cd415a8add15aa1f843df883710761e1c562858b0a1502fe04b803900761d648ee400d817e0034105c05915d102fe570820b0ec22ac2006c20b001a2b843ac875f0ea62b745628ad5117a02fc572401182ca3d4a006c03b0072004456885a710da00dc34585ed13ba31a400682eb0e6e1b44114828315a90bae008820b001a1c843f087e315ba08fc56a8757156108fe36f800f203a20d42ca87db0f4508a601d803900222b442d3886d006e1a2c2f689e112fa003442886d115aa22fc4608add15823d1455c88ed0659082e0088ad10b4e00344368721007200d401b803b04522b8410585ed13ba25146348cf30e661cd456a86cf0fc2003c38b849f00b22ba43f18add106a162c2cc8507158908a60088ad10b4e003443685e104522b2445d8fbb13b21b446568ad5047e0a0e2918ae4847f23243298add201235f211dce3f158108a60088ad10b4e21b430a8ab1155a0dcc0ef41a1917a2b92008c01115c2019c57481a115ca230c4628add18622b020d0c01115c2019c45e8ae880231c84685400d90da00e401d874f001a2b840d08ad5002233ca105c68b074506860068ae10f0a2b743a7886d007200ec02c81a10fc61cd4008ca0d133e00443098ac88023178445d400d801a2ad4390887300222b442d3874f10da077c1b48ab0840f10dc572400d8e4221cc0088ad10b4e1d3c4368039006e00ec80881df0da22b540068ae5119222f421b8add15d2068c558835d1571077e5538d911f49069616b8c7c82b305f4567888917f503b612e8255029a050c2968074817f1b7c84b409d97ee) (ReplayFast.packedGroup 6 0x2f443098be1181a026c0278c050eaa0de46a885a10da21d444ec80850ae902d60278613016a181c30f8a64816b184c05880b50c2602c404d82df0c3e0ae437287748137187c0278c0517a22d8c3b7805918362e54435861317c235445a3835b008a24e45be860717de456433080fd0a860d5426681cf181a03442bb8129013a026c6ed81e113b227746568cff1afa1944010818305d104a63098be1168e2e545b1835b0c0e45640278d5117a201145f780fd039e034402c8c1b10d6150c6068355180a24e45be8819153a01b417880571d3a078422782d51d9e0404349897b080226ac49a81b902510bc62bb845684a324e45b1423f89a612aa053c0611391013e30980a708ae186c5e8860717c2013c36e877b014e2efc2bb861f16fa2d1c11f8b63089a1c6c24f91d113aa24ac22c809e847f013c530834b0c3e2d1c2bb8b7d17c21b743bd80a7177e181c5f7861b047e01b402b83c7059e400424f8580847f013c30f85770c36181c5f7805910321b743bd80a7183621a404e82f1089a089c38d8519093e122c8e88ecb13961f844a08da6809f0164053804f09ee303460d860717de21a430d8bd10c262064058809d047e0212027c61300b2306c053804f2362048430d8607181a0e9c5f7886901620274198823f91c244ac5298785047d013e3038059009e306c30d8c0d074e029c19889d9225632b430f87850c26275c82491d0809f02c40278726814f029c3098be0814f094402c853f0f0a185c30d8bd1181a2d8c3b18607074e1b248758c1b01362fbc434857913ba23846348a53115e1cd4204820f04322e541be861f014e0d1c5a38b7d008a034c1b380f314a114fe5b18251181a181c30d8cc30c3e088429f8b9484a3016460d860717de21a430d8bd10ef61b742fc8b9516c6184c661861f17c22df42268251168e0b3436246c98c26016460d860717de21a430d8bd117c202c4036877b0dba330c30f8b6310fa08845be844d168e0d2c5ca905b0d8b083c07e9144854f0a9c55d45d58996344a171c2e30ba91ac63e98c20897b12b465f8f16833b345425e8a43033a11d22adc0cd01aa156a356ca37146a28e461a84e481071d840418aa68d070e0439544ab89560cca301c1f305fd13ae2758e2c8a9b214416882d30dfe002c4d1441186a62fd20e4c059013905ce1b38032813b15340b9832317e60274208861317ae186c5e384ad0c0e34745f28cc30e9e187c59e83830d062d642bb8bf503921b448288751135d10465ac832317e62dcc208896d18be187c59e83670c262f5c0198602882315345fd868300ae2d641918bf303f2325c1b384108a9b067c04ec54d013a0cd2353c3790aee184c30f8b1a8d071a0c3538b728d2b1b441a786948d4f186c5e38b5906462fcc30f8613167a2f5c3038ca523311a8e41d85950b2e21e4009443980e60b0c12a84392305075e1be8cc5084e075c22f468386461ec45fd833518ba060e170838307c6343c30f86130305180e30d8bc68a9b153419a41e38dc61b740f145b79516415a04ecbb510e60272191c059066a0c8c5da88730b6e02745fd45b780b20cd462e832380b2186c3518bf70f0a21f41c38b3d19862dcc22783230d062fd45ac8873178e1ab42db860317c91a8e40886a68d070cd434186a28d5b2fe419a86830d5a2fd4351c77b14c2330c110834b070e1a8a356cbc717f20cd4341861f0d5a181c58b838319662cf43908b591a3a2f942a18b8b05be29346c290c5238e25fc0b946ad96e62f1c5fc8b59089e2cf43568be50b6e0c8c0cf81728d5b181c5fc46a79f3a05ca351cb7317160b3459e877b0dba2d6430d86130c0e2f1c40d8ad3089a01141078d548d07219c4358bf5171617e61be8a6082370b8408d45839be6365421692450afe160c2fc421f873a237410f439786b6175a1b8c9e50f4e1cf453b4167824e04a41cb808d82ce0232174c371168d045e17481168cdf03840888d848caf195c29041e38dc2041c0f1465f85c6442a32cc6e510061eaa243c157090d195e4dd83a084f701bc3ea827b157d158e2b585630a1519066848f888c6f039c2f7924300e9189e42b912102ad18864a187fb213e004a30cc6ed0f51183e2ff8bee8c1741f416445ed93d2054c32545eb9d562d849258b928b5b080c468458d946a117451d8c690cde17a2129c25300e915ce40b8be88adb0ee449845118a222fa2087cc95186a043a04ec8c7013915362a68bb48ab70e8c199423f9b4e1f8411f455596aa2ce45ea8bc30a871d8c2a1454d91822fea2a2c3970665150e26a821901fa0d6c709901113c22144839453f97de2f445a385b716f906965af88bf16c5003600681a4803f007c4ff4523803e28520cac00d003e0652023c00d003e011a28ac01f001a145228dc00d003e2132059c00d003e02ca289c00d003e1b1214ec00d003e0a72052c01f01490f5600f800d07a91436006801f1a090996006801f04c90856006801f0429020e006801f0105093600f800d0499057600f800d02b9141e006801f20510a3e00f828e84d3003400f826889cb007c74844dd803e263a269c00d1849131e00f87bc892b003442f4287803e0a1a241c01f001a24fa23ec00d0fc9118600f800d09b91106006801f0e7110fe006903e883f003400f841e887b007c006902c8043003400f8020812b003400f8094886f)) (q (ReplayFast.packedGroup 6 0x23245fc42978172117a13cc95517f508e611881c917f2232445e89ed17ee2ff40d18b8b06ba2d62118cb7303922fe4117c36916b104a60948bfc844b11b4237831684430bb488742118ff6282a0ecc1d9169907864658b8283b307645c681e104031fc436f87bf0f4a256445986bf10ed07860ec8b8d03962e4c5c881e10f8e202a0f0cb9103962e4c539880a83b3072c5c981d91722078471f874083c307645c881cb10162e4a0ecc5ff0c22076430a8b3083b32e145c4881103962e4c3b680671716025c3848a3b146a2514634845d0e22076434386891be62e3c36884d5053609a20ecc0671c3a2e240e58b93012e176c2f283531b2a01e46f984cb035e076438541d7911600ca0e5c033000a184c5c340c985a603dc0648f42834b0014019419d843a103c194412d86d6034c6e08c9d060e0b441d183db0665030e36e82930fde17ea05ec3731e0902c60e3837707c6109c23a4065858220941a6403b86ea165c2ca842f08a1003e7e08cd6801b016419a926b000b016419a88c1117e186c44585c510320014377806503921684329800d0b92003c30f860700762c5c5a18bcd152a17740d28d5322620114864868b010a10f4282884b13b227744d680cb095212844e08c690c56074c2b1812c8077186c30380050dde016419a88bf118200342e485c500ca0724329888b1c6e2ebc8638bb9203a1a2c26a849f1095003e00685c50c36001403281c900b20cd445f800f0f0a2de430f8b43179a177406987471396117404289f2801f0014006800f0b8a186c36f8a2e801b171430d800500ca016419a88c111161dec530834b0c3e181c00680b507221dec36f8389089a0b9c4718227091d003602c83350aee1f72002c059066a22fc30d888b0b8a206405e861f001a181c661874f000a15dc3728b43179a2d2c60081a5002a44c482f84ad039200ec34588631096272c4e884cd09a226744a2862b1e0214f44048520800b003430383830c3e186c02c83350b8a02c470d81c9194a194c0028bc9167e2ffc5ad8ce91b86150c1928b8d018e0b7c62c8a8f022d00162e280b10392194c0068607194a016470d8cc30c361e443a783830c3e222c40c8335000a29f459b8bcb16a6338c0ce89f91402030c6668098833b1a2c36886531116377451880c3139635ec2e680c70196034428381cb18b22abc22282cb23d5030e34586d1192a11744ce843d18ce3d2457f862b09ae195a002c5c5016207243298607194a016470d83830c3e186c19a84ad10c6272c4e8845d18be030c848800516ad030e0e48059066a2fa46e28ddb088a03cc35382df164d00162568cc30e9e181c1c1888b0b8a016440c833521221b447b28f4f000a07ac1f186a7101d003630f8059066a230445f861b1116171440c8e37175e29e45db8b51166a15dc256876f008a02c45dc85c10472219c3688d9b1a6a281484681eb0f6e26bc353899720322e0c00689c6817b187c2e2888b00b20cd430d88bf033a030c05881c90b42101c05e8b6d16ea42443038814817b016419a861b111622fc0ce80c30b8a02c40e485a1080e219c32988c1103202f45e48b3f01a635ec4e5845d010a33a205ec5c5016207242d086d103ae2cdc5d78b5306ce07e405e8cfd1b8102f605880bc83af1b442e280b10392168425681d7166a2cb40fc8f4f13f2241405ec2cb059e0b3405e805683af12b436885c5016207242d080d3233209e45a88a0500ae0b2c16680bd817a2bea0cecb790c3e2d0c5e68c01034a0e2c06981f906ce214c7778eb88187030c6ac414981d62c1a061c059066a22fc30d888b01860e1c1be814916f22d0c5e68c01172224e40d2414981860df4372861b0b8a1fbc3bf872513261d0c1538149219a137a0a4c06d03ad030e02c83351182186c2e28e3716d62ebc5db8b510efe1c940fc876f041e40841bf8dcb166a214c58f409d8dd21b9c06e8a54802b02c4036861f0706005404e8149038a1b040ce919b1a4e1dd200ac3f5227a0fdc84d852f0186217400a88eb011e458c415409d862e0c3c04e8d1483af1dfc30386e50fde1c944b18ac713ca424c26f40b58dba1dec3038221016907560fc8a66839f29041de83c104aa27d20bdc22f04620ab41578d4a817b0df421381d706860d041f380bd1a5a0e6c116413d80b20842096c3a9137904a66ff8dfb0d6a1eca05dc88b0d2d019605886dd00da0192056c0ad02c604f2032c06509850276841806f02f500ce04e812d006500564f486e50d361a7c31e8014806700cc027804121be2de2019c0bb00ae0274027861b00b20cd402080330dde0804191812d16962f3453d8f4106c62a541e382cf081a221c5ee87e702521684069896712de3f944a08c99199a46441cf85d1027204ec31481d5094222bc1d9800b052e0e843f486da80670274096809d0176015c1e382cf009e186c0208c011e822f341b1861317ba1f9c4b68c5f00662d7a094cbdd0fce168467e40bb8f62013a04ec04f0f62013c30d819f013902d63bd86130449027602b861f175e2cd404e82011b6a266c5db84b317620f145b580d3059e18cc5a88301195600ca04ed0df0c3e2ebc5b58b3508b638343098cd50b822ec45db919916a1013e30d804e813705341de404f8c3e184c5f08059016a02742d0804f0d52181c04d8129009e1b9430980ba8253016405a809d1836) (ReplayFast.packedGroup 6 0x3430d8cc30c0e20ba006c613001a00ca19bc613006600145ed806d00a6072c02c833510d600cc00286070c36187c68e8554830700cc002861300b20cd4036805303062f6c19b8c60869f0cc47cd43378dca1fbc3bf89930e860de43a24183806600143098059066a49ac019800500b20cd43098bd916aa1d5c02992011502072c43581830c362dbc30f8c9f17860b341a7869516720f741ed80450c7230ec262894701f232541fc833686f30a9c86687aa86d31b9412d907913c60ed21b1c2a70bee0efa1a0c5a723d6179a194c55d0aa21e9a191c6810de108863768220855f055c0ebc2e718a5014e30981d7009e016419a88c10c3e075c027800517620df4662805300da181c1578059066a360c1cd822d05d3356463042af93b63daa156ce6100e909e602b8ba884730b7c1a28a8f1b0908c63768af6845f17bc386879483931b8c36e810706ee36120d1c72d0bd105d616983a8825b0b84471412987c60b841cc40f786ea0b7c1a040ed8b760974620400f83922fe40078bb5119e07245fc800f176a2fdc46588c517f60e945fe400f801e0ca45fb406586f60b9c438400f801e0194076822f17f503b641188250fae315c61c867f038a11dc36682b1018b06bc2c3801280cb07245fc800f16b20ba4076864f018a2fec0328bc70b32068c5b980f7146e009c5d0812d025243b416183e5107e1e1c21c412d80ca18745e3412997ae07245fc8b3d1a76181468e40f783922fe40d18b7316b20da455340ed83922fe40d18b7316b20da40ba8aa701da2fd40ba8065178e166430e80c517f62d640d18b73146e009c5d081290c222cf40d18b73103603da094c0c517f607245fc88bd025103de0e48bf917ae28f44d58a3508ba28ec6348a37063e068c5b98369001e1f8404b8a8917ca3474144893b0056196c32e80f707aa04b2076c0c517f607245fc80ed001d05d60628bfb16b2003c0e48bf90ec22fd4076c7f7055903160e48bf903462dcc0328bc716b20da407688a30c3a0f141f48b3d0e522e845eb82cf1f0a0c7c51b807f018903b60e48bf903462dcc0328bc716b20da42cc864f0cf2335c5eb83fb058620fc3a787870f022fcc5fa8aa70da2068c5b981f903922fe41b4800f0fc2025c51b8a3b0f1231a469d8dbf167a05d45c5406583462dcc0e48bf900ca2fcc3b5822f17f608e45fa86d104622d640fc80ed0cf22f5c6488c711b1d03b60d18b7300ca2fcc5ac81f9039208bc5fd823117f21dac45183c507d203b45d04231834608c211cc7ef001d08be0e48bf9055a1fc40074065801e07245fc8f9d0fe20ab45fd400f83462dcc0e48bf9045e0ca45fb800f17f6019411c8b590f7e1b7c13c8bf50ec20abc51b8027174238cc72187a3151601dc1de82ef18461c7215cc5990f0e20d213cc32917ee08e40078bfb03922fe43bc84a51b920ab211ccbf300ca0ca45fb800f17f608bc0e48bf903462dcc5ac8239146e009c5d082ad117232d41a64239801e2fec11c81c900fe2fe2032c00f17f60ca45fb81a316e601942cb91171742009c51b8279055f08e40e48aa717f109e61948bf700ca16645e381c9055e2fe2032c3c5001e2fec11c832917ee08bc0e48bf903462dcc13c87ad05722fcc4a883e71742009c51b88bd154e2ff43a7806510790ae65ac800f17f608e40e48bf903462dcc3b681f915de208213cc32917ee003c5fd822f03922fe441d82c1069a0ab2007c00f018b3e745f9400f845e0ca45fb800f04f20ae406286c3106211da15cc27906520c8c5fb42a380fe1db40fc8d7284f30ca45fb81c917f2068c5b983c507d230e45d085970fae20d43a78b5906d207e4076cd3f154d003e0078c390cfa165c3eb86cd08da20ea007c00f018a315c4188e44818b165c85780c510664832007c00f1146289c62b407784b6095407680130a5214cc03b422f83922fe40d18b73045e07245fc867317fa0ae413c82a3065236045fb43298ce60ca45fe42a38ce62ff420481c917f20a8c2178b8b06f230e42cb836286f30ca45fb8c4b17ae068c5b982cd03922fe42cc8bc70f8242bc451874f0c9e2a9c51b8a3513f632b461a837917ea175c5ac43798ef22fcc5ac81f91e3d0cc621489f0854707245fc859506c509e615185f117fa09e40e48bf9066220cc41890af05710d8e4618bf684f3118c0e48bf904f22fdc1b188c917f50d8e44e88a111350cc65fb83298392230c5fc427984f20a8c6408bfd08c607245fc88bd17f60c8e007889e857322f45fd427996b211a423281c917f2068c5b986cd08fe2fec13c82ad917a2ff213cc40903922fe46fb842d17162e846f6802712ea28dc19185d700fe083c5fa8a0b17e5068e0e48bf904f222f45fe8411055a2fdc0e48bf904f222f45fe87f1055a2fdc0e48bf904f222f45fe81a3171608e415c8329064625f451f8b590ec22a9a194c2ad17ee07245fc8279117a2ff40d1833117150c962c68aa685730ab45fb81c917f209e445e8bfd03462e2c11c88b9069a1ffc34382c105720ca45538a35186a1174192833184322d62194c381038e0ec2192cbe5171607245fc8097167a2b4c72a8d88864707245fc8097081210b47548ba085e316542cb8013227a263421a82c122050bb6218845085d31d843f78bf485971edc1b042b98e9e0ab45fb81c917f234345e382af8eee2d62156c2790392))))) (q (q (q (ReplayFast.packedGroup 6 0x218200dc2ef0026095c078801a832b065452784b30c41006e0a983c28033006c00c80dc88cf12cc233801289330d9c09e43bf89ee46cc00742e982920ba41544135826a15121bbc4d7094e212a19fc77116be1ddc5e6429b867e17f204ec377013908460318149042212645b5424d946a1b5c22e8c9504990846031819f077d048e0918210813b1b7404e405f8dd2089c02f421f83063212003c7330536087c00384dc80b71d74914404780b6011a132c85104c900263ab800881871de4061429d89aa0a7228cc5a11af5015e118805683931b840e4451580de19d2287c6250d71141e31286848033189400c401b8c4a006a282c6250a71003e325800e89ef191400744ef8c8e003a0a7c14f001d054e0a9800e828b051400744eb8cda003a274c671001d139e31d800e8297052c007415182a2003a262c643001d130e295800e89671abc00744ab8d3e003a249c69b001d123e34c800e891319ac00744858cd2003a23fc667001d11be332800e88d314d400744678d56003a231c527001d116629b800e88af14bc007444d93d2003a225c5b9001d11162d9800e832b1b9c00e84ef1e2900960128194808f151c02341ed90da1452004c00903d9030e3df80c281070d7404144438ede40da01bc03703c100e63c0803886ab16941aa4439908a1e2205ec777017910d61b98a68833b21bc0ce4411804a156a207c86f0a850c763bb831c8003000428d418f90ce063a206c777090907a637281e8805300a428341c99a2a0722032c42f00c9101e37584ea836f1b9c0db43ff90d63402152c2e105490eee17383ba87f70dd424443f98ff2139a1fac6e516250fa63be8cd2876b1b941da43d58fee282a145c7cb05150f0674a88f287170e2c1bf43bf9b7205221dcc84102410d961b288f2876f16bc0f043b19d2e23ca1d2c48b0a1d079e0f382a88737192400743998c9a003a002c0050bd50e460028764871f00142c14209800a082200fc005003d07d600281f4871b0014698438b800a15ea1c4c005125107c600281f0870f00147864383800a481a1bfc0051bc10df60028e7486f300148af4369800a465a1acc00522f10cde00290e2866b00148bb432b800a42da193c0051e490c9600290d685d300147cc42c7800a34aa158c005071d0aa60028b60850b001454c424f800a2ef2121c0050719082e0028b928403001460841e1800a305a0e5c005179d06be0028bec834b00143114159800a2f7a0a4c00516f504f60028b448243001460540c5800a300a05ac0050f25026e0028c1c80d705243a140678772247a031c00504021fc4033800f18a237bc7928969074a005c031807919f202d40358bbd17322edc5c18bb305aa1b442d389df146e0edc665406b800a1fc41008c511bde25a41d2806300f233e405a80171e4a019c007806b018a2eac5f78b95180a169c1ac809a818b232c035c0050fe208046288def12d20e94031807919f202d400b8f2500ce01ac00740b5800a0312031c079000a018c3f8896918a2463c05a80c58e96302a05ac0670dca37cc0d78c8102460aa453183b50926154a031c00512d21fc46f78c511e4a0804033800f0e42417458583a5002e018c035cbed1806169c368820a80c725a482e8b0b074a018c0358baa80c71fc44b483a51bde448c3f8820118a225a420483a51bde019c00785a7000a005c792806305aa02d45db86d113be25d41db85d716a102d600b83591196301404dc6d1101a2d8a03bc4d50649018e0f08b9480b30ea44b0405385de026a00bc005002e003c44090eb00a6305c3f88cb70d02233c8338bbe80af1e9403b87a280a7005c0298057116a43aa02bc005002e0564875842d1bc1014e00b81590cc643aa027c7ed064e287a00bc0670242005c0a8805305de054c12e86ed009e1eac67882310f3a14d419891ff0895013e00280670242013c00b405380ce048400b815100a600143758067232e119c3fa82b280a700140338121002e052c31a824f19a2465a00bc0670242014c02b8a430a6e005a02bc0530b7e14dc84d864a80a7019c09082ef00a60f04520825513d2426c1634053800a019c090805321ae445c2978c870cce17b2029c00500ce048417780530a6a1e7c1e1833121ad014e033812100a6193432489e904ba18640318a4080a7019c09082ef00a60ffc84d85ec80a709547fd83c105620a143d48857018a193200bd2170b0e1bac12a91a1050a0efc82782b1002d013e0a887f5232d010666888348067221431840158b9a173c0688506801b00146c48bec800b184c006804107060cdc029805700b200cc303861f066a001475f8bd516722d5402781cb1c1e0b546d1835b065625ec4cf85851bb62f6c0078d590dca0052027c033000a01040068059066a0e0c174804f00820b7c0198005001a016419a861f19860e0c11c80b70f0a3182027c04105be003430f860707062a3c12140418082184c0198005027a2f72020c1a5066e13ec00680b50c2601040278005034a1dfc30f8b39066e2d540228b6f06ce014c02b802712922f6464f876f09d209020d2cd0b0c0e06941b4861316dd0da60d283690c262f6a1b4c00f00b20cd40d2836900a6015c019802713b2021419b43698c262f5219bc6130c3606945e1418380ce003a04ec859013901b6368844280a7014c309806d03061b7c19b877b06d2) (q (ReplayFast.packedGroup 6 0x11dc0a0819f034e22f45a441a7837e22f45b28b9712722f4a0cfc003037e2e545a3825117a1050600180a108ee11ac302819f04fa2a9c51b8173000605045d18027180905064fd8141004e40945a78b33173610e48cc41738fde1b940eb82b30b76083411382208283000c5a38bd102e62d8a050c003028200140d381e1018a05240ac813d11e606bc10580a1049e104c15443ad87ce0eb2209c003059a07840fc89390826072c32981e8834f000c0d3846b97c60d0e45e8be0834f000c0d38249980a075645e8c06834f11dc0a0800503aa2d245b28b97034e01fa0eac477028222f40ea41e98fde1b943c085991a1a264c56382c100ea146c0e28a2709ba092a0eac003172a000c5a383b716c6136c0d3cc6f03a90506001832500060cd40d381e1018a05240ac813d035e034c2cf82a906ce418437287ef03960fe474287810b3210bc26584e30e4a427c41a822703d2334401f8141038206c434385170955069e001824914ca22f40d34249833e1fbc37287810b320fe47428725213e20f441a842f09c6083c11381e9056a33440708141007e07040d883430d7612ac2358187018e3aec0eb847708f212145ec824916a9121674c91c288f3000c6028b6304931db40fc824900fd11de001855488b722f45bf40178006005a209c94d1b81102e06986f687e70cc400981c108e904ee09d8139003d0d06442834087af03140ac81f123910d063458340878f07042188478875b0cc423b41db8d063c8c0ed8a2c871b12e40a2436586d63f22191c42f0a6d0bf636f84e708d21452140c42f10e109de22c8398839b100437d419fa43e079a0cec68b1bb63e9c4574185831a104c7d4417197222de460482cd1d5d057e0b8828681cb16847334003833e000a056c0ff1bb502963a48d888117153c282405b995a02b479d856c8007437c072800303060fcc17e8e0d0f8e1b7c0af88991432201c13b8280800703941e480e50306016c00181590b420314127828521be08441058005059a018c6b787b10402026c090838304f216e40ce86d1120a243c20583c713f2259c4c183011a9e0e7c1eb80cd039a120c4a980a4800703941e4836521be039475680970306229402d806301362a9c51b8a3b18d21ec482d85b9000633ec6f783230fc206144ef859d0b42022c5ec85d517b506160c286d1071a3022001c09b154e28dc4fd8003146a117461a80971a8a139451a845d146e025c4ef8511071a2e345ff8deb19761ab21c6c6d122ad0d966b780e4830b2edc4678c0082fb1fbc505406780ce040a027c571009d02b62d08cad1382173c0568fce82bf1f1c44c82fd030a1b7c3d287a304ee31dc03a40e580b60e341b2824f11e605643e080e50bc603140a4845b06b20484264827902fa13d40af85a10759057e242815f091e112c45186050146419427744f58bc6052413c817d024206bc2cf83ad89ea0aa21b2c3ad071a039460383c10bc62dfc1b28bc1154e28dc18f84c9227e2eb21d6c38d0ad603942f180970ae6405c0be88c5176e2ee45cc8b6b1d5a1d4c3688ccb059e28dc1d681f916a115ae02d88c5176103963e080e4891b168432a90d081cb22640728484888f12ac22340e58bc61f0480b86df05fa22640728e0d0ad6335a140c7a90a0a0a042464573871a116e3e087ef0dca1e94072c72301ca116a2b5c281186e1ea424685048993405c1c6440382a212ac27743f1910a1a3c2b5862a86db15242a58d7c85f327ec65689df05f232421abc411050e3ca2125c4ab002505f6443817c847f1684257824a83b30974029415f891e1214036c44b09ed016e308913307e20db42bd80631c22100c0af867911321eb41e4905b000a35bc2ff821103060f1453d861503b2016c12780c504f206bc09e812108162224036405b94ae0c9c82d800509922a9c4fd831f146a000c17f8c350ae60d5c43f86d1119e225c2da81f3175e2e645d9823f00b515ee394838c899325d451b84c9199615ca040c39d010228242bd417585a205d2272cba717d630245c885b3111232ec51c84e4875715f4282419d875631ac0ce45c1826234b22dfc457001e054e0a981510fe916e6444817c89a313443448e508b6747645d34497892e19621abc357174d066e734819b062916be261808889b722f45538b7d06d62d1a08bc227022d0cb6142839d003e0cb44d48f930e6e1d8c26d410b8b2a00741778d7f190e097408583e70afe3ffc366458d803a35fc64380710a0911ee24881a482ef11fc28d913d05861f140bb847a8b0f115c3d4458580ae30b22c1c3e30aa241e4198801302a2375a0a9c14b04b235fc0a9425988b21bac3d141a98aa2115c873800f09ee06a412c44e784aa468419884e72225160623483308af7108c10e86d70751087621187310e5e087428645778846143439a454588d214546d685448aeb41e437282310f4611a422c84570662004c2aed11700a5154637288030aa1156e3d182b308ae01d22aacb7f117a2df22a9c65309b9096600982590769070e0e189508aa311a43d145478dba250a2a2c51b089a150e234849309ed14fe0a5800e8a730ea44e34537a3fa45bc1a1453580261fec7b3452f8d1615e2283c07300de141a295c76f1edd149e36e87790c41146e23f848900e912963bc84a489bb165424986cc896705340d843c38b3236c2078cd6b2252) (ReplayFast.packedGroup 6 0x28d422e8a3b19fe28dc4fd82a30dfe033c3d6826b0022091427e858e82bf000c5e88bef00fe28d422e8a3b19fe28dc18f844f10223bcc067884f02be2b6c2068e0315fe0a3423e40cf80fe28dc4fd82a30dfe15240018a9d102228dc51e831f1356033c26341f58d1637a20f9c7a5158e20dc14f82c483af1fbc04d40cf800618540678b471b3201140b4419f80a6004a067c003019e057e30a8b46829f07141d640cd8582004a050c14f0361026e2cc87811069001e00180070142031406683370136005c00181e102b2060c2d081210da208043d7814902a60e0c1058c790551033600180a103c2001c1b4838f017502860018007014232a45f040a18006001c1bf80070142300400188c91809028605080cd07920012066c017000e033405081830b42084404b815f119230240a9817102e728dc665415f802e000c0c185a1012e30343688153172a0b344828a351995054e001838a819b0d4c050c003000e0da204cc7ad00231fbc2ba4007800e031400881210da205640a480a1039607c43aa815f00c60d6404c80cd0b3e06bc06ac60902d5033600b82fa8133000c09087550da20784142881106b223cc04c85a50b46033406a81f3075205cc0fd81530cb60dba0b9c3dd0cba40f206aceef192103360018811050a0784479809901a607d409e4099802e1d5436880991eca03544828fb5033e26bc503865b13f21ee4066818f192207cc030415f8eaa1b440ac817302be066603188f282e7214c17a82f71981057e0ac885302be4184154415f800605640f080d3027a424430481ae8143018c00380a102be05220b5c13d06ce0aa20afc2a906ce03820aec7c50a3502860038011024203140ac80a10eae0aa2050c149018a181405041538b4a109401483330ba632e451840a18006005c1ac81210da207840d7859f014224144fc89cb12ce057406a84830f72054a06ac3dd0cba03547f24153802e1b4448289cb12ce05744fc848302a6223c301415d819a3cec448830082a7005c368890513f2120c014888d1409028600180170da2078414282d105a60284253817502a601743dc83db03f6120c4fe8a03149625c44b2889482a7005c25784a706de10440a983dd0cba27544e7897114960c1c37c889482a70dbc2088d7481430284070c61d0279028668389d118be1bfc0fc82a880c3018419989c90746164425184cf0a05001e00380a100c62f8a050c0030685001e0318003000e0922023c14b19a2054a003c4770022011c3c780070142025436888bd17a60f4c0708a3711e2332a070c09713f632b404c8a311a8e32442d187b9111a07cc20885d28143000c3c78bd11aa2028424d8aa68143000c60686d1012e28dc4fd831f013245ac6a381fb1f96000c2d08a9d01a6244435e854b02bd001e3c780970142025436888bd17e235145e983d309aa42640168099135e27645038a370a1242046648cf3154e31140cc8237000d02860018c1b22b22f446a88c0d17de1b4404c89d9140e350445390708133005c17c40478c3a13ec23b80110c0a011a04ac8bd181d011e0018017008e306c6078b491a8a1d4c368836b01a634ec2058ccb0cba0b4c51b8891211a0c7c04a8306808f22f40018017153a2d1c8ac8c0d17de0dac06987530da2332c205893b146e28ec51a8a3d05a20b4c6568c6908ba26ac8e88f4915fe129c0ae8175076624dc47b88c5009605ac0954023878e1fd2008c063014218240118159035e0cd40a480c50142011c0f88011000a082c16682a9000607c40e581590b3e03140f0876f20c2038436a86d302e610443db8c8b013105ce0fc87b907b636ba070c003002e072c062876f02b2167c0f084431b76224c1eb40118006005c0e587ef035e167c19a88f303c20a1415481f90ede069c0b980c70ba212f44e589d113aa1eb43dc87b708ba267462f897101c22b6c64890390ca61a2c42886d50c5a18ac1828f3f0021069e001832482e700f43f7859f038e0dec432812f01e6042400981410b9a272c4e8845d18be376c78b87ad01c1050632785528047018c001846b08ee126c04b80a10046183413e8aa7146e05040ea847709360284011860d04fa2a9c51b809702820c7c65689fb117a0f4c5e98b6503f2385c6488f1f11263fc20a0c003002e0c7c65689fb180a2f446a887cf00062d8c5248eb91c2e324478f90391fe2152c13884108047008c0ea8047004611dc24d88bd07822fc41e98b65154e39e40fc8a37111a224457740478c3a0282011c003002e11dc24d80970142047460d8bef180a45640a08b95059a008c5e88d510ed6010c73c8a37147627ec656831f1fda277c4a285d10da603540668047082207ec7f882710e05008e00184770936306c0a08b950fde028408e84fb0f0216640018017059a301454e8097076e2d8c5248aa7146e28ec18f89df19fe1f2421f88f50046091415a883c8283000c6028a9d10220edc5b18a49154e28dc51a89fb195a0c7c22e814117a241846488f1701aa3c741b68271098d05063f786e502e61e8474240e18aa2096427980e11abe05020b9c7ef0dca1e04742872509c6089c0708141889a314a050c06301420504062814902b204f40df81cb02e6082c49c82a882e7000c0df81cb029203140f08173055209e41b39199059e0f3c4278dba833f005c7e14141800611ac00182490142))) (q (ReplayFast.packedGroup 6 0x58c779860904a2027c022836501e606342fe81b9099624d47b784a906c103a63df86df1b4a37d2053c0a7034d03663b0875f16a5029e00886110bfe0364053827903c2052409081cb035e009c26a89af05521d8c30a87bf0dbe0aa430881cb08de111409e8f6f093e177c38e80e91516111c27740a781b217fc308881103a20b141088255047a0834100815f074e1d7c5538a37147628d418f894502c63bcc30a8251008a10f46a68f6f0a161a442a080a70b21074606c8611117a303c5bf81cf97a62eb43af80271041067e3df80ce81d71fbc0f9408b8ef21b743f782930f7e15d43d18a8b01d61c7c611808a8193011c69687a50f46156c12c825b08d20f9c0cf4049808e0e6422c846905de073a008c06300220d8c19a401180c6012400880c5000e0aa4308876f0395012602481a6811b0acc1564049802223cc0a480c5000e113c19b804906c6074410582a90c2218540e581f9059a06bc2d3868b050a04f402280fd014a03241a0875b1e86108421f808c83a300444798337009207b40e88279000e109c3f78d4b055d07460088363035e169c00881e10292009c4ec8949018a001c154861103f2084c36a86d303a107b600880c5024223cc19b804903c222fc0a480070bfe18441548615035e072c26a85a70d1607e436881e1050a04f40228ed1087a0b240f680c90fd227e44d682d1209a37746b2806084270b3c559897105d504ce04987f30d450126003846f088a00440a480c503c217fc06c8279004e25244ec8049024207a40e58133055207e4559896d18be1bf481c884f0daa074630a81cb035e04f40228adb15fe090412280c9051a007a099c1e90fde1b942a180c503c21eb43d287a30552091c7de8ab312ce32646978f75083204c410584ef095614d2024c01103c2052413c83cf059e03140248a590551012600880c50da207840a48279004e281c0d78f4912920b3c45f844f050a001c2e287b7055207e4559802f12da259c62f8c9905a63d3c2d485ab03a204cc4d083b30092084c6b4413383c2052413c83cf07de0e84099832a83a32acc4b38c9903f21edc3dc80271292052c1ec833312be34bc26982bb03a10ed62138dd2833b1b94222846f0806150c009825b0339036623780d886c717fc003419d876a116435b40538dca117c1b1874d07ea06dc8ad833100a5005e00b819c80b7005c02d43bd802e170a001c0030a0d01de00b80768773000c30743b7802e12021d3c003074d00de00180368203005c08043af802e1bd21d6c0170a250e8e00b8c4683a7005c0e9439f800614621c7c0171ec90e2e0018d50870f000c8ac438380061f7a09bc017026d0dfe001916a86db005c5024369802e0eba1b3c01709290d2600183b88687005c1c3433b80060dfa19bc00306d10cae00b832a864b000c8db430780063a72182c00323a10c0e00b841e85ff000c1db415b8006056a17dc01720150be600b8a8685ef005c7e742f5802e2402175c01710a90b4e00b89048597005c4ef42c9802e36a2162c00315390ade00b862c8547005c315429f802e18c2147c017115d09c60018b9483c3000c0f0426b80062efa12ac00316f909460018b46849f000c5f042498006304a11ec003181908460018c1a841b000c5e8420180062fba0fdc003080905ce00b839e82e3000c602416d802e22520b1c00316c5057e0018baa82971ee4165401180060044602814b119230020a5c06302950366222804701b21604007414b8006004412440d98132011c88b9113077a0954177807508b213a4007409989d61f0c2df4025808e0ef4164833108ce11a41cc4011800603641bf80250b7a0044012809902e6052c01280d90022060c1e4815f0b4e44520afc017012e23240b8414b804a03640088099000608440af8c1303062d8c524814b0b4e16f45f7415f80060b341e48b948297005c00186d1012e277c1e48b95043208f206cc0630049026600180630771016641d86a30b2e096c88b8e42804b00440038059013222f460781730006005c45e8b6503f2303c192836913f60c7c4e080271a4a37747a78bad0f5a223444787b701b20bfc6cc885305a20b4c012904d06910366222846f0c22100c05a80cf8fea20d441b85950199026622d805980060044880800716fa292460d85ff000630340b9800317de30344618099118a2d8c54e85c513f60c7c6928f4f0a920a3c4298ccb147628d4634845d00b2184445391b68133000c5b1817300062a744fd831f1a4a3d3c7798d4f0a920f3426340598da20bac144854c8023000c0088c05117a232c6038353176d00466b780070c2209f400888bd16fe2d945e980cf0676000c6b78369117a07e45508325089e204403f8a37147627ec18f8cff2072026436a8ff107b601641a440998006005c03f8a3713820c7c4fd88bd175a07e41b487ef064a1b9415186ff1aca1eb4446888f0f7202643d182ff060e169c28f82d105a618bc0b18024819f009c51b807e8023000c6b7800716fa292400183b716c60da41928c1b0c2217fc0084059808a327402c8fa08023000c5e8844f0fde1b942e28bef00fe28dc51d8a3513f60c7c67f845d2072057c5d582b321da033c4288ff106060f1406380d9002233440a58a7e81b3000c0b6884f15b61b5454e80970d16376c7a3843f122a261c06c83e11c060adc00040cf80fe) (q (ReplayFast.packedGroup 6 0x103c0228f6f0222082c24f856305ce1b7c3df871d053e17042db40598c22072c4798121035e185404289dd128a04f426a85a705521d8c2078f6f0416127c17384270dbe1efc02c871d050616da001c02d024223cc0a481e100d6006c00888110c0a072c2ff81590ca6182409e80d30e8e272c4e889d5192a267467f894512561b7c3df832100f600c40c481c10856038436682a900061d8c022812701e606c4098814302b60bdc79c80750d1e147c40e81111b5a132c24e814c80f726742d0828503c21b7c3df80590fea1584046810b00ae1e8c15483e708be147c299809f04163ce4054818b059a0c0a016c02d034d00de047811308761e62016c06b00360044408802d181e2a845bf807b17e2169c01b818916ca1d8409b8bd3007a13545538a3b146a0a7467f894518d211745cb8cbb11d203cc0888b490c2a03ba09bc5a7042218445f186531a76048e30e8b48806f2fc42d38aa10422303c01b8bd30ebe2a9c51b8a3b146a32b467f894518d2117465d88e91a8203cc346812317c6194c49d831b018e071c2ec8b6506f60a745cb4123981e2fc45e984d5102218545a48b65022309a4022821705221cd203dc02d181e006c3028bd30ebe2dfc10885ff17c6194c2d08d3b0a6100b6088801b00f600b40b040e1885607042cb859b222e015c23a9219048500b603d844f0036004437788bd058a08f410680e1049e16840538a37147a32b418f89ab091a182412880d3005a12840b1809f008a3d841b2818d0372073c0ba893681c317841dc40598fea004c19882c1029e254402c407b803600442cc87870c2222f411e860504021a2c3df82b902c61f843b08aa7146e28d46568e89099609cc24f861d060901ae035827903c2052401389d9024223cc00d807b0396048c2ff819480f709e40f08149079e0b3c308860502b206bc32989d301c101ae0d3806b04222dfc5d68027146e303c553876116c901ae088806b089e062400d80110dde01ec1678173117a0b1411e824f0b4204dc106875f0282029c17d8201146e1b64656848d039e182412841cf814e28f44d58a37063e034c0168dc1060212a41368361070a24d449e81b9013e07f209bc173117a1814100868b059e073c1e583cd0c0a080411e8137049e0b1430e825101a6058c3b0893b154e194451b8a3506660c7c4e0845d13723d8421b8cbb0a41073e30282010f0e093c30e82510dbe1efc522900082e7184445e823d041a05041dc407b917a057a035c06b04f2004400d814900f6072c0f0802713b20484479817302b214bc0d781958c1206160ac81e11c9e04f20b9c0110036052403d81cb03c2009c4ec812111e617fc091c085035d01ee01b81a680d7006c035807b08ee048c0b0c8bd02a308f4100820d02831d7c13f808480f7069c23b806b00f6048e60781cf042101ee227806b003622f4162823d02be08342ff824f0b42029c51b8a3d195a0c7c4d5848d02c6182412880d3005a011421a84a9030a0d92035c1a7002200de3c3819e8037004401b87790282048c00d84ab02a201ac03d81d080d700443df81d68037065409187790ff6006c03d806b08de122428d895102e60afc009407b8ef211342228c8300f501ae00d87fb00d6048c3bc849302c1006e2cc804d07d2006a0cac1230ef218540ca808f0956054430e807b03a30e647de8962832b18543bc87fb0c3a05cc009819500d6122428d8951057d065612b844c80d71fec36e87790026048c0ca806b0a7d06563bc86dd12a20a8441b417382461de436e80930b2a124c03d816104f6146a03dc6dd089a01ec113882e82c31b7403584f680371b741fc801a82471de436e844b1286065400d840309121fbc3df855a80371de436e81230035050601b81a7024b032400840a18ef21b744a1848f0a4e10bc0ca81c10226382405040c98ef20a4c3df822313d63bfa01bc1a7006e032400840ef884e071c1bd860110ca04bc23a822d030203ba064c6df0f7e011c2a28331019234b43fa844d080611fc17e851a806f004401b8c0f16fe2eb40d388f30422009c51b80a7020b07b45e940a78ebe2a9a01bc0a7006e09e40d3810502b206bc2cf81e10292009c4ec801103da072c09084d50bd203cc2bc8a0712ea0f3c16788ab114e06940ac81cb02e6071c26a81e106f60aa42ec8763018e1cd4794820f028210bc1a3410582b2112c24785e10022052413c81ed039607840138a0712460f3c1678121050a1bbc40886df0f7e0744304813d01a60c044b3896f12d632646668a4b065634bc098824709de1e94327851b0fc23f942e9816d04c2213c2d184a90a461eec0b08a110256049448c83670a02108c082417382e6082a0e8c7bf0bc2072c0f08027140e0f3c1678121083622a420c841d04161824051813d0c9e034c7f282a9109e168c2d28763031e0cb20b9c5d7055100de05381d103e622f41628255047a093c1068201070e057c1d3875f154e28dc51d8a35195a0c7c4c085c7128a11747d58f0b0dae1b642bc88ab02e60f2c1438411006d05ce78582cf058a353c1ab826302e507ce0d3801103db1e1c2cc87bf033e0f0c0e084ab0586146c36641d1834e0744088c8bd04a9028e225848f0a8613dc05184590bfa044c8de811083a31814227844b091e029c45e82c5047a093c106815f0ebe2a9c51b8a3b147a0c7c4a289ab1e16) (ReplayFast.packedGroup 6 0x177c2af85ef0112149438e842f061a11d423981c101990046001844508de036c06c89510022177c2f780e08023000c25f84b90e260042070c00308de111438e85df0c6e02242cb84c31fb9036e001846f088a07141fb80e7030e177c171838c81b3000c4a88a3310b217bc2ef870d19190356001837500e20714244845109ba10ba069c00300760dd416f84451d4211bc4a88641097e1acc2af85af0bbd030600183750f0e114c22686df1b0d02a600183750f0e0b7c0e480f08147077c5af40a181b22f2c3bb8b5c8063000c30287bf227a01d410282c3067247b40ff8309232a130424580312106464c74385fd13661fd204fc00306ea00ec3048cb304722c6c2dd866f02261efc0cf87f50e2620ec20380cc810313bc22c814480fb000c24783750c1200ec11c8b1b196619bc102851b144e19047f984c307350186001801d04060b8c68a90c1017213ba027c00300e6112c36f845723aa439c233801d0d66337c27b4033897637d2015cd870005004668a80892325002e0d38061012e004411e815f042205c410086d10ea6002c138801504a2185430e838700b2083200ac98b0be5002e001801102e208f43a986d100c20804108815f058a025c1ba8015049e0e1c5538a37147628d465689c1059631a44a0845d076e0b747a483370076013c00583a9076626fc1f7802b0d1608fc14787eb073a148409c80328057000c11e8201058a0ea41c381770056027c192402b8da23d2430e825115fe00ac1ce404f89ae0a244538f7e802b00440b8823d0ea61b4403082010422057c04b83370c2a09445538a37147628d44fd8c6908ba3d2400a85a70b1e376c1db84d7000200ae6338162802b08f43a980808023018404b88bd1192303c5508bf1175a301c368875300222e5c00a8b490c2a18746a2805917a5005616a809701fa2a9c51b8a3b146a0b2c6348c3508ba16ac81a8d390532105c10d84330e5e013c6f34011800622f46038c0f0ea61b445d6806117e20cdc04b803b002235145f18aa7146e28d4677908d076e0f4c015864f002a1ee402ec3d102d9005604b82cb05ba32b455080150245012e0bb80028057025c3a98aa7146a1b441db8aa1094e0d9c49988f5146e0b2c16e83b308ba28ec6348cc9095a27ec5188a3d135633bc656844f0c3a2d24015807d014201746ee87b907a206e4025816d0b9604aa050c3330cba0052015c4ad094e025c00083a11b8e00ac0c880d1009637740144011866e22f46038c0f0ea601845538a3b146a33fc4a28c6908ba004445e8c07181e1d4c19b8aa7146e27ec040409f8d0e0df2008cbf1012e18545a487111976004204ac3c71c15004630a8b4910222fc45b2861100222f4a040c003088a11bc2a1842f06ea0b7c7508cd108a2000c22284eb08ae0efc14a831280c30184040823d02be05c46658271047a084451a8c35032e058a040c8bd181e301c66588bd175a01845cb82d5181e17fc19b8a35186a02042eb8b64810328ec6348945180e303c3688be3012e28dc17c87531542204420b84150c0a2f4c10e90b90101022e0f790190a7241da030c5ff012e025411e815f042205c41278753034e0cdc4618aa7146e27ec03090fb0c0a0e2a030ca3b18d2251451b8cad13f628d4304825102e208f43688211058a022c2d0823f076e0b2c16e8605041a0e7c1bf818f01a209bc030407b800618141ba807a812b069c0ea80950bfe440419b88bd0c122f8c5508bad16922a9c51b8a3513f632b45b28ddd013e181404583d321f5027e04b85a10ca61d1c1db80cb0029022e302800306ea1eb403dc177014500264d4800880ef000c16f8f6b1cd2022462c402785e6000e0018027067501961f28e6280a7014c12d81dc805b1d64016824d154d009e0018673066d001e2168cfa800b100c2a180128007000c00282e900063ab4002c00303ce001490f8499029100160018005004e0194003402780c6000c03d814902d6069c03b807b035e0484479814903c20d640018005069620440f3800703c618740e5803d0c2a056404f802704f2109c0e1808a813f167c3b184d5135e27645038f7f15b61a4c4538735042e08dc230408b80060d2c00281c710ca109c077847502120f9c00987f50119001e30a800680f711dc24d800280ef01dc0a480d5000501de23b80030c120dac47888bd04a1000e031800280b31d7c03b402d8ebe0eba008c4d50221000e0d38003066a0d6400883790a4e1a943bc8097014217fc03281c10862293c016805880d71de436e87fb229a0692032c1c706f621940358091086204241e384750bb20b0c0c0806503f501ae3bc86dd0ff6004c3a28ac30b2a089c2768835020e254406d85d880b7084418388bd040209443c682708007000c0d340598292061413c4003800600440458124805b044c70484b28007000c0d3401b8a3e0a8a001c02d024223cc0a4828503c201ac1c9801b0022000c0d7868b0b4e01640ac865300f6072c26a8579109627644ee84a1138231a4151851f05521d8c0e9805b0dbe1efc0c487f50f4501ee0f081590ca623cc0d7868b02921e1c30e813d1a92272c0cf899d03820bdc098842b0f0e1efc69680c10e3e12ec25a855c80b3006c0168003035e169c479868b024201ac00888110c22072c26a8615027a02144ec89dd138233fc4a28c6900b2062421582a90ec6)))) (q (q (ReplayFast.packedGroup 6 0x8340b8876b154e28f44d58a37195a030430a846f04a2045c0228aaf018e10d407881268183080412780c10716193c6be405b807e02ac19b81a70016057c01a82710c3a0b5402d81e8815700fc0d3833702be002c055827101b606fc10682d510220844162809702e21dac5538a37147628d46568945186a3b3c079810502c6182412880f50bfe093c1c585a1047e0b2c83b8401138904160b881bf041a1784247844b0bfa0ee430484cb049e09441c5852b02c502ae00181bf041a0b7c1ba81630eee363c51b8a3b13f632b44a280ab0ef2151c19140ab837e18242ff8251049e05c4055839f047e034408240ab800602ac23f851b0d8e44f41618d66820b0e2c106817110220b1412880cb02c641dc4e189c5087e07341b0826f1dd103c607981b309ba0fea077c3951ea100fe005805d007e036c005408f80061de436e83d51c0e023a01cc00306ea00e4218847481c306b41fd403980061de436e8717227a34a425b88350ff200e43fd408f8456023c1788cdc8023000c6fc913d0ef201c403a80e705c6004206dc77900e20a4c4f2817c81b3000c1ba82df068a33b42fe84311c49034e0018381027e071c16082c309ba11d400981ab095604bc1be80e308a9030600182df06ea00ec1be84ab09260462055c003091e112c16f837500761b340e087fb015614dc2288463204502ae1fe829a807f002c02e803f00d3018c0d3403f801600fc02ecd6f066d00fe01f805d00c602ac060800300d21f0c89e8cd10156002c03187ef007e0174073827d03b6244c55388bd146a19ec5d68b6517e22e5c5a48c3508ba169c6f48e1305aa204c34384cb041e289c416823480d302ac031803f00ba01a4060c27d154e28dc65680bf917a01565f183d300aa2fc2034c0ab00c6113c01f805d012e02fc45e8615175a2f4c5b28bf1172e2d2438485a705aa03f40228a35147a30d422e89ab05321c440348166817f002c055808980060dd416f8ea10fde185401d811723563f3462c825f00ea022429687a6815717fc031803f00ba22f45f18bd316ca0f4c2d08d8f0ca6235201fc183066e000c10f805d001602ac00e803f19a206948438002807f02ac02e800b0fde1b943d187a5007e3ef4053c2a70e99007600187ef088a029c3e18cd10f8a44f407384e90a86177c87781c50c7e007412f89f51f1d029e00186e5014e1e9412c82751a2a464c0738253011102ae408818300ba002c39085e1089602ac13e88bd0c12123c6038be317a62d941e98b491b1e011418e8a37147628f42c589fb195a25144d592211ede265c2b284ff138606cc4d286cd0962193c2d185cc807f000c1ba82df007e154414040ab8006112c3f786e5015639fc24381b708b20a9c26f40aba186000a02ec05d1ade002a02ec05d066d029e22286e500e613ac0d4403f80060dd416f8551085e0fec07b91fd0a6e360c1138013089a00fc0d6827680bb018c02e81a680e3000c36e912880bb002c1a9800b0c22187430288bd175a2fc46a28b4900ba0324603405d8c222f8c04b87ef03d20f0404d8653154e24ec3d68e79146e28d406880cb19de0edc02e802880d70704255838880bf000c308802d06ea181436e806b1ad60bb201ac0030f020b7c1ba805f0dca258c1fc803509c600e601f83fa805b000c16f809d0071002e053802d01560804005807102be0cec12881830b4e092411e8759037609c407e82d5012e2a9c51b8a35017e0b2a055c071001616f419d402d80e2029c11e815f00160cec12482c5030618740558609041a09c40168200817f30d422e81a2815702fc00140a780e2029c05d402d85aa00b2053c673001501c6031800b8016069a033c0030f7e1b7c12c87a31a2a217422682030d661c643c3919480170cdc033821102be08f40b18761001609c44c581968017019c038800b014e084404f803302a1029e033800b02c601c411e85ff0c2218540668201041a0944138807d8b4e103a038c33700ce08440af823d0016058c0388271032e25f451f81ed014e0832038c0030016019c055823d007600cc06a807d041a1904100838700e102ae00184451cfe0042033c067066d02a60018913018e1d1a033c0a9117a2eb45508c0f00162d943b080c117c6194c0338b9701562fc45538083053a1f841148bd281572d945cb821905aa2f8c2d080970c0a2f4c0538a37195a0b2c2e686cf0f7e127c38e81eb0c1210345a44067815222f40608be30b42194c607800b16ca1d844088aa1012e0c6404f803317e22f4c73c893b014e13542508a37147628d467f894518d211740e98cbb1ca2420434680ab0222019a060c8bd16ca2a8460780c1172e17fc5f886110c2a2f4c5a4829d0e110306066800a81530cdc45e8bad1542303c0058b650ec202a45cb80c117e22a9c14e810481832d9410c82d50ec22044550844f012e18145e980a7147628d467f894518d230d42eb8d39082a105c3048b49081a02f407a804504ce11f42bb856f0ad2142a054c003117a002c60780d300fa030401d80d517e235145e9864100e3029c23f8a3515060df2037c00300e201bc23d404d800600ec1ba837d0abe14b42bf842f0a1e023c01f8eb68067000c01d83750f0e02a4026803300e20fdc0288451096a10bc270851c8067000c3c380330c81033600182df06ea00ec75089510c8212fc33b86270d66) (q (ReplayFast.packedGroup 6 0xd345f587e10105002619b8113001200a445e8019012e2f8c5b28c071542303c5a4805b17e2194c73c893b00fe1b4425784a701a2032c51b8a3b146a00844fd8cff18d2117437e802f20a632ec0a583a08053069c0058043089a02ac05180db009100260d385e1022600640058097004a22f45f18b65180e2a846078b4900b616843688aa7146e28ec4fd8cad211a0b2c6348ddd14621d1c25680d1015e00a4004836e8227050c0d34099816e111404c804701e2044c13a816e8287002c00c810d117a2d946078b490bfe0b943088bd2823702ac0a1842b03b1043605583b504ea0512051c42904b6046a036c0630675006600c806d0675015602a80a2812713ac274810d012601d20bac0b7088a2172036c06300d9000e23d800282e7160c001416f8336000a0b5c5850005059e243800282c308bc001415f844a000a094c129000503de07b8002825b04b4001403b8076000a058c0b10005056e19c800282a3197c001411b8236000a0a7c91300050536171800280a30144001413f827e000a0a4c3110005051643d800282870a940014141985a000a09bc28b000504be2f7800282570af40014087810e000a093cce50005049668a80028247286c001411d9466000a08cc5670005044e6268002822344bc001410d8bea000a084d13d0005041e2488002820b32cc00140f1a0fa000a073c3ed00050396750800281c739fc00140e186ea000a06fc3f700050376073800281b3038c00140d785be000a013c02707bd030618a8002817f0c5c00140b785c2000a059c3eb000502ae1f18002813b0c2c0014093840a000a048c381000501ce0018043089a04b2007c51b001d01b600c81a6801f000c170804700861134007800508ae182a026c48f00d9010e001804704ba2904376907d0f86161a00cc0030016037c19b800300e608440058019070241fc17083e3062216b406e84b70fa6187468d804301620134304815080e70cdc00180190702002c83f82e107c60c442d680dd096e031c27c87d30c3a346c05081c70162165c4ae83f30a4a18242af88bd0c9e2fc45f188ef1275010e001801900160f8c170838120fe0c442d68073061e0684226885c8033002c021833700060e041f1818319ca10b408d8275021a0c5c23880e3037a0062021c0030016010c04880b100990246001800b01be010c05880d68087000c005838107c6037c048821102e2187401e820d008604fc30482010156034a048c0030016037c27c83e30c3a00f413e8aa7146e32b409f8609017e034a012c00308960f8c17080248017002c048833a801719cc005409180c6002e005833680ab1d64595401b900611a454f400b8036002c47788bd009900b6138835f04a1006e0d3800305be006c005834b0076008c048802d0dba1de4038805f00de01d44a886b1106a0df43fc80e10ff500b600180910036002c1a5802305be025c049821117e2016c6a28be3005a0a0407a87f900aa272c22e809d044e357c6ce8344813b000c16f800b06960a043fc803b013a03cc0838dc709da14cc3438588813b000c16f82810ff2071c01d83450bb2038c06e84ed01662baa049c00b012622f404a40938006024400d800b0696008c01d82df012e027414081c701ea1fe445e824f04021a2c04989d91efe376c26580f30e86357c3a685d901c60374059ccd10a663f341b840938006093c016838b00160d2c011820101ea039416f82810ff2024c01e803b195a03c42e88d7d018e193c1be8ad71abe3162055ca37146a32b422e8c9301e10246001801b00160d2c01182df019a3a84044ccd10111008e00182df0c1217fc01180910ff213c435085271abe16ec05b80d88047000c16f83228037069c005801b00460256128837302c502163fa8ec68047006c0058023009b09c41ae81628047000c00d823d00160d2c30e820d0ebe084404b82df0c2a071c30480f5049e21941008387010a27644ee89fb195a31a40b1809502fe01bc3208073015637d4359804d04be0ca441480228157000c24f84b70ba2031c2ec8e23020d013600186b300990256106823d06fe08cc1c1401b8016035c00580ab000600ec16f81050182002c1a58097023a18540e380e510ca187405981e300de25443208073117a303c5f88bd317c6194c00d85590d621acc12f809510520ca204ac0030076025200dc4d50d9a1a1c2bc884b13b2127c4e0801b0abd02ce05080b5117a303c5f88c0717a62f8c02a8369195a02ca082c00b020a035a069c0030c2a0b0416180db0a36034c926837c820b002c1a580f5015503fe00180f501aa0b7c16082c301b6146c03a838900d611b40098463073602e418840f5800600ec0e3886501b61b3423f851b227a0b0c09f40db8926092a06bc8bd11dd03060058609015722f402dcb6506e62d2201fc7871c61005e001916f07f500562c987f31071002e0058015002e0d4c19d401780c6005601f815f00160cdc0d382110156016c06d802704020834162809702e21dac5538a37146a32b461a801704e20b5400a8ecf04a203fc30a824f070e0e2c1658d7d0ba210fc0b780d6802f000c100820d02e21dac5538a3508ba250451d8cff146e32b404b82df06ea058c01e80c1002e169c34584d11bb60edc7c180f301e209440228291000103c630a81c7049e04bc063839e8183000c0b1837505be) (ReplayFast.packedGroup 6 0x56432980c5189e072c2d082a90eae1b44016820b0c3a04f40aa80fd0682276416b82d913f632b44e0908d1bba28c41d685ce805b02ac070842701620ed422f847308ea09d405c815e803f005c00d800106b21814003800b002602d40f881cb02b216843298121018a0aa43ab86d1102200b41058609027a007c02a89f71f161edc16c805713a100b607080e7006e3344067401b800e048400b82a911e6185409e85ff035e169c345801b0416103c30881ca803f001c02081588003001c0058017024203144798279005a056432982a900b206bc3458c4f03961874005800711e606bc3458121018a1d5c0ac85a10ca61b441ac813d06ee016c52384d900ba007c17a834118d23e4c000405d8836319c6de828e80b7001c0058013024206bc479868b06b2031432983770b421b443f487eb003e0d0c169834106da279c4fc80fb095e0bdc6ee8134803f002c003868b0ca60b7416d8001003e376c09c89d913820bda02cc007002e00b413c8359000e002c0098121018a0aa43ab81590b42194c36888110c0a18240e581f1027a01544fb8f8b1a6a0b744e887b700af25140454055800e05641c781ca808334d40e5402d800e09e400b8121018a1b444798615027a17fc0d785a70d160aa400d820b041210641ad81008037001c09080c505521d5c0d786d101ae038401d80e50c22072c05a8ed10fc2010200bc00f000e005c0ac8121018a1b44479835904f2006c105820908320aa43ab8219005a06bc2cf82cb0746281c1ad8733027a135430e81ca805b001c0908007018a182409e8605039607c434e401b802e006607080f5007603540258cd100f601ac07f8084802f003c00385ff002e082410581af0c2a04f409080c50da218440e585570551005e22280768027001c142400b83c2001e0038017001609243b981628017018c0d380170026001c005801902c61ddc106861100fd006600b82ff000d005e00b833b0026002c1558337002f002c03c81a70016005c009802b002e004c02d80170026001c3a78019001602dc308833f1bf200a40788149003601f4158401b8132004a00bc0070722018c00388bd0761004e009800700c60152009c1a7002e006c02e8012802b1b8401f4013800e005c00580a100aa02ac3a786df014604dc0bd87bf1ad6044401f807500a2046c0a380130282119400a402981ba04bc4a8811c8037005c00386df00aa3dec0504017a202001e0038d6f002d001e014802d04920164014801900ca08f4162800b002e001c0558127003602e40b18271029a1b7c0bf805700e61f84041820080cb019403640738b76021a036c06d002d00a6014801680cb001c0058017085a1b7c05b80ab1c661c1a016c063002f0cdc00b8007005a01f40d3405b80ba011a016c337034e006402d8251002e00b45538a3508ba28ec67f8271047a0844003800b0156058c10c817f014601cc0fa82010c0a083405e82b50d4604cc1a787f4802f005c003805d034d005e0d38065000e005c19b807d8056002a032c099002f069c02d823d00320944003800b02c60cdc06686110bfe09c4106820100fa005a02dc007001622f40d3833700ca016c607807f80ba00aa02dc8bd0032001c00581a700b60cdc0328aa7146e32b45f18b6501562d2405b807f0ca616843a380a90b9a031c5cb849f018208640f5840d1bb22f4a03fc00b001e0cda032c00b16ca00645a480cd005618445e980cd181e17fc172405d801602ac00c80e101ce053c08282071989011e36e87790fde030c6fa83a50e8500be36e87790f7e03aa015c6dd05261de43df87ef054e37d40b987a3046a386461183aa8037002c0558019052e053a00bc44502ea058409780930bbd002605186df005603b400b4007800e002400d833b0032002c09380b9085a02ac05b8e3300ca04a200dc063001300240d3400f801e02cc017400980120cda002c6e5014602dc04e8173000a05e428d801b0661002602e86e50016028c055800904220064128800702e21fbc01780470176058c04a8271045601fc51a845d03ea0804091874c80bb002411e8337001600240b886d101560844003824f003209441628097005e16840238271005a332c51b8a3b146a0b2c17c8c69186a117416b81f50402058c63382191b7e33cc454832f01f21434302820c808f002c05580ae805f02dc023811f001d001e004802f000e092402cc8cf04d5001e005800705560232003c05d001600240b88019012e08f4368808d0376001c138802d0402169c02c861104190236017833680bb00bc0c18336805f00640048251001602dc0318211011a017404c802f04e200b4100827f03e9017603181a7001208f404680630422002c0b8801904a2025408682710bfe08040f281f4801302fc02e8008817f018c00581a701560cdc45e800900321b943f780a30566016c00780bb00862f8c0578aa70ca608ac51b8cad1f160f4c3c0872480870acc021812901ba334205dc10b0b1902be00c800b08be0ed407080b904ea02fa04ec0ab089a09745208e33098a19641984099801602dc01786e500321c1c12e8227022e125c110809d0775023604c800a80a71b9405580570462014a024c0e10045010e159816b04620cc409480dd011900be37285b102a21c1a004c0090053232400580630176054c1a48b5f152a10b405180071722))) (q (q (ReplayFast.packedGroup 5 0x160c181a7000e060c47980c50006004400281af002a04f400b81cb03e20aa400780070026002c001815904160d6c02283550ede167c4088279041210642f9810112ea25e421f89fb195a25144e1922120ed005e0f48000802b0014001861d007a034c09f80df0212165c23f837d09560212002c007002203140018001037e07c4003800b002600040df81cb05521dbc1058609027a0d6c001848f030623cc0ac800504f2005400b84cb0a5626bc4d689fb195a260452e8c35244232c43dc888f1d9e03440778db6802f00043f786e50896123c2fe874d022a0a9c277815d0f490056003800b027a112c105818311e6193c44884ef026204546db85fd1306132c4d8852a8023000c00080e101aa008c01d80ff078e0212004c0350001000e0048001005e000a004c0070002000c6fc877900e201d4014801102120aa40a6814f02ae023c10588f30c2a17fc87681c5027a06bc2ef8187047612e40a382788007018c0d380030002002437287ef0176010a004c001033a000e0d38007055209e44798615027a00043088003041617fc0d7823b0039000e00080d701c2008c07280888003018c0d380150156006400086df0f7e028c00480030fea1fcc08d83f3007e02440d240038f7e1b7c05b87a3056605ac15c83310a52000a004c001002a1efc004817b022216ec0964015834e001c00b88f3003606bc3458001055200640ac85a104f20d6409087bf003e00540e5852f0ec61354470844914a6083c10c828f0416102407b4015800e000400b801900361efc36f88f3035e1a2c0ac85a104f21e1c0198d6b002a04dc1058209021201d4092841900a2041c1a580a50279007e00580070d16194c2d087e10fd21fac15c81cb0a5e1d8c26a89d913ba212c4e08c6909420bdc0e9813a8037002c00380010552005c00c81590ca6168413c88f306b204843df801b013e181410582090396106410c87630c1204f4022835b072e043c4ba8947067a0ef200dc0070026002c00082a9002e00640ac86530b4209e447983590242027c302820b0412072c20c8219114e182409e835b072e0e8c4ba89770db2099465683d1042900660d380070002005c09085ff035e169c00386df0f7e24b40e582a90c2a033409e840f0415005e00781a7000e00041548279002e06bc47981210036007c3f087f503da006425581cb01d2082c104876309aa209c20c835106fa0d2c025401f8036019c000401b80021efc36f844501c6059c25c845902b6439a00bc1a7004a00042ff8605091e112c3df8609009e0424018848900c202040264001834e001c47983590242005c000801b003e001c00581af0d16) (ReplayFast.packedGroup 4 0x1a2c004820b0006056432985a10fde343415482c1002604f40aa823b13b209e44e080bb056e08ac09890ff06620502009c0010fde026c3e287810256264c083401180020d4c0058007018a000c0ac80050ca600040df81f11f16274462f800f0396273c525816d05521dbc37d86d3058e1b3c38181f713aa24ac4a289cb133a30d42f0844f0012082c2d0872111e6182409e835b008a14ac0b484cb07e21d34258820f134e0ffc46c8026801f002c00380090006056400286530b4200043d680630dca1fbc4798379013607c400781af0d163e2c42589cb09962674151851f014e1e9a007c00b000e004c447800300021fbc3d6809b03e20024031837911e603143db87b90416056400286530b42014c13c82091f160db44e586d30daa32642208db6801301a400381990016001c0098003001e056400286530012072c0088a4b02da279c0f880e1063216840628001114a008c0d783350d160aa442582b705463e2c3b784cd02ca272c4e8845d18be25146ed8f3f0e06064c0e68021123614f478081028023273c0058007000605640028653000200d40f88f8a801f002c00380e10002000c0ac80050ca616843d68d6f0fde00d447981f1004600ec0d78335106a3f343458d7d1096272c265845d133a357c0da8ddb054603cc28f8cc506e1)) (q (ReplayFast.packedGroup 2 0x401580c8800b018c0d380070332002c003800900220c9c0d7800f0416000c0ac80050ca61684062868b0026072c0f88f8b1096272c4e784cd08ba2674525800d1e1e02b415b816d027a03cc1e281650122071c90d85d905520b0c06380d90ede12f403a853b0041004e005800700021e040028011035e) (ReplayFast.packedGroup 1 0x419d8673066e00060018001000a011c0038009000200143bc800301ae017c08c806f12a212940e08038801300040248007800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2466246 : (runProg 6 (evenMask 217) (s2466246,get4 s2466246 0) p2466246).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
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
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1332 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1342 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1448 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1591 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1597 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1603 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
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
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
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
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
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
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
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
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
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
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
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
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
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
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h58 h64 h84 h108 h112 h117 h122 h123 h125
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u44 := (R u108 Z2223 108)
  have u48 := (R u112 Z2435 112)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2466246 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u117 Z2843 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z878,Z3782,Z878,Z878⟩,⟨Z1526,Z4149,Z1526,Z1526⟩,(R u108 Z2251 108)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u57 Z3111 57),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1100 70),Z3917,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u1 Z1647 1),Z2372⟩,⟨⟨Z493,Z3376,Z493,Z493⟩,⟨(R Z1292 u58 58),Z3989,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1815,(R Z2566 u58 58)⟩,⟨⟨(R u70 Z676 70),Z3591,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1413,Z4063,Z1413,Z1413⟩,(R u71 Z2000 71),Z2679⟩⟩,⟨⟨⟨Z35,Z2886,Z35,Z35⟩,⟨Z924,Z3827,Z924,Z924⟩,Z1553,(R u108 Z2269 108)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R Z3209 u122 122) u125 125),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u71 Z1142 71),Z3937,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1695,(R u112 Z2413 112)⟩,⟨⟨Z532,Z3432,Z532,Z532⟩,⟨Z1334,Z4009,Z1334,Z1334⟩,(R (R Z1875 u5 5) u53 53),Z2594⟩,⟨⟨(R u71 Z720 71),Z3633,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1451,Z4081,Z1451,Z1451⟩,(R u57 Z2070 57),(R u117 Z2745 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u57 Z2919 57),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z975,Z3866,Z975,Z975⟩,Z1576,Z2317⟩,⟨⟨(R u65 Z409 65),(R u64 Z3268 64),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨Z1198,Z3953,Z1198,Z1198⟩,Z1741,(R u112 (R u108 Z2468 108) 112)⟩,⟨⟨Z607,Z3500,Z607,Z607⟩,⟨(R Z1370 u123 123),Z4026,(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R u6 Z1918 6),Z2636⟩,⟨⟨(R u112 Z775 112),Z3680,(R u112 Z775 112),(R u112 Z775 112)⟩,⟨(R Z1479 u125 125),Z4101,(R Z1479 u125 125),(R Z1479 u125 125)⟩,(R u121 Z2109 121),(R u117 Z2781 117)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u57 Z3001 57),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1057,Z3900,Z1057,Z1057⟩,Z1608,(R Z2353 u48 48)⟩,⟨⟨Z457,Z3324,Z457,Z457⟩,⟨(R u121 Z1249 121),Z3973,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1773,(R u121 Z2522 121)⟩,⟨⟨(R u6 Z635 6),Z3547,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1386,(R Z4045 u84 84),Z1386,Z1386⟩,Z1958,Z2656⟩,⟨⟨(R u65 Z832 65),Z3724,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1505,Z4121,Z1505,Z1505⟩,Z2170,Z2806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u117 Z2847 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z894 u84 84),Z3787,(R Z894 u84 84),(R Z894 u84 84)⟩,⟨Z1534,Z4154,Z1534,Z1534⟩,(R u112 (R u108 Z2256 108) 112)⟩,⟨⟨(R u71 Z308 71),(R u57 Z3124 57),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1110,Z3921,Z1110,Z1110⟩,Z1661,Z2393⟩,⟨⟨Z506,Z3384,Z506,Z506⟩,⟨Z1296,Z3993,Z1296,Z1296⟩,(R Z1823 u44 44),Z2571⟩,⟨⟨Z686,Z3599,Z686,Z686⟩,⟨(R Z1422 u84 84),Z4067,(R Z1422 u84 84),(R Z1422 u84 84)⟩,Z2005,Z2687⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2892,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z942,Z3835,Z942,Z942⟩,Z1562,Z2280⟩,⟨⟨Z368,(R u64 Z3220 64),Z368,Z368⟩,⟨(R u71 Z1150 71),Z3941,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1704,(R u112 Z2418 112)⟩,⟨⟨(R Z552 u44 44),Z3437,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1344,Z4013,Z1344,Z1344⟩,(R u117 Z1881 117),Z2604⟩,⟨⟨(R u71 Z727 71),Z3645,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1456,Z4087,Z1456,Z1456⟩,(R u57 Z2078 57),(R (R u117 Z2751 117) u125 125)⟩⟩,⟨⟨⟨Z163,(R u57 Z2923 57),Z163,Z163⟩,⟨(R Z1025 u5 5),Z3875,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1584,(R Z2326 u125 125)⟩,⟨⟨Z424,(R u64 Z3275 64),Z424,Z424⟩,⟨(R Z1214 u84 84),Z3957,(R Z1214 u84 84),(R Z1214 u84 84)⟩,Z1745,(R u112 Z2476 112)⟩,⟨⟨Z613,Z3509,Z613,Z613⟩,⟨(R Z1374 u123 123),Z4031,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u6 Z1924 6),(R Z2644 u123 123)⟩,⟨⟨Z786,Z3696,Z786,Z786⟩,⟨Z1485,Z4106,Z1485,Z1485⟩,Z2126,(R u117 Z2785 117)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u57 Z3011 57),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u6 Z1071 6),(R Z3905 u84 84),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1621,(R u112 Z2358 112)⟩,⟨⟨Z468,Z3331,Z468,Z468⟩,⟨(R u121 Z1257 121),Z3977,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1780,(R u121 Z2529 121)⟩,⟨⟨(R u6 Z647 6),Z3564,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1390,Z4049,Z1390,Z1390⟩,(R u7 Z1968 7),Z2660⟩,⟨⟨Z840,Z3743,Z840,Z840⟩,⟨Z1511,Z4126,Z1511,Z1511⟩,(R Z2194 u44 44),Z2823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2859,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z900,Z3810,Z900,Z900⟩,⟨Z1540,Z4162,Z1540,Z1540⟩,(R u112 (R u108 Z2260 108) 112)⟩,⟨⟨(R u71 Z312 71),(R u64 Z3174 64),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u7 Z1120 7),Z3927,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u65 Z1676 65),Z2399⟩,⟨⟨Z516,Z3390,Z516,Z516⟩,⟨(R Z1318 u122 122),Z3997,(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z1828,Z2580⟩,⟨⟨(R u7 Z695 7),Z3610,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R Z1427 u84 84),Z4073,(R Z1427 u84 84),(R Z1427 u84 84)⟩,(R Z2035 u48 48),(R Z2696 u84 84)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2901,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z949 u84 84),Z3841,(R Z949 u84 84),(R Z949 u84 84)⟩,Z1566,Z2302⟩,⟨⟨(R u1 Z379 1),Z3257,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u71 Z1156 71),(R Z3945 u84 84),(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1715,Z2422⟩,⟨⟨Z580,Z3446,Z580,Z580⟩,⟨Z1348,Z4017,Z1348,Z1348⟩,Z1889,Z2616⟩,⟨⟨Z735,Z3654,Z735,Z735⟩,⟨Z1462,Z4091,Z1462,Z1462⟩,(R u121 Z2093 121),Z2765⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u57 Z2927 57),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1035,Z3882,Z1035,Z1035⟩,Z1589,Z2334⟩,⟨⟨Z434,(R u64 (R Z3288 u48 48) 64),Z434,Z434⟩,⟨(R u57 Z1225 57),Z3961,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1751,(R u57 Z2490 57)⟩,⟨⟨Z622,Z3515,Z622,Z622⟩,⟨Z1378,(R Z4035 u84 84),Z1378,Z1378⟩,(R u70 Z1940 70),Z2648⟩,⟨⟨(R u1 Z804 1),Z3712,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1490,Z4111,Z1490,Z1490⟩,(R (R Z2141 u44 44) u58 58),Z2790⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u57 Z3015 57),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1077 6),Z3909,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1634,Z2362⟩,⟨⟨Z473,Z3339,Z473,Z473⟩,⟨Z1263,(R Z3981 u84 84),Z1263,Z1263⟩,Z1789,Z2547⟩,⟨⟨(R u6 Z653 6),Z3570,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1394,Z4053,Z1394,Z1394⟩,(R u7 Z1978 7),Z2664⟩,⟨⟨Z850,Z3756,Z850,Z850⟩,⟨Z1516,Z4131,Z1516,Z1516⟩,(R u108 Z2200 108),(R u117 Z2834 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u64 Z2873 64),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z907,Z3821,Z907,Z907⟩,⟨Z1547,Z4166,Z1547,Z1547⟩,(R u108 Z2265 108)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R (R Z3205 u122 122) u125 125) u128 128),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u7 Z1127 7),Z3933,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u65 Z1684 65),(R u112 Z2409 112)⟩,⟨⟨Z525,Z3422,Z525,Z525⟩,⟨Z1322,Z4003,Z1322,Z1322⟩,(R u108 Z1839 108),(R Z2589 u122 122)⟩,⟨⟨(R u7 Z704 7),Z3617,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1436,Z4077,Z1436,Z1436⟩,(R u112 Z2054 112),(R u117 Z2727 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2908,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z963,Z3861,Z963,Z963⟩,Z1571,Z2309⟩,⟨⟨(R u65 Z399 65),(R (R Z3262 u123 123) u128 128),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1181,Z3949,Z1181,Z1181⟩,Z1727,Z2434⟩,⟨⟨Z596,Z3472,Z596,Z596⟩,⟨Z1354,Z4021,Z1354,Z1354⟩,(R Z1900 u69 69),Z2623⟩,⟨⟨(R Z763 u48 48),Z3661,(R Z763 u48 48),(R Z763 u48 48)⟩,⟨Z1471,Z4096,Z1471,Z1471⟩,(R u121 Z2102 121),Z2771⟩⟩,⟨⟨⟨(R u6 Z259 6),(R u121 Z2943 121),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R u117 Z1043 117),Z3896,(R u117 Z1043 117),(R u117 Z1043 117)⟩,(R u64 Z1597 64),Z2339⟩,⟨⟨Z443,Z3320,Z443,Z443⟩,⟨(R u57 Z1232 57),Z3967,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1763,(R u57 Z2503 57)⟩,⟨⟨(R Z630 u69 69),Z3522,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1382,(R Z4039 u84 84),Z1382,Z1382⟩,(R u70 Z1949 70),Z2652⟩,⟨⟨(R u65 Z824 65),Z3718,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1494,Z4116,Z1494,Z1494⟩,(R u108 Z2156 108),Z2794⟩⟩,⟨⟨⟨(R u7 Z286 7),(R (R Z3076 u44 44) u58 58),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u70 Z1093 70),Z3913,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1638 u128 128),(R u112 Z2367 112)⟩,⟨⟨Z480,Z3353,Z480,Z480⟩,⟨Z1277,Z3985,Z1277,Z1277⟩,Z1797,Z2560⟩,⟨⟨(R u70 Z668 70),Z3577,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1405,Z4059,Z1405,Z1405⟩,(R u71 Z1993 71),Z2674⟩,⟨⟨Z860,Z3775,Z860,Z860⟩,⟨Z1520,Z4137,Z1520,Z1520⟩,Z2211,Z2838⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u117 Z2844 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z880,Z3783,Z880,Z880⟩,⟨Z1528,Z4150,Z1528,Z1528⟩,(R u108 Z2252 108)⟩,⟨⟨(R u71 Z301 71),(R u57 Z3112 57),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1102 70),Z3918,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u1 Z1649 1),Z2374⟩,⟨⟨Z495,Z3378,Z495,Z495⟩,⟨(R Z1293 u58 58),Z3990,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R Z1820 u44 44),(R Z2567 u58 58)⟩,⟨⟨(R u70 Z677 70),Z3593,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1414,Z4064,Z1414,Z1414⟩,(R u71 Z2002 71),Z2681⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2888,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z935,Z3828,Z935,Z935⟩,Z1558,(R u108 Z2273 108)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R Z3210 u122 122) u128 128),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z1144 71),Z3938,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1696,(R u112 Z2414 112)⟩,⟨⟨Z533,Z3433,Z533,Z533⟩,⟨Z1336,Z4010,Z1336,Z1336⟩,(R (R Z1876 u5 5) u53 53),Z2597⟩,⟨⟨(R u71 Z721 71),Z3641,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1453,Z4083,Z1453,Z1453⟩,(R u57 Z2072 57),(R (R u117 Z2747 117) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u57 Z2920 57),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z976,Z3868,Z976,Z976⟩,Z1578,Z2320⟩,⟨⟨(R u65 Z411 65),(R u64 Z3269 64),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1204,Z3954,Z1204,Z1204⟩,Z1742,(R u112 Z2470 112)⟩,⟨⟨Z609,Z3501,Z609,Z609⟩,⟨(R Z1371 u123 123),Z4028,(R Z1371 u123 123),(R Z1371 u123 123)⟩,(R u6 Z1920 6),(R Z2641 u123 123)⟩,⟨⟨Z777,Z3689,Z777,Z777⟩,⟨(R Z1480 u125 125),Z4102,(R Z1480 u125 125),(R Z1480 u125 125)⟩,Z2112,(R u117 Z2782 117)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u57 Z3002 57),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u6 Z1063 6),Z3901,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1615,(R Z2355 u48 48)⟩,⟨⟨Z459,Z3326,Z459,Z459⟩,⟨(R u121 Z1251 121),Z3974,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1775,(R u121 Z2523 121)⟩,⟨⟨(R u6 Z638 6),Z3548,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1387,(R Z4046 u84 84),Z1387,Z1387⟩,(R u7 Z1962 7),Z2657⟩,⟨⟨(R u65 Z834 65),Z3733,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨Z1508,Z4122,Z1508,Z1508⟩,Z2183,Z2811⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2849,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z895 u84 84),Z3789,(R Z895 u84 84),(R Z895 u84 84)⟩,⟨Z1535,Z4155,Z1535,Z1535⟩,(R u108 Z2257 108)⟩,⟨⟨(R u71 Z309 71),Z3158,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u7 Z1113 7),Z3922,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u65 Z1670 65),Z2394⟩,⟨⟨Z507,Z3385,Z507,Z507⟩,⟨Z1306,Z3994,Z1306,Z1306⟩,(R Z1824 u44 44),Z2573⟩,⟨⟨(R u7 Z688 7),Z3602,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R Z1423 u84 84),Z4068,(R Z1423 u84 84),(R Z1423 u84 84)⟩,Z2011,Z2690⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2895,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z945 u84 84),Z3837,(R Z945 u84 84),(R Z945 u84 84)⟩,Z1563,Z2297⟩,⟨⟨(R u1 Z370 1),(R u64 Z3221 64),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1152 71),Z3942,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1705,Z2419⟩,⟨⟨(R Z553 u44 44),Z3439,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1345,Z4014,Z1345,Z1345⟩,Z1883,Z2607⟩,⟨⟨(R u71 Z729 71),Z3647,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1457,Z4088,Z1457,Z1457⟩,(R u57 Z2080 57),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨⟨Z164,(R u57 Z2924 57),Z164,Z164⟩,⟨(R (R Z1027 u5 5) u53 53),Z3876,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1585,(R Z2327 u125 125)⟩,⟨⟨Z425,(R u64 Z3277 64),Z425,Z425⟩,⟨Z1216,Z3958,Z1216,Z1216⟩,Z1746,(R u112 (R u108 Z2479 108) 112)⟩,⟨⟨Z616,Z3510,Z616,Z616⟩,⟨Z1375,(R Z4032 u84 84),Z1375,Z1375⟩,(R u6 Z1925 6),(R Z2645 u123 123)⟩,⟨⟨Z792,Z3707,Z792,Z792⟩,⟨Z1486,Z4107,Z1486,Z1486⟩,Z2135,(R u117 Z2786 117)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u57 Z3012 57),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u6 Z1073 6),(R Z3906 u84 84),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1624,(R u112 Z2359 112)⟩,⟨⟨Z469,Z3333,Z469,Z469⟩,⟨(R u121 Z1258 121),Z3978,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1783,(R u121 (R u117 Z2531 117) 121)⟩,⟨⟨(R u6 Z648 6),Z3566,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1391,Z4050,Z1391,Z1391⟩,(R u7 Z1971 7),Z2661⟩,⟨⟨Z845,Z3746,Z845,Z845⟩,⟨Z1512,Z4128,Z1512,Z1512⟩,(R Z2195 u44 44),Z2824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2862,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z902,Z3813,Z902,Z902⟩,⟨Z1541,Z4163,Z1541,Z1541⟩,(R u112 (R u108 Z2261 108) 112)⟩,⟨⟨(R u71 Z313 71),Z3178,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1122 7),Z3928,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u65 Z1679 65),Z2401⟩,⟨⟨Z519,Z3403,Z519,Z519⟩,⟨(R Z1319 u122 122),Z3998,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u108 Z1833 108),Z2583⟩,⟨⟨(R u7 Z697 7),Z3613,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1428,Z4074,Z1428,Z1428⟩,Z2043,(R Z2697 u84 84)⟩⟩,⟨⟨⟨Z88,Z2904,Z88,Z88⟩,⟨Z953,Z3854,Z953,Z953⟩,Z1567,Z2304⟩,⟨⟨(R u1 Z382 1),(R (R (R Z3258 u123 123) u125 125) u128 128),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1158,(R Z3946 u84 84),Z1158,Z1158⟩,Z1721,Z2424⟩,⟨⟨Z583,Z3469,Z583,Z583⟩,⟨Z1349,Z4018,Z1349,Z1349⟩,(R u117 Z1890 117),Z2618⟩,⟨⟨Z739,Z3656,Z739,Z739⟩,⟨Z1465,Z4092,Z1465,Z1465⟩,(R u121 Z2096 121),Z2766⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u57 Z2928 57),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u117 Z1037 117),Z3883,(R u117 Z1037 117),(R u117 Z1037 117)⟩,Z1590,Z2335⟩,⟨⟨Z437,Z3317,Z437,Z437⟩,⟨(R u57 Z1226 57),Z3962,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1752,(R u57 Z2496 57)⟩,⟨⟨Z625,Z3517,Z625,Z625⟩,⟨Z1379,(R Z4036 u84 84),Z1379,Z1379⟩,(R u70 Z1941 70),Z2649⟩,⟨⟨(R u1 Z806 1),Z3713,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1491,Z4112,Z1491,Z1491⟩,(R (R Z2143 u44 44) u58 58),Z2791⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3052,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u70 Z1086 70),Z3910,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1635 u128 128),Z2363⟩,⟨⟨Z474,Z3341,Z474,Z474⟩,⟨Z1269,(R Z3982 u84 84),Z1269,Z1269⟩,Z1794,Z2548⟩,⟨⟨(R u70 Z661 70),Z3572,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1395,Z4054,Z1395,Z1395⟩,Z1979,Z2665⟩,⟨⟨Z854,Z3757,Z854,Z854⟩,⟨Z1517,Z4133,Z1517,Z1517⟩,(R u108 Z2201 108),(R u117 Z2835 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2875,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z913,Z3823,Z913,Z913⟩,⟨Z1549,Z4167,Z1549,Z1549⟩,(R u112 (R u108 Z2266 108) 112)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R (R Z3206 u122 122) u125 125) u128 128),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u7 Z1129 7),Z3934,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u65 Z1685 65),(R u112 Z2410 112)⟩,⟨⟨Z526,Z3424,Z526,Z526⟩,⟨Z1328,Z4004,Z1328,Z1328⟩,(R u108 Z1842 108),(R Z2591 u122 122)⟩,⟨⟨(R u7 Z706 7),Z3619,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1445,Z4078,Z1445,Z1445⟩,Z2060,(R u117 Z2729 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z2909 u128 128),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z972,Z3862,Z972,Z972⟩,Z1572,Z2311⟩,⟨⟨(R u65 Z403 65),(R (R Z3263 u123 123) u125 125),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨Z1187,Z3950,Z1187,Z1187⟩,Z1731,(R u112 (R u108 Z2462 108) 112)⟩,⟨⟨Z599,Z3473,Z599,Z599⟩,⟨Z1356,Z4022,Z1356,Z1356⟩,Z1905,Z2626⟩,⟨⟨(R u112 Z769 112),Z3663,(R u112 Z769 112),(R u112 Z769 112)⟩,⟨(R Z1476 u125 125),Z4098,(R Z1476 u125 125),(R Z1476 u125 125)⟩,(R u121 Z2104 121),(R Z2776 u53 53)⟩⟩,⟨⟨⟨(R u6 Z260 6),(R u121 Z2944 121),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R u117 Z1045 117),Z3897,(R u117 Z1045 117),(R u117 Z1045 117)⟩,Z1601,Z2346⟩,⟨⟨Z448,Z3321,Z448,Z448⟩,⟨(R u57 Z1234 57),Z3968,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1768,(R Z2511 u53 53)⟩,⟨⟨(R Z631 u69 69),Z3524,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1383,(R Z4041 u84 84),Z1383,Z1383⟩,(R u70 Z1950 70),Z2653⟩,⟨⟨(R u65 Z826 65),Z3719,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1499,Z4117,Z1499,Z1499⟩,(R u108 Z2158 108),Z2796⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u108 Z3098 108),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u70 Z1095 70),Z3914,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1639 u128 128),(R u112 Z2368 112)⟩,⟨⟨Z481,Z3372,Z481,Z481⟩,⟨Z1283,Z3986,Z1283,Z1283⟩,Z1799,(R Z2562 u58 58)⟩,⟨⟨(R u70 Z670 70),Z3578,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1407,Z4060,Z1407,Z1407⟩,(R u71 Z1994 71),Z2675⟩,⟨⟨Z863,Z3776,Z863,Z863⟩,⟨Z1522,Z4138,Z1522,Z1522⟩,Z2214,Z2839⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u117 Z2845 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z889,Z3784,Z889,Z889⟩,⟨Z1532,Z4151,Z1532,Z1532⟩,(R u112 (R u108 Z2254 108) 112)⟩,⟨⟨(R u71 Z302 71),(R u57 Z3117 57),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1103 70),Z3919,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u1 Z1650 1),Z2380⟩,⟨⟨Z500,Z3380,Z500,Z500⟩,⟨(R Z1294 u58 58),Z3991,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R Z1821 u44 44),Z2568⟩,⟨⟨(R u70 Z679 70),Z3596,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1417,Z4065,Z1417,Z1417⟩,(R u71 Z2003 71),Z2684⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2889,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z937,Z3830,Z937,Z937⟩,Z1559,Z2276⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3211,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1146 71),Z3939,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1699,(R u112 Z2415 112)⟩,⟨⟨(R Z550 u44 44),Z3434,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1339,Z4011,Z1339,Z1339⟩,Z1879,Z2598⟩,⟨⟨(R u71 Z723 71),Z3642,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1454,Z4084,Z1454,Z1454⟩,(R u57 Z2074 57),(R (R u117 Z2748 117) u125 125)⟩⟩,⟨⟨⟨Z161,(R u57 Z2921 57),Z161,Z161⟩,⟨Z977,Z3873,Z977,Z977⟩,Z1579,(R Z2323 u125 125)⟩,⟨⟨Z417,(R u64 Z3271 64),Z417,Z417⟩,⟨(R Z1210 u84 84),Z3955,(R Z1210 u84 84),(R Z1210 u84 84)⟩,Z1743,(R u112 (R u108 Z2472 108) 112)⟩,⟨⟨Z610,Z3503,Z610,Z610⟩,⟨(R Z1372 u123 123),Z4029,(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R u6 Z1921 6),(R Z2642 u123 123)⟩,⟨⟨(R u112 Z781 112),Z3690,(R u112 Z781 112),(R u112 Z781 112)⟩,⟨Z1481,Z4103,Z1481,Z1481⟩,Z2117,(R u117 Z2783 117)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u57 Z3003 57),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u6 Z1067 6),Z3902,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1618,(R u112 Z2356 112)⟩,⟨⟨Z463,Z3327,Z463,Z463⟩,⟨(R u121 Z1252 121),Z3975,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1777,(R u121 (R u117 Z2525 117) 121)⟩,⟨⟨(R u6 Z641 6),Z3550,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1388,(R Z4047 u84 84),Z1388,Z1388⟩,(R u7 Z1965 7),Z2658⟩,⟨⟨(R u65 Z835 65),Z3735,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1509,Z4123,Z1509,Z1509⟩,(R Z2191 u44 44),Z2812⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2850,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z897 u84 84),Z3791,(R Z897 u84 84),(R Z897 u84 84)⟩,⟨Z1538,Z4156,Z1538,Z1538⟩,(R u108 Z2258 108)⟩,⟨⟨(R u71 Z310 71),(R u64 Z3172 64),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u7 Z1116 7),Z3925,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u65 Z1673 65),Z2395⟩,⟨⟨Z510,Z3386,Z510,Z510⟩,⟨Z1312,Z3995,Z1312,Z1312⟩,(R Z1825 u44 44),Z2577⟩,⟨⟨(R u7 Z691 7),Z3606,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R Z1425 u84 84),Z4070,(R Z1425 u84 84),(R Z1425 u84 84)⟩,Z2017,Z2694⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2897,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z947 u84 84),Z3839,(R Z947 u84 84),(R Z947 u84 84)⟩,Z1564,Z2299⟩,⟨⟨(R u1 Z373 1),Z3226,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u71 Z1153 71),Z3943,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1707,Z2420⟩,⟨⟨(R u108 Z557 108),Z3441,(R u108 Z557 108),(R u108 Z557 108)⟩,⟨Z1346,(R Z4015 u84 84),Z1346,Z1346⟩,(R u117 Z1884 117),Z2610⟩,⟨⟨(R u71 Z730 71),Z3652,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1459,Z4089,Z1459,Z1459⟩,(R u57 Z2081 57),Z2753⟩⟩,⟨⟨⟨(R Z188 u84 84),(R u57 Z2925 57),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1032,Z3880,Z1032,Z1032⟩,Z1586,(R Z2328 u125 125)⟩,⟨⟨Z431,(R u64 Z3279 64),Z431,Z431⟩,⟨(R u57 Z1220 57),Z3959,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1748,(R (R u112 Z2485 112) u128 128)⟩,⟨⟨Z618,Z3512,Z618,Z618⟩,⟨Z1376,(R Z4033 u84 84),Z1376,Z1376⟩,(R u70 Z1935 70),(R Z2646 u123 123)⟩,⟨⟨(R u1 Z798 1),Z3708,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1487,Z4109,Z1487,Z1487⟩,(R (R Z2138 u44 44) u58 58),(R u117 Z2787 117)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u57 Z3013 57),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u6 Z1074 6),Z3907,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1627,Z2360⟩,⟨⟨Z471,Z3335,Z471,Z471⟩,⟨(R u121 Z1260 121),Z3979,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1784,(R u121 (R u117 Z2532 117) 121)⟩,⟨⟨(R u6 Z650 6),Z3568,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1392,Z4051,Z1392,Z1392⟩,(R u7 Z1976 7),Z2662⟩,⟨⟨Z847,Z3749,Z847,Z847⟩,⟨Z1513,Z4129,Z1513,Z1513⟩,Z2196,(R Z2830 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u64 Z2867 64),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z903,Z3816,Z903,Z903⟩,⟨Z1545,Z4164,Z1545,Z1545⟩,(R u112 (R u108 Z2262 108) 112)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z3183 u58 58),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u7 Z1124 7),Z3931,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u65 Z1681 65),(R Z2404 u48 48)⟩,⟨⟨Z521,Z3412,Z521,Z521⟩,⟨(R Z1320 u122 122),Z4001,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u108 Z1836 108),Z2586⟩,⟨⟨(R u7 Z701 7),Z3615,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1431,Z4075,Z1431,Z1431⟩,(R u112 Z2045 112),(R Z2698 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z2906 u128 128),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z955,Z3858,Z955,Z955⟩,Z1569,Z2306⟩,⟨⟨Z391,(R (R (R Z3259 u123 123) u125 125) u128 128),Z391,Z391⟩,⟨Z1163,Z3947,Z1163,Z1163⟩,Z1722,Z2425⟩,⟨⟨Z590,Z3470,Z590,Z590⟩,⟨Z1350,Z4019,Z1350,Z1350⟩,(R u117 Z1892 117),Z2619⟩,⟨⟨Z745,Z3658,Z745,Z745⟩,⟨Z1466,Z4093,Z1466,Z1466⟩,(R u121 Z2098 121),Z2768⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R u57 Z2929 57) u58 58),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u117 Z1039 117),Z3891,(R u117 Z1039 117),(R u117 Z1039 117)⟩,(R u64 Z1591 64),Z2336⟩,⟨⟨Z440,Z3318,Z440,Z440⟩,⟨(R u57 Z1229 57),Z3965,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1754,(R u57 Z2497 57)⟩,⟨⟨(R Z627 u69 69),Z3519,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1380,(R Z4037 u84 84),Z1380,Z1380⟩,(R u70 Z1944 70),Z2650⟩,⟨⟨(R u1 Z811 1),Z3715,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1492,Z4113,Z1492,Z1492⟩,(R u108 Z2147 108),Z2792⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u64 Z3057 64),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u70 Z1089 70),Z3911,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1636 u128 128),Z2365⟩,⟨⟨Z477,Z3351,Z477,Z477⟩,⟨Z1271,Z3983,Z1271,Z1271⟩,Z1795,Z2551⟩,⟨⟨(R u70 Z664 70),Z3574,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1402,Z4056,Z1402,Z1402⟩,(R u71 Z1988 71),Z2666⟩,⟨⟨Z856,Z3763,Z856,Z856⟩,⟨Z1518,Z4134,Z1518,Z1518⟩,(R u108 Z2205 108),(R u117 Z2836 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u64 Z2879 64),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z916,Z3824,Z916,Z916⟩,Z1550,(R u112 (R u108 Z2267 108) 112)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R (R Z3207 u122 122) u125 125) u128 128),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u7 Z1130 7),Z3935,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1687,(R u112 Z2411 112)⟩,⟨⟨Z527,Z3425,Z527,Z527⟩,⟨Z1330,Z4007,Z1330,Z1330⟩,Z1848,(R Z2592 u122 122)⟩,⟨⟨(R u71 Z714 71),Z3620,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1448,Z4079,Z1448,Z1448⟩,Z2064,(R u117 Z2736 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z2910 u128 128),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z973,Z3863,Z973,Z973⟩,Z1573,Z2313⟩,⟨⟨(R u65 Z405 65),(R u64 Z3265 64),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1191,Z3951,Z1191,Z1191⟩,Z1733,(R u112 Z2465 112)⟩,⟨⟨(R Z601 u5 5),Z3495,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1359,Z4023,Z1359,Z1359⟩,(R u6 Z1909 6),Z2627⟩,⟨⟨Z771,Z3665,Z771,Z771⟩,⟨(R Z1477 u125 125),Z4099,(R Z1477 u125 125),(R Z1477 u125 125)⟩,(R u121 Z2106 121),(R Z2777 u53 53)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u117 Z1048 117),Z3898,(R u117 Z1048 117),(R u117 Z1048 117)⟩,(R u64 Z1603 64),Z2348⟩,⟨⟨Z450,Z3322,Z450,Z450⟩,⟨(R u57 Z1235 57),Z3971,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1769,(R u121 Z2516 121)⟩,⟨⟨(R Z632 u69 69),Z3545,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨Z1384,(R Z4042 u84 84),Z1384,Z1384⟩,(R u70 Z1951 70),Z2654⟩,⟨⟨(R u65 Z828 65),Z3721,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1500,Z4119,Z1500,Z1500⟩,Z2161,Z2797⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R (R Z3100 u122 122) u123 123) u128 128),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u70 Z1097 70),Z3915,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1640,(R u112 Z2369 112)⟩,⟨⟨Z484,Z3373,Z484,Z484⟩,⟨Z1290,Z3987,Z1290,Z1290⟩,Z1803,(R Z2563 u58 58)⟩,⟨⟨(R u70 Z673 70),Z3579,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1408,Z4061,Z1408,Z1408⟩,(R u71 Z1997 71),Z2676⟩,⟨⟨Z868,Z3778,Z868,Z868⟩,⟨Z1523,Z4139,Z1523,Z1523⟩,(R Z2222 u123 123),Z2840⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u117 Z2846 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z892 u84 84),Z3786,(R Z892 u84 84),(R Z892 u84 84)⟩,⟨Z1533,Z4152,Z1533,Z1533⟩,(R u112 (R u108 Z2255 108) 112)⟩,⟨⟨(R u71 Z303 71),(R u57 Z3118 57),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1105,Z3920,Z1105,Z1105⟩,(R u1 Z1659 1),Z2382⟩,⟨⟨Z503,Z3382,Z503,Z503⟩,⟨(R Z1295 u58 58),Z3992,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1822,Z2570⟩,⟨⟨Z682,Z3598,Z682,Z682⟩,⟨Z1420,Z4066,Z1420,Z1420⟩,(R u71 Z2004 71),Z2685⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2891,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z939,Z3833,Z939,Z939⟩,Z1561,Z2279⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u64 Z3219 64),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1148 71),Z3940,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1701,(R u112 Z2416 112)⟩,⟨⟨(R Z551 u44 44),Z3436,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1342,Z4012,Z1342,Z1342⟩,Z1880,Z2603⟩,⟨⟨(R u71 Z726 71),Z3644,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1455,Z4086,Z1455,Z1455⟩,(R u57 Z2076 57),(R (R u117 Z2750 117) u125 125)⟩⟩,⟨⟨⟨Z162,(R u57 Z2922 57),Z162,Z162⟩,⟨Z1004,Z3874,Z1004,Z1004⟩,Z1581,(R Z2325 u125 125)⟩,⟨⟨Z421,(R u64 Z3273 64),Z421,Z421⟩,⟨(R Z1212 u84 84),Z3956,(R Z1212 u84 84),(R Z1212 u84 84)⟩,Z1744,(R u112 (R u108 Z2474 108) 112)⟩,⟨⟨Z612,Z3508,Z612,Z612⟩,⟨(R Z1373 u123 123),Z4030,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u6 Z1923 6),Z2643⟩,⟨⟨(R u112 Z784 112),Z3691,(R u112 Z784 112),(R u112 Z784 112)⟩,⟨Z1482,Z4104,Z1482,Z1482⟩,Z2122,(R u117 Z2784 117)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u57 Z3010 57),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u6 Z1069 6),Z3904,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1619,(R u112 Z2357 112)⟩,⟨⟨Z466,Z3328,Z466,Z466⟩,⟨(R u121 Z1255 121),Z3976,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1778,(R u121 Z2528 121)⟩,⟨⟨(R u6 Z644 6),Z3563,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1389,Z4048,Z1389,Z1389⟩,(R u7 Z1967 7),Z2659⟩,⟨⟨(R u65 Z837 65),Z3737,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨Z1510,Z4125,Z1510,Z1510⟩,(R Z2193 u44 44),Z2813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2857,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z898,Z3792,Z898,Z898⟩,⟨Z1539,Z4157,Z1539,Z1539⟩,(R u108 Z2259 108)⟩,⟨⟨(R u71 Z311 71),(R u64 Z3173 64),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u7 Z1118 7),Z3926,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u65 Z1675 65),Z2396⟩,⟨⟨Z512,Z3388,Z512,Z512⟩,⟨(R Z1317 u122 122),Z3996,(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z1826,Z2579⟩,⟨⟨(R u7 Z694 7),Z3609,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R Z1426 u84 84),Z4071,(R Z1426 u84 84),(R Z1426 u84 84)⟩,Z2023,(R Z2695 u84 84)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2898,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z948 u84 84),Z3840,(R Z948 u84 84),(R Z948 u84 84)⟩,Z1565,Z2301⟩,⟨⟨(R u1 Z376 1),Z3237,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u71 Z1155 71),Z3944,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1710,Z2421⟩,⟨⟨Z574,Z3443,Z574,Z574⟩,⟨Z1347,Z4016,Z1347,Z1347⟩,(R u117 Z1886 117),Z2615⟩,⟨⟨(R u71 Z732 71),Z3653,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1460,Z4090,Z1460,Z1460⟩,(R u57 Z2083 57),Z2764⟩⟩,⟨⟨⟨(R Z190 u84 84),(R u57 Z2926 57),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u117 Z1034 117),Z3881,(R u117 Z1034 117),(R u117 Z1034 117)⟩,Z1587,Z2329⟩,⟨⟨Z433,(R u64 Z3282 64),Z433,Z433⟩,⟨(R u57 Z1223 57),Z3960,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1749,Z2488⟩,⟨⟨Z619,Z3514,Z619,Z619⟩,⟨Z1377,(R Z4034 u84 84),Z1377,Z1377⟩,(R u70 Z1938 70),Z2647⟩,⟨⟨(R u1 Z800 1),Z3710,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨Z1488,Z4110,Z1488,Z1488⟩,(R (R Z2140 u44 44) u58 58),(R u117 Z2788 117)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u57 Z3014 57),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1076 6),Z3908,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1630,Z2361⟩,⟨⟨Z472,Z3337,Z472,Z472⟩,⟨(R u121 Z1261 121),Z3980,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1786,Z2541⟩,⟨⟨(R u6 Z651 6),Z3569,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1393,Z4052,Z1393,Z1393⟩,(R u7 Z1977 7),Z2663⟩,⟨⟨Z849,Z3754,Z849,Z849⟩,⟨Z1514,Z4130,Z1514,Z1514⟩,(R u108 Z2197 108),(R u117 Z2833 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u64 Z2868 64),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z905,Z3817,Z905,Z905⟩,⟨Z1546,Z4165,Z1546,Z1546⟩,(R u108 Z2263 108)⟩,⟨⟨Z315,Z3204,Z315,Z315⟩,⟨(R u7 Z1126 7),Z3932,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u65 Z1682 65),(R Z2406 u48 48)⟩,⟨⟨Z522,Z3415,Z522,Z522⟩,⟨(R Z1321 u122 122),Z4002,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1837,(R Z2588 u122 122)⟩,⟨⟨(R u7 Z703 7),Z3616,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1434,Z4076,Z1434,Z1434⟩,(R u112 Z2051 112),(R Z2699 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z2907 u128 128),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z959,Z3859,Z959,Z959⟩,Z1570,Z2307⟩,⟨⟨(R u65 Z396 65),(R (R (R Z3260 u123 123) u125 125) u128 128),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1164,Z3948,Z1164,Z1164⟩,Z1725,Z2427⟩,⟨⟨Z592,Z3471,Z592,Z592⟩,⟨Z1353,Z4020,Z1353,Z1353⟩,(R u117 Z1895 117),Z2620⟩,⟨⟨(R Z761 u48 48),Z3660,(R Z761 u48 48),(R Z761 u48 48)⟩,⟨Z1468,Z4095,Z1468,Z1468⟩,(R u121 Z2100 121),Z2770⟩⟩,⟨⟨⟨(R u6 Z258 6),(R u121 Z2942 121),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1041,Z3895,Z1041,Z1041⟩,Z1595,Z2337⟩,⟨⟨Z442,Z3319,Z442,Z442⟩,⟨(R u57 Z1231 57),Z3966,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1760,(R u57 Z2502 57)⟩,⟨⟨(R Z628 u69 69),Z3521,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1381,(R Z4038 u84 84),Z1381,Z1381⟩,(R u70 Z1947 70),Z2651⟩,⟨⟨(R u65 Z821 65),Z3716,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1493,Z4114,Z1493,Z1493⟩,(R u108 Z2154 108),Z2793⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u64 Z3059 64),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u70 Z1091 70),Z3912,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1637 u128 128),(R u112 Z2366 112)⟩,⟨⟨Z478,Z3352,Z478,Z478⟩,⟨Z1272,Z3984,Z1272,Z1272⟩,Z1796,Z2557⟩,⟨⟨(R u70 Z667 70),Z3575,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1404,Z4057,Z1404,Z1404⟩,(R u71 Z1991 71),Z2667⟩,⟨⟨Z858,Z3774,Z858,Z858⟩,⟨Z1519,Z4136,Z1519,Z1519⟩,Z2207,Z2837⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2882,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z919,Z3825,Z919,Z919⟩,Z1552,(R u112 (R u108 Z2268 108) 112)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R Z3208 u125 125) u128 128),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u71 Z1139 71),Z3936,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1693,(R u112 Z2412 112)⟩,⟨⟨Z529,Z3427,Z529,Z529⟩,⟨Z1332,Z4008,Z1332,Z1332⟩,Z1852,(R Z2593 u122 122)⟩,⟨⟨(R u71 Z717 71),Z3629,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1450,Z4080,Z1450,Z1450⟩,(R u57 Z2067 57),(R u117 Z2742 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z2911 u128 128),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z974,Z3864,Z974,Z974⟩,Z1575,Z2315⟩,⟨⟨(R u65 Z408 65),(R u64 Z3266 64),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1193,Z3952,Z1193,Z1193⟩,Z1736,(R u112 (R u108 Z2466 108) 112)⟩,⟨⟨(R Z602 u5 5),Z3498,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1365,Z4025,Z1365,Z1365⟩,(R u6 Z1915 6),Z2630⟩,⟨⟨(R u112 Z772 112),Z3670,(R u112 Z772 112),(R u112 Z772 112)⟩,⟨(R Z1478 u125 125),Z4100,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R u121 Z2107 121),(R u117 Z2780 117)⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u57 Z3000 57),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z1051 u69 69),Z3899,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u64 Z1607 64),(R Z2351 u48 48)⟩,⟨⟨Z453,Z3323,Z453,Z453⟩,⟨(R u121 Z1246 121),Z3972,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1772,(R u121 (R u117 Z2519 117) 121)⟩,⟨⟨Z633,Z3546,Z633,Z633⟩,⟨Z1385,(R Z4044 u84 84),Z1385,Z1385⟩,Z1952,Z2655⟩,⟨⟨(R u65 Z830 65),Z3722,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1502,Z4120,Z1502,Z1502⟩,(R Z2168 u122 122),Z2805⟩⟩,⟨⟨⟨(R u7 Z297 7),(R u57 Z3106 57),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u70 Z1099 70),Z3916,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u1 Z1644 1),(R u112 Z2371 112)⟩,⟨⟨Z490,Z3375,Z490,Z490⟩,⟨(R Z1291 u58 58),Z3988,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1806,(R Z2565 u58 58)⟩,⟨⟨(R u70 Z674 70),Z3589,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1411,Z4062,Z1411,Z1411⟩,(R u71 Z1999 71),Z2678⟩,⟨⟨Z876,Z3780,Z876,Z876⟩,⟨Z1525,Z4147,Z1525,Z1525⟩,(R u112 (R u108 Z2250 108) 112),Z2841⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2466246 ok2466246)
