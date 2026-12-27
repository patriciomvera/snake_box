import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s1866862 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 15033171973) (lf 548883) (lf 548883)) (lf 129205167022243) (lf 99135754527527676485861384) (lf 132506789388489)) (node (node (lf 10403094675) (lf 119858042454056) (lf 10403094675) (lf 10403094675)) (lf 1482805) (lf 53331750395977) (lf 69826438324327)) (node (node (lf 120407194837147) (lf 123158724870216) (lf 120407194837147) (lf 120407194837147)) (lf 1414163272302936090) (lf 136903762026649) (lf 3383707)) (node (lf 15235080355) (lf 864796144299262110) (lf 123710025162959) (lf 3211601))) (node (node (node (lf 565253) (lf 14362402902) (lf 565253) (lf 565253)) (lf 12685025453) (lf 12175328513094859710530) (lf 131407411962059)) (node (node (lf 117108525670547) (lf 125356405981236) (lf 117108525670547) (lf 117108525670547)) (lf 1499191) (lf 1531272257522401300) (lf 16175177937)) (node (node (lf 85837127663781805736280084) (lf 119861129461846) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 35738222026797) (lf 122060556427418) (lf 3408153)) (node (lf 125905692565667) (lf 4765294659) (lf 15101321437) (lf 3440993))) (node (node (node (lf 7379454313395251101828) (lf 14630469649) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 11745452199) (lf 6241755205) (lf 68727060930661)) (node (node (lf 118209782161559) (lf 128655075131446) (lf 118209782161559) (lf 118209782161559)) (lf 35737953558553) (lf 122060287959238) (lf 16711884985)) (node (node (lf 10805829783) (lf 125359358771296) (lf 10805829783) (lf 10805829783)) (lf 103916399665309) (lf 105181121517887267174711324) (lf 3195179)) (node (lf 783718705347707014) (lf 55531042086981) (lf 1603340847951945764) (lf 3441009))) (node (node (node (lf 1695879) (lf 119856968712216) (lf 1695879) (lf 1695879)) (lf 106114751783085) (lf 6375989319) (lf 132507057823917)) (node (node (lf 119307280507029) (lf 12483280954) (lf 119307280507029) (lf 119307280507029)) (lf 136901614297241) (lf 53332287234073) (lf 16712081633)) (node (node (lf 53330676293657) (lf 16912449638) (lf 53330676293657) (lf 53330676293657)) (lf 69823350956091) (lf 9298167940976811344028) (lf 3440961)) (node (lf 8560118005452542083208) (lf 8412670172895966150788) (lf 1044961022799544484) (lf 3441021)))) (node (node (node (node (lf 1335429) (lf 15704342533) (lf 1335429) (lf 1335429)) (lf 3288703019) (lf 128106595147913) (lf 136905372803273)) (node (node (lf 12013756563) (lf 128654135607336) (lf 12013756563) (lf 12013756563)) (lf 1387141674136010772) (lf 101553310987325458780586000) (lf 131957436268718)) (node (node (lf 102815008776339) (lf 131954818023496) (lf 102815008776339) (lf 102815008776339)) (lf 103916399583387) (lf 8265118743802991411352) (lf 3244301)) (node (lf 1351717) (lf 11806208975238779568176) (lf 1008928926708973774) (lf 3424597))) (node (node (node (lf 1613957) (lf 1106022) (lf 1613957) (lf 1613957)) (lf 15906349229) (lf 120410282221763) (lf 1071986469458690218)) (node (node (lf 117110136316053) (lf 136351522422836) (lf 117110136316053) (lf 117110136316053)) (lf 105015642841239) (lf 121510599237781) (lf 1040505)) (node (node (lf 14832345243) (lf 128657222615126) (lf 14832345243) (lf 14832345243)) (lf 68723570860061) (lf 1810525) (lf 3522841)) (node (lf 125906229469349) (lf 15235326147) (lf 15101305041) (lf 3539297))) (node (node (node (lf 9887797121271134814212) (lf 1187942) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 16040452263) (lf 14832738507) (lf 68727060930605)) (node (node (lf 118209782210711) (lf 12214845494) (lf 118209782210711) (lf 118209782210711)) (lf 66524279119897) (lf 122060220711062) (lf 68726792364093)) (node (node (lf 12819095707) (lf 136354475212896) (lf 12819095707) (lf 12819095707)) (lf 106115557138605) (lf 123709890977949) (lf 3211569)) (node (lf 1384489) (lf 117111478853827) (lf 130307766132963) (lf 3539313))) (node (node (node (lf 927837191354318982) (lf 128653061865496) (lf 927837191354318982) (lf 927837191354318982)) (lf 8855301943827497287824) (lf 14966989007) (lf 9298240007368016167084)) (node (node (lf 119307280490633) (lf 119859653066816) (lf 119307280490633) (lf 119307280490633)) (lf 101716973658265) (lf 119311441764553) (lf 138555110064320)) (node (node (lf 123705863938201) (lf 138554169589866) (lf 123705863938201) (lf 123705863938201)) (lf 69823350956063) (lf 53332690034775) (lf 3178821)) (node (lf 58827831894059) (lf 118210990497987) (lf 1908841) (lf 3359103)))) (node (node (node (node (lf 1597575) (lf 1032197) (lf 1597575) (lf 1597575)) (lf 4094009381) (lf 7969930299079227113608) (lf 1117024664621449384)) (node (node (lf 46731190509587) (lf 100067638165556) (lf 46731190509587) (lf 46731190509587)) (lf 103915996995733) (lf 132505178579145) (lf 13577312605488510992464)) (node (node (lf 837756402579759250) (lf 119860995244116) (lf 837756402579759250) (lf 837756402579759250)) (lf 102816351084699) (lf 1558297154291458122) (lf 3162383)) (node (lf 55528357437477) (lf 11806208974138999439392) (lf 1843297) (lf 3359067))) (node (node (node (lf 1237127) (lf 16912539772) (lf 1237127) (lf 1237127)) (lf 4228259887) (lf 129207314768067) (lf 1941613)) (node (node (lf 7822230220957683957892) (lf 105565330604086) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 828762948696850582) (lf 120960776315028) (lf 1040439)) (node (node (lf 12684861589) (lf 14362329174) (lf 12684861589) (lf 12684861589)) (lf 68723839311917) (lf 68725718605909) (lf 3227941)) (node (lf 8412526037914533249156) (lf 1017924579749298371) (lf 15369789635) (lf 3457381))) (node (node (node (lf 918828892453732484) (lf 92369177608216) (lf 918828892453732484) (lf 918828892453732484)) (lf 62125695688745) (lf 15906513101) (lf 132507057873101)) (node (node (lf 7896026205551422750854) (lf 119859250413626) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 101717107974313) (lf 48934106603545) (lf 16980484317)) (node (node (lf 14966841503) (lf 128658162139236) (lf 14966841503) (lf 14966841503)) (lf 139100905971885) (lf 139103053766861) (lf 3473717)) (node (lf 128104447402149) (lf 125908377182403) (lf 130307497681061) (lf 3473785))) (node (node (node (lf 663569) (lf 10201579544) (lf 663569) (lf 663569)) (lf 12148170915) (lf 16040714443) (lf 1957999)) (node (node (lf 7969822190145161560200) (lf 128655746220096) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 136902151184537) (lf 123709622509721) (lf 3162371)) (node (node (lf 1335331) (lf 16107159664) (lf 1335331) (lf 1335331)) (lf 106115691405487) (lf 69825498701911) (lf 3424585)) (node (lf 102816082665643) (lf 963880284776317062) (lf 62129454243913) (lf 12080685108)))) (node (node (node (node (lf 873787397950718084) (lf 12886007872) (lf 873787397950718084) (lf 873787397950718084)) (lf 11611234469) (lf 1663051) (lf 1630363545496281162)) (node (node (lf 83418980732527781374738436) (lf 116560312827956) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 846777897163571348) (lf 8855446076609906933904) (lf 13577312604388730732592)) (node (node (lf 4093878299) (lf 128657088397396) (lf 4093878299) (lf 4093878299)) (lf 846779546229620890) (lf 122610379350171) (lf 3227925)) (node (lf 95119098552483) (lf 12953575601) (lf 12986944728738600517664) (lf 3342685))) (node (node (node (lf 40134926082057) (lf 12080783412) (lf 40134926082057) (lf 40134926082057)) (lf 11879702699) (lf 5436448843) (lf 68726792478821)) (node (node (lf 100615582834835) (lf 119858981978166) (lf 100615582834835) (lf 100615582834835)) (lf 35737953558581) (lf 1761367) (lf 2039929)) (node (node (lf 4228128799) (lf 128657491050586) (lf 4228128799) (lf 4228128799)) (lf 106115557187765) (lf 68725987057741) (lf 3457321)) (node (lf 56628540153895) (lf 55531042021443) (lf 1053967672365564066) (lf 3457387))) (node (node (node (lf 385055) (lf 105563317338136) (lf 385055) (lf 385055)) (lf 62126769446957) (lf 8707854109071898132676) (lf 130307900350637)) (node (node (lf 84628054252200188107210760) (lf 128655343566906) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 106115288719513) (lf 53332287332425) (lf 1720444884026638398)) (node (node (lf 53328528793625) (lf 15301853284) (lf 53328528793625) (lf 53328528793625)) (lf 9298023808193998979228) (lf 139103053717709) (lf 3391803)) (node (lf 128104447385737) (lf 125908377247941) (lf 128108474179749) (lf 3219847))) (node (node (node (lf 1712273) (lf 105564391079976) (lf 1712273) (lf 1712273)) (lf 12282388627) (lf 8781650092566125297862) (lf 62129856897103)) (node (node (lf 50031738724379) (lf 12885934144) (lf 50031738724379) (lf 50031738724379)) (lf 34638710399003) (lf 123709622493385) (lf 3449251)) (node (lf 12013838499) (lf 105015911309487) (lf 69825364451359) (lf 3162443)) (node (lf 129205167038635) (lf 48933703852101) (lf 62129454227497) (lf 13422862408))))) (node (node (node (node (node (lf 548899) (lf 15033475168) (lf 548899) (lf 548899)) (lf 837765199746654370) (lf 128106595147973) (lf 136904835899593)) (node (node (lf 12013707411) (lf 123156577386536) (lf 12013707411) (lf 12013707411)) (lf 1387141674337476644) (lf 62127843418185) (lf 132507192090831)) (node (node (lf 102814874558611) (lf 125357748158536) (lf 102814874558611) (lf 102814874558611)) (lf 105016045559963) (lf 136904298930377) (lf 3227913)) (node (lf 12013887651) (lf 864796144030826654) (lf 123710025162911) (lf 3342673))) (node (node (node (lf 1122437) (lf 14630469639) (lf 1122437) (lf 1122437)) (lf 15906250925) (lf 113813212455107) (lf 131407411962027)) (node (node (lf 117110136283283) (lf 12080431156) (lf 117110136283283) (lf 117110136283283)) (lf 101717107957911) (lf 1531274456545656852) (lf 16175145137)) (node (node (lf 10805813403) (lf 123159664394326) (lf 10805813403) (lf 10805813403)) (lf 68723839311931) (lf 999920078253801626) (lf 3424537)) (node (lf 125906229436579) (lf 5033730115) (lf 15101321433) (lf 3473761))) (node (node (node (lf 237585) (lf 15033171985) (lf 237585) (lf 237585)) (lf 12819226795) (lf 7315628109) (lf 62129722662989)) (node (node (lf 100615985488019) (lf 131953610063926) (lf 100615985488019) (lf 100615985488019)) (lf 35737953542185) (lf 122060287959190) (lf 136904835801273)) (node (node (lf 12819112095) (lf 15033221216) (lf 12819112095) (lf 12819112095)) (lf 139100906021045) (lf 123709890978005) (lf 3309867)) (node (lf 819747502366670982) (lf 97926090784102505085681668) (lf 1603338648727093284) (lf 3457393))) (node (node (node (lf 1433759) (lf 123155503644696) (lf 1433759) (lf 1433759)) (lf 106114751783081) (lf 7449862223) (lf 139104127590605)) (node (node (lf 101715094462601) (lf 109964048269376) (lf 101715094462601) (lf 101715094462601)) (lf 106115288703145) (lf 66526963769369) (lf 16712081601)) (node (node (lf 87046200935750735069642768) (lf 1032294) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 35738356211759) (lf 9298167940976811278492) (lf 3473729)) (node (lf 8560118009301034123400) (lf 8412670172896167501956) (lf 1062975421309026468) (lf 3473789)))) (node (node (node (node (lf 1597573) (lf 16107217008) (lf 1597573) (lf 1597573)) (lf 3020251173) (lf 128107132035269) (lf 136905372803241)) (node (node (lf 801725406134829203) (lf 131952670539816) (lf 801725406134829203) (lf 801725406134829203)) (lf 11363464596172608667668) (lf 132505178595533) (lf 131957436039342)) (node (node (lf 120407194820755) (lf 138551887888456) (lf 120407194820755) (lf 120407194820755)) (lf 105015911276715) (lf 9150593986187708924056) (lf 3260685)) (node (lf 29139809902627) (lf 11806208975238779568160) (lf 1008928926708973726) (lf 3473749))) (node (node (node (lf 73735) (lf 15704342535) (lf 73735) (lf 73735)) (lf 8707709976289488486564) (lf 129207314784459) (lf 1071986469458493610)) (node (node (lf 117110136348821) (lf 138550545711156) (lf 117110136348821) (lf 117110136348821)) (lf 100617327796375) (lf 119311307415701) (lf 991335)) (node (node (lf 10805813397) (lf 131955757547606) (lf 10805813397) (lf 10805813397)) (lf 35738221977645) (lf 53332555817045) (lf 3162395)) (node (lf 125906229502117) (lf 13624729795) (lf 15101304993) (lf 3375461))) (node (node (node (lf 1417373) (lf 15704342545) (lf 1417373) (lf 1417373)) (lf 16040583343) (lf 15906480331) (lf 68726792429645)) (node (node (lf 6715326495144419672198) (lf 105565599039546) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 35737953443865) (lf 1777753) (lf 208915598770268)) (node (node (lf 14966579355) (lf 138553498501216) (lf 14966579355) (lf 14966579355)) (lf 106115557138589) (lf 121510733455565) (lf 3375413)) (node (lf 89464347826477860678582308) (lf 125907571876035) (lf 128108474425541) (lf 3252619))) (node (node (node (lf 139273) (lf 131951596797976) (lf 139273) (lf 139273)) (lf 8855301943827363070096) (lf 16040730831) (lf 8855504637150434525356)) (node (node (lf 7969714099905612644488) (lf 123158187999296) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 136901614280873) (lf 136903762043093) (lf 138555109933248)) (node (node (lf 7084274890716363292816) (lf 15704506474) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 69823216705583) (lf 53332690034767) (lf 3227973)) (node (lf 58827831861283) (lf 118211393167559) (lf 62129454243941) (lf 3383707)))) (node (node (node (node (lf 1335443) (lf 1089662) (lf 1335443) (lf 1335443)) (lf 7315365933) (lf 8560262138234951729288) (lf 1080992018976014504)) (node (node (lf 46731190542357) (lf 102266661453876) (lf 46731190542357) (lf 46731190542357)) (lf 103916265447573) (lf 132506252353737) (lf 13577312605488510992432)) (node (node (lf 981871590655615122) (lf 123159530176596) (lf 981871590655615122) (lf 981871590655615122)) (lf 855787295844221098) (lf 1558297154291458074) (lf 3211535)) (node (lf 55528894308389) (lf 12953575613) (lf 53332689952801) (lf 3391835))) (node (node (node (lf 1368199) (lf 1032199) (lf 1368199) (lf 1368199)) (lf 7449485359) (lf 981897982156300482) (lf 62129722712165)) (node (node (lf 7822230220957885309060) (lf 109963377180726) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 855785096552431766) (lf 118761551593620) (lf 843863)) (node (node (lf 14832345237) (lf 123159932829786) (lf 14832345237) (lf 14832345237)) (lf 68723839311901) (lf 53332555767885) (lf 3309861)) (node (lf 8412526040113556504708) (lf 1613893) (lf 15369789603) (lf 3539301))) (node (node (node (lf 253969) (lf 98966247473176) (lf 253969) (lf 253969)) (lf 62126769446959) (lf 14832738501) (lf 132507057873069)) (node (node (lf 1253401) (lf 123157785346106) (lf 1253401) (lf 1253401)) (lf 101717107974297) (lf 53332287348809) (lf 16980484285)) (node (node (lf 8191210140627843104918) (lf 131956697071716) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139100905971869) (lf 139103053766813) (lf 3506485)) (node (lf 128104447402121) (lf 117111747322053) (lf 125909316706469) (lf 3506553))) (node (node (node (lf 1187977) (lf 98967321215016) (lf 1187977) (lf 1187977)) (lf 12148170899) (lf 14966972615) (lf 62129856929895)) (node (node (lf 1269787) (lf 131954281152576) (lf 1269787) (lf 1269787)) (lf 136901614182553) (lf 136903762043081) (lf 3195139)) (node (node (lf 2885984291) (lf 138555109113976) (lf 2885984291) (lf 2885984291)) (lf 106115691405471) (lf 69825498701855) (lf 3457353)) (node (lf 129204361732267) (lf 963883583378350214) (lf 62129454243881) (lf 12214902838)))) (node (node (node (node (lf 73733) (lf 13422362631) (lf 73733) (lf 73733)) (lf 12684992683) (lf 58829979623499) (lf 1630363545496281130)) (node (node (lf 99516071190675) (lf 117659824472116) (lf 99516071190675) (lf 99516071190675)) (lf 828761849185206420) (lf 1744981) (lf 16175194345)) (node (node (lf 6241361947) (lf 131955623329876) (lf 6241361947) (lf 6241361947)) (lf 855786745484361882) (lf 121510733373595) (lf 3211543)) (node (lf 99517145063587) (lf 12953575585) (lf 12986944728738600452128) (lf 3318163))) (node (node (node (lf 79790579942186610048679940) (lf 12215001142) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 11879702695) (lf 5167996997) (lf 59930565189709)) (node (node (lf 118207768879251) (lf 123157516910646) (lf 118207768879251) (lf 118207768879251)) (lf 31339772813353) (lf 122610110881943) (lf 1693419987324829752)) (node (node (lf 6375612447) (lf 131956025983066) (lf 6375612447) (lf 6375612447)) (lf 106115557187757) (lf 68725987057693) (lf 3506473)) (node (lf 100616656707747) (lf 46734412161093) (lf 1876069) (lf 3285391))) (node (node (node (lf 9961593105864873607174) (lf 109961363914776) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 62126769446953) (lf 5436465227) (lf 139104127639757)) (node (node (lf 84628054252200188107194376) (lf 131953878499386) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 136902151184567) (lf 53332287332377) (lf 16980582641)) (node (node (lf 35736342732825) (lf 15704342630) (lf 35736342732825) (lf 35736342732825)) (lf 1564735) (lf 139103053717661) (lf 3350935)) (node (lf 101716705222793) (lf 7822338331541218279556) (lf 130307497435301) (lf 3375485))) (node (node (node (lf 1543675923) (lf 109962437656616) (lf 1543675923) (lf 1543675923)) (lf 12550824099) (lf 1712209) (lf 62129856897071)) (node (node (lf 50031738707987) (lf 116561655005256) (lf 50031738707987) (lf 50031738707987)) (lf 1414164371881812010) (lf 136904298930389) (lf 3482023)) (node (lf 15235063971) (lf 105015911309471) (lf 123710025195735) (lf 3195211)) (node (lf 102816082649251) (lf 99135754527527676485877828) (lf 57731139051561) (lf 14228168788))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 835589) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1053937981860438178) (lf 110514274869385) (lf 136904835899561)) (node (node (lf 10403111059) (lf 125355600674856) (lf 10403111059) (lf 10403111059)) (lf 1387141674337476628) (lf 62128917192781) (lf 132507192090799)) (node (node (lf 120407060603027) (lf 13422608456) (lf 120407060603027) (lf 120407060603027)) (lf 103916399648939) (lf 136904298930329) (lf 3178765)) (node (lf 15235113123) (lf 860289795624386718) (lf 122610245099727) (lf 3375445))) (node (node (node (lf 1220741) (lf 15033491552) (lf 1220741) (lf 1220741)) (lf 12684992677) (lf 120410416455883) (lf 129207851638955)) (node (node (lf 99516339658901) (lf 128654940913716) (lf 99516339658901) (lf 99516339658901)) (lf 105015777091735) (lf 12544200349672429617172) (lf 1859763)) (node (node (lf 10537361557) (lf 125358687682646) (lf 10537361557) (lf 10537361557)) (lf 68723570860085) (lf 120960977551514) (lf 3473689)) (node (lf 99517413531813) (lf 13356277955) (lf 15101321377) (lf 3490145))) (node (node (node (lf 368657) (lf 15033573472) (lf 368657) (lf 368657)) (lf 16040452267) (lf 14027432139) (lf 62129722662957)) (node (node (lf 118208171532435) (lf 136351656640566) (lf 118208171532435) (lf 118208171532435)) (lf 35737953542169) (lf 118761685827734) (lf 136904768684216)) (node (node (lf 14966595743) (lf 128657893703776) (lf 14966595743) (lf 14966595743)) (lf 139100906021037) (lf 123709890977997) (lf 3457325)) (node (lf 819750800968704134) (lf 97926681079912863791333380) (lf 1603340847750348836) (lf 3482023))) (node (node (node (lf 1695903) (lf 125354526933016) (lf 1695903) (lf 1695903)) (lf 106114751766697) (lf 14027448523) (lf 139104127590573)) (node (node (lf 119309428007063) (lf 116561118134336) (lf 119309428007063) (lf 119309428007063)) (lf 106115288703129) (lf 66526426767385) (lf 16711950529)) (node (node (lf 123705863954585) (lf 131957099724906) (lf 123705863954585) (lf 123705863954585)) (lf 69823350956087) (lf 9298167940976408625308) (lf 3522881)) (node (lf 8560118009301034107016) (lf 1630279) (lf 1062977070777794724) (lf 3506557)))) (node (node (node (node (lf 1204359) (lf 16644087928) (lf 1204359) (lf 1204359)) (lf 7315234859) (lf 128107668906181) (lf 136904835670185)) (node (node (lf 1220629) (lf 138549740404776) (lf 1220629) (lf 1220629)) (lf 101716973740197) (lf 123709085573321) (lf 1974385)) (node (node (lf 120409073901723) (lf 13422805064) (lf 120409073901723) (lf 120409073901723)) (lf 105015911276699) (lf 1794139) (lf 3293453)) (node (lf 55528088969251) (lf 11806208975238779502624) (lf 1008928926708908190) (lf 3490133))) (node (node (node (lf 188423) (lf 16107233392) (lf 188423) (lf 188423)) (lf 1433647) (lf 120410416439491) (lf 1062978719843958954)) (node (node (lf 6641530511650192507012) (lf 12080627764) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 855785096552530086) (lf 121510330671253) (lf 1040487)) (node (node (lf 12684894365) (lf 136353804124246) (lf 12684894365) (lf 12684894365)) (lf 35738221977629) (lf 68725987057755) (lf 3490077)) (node (lf 6641602578041397330052) (lf 15235342531) (lf 8302034753247350751392) (lf 3391845))) (node (node (node (lf 1679517) (lf 1032209) (lf 1679517) (lf 1679517)) (lf 8781505959783715651750) (lf 14027432133) (lf 68726792429613)) (node (node (lf 7895918115861830975622) (lf 109963645616186) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 66524816023577) (lf 53332287348821) (lf 208915598770236)) (node (node (lf 12819095703) (lf 15033417824) (lf 12819095703) (lf 12819095703)) (lf 139101174472877) (lf 139103053766869) (lf 3391797)) (node (lf 89464347826477860678582280) (lf 117111747289283) (lf 128108474425509) (lf 3424633))) (node (node (node (lf 270353) (lf 136349643374616) (lf 270353) (lf 270353)) (lf 12282405043) (lf 13893198023) (lf 9298240007368015970476)) (node (node (lf 7969822186296669536392) (lf 125357211287616) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 136901614280857) (lf 119311441764505) (lf 138554573062336)) (node (node (lf 8264866511433774596240) (lf 136355548954736) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 69823216705567) (lf 69825498701915) (lf 3342661)) (node (lf 10994520702001000833058) (lf 118211393151171) (lf 57731273498697) (lf 3408255)))) (node (node (node (node (lf 1597587) (lf 12080701492) (lf 1597587) (lf 1597587)) (lf 90673421238059478307651620) (lf 8560262142083443769480) (lf 1117024664621220008)) (node (node (lf 46732801155093) (lf 105565196386356) (lf 46732801155093) (lf 46732801155093)) (lf 103915996881045) (lf 8855378520966094717072) (lf 13577312605488510795824)) (node (node (lf 981886983818403986) (lf 125358553464916) (lf 981886983818403986) (lf 981886983818403986)) (lf 855787295844221082) (lf 12765570287955624935450) (lf 3244303)) (node (lf 55528894341157) (lf 106115691389105) (lf 53332555735073) (lf 3440987))) (node (node (node (lf 1630343) (lf 1106046) (lf 1630343) (lf 1630343)) (lf 4228243499) (lf 1053955576194228418) (lf 68727060930667)) (node (node (lf 1237015) (lf 116560447045686) (lf 1237015) (lf 1237015)) (lf 855784546461073558) (lf 120960574849172) (lf 843831)) (node (node (lf 14832607389) (lf 125358956118106) (lf 14832607389) (lf 14832607389)) (lf 68723570810925) (lf 68725987057749) (lf 3408169)) (node (lf 8412526040113757855876) (lf 55530236715075) (lf 15772442819) (lf 3359083))) (node (node (node (lf 385041) (lf 100065759117336) (lf 385041) (lf 385041)) (lf 35737416605737) (lf 15906480325) (lf 139104127639781)) (node (node (lf 84628054252200188107210772) (lf 125356808634426) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 136901614297269) (lf 53332287348761) (lf 16980353213)) (node (node (lf 1318945) (lf 136354743648356) (lf 1318945) (lf 1318945)) (lf 7084401006900703232156) (lf 123709890928845) (lf 3522869)) (node (lf 101716168319113) (lf 125907840344261) (lf 130307766132933) (lf 3539321))) (node (node (node (lf 1319057) (lf 100066832859176) (lf 1319057) (lf 1319057)) (lf 12550856883) (lf 16040714439) (lf 69826572574827)) (node (node (lf 32437673631771) (lf 136352327729216) (lf 32437673631771) (lf 32437673631771)) (lf 7084382990303170461848) (lf 119311441666201) (lf 3219847)) (node (node (lf 11208532131) (lf 16644030584) (lf 11208532131) (lf 11208532131)) (lf 106115691372719) (lf 69825364451415) (lf 3490121)) (node (lf 102815948431523) (lf 963883583311200390) (lf 57731273269289) (lf 12885991488)))) (node (node (node (node (lf 172037) (lf 13422878792) (lf 172037) (lf 172037)) (lf 15906218155) (lf 58829979607107) (lf 130307900334251)) (node (node (lf 117108257235091) (lf 119858847760436) (lf 117108257235091) (lf 117108257235091)) (lf 846776247694688404) (lf 1531274456747122756) (lf 16175194289)) (node (node (lf 4093911069) (lf 138552693194836) (lf 4093911069) (lf 4093911069)) (lf 1548349) (lf 122610245001371) (lf 3277079)) (node (lf 125905424130211) (lf 12953559217) (lf 12986944728738332016672) (lf 3375457))) (node (node (node (lf 6198790635083801870468) (lf 13422362641) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 12819243183) (lf 5436448837) (lf 59930565189677)) (node (node (lf 100615985504407) (lf 125356540198966) (lf 100615985504407) (lf 100615985504407)) (lf 31339772813337) (lf 119311441649815) (lf 16712016089)) (node (node (lf 6375596055) (lf 138553095848026) (lf 6375596055) (lf 6375596055)) (lf 106115557187741) (lf 68725718556749) (lf 3522857)) (node (lf 100617059377319) (lf 55530505183301) (lf 59930162274341) (lf 3375473))) (node (node (node (lf 1302663) (lf 116558433779736) (lf 1302663) (lf 1302663)) (lf 91880723694654925561987088) (lf 7449747535) (lf 139104127639725)) (node (node (lf 84122774184073) (lf 136351925076026) (lf 84122774184073) (lf 84122774184073)) (lf 101717107875993) (lf 66526426865737) (lf 16980582625)) (node (node (lf 53328528777241) (lf 16107044966) (lf 53328528777241) (lf 53328528777241)) (lf 35738356244535) (lf 9298167940976811344076) (lf 3375425)) (node (lf 128105521225897) (lf 8412634141899923931268) (lf 1062977070778040516) (lf 3391869))) (node (node (node (lf 1812111379) (lf 116559507521576) (lf 1812111379) (lf 1812111379)) (lf 12550824083) (lf 62127843434569) (lf 69826572574799)) (node (node (lf 10404224882845128286226) (lf 117661166649416) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1414164371881811994) (lf 136903762026697) (lf 3514795)) (node (lf 11476983971) (lf 864796144299327662) (lf 123710025195727) (lf 3342667)) (node (lf 129204361715875) (lf 99135754527523827993837576) (lf 62129453998121) (lf 14362386518))))) (node (node (node (node (node (lf 1204357) (lf 1089638) (lf 1204357) (lf 1204357)) (lf 1053944579064430763) (lf 128107668906183) (lf 128108474212521)) (node (node (lf 12013723795) (lf 11275124776) (lf 12013723795) (lf 12013723795)) (lf 1387139475112755220) (lf 62128917192777) (lf 131957436268750)) (node (node (lf 120409073885339) (lf 128656283091016) (lf 120409073885339) (lf 120409073885339)) (lf 103916399648923) (lf 136903761928345) (lf 3195149)) (node (lf 8338730055520019054755) (lf 1581121) (lf 122610245099679) (lf 3391829))) (node (node (node (lf 1351813) (lf 835591) (lf 1351813) (lf 1351813)) (lf 15906218149) (lf 129206509478091) (lf 1071986469458690250)) (node (node (lf 117108525703317) (lf 131953475846196) (lf 117108525703317) (lf 117108525703317)) (lf 101717107859607) (lf 121510599237829) (lf 1851570)) (node (node (lf 12684861595) (lf 14362132566) (lf 12684861595) (lf 12684861595)) (lf 68723570860077) (lf 122060489179290) (lf 3490073)) (node (lf 125905692598437) (lf 13624713411) (lf 15101305049) (lf 3514795))) (node (node (node (lf 630801) (lf 835601) (lf 630801) (lf 630801)) (lf 12819226791) (lf 13758980293) (lf 68727060930637)) (node (node (lf 118209782145171) (lf 138550679928886) (lf 118209782145171) (lf 118209782145171)) (lf 31339638497305) (lf 999917878962077846) (lf 2072701)) (node (node (lf 10671579287) (lf 131956428636256) (lf 10671579287) (lf 10671579287)) (lf 139100906021021) (lf 139103322218715) (lf 3178801)) (node (lf 819750800901554310) (lf 97926681115943859833552900) (lf 13134568226422339960868) (lf 3506545))) (node (node (node (lf 1695919) (lf 10201382936) (lf 1695919) (lf 1695919)) (lf 8855301943827497320592) (lf 14027448519) (lf 9298240007368016167116)) (node (node (lf 101715094446217) (lf 117660629778496) (lf 101715094446217) (lf 101715094446217)) (lf 136902151184565) (lf 123709622509781) (lf 138555110064352)) (node (node (lf 106113677893785) (lf 136355146301546) (lf 106113677893785) (lf 106113677893785)) (lf 69823350956079) (lf 1826911) (lf 3547567)) (node (lf 58827831877675) (lf 56629748359235) (lf 61029808136231) (lf 3539325)))) (node (node (node (node (lf 1335431) (lf 16912523388) (lf 1335431) (lf 1335431)) (lf 3288703013) (lf 128106595131529) (lf 1117024664621449416)) (node (node (lf 29138736029715) (lf 11275321384) (lf 29138736029715) (lf 29138736029715)) (lf 101716973740181) (lf 132505178595529) (lf 62129856946257)) (node (node (lf 120409073868947) (lf 117661971955796) (lf 120409073868947) (lf 120409073868947)) (lf 105015911211163) (lf 52233044189211) (lf 3326221)) (node (lf 29140078370853) (lf 11806208975238511067168) (lf 1008928926440472734) (lf 3539285))) (node (node (node (lf 1122439) (lf 16644104312) (lf 1122439) (lf 1122439)) (lf 3288719403) (lf 129207314800843) (lf 1071985919098699946)) (node (node (lf 7822122132367603810436) (lf 102266795671606) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 855785096552530070) (lf 120960776315076) (lf 1040471)) (node (node (lf 14832378013) (lf 138552827412566) (lf 14832378013) (lf 14832378013)) (lf 68723839311925) (lf 53332555816989) (lf 3277089)) (node (lf 8412490009117514285188) (lf 15235375299) (lf 15772459235) (lf 3424613))) (node (node (node (lf 1679533) (lf 1187966) (lf 1679533) (lf 1679533)) (lf 1450033) (lf 14832771277) (lf 132507057873125)) (node (node (lf 7896026205551489900678) (lf 116560715481146) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 106115288719541) (lf 48934106603593) (lf 208915598639164)) (node (node (lf 14966579351) (lf 15301656676) (lf 14966579351) (lf 14966579351)) (lf 139101174472861) (lf 121510733455517) (lf 3424565)) (node (lf 89464347826477860678565896) (lf 125907840311491) (lf 130307497681093) (lf 3449251))) (node (node (node (lf 401425) (lf 138548666662936) (lf 401425) (lf 401425)) (lf 12550840499) (lf 14966972619) (lf 9298240007367613317292)) (node (node (lf 7969822190145161576584) (lf 12885737536) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 136902151184553) (lf 136904298930391) (lf 136355549806784)) (node (node (lf 8265006124671624773776) (lf 138554572243056) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 106115691405495) (lf 53332690034719) (lf 3408201)) (node (lf 10994736874783114616866) (lf 927851487757353094) (lf 57731273498665) (lf 3539327)))) (node (node (node (node (lf 1597603) (lf 12214919222) (lf 1597603) (lf 1597603)) (lf 11879686315) (lf 8560262142083443753096) (lf 1925227)) (node (node (lf 46732801187861) (lf 109963242962996) (lf 46732801187861) (lf 46732801187861)) (lf 846777897163571364) (lf 8855446076609906966672) (lf 13577312605488242360368)) (node (node (lf 1286173) (lf 14227914836) (lf 1286173) (lf 1286173)) (lf 855787295844155546) (lf 122610379350219) (lf 3260687)) (node (lf 88255274378863047984037892) (lf 106115691323553) (lf 12986944728738600517712) (lf 3277149))) (node (node (node (lf 1122313) (lf 12080021521) (lf 1122313) (lf 1122313)) (lf 4228243495) (lf 1679437) (lf 62129722712141)) (node (node (lf 84023517546408279781031942) (lf 117659958689846) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1515577) (lf 990910679573102740) (lf 712759)) (node (node (lf 1302559) (lf 14630568026) (lf 1302559) (lf 1302559)) (lf 68723570810909) (lf 53332555767837) (lf 3424553)) (node (lf 1368103) (lf 46734412128323) (lf 15772442787) (lf 3391851))) (node (node (node (lf 647185) (lf 102264782405656) (lf 647185) (lf 647185)) (lf 62125695672361) (lf 15906611405) (lf 130307900350669)) (node (node (lf 84628054252196339615170568) (lf 12483084346) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 106115288719529) (lf 48934106505241) (lf 139104060407996)) (node (node (lf 35736342749213) (lf 138553766936676) (lf 35736342749213) (lf 35736342749213)) (lf 9298023808194401632412) (lf 123709890928797) (lf 3359035)) (node (lf 128105521160357) (lf 125908377215173) (lf 130307766132901) (lf 3187075))) (node (node (node (lf 1450129) (lf 102265856147496) (lf 1450129) (lf 1450129)) (lf 12282388643) (lf 16040845519) (lf 69826572574823)) (node (node (lf 50029859676187) (lf 138551351017536) (lf 50029859676187) (lf 50029859676187)) (lf 1531963) (lf 136903762043033) (lf 3227907)) (node (node (lf 11476967587) (lf 16912466044) (lf 11476967587) (lf 11476967587)) (lf 106115691372703) (lf 69825364451407) (lf 3539273)) (node (lf 129204227498147) (lf 1646665) (lf 62129454227529) (lf 13422362629)))) (node (node (node (node (lf 303109) (lf 14228185172) (lf 303109) (lf 303109)) (lf 11879686309) (lf 12175256455500821782594) (lf 130307900137643)) (node (node (lf 99516339626131) (lf 123157382692916) (lf 99516339626131) (lf 99516339626131)) (lf 846777897163456660) (lf 1531274456747122708) (lf 16175177961)) (node (node (lf 6241361941) (lf 14228111444) (lf 6241361941) (lf 6241361941)) (lf 35738222026805) (lf 122060556427466) (lf 3375385)) (node (lf 99517413499043) (lf 7121298999747529801888) (lf 12986944727638820388896) (lf 3408225))) (node (node (node (lf 7379382255801213173892) (lf 14227767313) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 16040468655) (lf 6241787981) (lf 68726792478765)) (node (node (lf 118208171548823) (lf 12214648886) (lf 118208171548823) (lf 118208171548823)) (lf 35737953558569) (lf 122609976533143) (lf 16712016057)) (node (node (lf 10805829787) (lf 14630764634) (lf 10805829787) (lf 10805829787)) (lf 103916399665325) (lf 105180088500219139439820828) (lf 3162411)) (node (lf 100617059360931) (lf 55531042054213) (lf 1603340847951945796) (lf 3408241))) (node (node (node (lf 1433735) (lf 117657945423896) (lf 1433735) (lf 1433735)) (lf 97318524526761) (lf 5302214727) (lf 132507057823949)) (node (node (lf 101715094462613) (lf 138550948364346) (lf 101715094462613) (lf 101715094462613)) (lf 136901614297257) (lf 48933972287513) (lf 16980582593)) (node (node (lf 53330676293661) (lf 16643981414) (lf 53330676293661) (lf 53330676293661)) (lf 35738356244511) (lf 8265136760400524181660) (lf 3408193)) (node (lf 6789194545579406164104) (lf 8412670170696942895236) (lf 1062977070778040484) (lf 3416479))) (node (node (node (lf 10134659219) (lf 117659019165736) (lf 10134659219) (lf 10134659219)) (lf 6863008549520194945170) (lf 62128917192783) (lf 69826572574767)) (node (node (lf 10404368998033204142098) (lf 119860189937736) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11584834534455803985946) (lf 119311307448473) (lf 3547567)) (node (lf 12013854883) (lf 864796144299327646) (lf 123710025195679) (lf 3178833)) (node (lf 129205167055019) (lf 99135754527527676485877768) (lf 136905372803301) (lf 14630469637))))))
set_option maxRecDepth 524288 in
private def p1866862 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2b52557c447155d28be0148a2e960f18143624b05842e099a581c161058a0e2a580c1350aca2bfe027835895fb10bc28f47cf885e18b23dcc7c50f71187e30f85248e9f1f3c3a747b78fbe1eda57dc3d50bc92be635888b495ef195c31384470bb92bd60a583148ca71944329805095e707e418947118e22016a578c21d04091e6e0aa859e87430ffc20083a1078d0cde29d83370d9d1c36024879b0e192bbe31a86cc95db14b44884aeb849e0792574ca1d0d211bce37980048e9314b454546f584ba012437a8748941b2834189476b8f961daa573c1ff06252b96046828495c705dc0d9417f82fe05f41894ae18a5a1b2a56fc21906252b76100831295b70fa42624ad98352284a56bc3e909812b5609f812302d92b4e3568916959f2b3c48b4ad18dca244a567c6ad123d263e34986cd0cd3276c3df466186360c4c093898e8cbf198432f46678cce013c3344acd8bf22962565cacb0d621adc4984acb916e1abc4644ac992c62b1e3578926958b0134025866a86ff05340a889b486fb0dfc031837c823b1f843d0853b0d9e04742cc41d78ab6156402841d583ae075420b4ac3809a013c1aa4ac18812131255fc15107012af624386730be218d43484abb85360a5c09880ae936326c401485e093fb00cc4fe4ab989b2295a55bc5ff0bc92ad627584b09567064c4e1884e9563053426447118fae1c424e1c9c305052abe1d38434939b12744e685c2955b18e43654aab84b61a62554c5eb0b7d2a9e32083bf154b1b2c500849c8f131f3c3c447dd8d221f743df4aa384ea1a9a550c5f70d9626042e047af8f9e1eba391c7cf0e452a7e3128526953b17fc36247718f9e1dc254dc5af0bb91d9600a80850ec92a6635c86e6952f189418d4a9581120442549c26d0d4d2a463208a3e8fbb1f7c3ee4a8f8f861d8a52fc4d314bd1aee1ad82ac89cb139435d47dd8fba1b2a3e1c7c50f852a3613786a6939309cc353478d8f1a272414247158e2a016a3e6c1610b321f3435d47a58f4e1e92545c6350d952a2631985c0931b10c44c683110a4d2a1e32085be950b06242e04a83864a1b3a540c7e70eaa0a0a53fc68b0c4d29f6137831494f702a40784a798b321b3c53bc9db0f3d29d617080ee94e703cc2894a7181460a72537c0c1144529b652e86a6909f064c2e04849909e1ab44244a6b8c6216fa534c4f30d89299e26d8a6582c21662531c095050d298626c8a5f890e165a52ec013002a16e24fcc79f0b311f364fc87cc839b096c0e64a5b85da03c252cc25b0d25295e1df849c94ab05ec3534a5385be0ac23b2c4350a4d1bfe37f8764930326043d74a5185aa09b414b4a4f890e1a42526c4870d31292e29a86ca949314a41d984b4948f18e4366463b8c760f042df46f38fb21bca389c71300b50846108820f0721291618f838a948714ac24e47058e0a012237cc6cf0fc21be43a782849483025424f4a3f877e16fa51ec32f0509273e04a89cf0b7d28ee19786ce94730254142441d877e16fc4e6849c83d7079c0f585130a2203e407d841d08361bc251bc193146228d64e185c094670d8436c4a31812a064c16382868ef31f5c3bc4a2f874e111c1f0434f810e032a1a6c34f069928b622983da9457114c1f04991932228ac43d85f9120528ae2fe85f7110928a648685fb12b126464c88952944f0b1c01c80da944b24c4275891e932324242fd888a8f63154c4c8474d8f621d32511c4ed098928861e585e0943f06ec15847738f8a1dca50ec6310bb9286e2d280ee943313dc36247b18fbe1cd237dc7b10df61d441434a1784b6073a50ac5af0d4d098e131839e942709bc19c829694230c9417e4a0f890e1672506c6a50c5127ee4fd84a48f0f1e1c3ef879e94170e941f74a0985aa1b1232fc65f00a11cf637f873c8e6f1f3c39b4a0782a2091c1c049b9939e26e2502c3d70bb9280e4c0874e940326043c449eb86de27aa4ffc7e90f3927f6123806893f71e242cf89f98df21e824fbc75f13eb1f7c3a649f38af6130a3d6c7df0f591c9e3d387268e571f5c39549f18c1a27124f7c6410bd617024f6c343062927ae13a82ae93d30a542f149e787b201424f2c26d05aa0aba4f1c3230d9d1ce637d873893c31614217852693bf199402849dd85ae0aca4edc7df0fb9276627586c493af09b416782ae93ab10c429349d38a8614823aac6ff0ea90d361a6805093a309b416882b08dfb1bf43c649cf894227363d887c50f15272e143878d13931e9c3a949c78fbe1e1a4e2c2eb0d89270e4ca87508fd31fac3f449c18d4a0a5a3abc52d0d9d1c0638087568eeb1bf43ba49bf89d213124dec26d05aa0ac24ddc325050526e61df85c2936f0d2402849b589d6130a0f6c22f03d926ce3bc87d70ed126c62f085df08aa0f6a4d4c475135126be100862e935b18cc30d49ab8c7218623dac7eb0f6926a61258068934f19cc4a149a5889614924d1c3070a4126860f88316933f16cc353499d812a227a4cdc08d093d266609a8314932f043c29049958df61ec24c9c5e30bba18140d649918aa201424c7c6290c5e08a422580508e271c4c383c0490deb1bd4383498d8b6a10c431646f1800a012437887d70e09262e32e865b00a1262613783390629261e3208985865e1b324c1c71300b5260637c87e092ff0ea41d3862692fb0304262497b83360a6a4bcc0a90965) (q (ReplayFast.packedGroup 6 0x2e5e27e87968e071c0c3844b9589d212ba397c54d0961058e39781628faf141c3eb4b938bbe178c30183da9723280c5414b8f858e28e25c6c4cb0d892e2e12b86490d252e262f486c4970f2a0c53b8596962301c45884b59858a2d625c2c4870cee1a4253ac0c109ee29d25c1c36106d70c7c1b54b81952214925bfc4fd0de12df655a8b650a412dae5b5851e96f7193c2ee4b798bc62dde3dd862c96e309e43534b6f890e2dba297c52f16e12c0e1b08637863e2c0a241c4830c6e1a425bac27716e716dc3534b7181f2144a5b7c5fd0f312db65b2852496d7052c292472f80b61cba5b4c59d087e16625b3c1bf05592d96092808100492d8e38b875e96c3195436b420d864e1b3410682fa8f4f19343d34b5f86c22d76191838b82c20e2a41cc839001a0044007806896b7276c5414aed8a6a2bb23cbc3d709651bde2f785c28a7f14fc37b87969667003c24c4a578a722cca511c4ed01820abc51182b304ee09e425783a500651c56275850110bd1bc61eb84ae8317062c37846fd87a212ba2cac4f7166d024e04980da8a671d4c39386fd0ea21dcc04a84db00720efc52b8a270b2a10021dbc5af0bbd001638889830e2a00143828533076d2d6618f8b4c96af23e41ae88c896ab1e3424f4b5384ee09e403b43b7876e12722e3c3bf0b8d2d4633b88ee969f13cc20b42518d261a441288b10969b02545818b4b93ee0a125a4c5b703ee18a204bc09705092d1e008800d00651e6601c84008a8301243cc8540968b11bc55745338a6e14cc3834b43877e1e2424e49cb812a272c59e4b4194c221aa59fc48709c2165a59ec4db14812cee42388270e252ce62768b378182130a59ac31f05092cce2408596966306242ef4b2f829e1632596c5e10bba089c0d64b2b84b60e22594c0c1055d2c9e12d87c4964b238c16d88b2964717fc190848712b92c863c3849c89a7134c48984cf1201134e26684d311f51fbe37f87ee86d7096c16183888643180c482421586da0dac38941e783220c8412a81e704292c7e07d86f083d71c3c3da81eb0c352c76357889a963725643578924842b18f410a4b19863e1faa2bacb19163624cc2ba8922963715b42b88920963325344988569127d07ce0f9862a962f12cc1d284c4962b11a4239841496272c241d684c48cc308043304b11890a11fc3894b0f81560d2c14c4b0d929a14b449f4b0b828a05b23e5c06708de18bc3e58202961300d401884c4960b21ac4338abd10b5033e0a780ce95ef05842cd4ae38d622b6635688be934f269c559c96b0c722562550c6730c312a460a58110934f16fc4ac48358c7216fa40ac81512ca18e44a9483192c620be35a88c8905b11dc2c6882980c61a2a412c4770d16018c2c748218b6e162e13886a68b13162c0328588903f018402e858e903b16d43534819829e034240bc9a7128901ce14c829f04e206ba011c0730045205631a864112a1203e0888524901b12cc09984ae9017031c1574807874e0f343fc47f3802609cc3f9480395061b2c32088a08ffb280c36647fb809a04423fcc6270f9619ba3ddc1770f751fd642982e111211fce05187f185360a6411281ae8fd70b0c0c982828fbf10c41d847d989fa1f5e30186c48f97189c10e862e8f8b058416583908f7708640d647a7832217023c9c5ef1565006640580188f231ff43e5477b8ff61f123b3c7f50f751d6e3f987a68eb3203c3c9474590061e4224cc80d0ef501de409876680d71fe43ad40698fe21d6201fc8070e89009e0138498805f08e403b4023804600ba01ec023007900ee011803e805701ac015803a80230044034400f801e01a2006c00d00d1006641680188f97208400c47c5903e00623ddc81900311e9e40b80188f2720c400c4791904a00623bdc82f00311d9e41a80188eb7207400c4759902a00623a2c8290031017e02f801880bb017400c4035806a0062019c033003101860308018806300c400c40498eb6012202dc7bb00b51bde3dd86f6800b1f2c00247318f961cc238cc7cb0e311c0e3e587028e831f643bd473f8fb21d02396c7d70e7d1ca63ef87928e2f1f7c3ac470f8fd61e42385c7670e5104863d38120842b1f143a2821482431cb4090405b8e2e016a024c70f00911c2638480488def1c2c02440058dee00124d7c5b7135d29b63208aa0883b17b420e4a2d811229b2515c5f11521284e2d78af693db09bc4f6425d8bde213a0b1c06d02c5026600e8098832f01bc12e40b7803e065a016c02d016d0f1601083c4878700841e143c780420f1a244c071091100ee00d803a9417180c534449984322b8a24bc2e7142501de03b8b04892b0b8c56c43f5806a282a014c02914590fce0148a2a869f00c41a7407980f212621f8c03507e90fbe01a83f087bf00d41f9426b806a0fba020c02907bd00be017804084d301e424b40ad80f21252012c025015902be01280ae81630094058420980ee09a20b5c07704d501d603a816a807b00bc01e403f805e00fa0f6c20903d905b603a816c935300d44d440cb8062032a066c0310199033e01880ce838b00cc0e240d1806203421edc02907b502ce01280b284cf01dc13341b5804e06d20b7c07502dd070e01981c2838f00cc0e341c1806607021f0c02907c10f7601483dc87c700a41f141b3804e06ca0d7c027035d06c601381b0835b009c0d64ad580ea) (ReplayFast.packedGroup 6 0x201e1d488068f9b201459d42cd859a1f32613c2c3184d1f2e23b87ca8f4f17bc3d34c638b6e318a5fac2d717e90f0e1d183c298f311b465a45cf8b9e31e261ac17718692f0e0428bc299ff2124007800d002200fa67ec849001e00340088766985b0214616474d8e9a2c624fec84913f92d1e0078b4699f7096c67cc9f50ebe1f1267bc2e10fad33d60638c1a9577004c0d18aba99e70cbc15c828299e309ec3534cef8ada14b42cb4ced89ee0bb43624ceb80720b2c0e74ce984da030416982b099cf004c0124ce584da2aec64e80131835338e3c487e10d951ff619287fc99c3025415e828499bf1e2459e4cd98c0a3362174c2e905352a061978a8099bb020c3534cdb864a1b3266cc50119af0bcc3624cd584ea2852669c177035d33461a186d6999f27d41414bf7865e2f3c5fb4ccd938e1272665c1bb0559332600981751575331e1df8cc58a6a31f2661c08d063a0a6237dc2bb0df5330600a80248b7b17ec01c82cb02c2096c243859d0f421e8c39b87710f86073c3cc85bd14992d561628b54997f09b45e34cbd8a56166265dc639148e170418e8189052d32e60ba81ae996f07940f18175036532d61d5826a900f0f444034cb38d1618a2658c2e10d8926de12989b6995f192412c8692995b26f41c14cab83121cdc0e74ca9812a0a2a653c5fd142f00e41658a16943b0ecc50e4ca59402303a651c3230d990cc61988388994310c428f4c9f84b60e4264ec29b00fe2aea64dc1590b3132661d6826a87e30eb41f84c97821e0c6264ac6390b81324e32586ca98fb190463e85be992314d4552c6351549323e29886ca991b16342614c8b8a6a2a2a644c3a907c1315e2fb8c56990f17c45274c85821e1492641cabd0a6a1efc4ed8a8a9903121c1df86910f0616fa63fc53509b2107263ec9950fc61b2a63dc3a907b931e61d48c3e98ef021c3534c75865e1ff2639c0f101de01fc0684c71815212c2637c657079e189c23a83b098db0dbc6368125131131b61678298946b17ec0c98a35163131ae1a1826f062531a63198618973725fc5cd4c678d5a2382632c6ff0711306e1588c1b055d318e100862c98b70a6c14b813118b53186137829718bf0cfc1a0805098bb09c42d9829b052e177c2f0813108aa316e11480508eb709ec13e875a98b30bac176803c948313445204c578c6628fa62ac4eb095d314e22b813500a131461378bdc989f1ebc2e1483b9076003c00680110eb531360a780ca97d32fa42904c4b82620092624c6731149311e45186b5112131162068028936f09643894007800e26da5edc00717b52eb60038bac9783001c5e049df800e277a5f0c00717c1279e00389e69447001c5114b47800e2d1a330c0070cc1017e003805e903f001c40f405d800e0172018c0070061018600380608067001c0194b09800e2c2201ac00700692c4e0038b1283af001c0eb465f800e197a329c0070ca52aee0038aba869b001c1a647b1800e1ec24c9c0071325014600380509317001c4c54c43826a04a418b4c41807e1ab403b4c3f88aa0f7261cc007187130f62238432987708841334c3989d62c2261bc127022130d610c8202986704a40894c318cee00fa617c299053a0bac0d74b91972226ea616c147019930ae13584c8985309540c881ca87cf00e41f34c27863e1e4a601c1c10492300a612c16101a90f9e1f383fc984714d424e4c218a3e11dc3134c1f85b203044f54c1d818213c44f94c1b848e0702513ca270e4e1cea60cc25b065e263a60bc25b07121b3460ac9db0ebd304e1a1829c982314c43674c0f8a62127a606c25b1817121c34b4c098a6a2a0a381c703007d301e0ff831a8e071aac24c402b8e0600aa602c75f13b628ea601c2410c5130061258382831f081418c418b831e062a04bc32d012d291615c835d14892ffe0a080d096ab0cbc04a853509b62d52005c09500152e8633a89ac866b0cd45d0453d8a7a1b2a5fec3a3083d2fee2b48a5e97eb06f41ba82b2902713c4261453382a2052c18b4287817e05ba005c1930a660a1a004c32f04b619dc4c74007801600240038bf510252fe635e85ac8ffb1ff41424bf78fc21b325fac6ad007d2fce07880ed028205ba5f8c16114822fbe3c3859897db1acc01f4beb8c1a1b125f4c46f0a492f9e0a2816e97cb139c2584be3832a17025f0c6590cae01425efc2ed17bb02a414c4bdb86a20d4c0284bd5844a2f525ecc1070a491e3626880950f1a12825ebc3a507e12f56093835897a70c5410d831a95e329f418c824315e12f460d485de979f064c5d54bcd8bf219d42df8bcb959a1e0e3d687be887f1b343658333066210fc3c143c388760f0a422c845001e00343a24bc9866a19343664bc785aa0ab25e2c3250a622d525e1c1470195023e047828493cf12c4259813513cd26de58789b69783003c0088030977f131423983f4977b11d41fa4bbb80fe00925dcc173041607ba5dbc6e511d12ed63ed870f0a2128e61628a389767100c5d8c3a507b92ebe2a184b0951317e40c98a88975b160c2c08b4680df01c4037869693bf198c4ef4bab8f5e17025d4c7bf0d211e0e24480490f052e9e31985be974b0b2c5af4a9b8d7a2a6a5b3c53b06521b3a3b5c27716cd0f1e1e3876b0e112e8e1938ba18c921b325cfc2cb02c20e3a5cec3a71737111c1ee438b86c20e2a5ccc6e312e1))) (q (q (ReplayFast.packedGroup 6 0x25bc4b48957123a21bc31989ce9033019c03289730706206424b82f1016203b24b9c36f0dd907764b681dc92ab25dc3568960915325cc3598ac88c231ab44ae446598c6158423c41dd802e2fa40ee84250a3a11941ee840d0c2216b41cd8d768c232fa4187830303ba147400b842507ba041c028842f0dae17a43088955033208ac1278265115107766e28be906061b5c083830f18c6183c1e980510bd218440cc822b049e07741328c61115137165178dc49b8f0dbc5654dc58a3e16142be86ef06de259a6e1c5351281370635689749b7f25c4648c6af1255134664884d110ba135448944d1899a13444314c919246243c26d885e92e7248c487892b192224a24b6c5b319e1259e35588c50d6e24b24aac19b1a1a2fa41e9830f020e318402881dd045522a635588a912be259c4aa896d12e623d4197867318dd35de212827b002614841878303020e1b5c37486030c1a1a9c0bd8d7696671aac599474198be1d026dec14d028e0c6a6ddc247070536e62a78ab49b6f258429889369b6b03c458380229b6713142618473193105660ac8599027a03626d8c5830b02367e0078d9e982709bc6094daf97d22abc2924dad8d5625d26d5c4531ae936a6353827104e600d26d3c6a505352c7e5fb88908e3f1ed438f4a1d818a13221fdc19d1361057e3e187730d2228741fd402b82be058401541638152354207cc0f9163d04e609c81629b4b2a243198bca8437052c13a831b15ea086c1024da38a6228ea6d0c0330569360e13b805c90270304409473f8a562cf216cc0c105b20aca274c4e90e7d31d6259880d00492da60de82b28fab168c2d084ae8fa734d42588d8300491f462958bf08a8318d463a40bd817a0aca285c09511962f1447b44e59b363682166c36f0629079e5f7849e823f23e4265888f12b217a42b3884d102221c435c890d007213943e887d30faa079c39387a50dfe168c4a6858d0a1605845ae82cd0a1a126c06d8b69023e15026d0c15108ee092c6cfc00d002201da6cec633179617026cdc47702a2092c007409382b6024a6ccc0c70991081e13282069b2f0ddc4fe826d059e0dd45e082b09b2b06043534d93886234c2632cc650fcd263e12d898e9b230044006800f0f21363e33486929b1b078c0f0821f04cd362e13682d11a1536266c481331a6a02ba6c4cd83015e361e02883d9095d360e026812b1b0536161ab804d025a04d46c1c0ad0b593606057804b035d35fe4ed8ae09afb068c14d4d7b8356316c2f146ab8d561aa44b14d278afe349a6bcc27304e201da6bbc06700ca0144089842f0d460824333822a8d471a8c34f822a9aeb0d2c1a480509ae72ad462a813108aa01426b8c5210a3e041c21580509adf0e244fb82829adb0b8416f803c9ad713ac2604af3868a2bca6b4c60d09fa2c8616f86c48ad314ac1df8b210ad12e7e12d8b9e9acf066c14b4d6583fa003a6b1c9270d5a24c26b0c1bb0c29357e18c81490225357619e833b00a1356e36b8347868e0d140284d5986de0ab26abc11300a205241a28c5383ea0c4a424c84918a531664248c5898b7212462d4c619092318262ec84918b9001e424800697b721245ed4bad90922eb24efc84913bd2f864248be093cf21244f3466190921982007c849001d0036424800c8023212400841d79092075a32fc8490cbd194e4248652869b21241a647b190921ec201ec849007900ee424803a935321244d44051909201424c5c849131530ce18c8313029230ca6aac6b512c5354e424854f0a9601426a8c4ed0965353e0548d4d825e12c2047c2c5011d352e113829c966721240088b329a9318e420e4d47909206a45e885e108aa316a067c4bf019d317e4248c5e9a8b08946a1c13506ad35061148227053d34fe5af8c15194534f6424898b0c5134ee0948d189a73130c69bc07f01952bd60a88af49a6b21242aa855700a134ce2a585249a6318b43138245040534be313862b0b6e34b612182029a5704cc14c46f190920f5c37885dd0bc2203422b822700a134a623683ab0865349e424842b00a2152408085209a4b031c15a4d19828e3462553c63511491d0608383188e7f0fac26046f38646304231dc14d0115076e42481db0079133e2678aa68b27348c45643298d622242117c3bf09b22c84530412189e631e207dc4ef0981024629a8aad0fc61ee44d689ab0fb61c3c3e187e10f5e1f9431c8c7d0c7617043488693077205cc105847f045e2c444c1873f0e821bcc0f6841f01f6024429783290b260482691c6ad1145348622484348ad313342b485969a3f0ae416188749a3b012c2b24d1b91b6190446a4d19810a044268bc2c106ba2d725e0c849001a2f0268ac9171146250c4778b5510cd31264538c491145344e57689130a6224ca688c7e10ee20fea687c465088a09a2686ca2f0a4e147c09484530ac92fc626d8bf09a1706f41564c25812a0b146124d0982620d62683c2df063605f40e047599092003c008800d0eb134162098415089a0f82681c6310c4e2052680c23d03c5331e0c989ca97c709245a34bcd8192130a5a3c849168d202e57686ca80170b1c00544e38c662f32211c5b508450b3627182cc8c7b18f45f1468984f2202a343c849024a01422b0c68700ce1a222aec55d009a1582640c5f7190131be320898e967717dc663400b8bf6002a211c42318dd) (ReplayFast.packedGroup 6 0x111c1d383da91eb130c70784c091bb3464291486d8ff6047c2e5837d0702019c557886d0dae14940938b71022121b6436811f11ba17fc6ef48dd9bba21b63fd838100ce2abc28f483b91b218d446d481f92d618d44b847fb80ca2abc6ea4783914e228c44b889f114a320c44c460f8d5a23ba1cac6a70a42147c044838a823f048c6f5811f1b5e043c1c5851f072a0dc41b78acb0b0a367c2bec6b110750e563fd811f024636bc087838b0a3e0c346f583950706381c02f439586f20e542be857b1b3e168e3578d90872b0e5435383a91872207a1cac3950b0a2cca1c5caaf074e018208fc7fb1bd60d6c30786d71b5e0c7407981dd024e0e4c39781111a32103435e801501122e741ee851f1586168c1c0837d00ce091c2c784ed13a20ac415b811f0d56237447a894910da0bf45b1838a823f23844b5811f12e9183e3fd81231c1638746f18deb06ea183c3c186e50afa29523c1c60f1bd60ecc2f48e1b1c1a10343c14e2184da0a6a706cdeb1c1a12c270dc3751c363862273c4e71c25183e1ba8deb1aee384c20684eb0c1d387e29181dd0961387670a8e0a9c370dd42c284eb14a938662c28e17802200345844e158dc6257a709c4c309822f04707c0c707da00d2705cdeb0702382c6ef87fb1bd60e0470580671c1e1b843fd8deb0702382c0338e0f1c2315ec1ca4e0f8b1e1bac55a8e0d83ba36ba705c067155e148c3fd806303ba12c470583750d7a2312705c7fb00c607742588e0b09f6139c1ca4e0b8d7a1baa704cb09103d1fee3fd81231bc609d47018e0787521a9a702c4d91245380e2dc8aa29c0300c460d4d61861a1a9a52ac00d16651fee6b08a2f1baa380452a87fa9c0328bc2924dff8a4a1fee008800d0ff60f826fec959123e24344bb8971167625326b0ca2f0a4a35840318a2d186e1b5a6f7c1271a31358651785251ac237bc6fe41dd810207726feca2f1bf7377c28f4d6180c63584304895e974f255c4b48ba712dd205640a86cc9bf326046514df58d5a245c443894f120a228c4a1800b10cd37b64ac891f121a25dc4b18ab318fe25326f4c9a712ed358602083e3002a1fea3c9c04d009e0d5a300c403074a0102091c601024637ac6f442bb92b222b4464888f12c623e455982bb065e1e4a300c1230c0237ac0078243049635842d985d90c5237b435e8df49bef1acc4974df593fa003c12185b3030e09dc4624deb82a2371e0a485209ac335840318601002637ac2068dc69be70dd43764df19bca37be1ba8de29bdb004c6e3cdc71b5d37ae031801700260f7402681111b5d375e40a8dd712ad23166d686ab0d6223126b0c5b71bcd180609180171ac237ac2d985d91bda003c08681510a462abc215820107b618a4300868a9bdb09ec12381fb030d37ae6b08123145e147c0a88de9801e37661bc8de29baf25a4319896e89c725744ad84e311dd358600b80131ac2172c1f08a2f009a2e0428f4d6182463764201840d1ac2180c3008dd7155e379c00781511bce003c0a684c70729379e12582430c51375e6eb851f0a4a049c36b8ddb0dcd358600b83e1145e37540268d609bcb223c4bb895912c623844b588f912e2096c339832318dd378e57188309bc31ac445f4ddf9bb61bb26eec6eb1bb715ec6bb4dd9802e0f6c02684471baf35846eac1510292148a6b0c013101d048e091840d080635826e3c1dd096135866e28615898235da103c2771ba602ac0cf805083bb0494088412380ca0774033838504ee0e040918dc70bb20f646e98dc515fa35dc0328067070a16cc1c08b39007637045be82770c2a358416b8187040e077a6e0c5ff12bf1aac6e0895e9b8f01940ee801700260f74026811117d1109620684b08247005c6e385b30bb2048c212846d08de2e4c1ed840d1b9f13041ca40b181da03bc09580b09b9b250c46b88ef114618dc433492d9b9a24b2232c8db11e6229c4a38b5910d5048e6e385d90b66077403280170026048c2328b92824707746e78dc50245374e6ba82cf052d048e03280170026148c088804d024e048c1ed840d081616b436b86e69ba3103420184c09b9f01940ee8dc7002e004c300846507b5373635586b312bd371e0ee8065002e004c1f08a2f08cb013408884649b87370c48a44659b8a148a0eec27b133e077400b84650c120f742238a559b8a147a4e7c6ad129d170e2e18835114a064c444446597d20c0c23285850afa371c36b86ea85cb0b945ee446588ca147c212801707ba13a41ca446583ba005c23286090bfe0102232c96d145e147c2c28395915236b20eec27b133e09ec0ee846517d20c0c36b8107061e004c1d98a550b0a11bc2be8c63139e1034207860d07a612c41ca8050939f17a43c1c783139d359e1758d668f0736fc45487829b970bac14b4783929a24344b58963134e1e0c55e4a5584f607742328be90606041c18780170026147c212846d07ba01446b5840d081e1834258839594aa0e526e4c9610d6a231a639c6ad072f250c2b88926872b019c032822b04120e541cb836f092e31cc012446592da11926e2c5851aef22a4582c8191261273e49786b312c125ce582886890331acc4b141c5838a061a232c1dd002e0ecc2f483e1145e0104026844d081a103c201881908c922a63568ac8903315f42c28c6304f614941818a5504f6004c36b8819015e134414e88a91156)) (q (ReplayFast.packedGroup 6 0x19c10148298a3e10bc2588e29105238d26c1c2791b0539063208cda9c7f069414b4e318af613024b2c9651b5e38c42584e3d898a01fc5844e3b8b6e35943144e39898a1a9c06385b7006138de28f8e310a4938d62908e290d0e02045a4805c92531abc4944e33855e0ab401881bf178138c60a581dc9c5f16142c384c50d122f043b58b0897ff03c43f98bff01d937a64ac896b12ee37a44c08aac9c5b1ac44634e2b8a4616b409f8e1e9c4f2e741ee84530a3d37fe46f836111ed37ce2a683f29be3150c1f949658a3e38a40328aae8d031a0433b867512b51a064ae868112c90aa61738298823f0aa408f8dd5875238926e9c37b06f2377208fc2a9023e35862e58e24907735ac6b084c4823f047c22984e305522ecc41d4dcf8fc21f8c3d787b90b7e25444a98aa1129d20ee6f18379107635da4dfc26f137d371e2ff860907b93716121823d0455063e1bc8275031d370629381290ac936d60fc862c9ac316145e045a3870605442d14c458b961a9a4dfc27b036120ee1bd84c10b0a1f3e0078e1889cb09bc27246019bce07e4314862d085e1a2a1cac67318310aa608f8453072a172c2ec82a91bce18044af8b93095a354c6f18de7137e1a9c3e787cb96a609e461c88a88c03005c09187cb02a2004223bc5170c4e11dc34544e3894e31121a6c6a7104209cc02e4123802a10c409142a9872a17642e5811f08a6180415483a507960f444af8d77002e00540a885670a5216142bd86a7002220ec3d884e3069a13dc5498375174d34be44788ad171e21c25d3cd2d0d5a245c4338943174e228a696c94d123e22b447c8bf110e120ee30280230bfe14a47058565026604bc09a883b04fe25543568a7506ea1e0c48b886712862e9e5f888ee90772a4c14f82e706f90e162a480508553180408f83950b960e141eb84ad094e257c6bb81510b0a1a9c13584c505520d3c1be82f1073636d2354cba710761b2a1c2c11f072a17642e584530d510d361be8385069a0e64121822a8c2b09c41398b088c03047c30086149a2316546bb4ba795062bf64538a8b11491c0e0998135053918561ca811f08a614a457e854307ae129c2a68ba712be3444381826b0c2934461eb85d9076634b46bb84c1166e0f944aa8d2f1a221ab4190886709c2250a688c5e91a5e1ab44ae895b0642250c5918d11151534be470896b12c622b4486894d12e22e6c5414d2d800e1bb2381c0650e052fb61688e20974f37041ca4b9b8cd22af257ec3950bb2172c08f8029188a100c57e4b6384da374a599c18700bd2bf62298b931b9d29561698e20872b0e546bb49bf96ea26fa3e7c1f7001e16dc3e749bf829a052402e827901151e4619283231129109646a89e311d90e56212811f08a62ecc3c881510a2e16141ca801117820f844df83dc8f23047c2298bb30f221034260479188a60f8c25384c0884b35dc3c88151023e10942a684a70a86114c5d98585098a2f0452a8df31bc5295608f845317661094253895f098a18243718c7b0d4e0aa41be4791823e10942298bb3094e1852381c0670709180600a83a702450c2e6eb830a8247048c29345a380ca05245578526884b047c2298a2f0c020fcc64483e3002a103409184250a8e149c0a8895f09c6163c03386df0701138e26286a705521b7c1be4425823e114c1f183f3076610940a884e31b8a0042271c5e912be18243068df11bc61ab41ba8499910e138c4a74425823e114c186c60107c6103430a430b8f5a276c3658ba6824704a40a48110823f048c08f84250932172c6f385a307a237ac1868e1d00c229542ff868b0c520c2c353430d8a420c3450a45a38932168c301895e8b471e440a88425023e12642e58de71292168c23b870314a91e4608f84990b961764650851f08561aa65c9895e89cb317c14e4499893237ac212879115fa387408f812309ca10341e486a91c3a2c22272cdeb173a168c23b8b6309c92bf66ec84248f23109408f81231942265c28f8b9d081a00d401884c70d532fb43c84499884a047c0918a2f1baa321428f84990b4611dc008804100c22ccc304868a8b4718ac18785248933092c4bf805e884b10942d183d1024637ac08f85cb1bce12643e5800d16c601da24ccde70a42147c57e8111085e012c696862900ee1aa424c87038bfe1a2a2d1c11f084a172c6f381230e0605443e580110b46180c0a88a548e07047c21285cb1bce048c65085a30c06371c3818afd95fa00322d1c9491ac20f6a212ce270246047c6ff8deb1c52168c00a800d17d211dc0ee84251735168e7138123023e37fc6f58d2f081a0f2470c80610b4601da697cb9d0a4a0444026804b18f634c25cdcb9b1a5e0f72714c51f0a422e740ee84249c4f048c08f8dff04960e544bf8b9b00be103420184b100fe26fc6bb4dff945e37541ca8dff0a3e1f2c23b8c891a5f013c6974dff945e37fa6b0c04f1a610e5612581f31a5d047e08f83950b9635846d74e259546378a711c9970716147a70ec00d08de321270dcab509d601fc2624e0f9ad635da538c27314e1001e13682cf000e0a5a1cac3951bc53836367853512322bbc48d4e0b92d625dc48f890d12e2258c641894c9c0f132426084f7178521b64708977115a207c66d47fb98ce235a1cac86d0ff6047c09183951aee0dd46efc5851bbb367c5b1c6ad19fd0e562e583949293) (ReplayFast.packedGroup 6 0x64c6274815868a26822c7cbcf0fc10c1e13d81f5063507160e28015074e0ea4183858f0a3d1a6e2808c70860f1b5c2928b6b0d4e0c1c61b458f8d3620540e283a707520c144af83a5002e005408f83b30bd22e04033806312ca376c2c78c4b148e103430684c5198a28346f180c118a61bb413682db1cb6012c05787f098a7255435688d7064a228a523c3e3009a2a543098a471bc5312e1d983cb17c7382c4aa86ad0642250c48b84d9197125961e88964970335dc5a4c5850b0e0042599c58715bf13ac41d49658d7a2592523c2df1a15268e45d8535116925a65518aca84c335741308050902b07141d3869b12be18242ff8015102a0f8c0268b80902b257c35e895f038a0e9c1d483050d3617fc4b2469b9baa0712223cc5f062509860f8826087e72284455883511490c2635888c0860b2dac5f18245002107164af835307e6047c1d985e9060a1a6c18e8a47132e147c2908e2312d2268c20c8447155e0c241a282251b8e019c56f8e27145e375c206860d0962071462581811cb237246e7881495bf172c30281c4948f1a6c182895f06a6047c5a28c850a4a0c1c52386bd0d7e1b743538e0903020ab46f14add939e2562523c3530d360c145a28525060e0c741d985e9188a283652389550d5a256c41a894e838b2a8c0e2469b860a0d4c08f869b1c4625a413d8c528d372d145a4827b062614760c286a6860b257c1a9851d060a265c28f85211ae2268c0868225088e371c2178c410b6e2cca182c69b0a3a047c1a98adf1692047c1a98adf08de2a5c18286a68d3714744af83530bfe18245ce869a8a3b0d4c08f8add196614744cb8d7100be01840fc868b1419147608f835315ba14745a443118c5a0c44353451d8a3a0c5413e8c409967047c1a98add12be17fc1a98609173a2d266428c408d371494184869b0c552b7e631851d09c52a5e352851d152d2b7613d8adc860b09f4182805f1965138e13d84e2948f25644b5883512ed170e4b085c3129d25a628f8521088e041c028496784fa1a9a412c6b31261148e1978aee89c7080418d43f386a6047c13783f309c6114c2568d5318be2b7c27244e392be1af41f984b1014631c41a9895f09c609bc08f8825173a0f747138d331aee1614135852317861312412c0ab09c609bc1e98c5f00a20c4c35381f503f216e2271c26f18890fce1a9826f023e209422984e307e600a462f85d90806180c53e829d052e1c0c0878519015e037c16984c712cd20961a9811f104a321466883b30bd2360c1f08041009a257c304860d169231046318a47063a0ce4446cdd7061616fc4ca87ad0fc61efc40a888d12c225bc4b488f70ce62b32523c26f062605dc731430b9bae253c4ab8953110a23b44a88dc30ce6096c1858e66906b20d44c08a469be31ac445b4d8386a6047c4128cd10bb2257c2ff84971bf532e64ae891712b638d4552452393ca0b542918e329693397c6bb4ac392d6207c339898e952319d446148dd98c60184414c627048a1a2a412c26f088e28bc62f85d9062629f4272810f0d0e07e40fa838a86a7047c4af87cb11ba37cc36b86bd0d7e1b6c36e86df06a62b0c5d983e107ba1cbc4b2860d1c6e04c4414846f00a2378c71788250b1e2d246c1814f18350d4e4af88dd0f9637cc35e86d717b6111c1a98e370e5d0d4e46e87cb1be6257c36b835317b6111c1a886bf023e01043068de3152a32e246ec95f1ce21f2c08f8a910c12371c5ce804d08a637c435e84b11aee23742c2826b098a386c0128e318182378a6f8c6091b8e182c3718453009e01345ce87931be212ac36180729be32a545ef84b1014635dc46e85870b0a09ac26280cb05aa38ba548cdf112be39c43e58e31173a0f74026804f08a639bc275851f0a4a2dac4128a910b1e004c1018a2c9cdf38dc2584e3192be047c20684031c6235dc6f18dd105b638ba718c6ed1be3257c73884fb0f9637c47188b9d07ba11347378d7689331ab424c4e739c86306a734c88f115a39a447c4e3192be39c427d84031c6235da738c95f0f960f840268a2f07e6047c6f186bf152a0abc68c8524998b25644bb8971123e33144a64e5b85ce09b465ccbc71972396a737c57b1c55387e71b8daf155e01940ee4e0589d635da3e5c95f0b9638146f186a704ee1f2a234c0ad00ca11a470f4a7f848a2f8c53f48dd91ba130a72dce5b1aed39b64a7888711de2c644514e6b84da0b5471086a702f61fc21aec8ef06ba22fa734c641184d399e3df86929c0b257c30185cb005225242ec8b93009a2a5435344d389a623f4702890e925f24bc3598e659c6a245a497ce45125d38d671a89609cc70a7414b82ed015d2a562928b6b152939863678791112628ec4654e478f22391c4494e5f8af6147a72ecb530d4d396e1368b2919c9396615680df0569395e5a38bc1056539562618e5388e609aa728c6350d25393e35688d69c9b02140184aa7954e229a725c7750f8d2d5e5ab88e09c93235c1b088ee8a47053c2914c2191c225dc47c881f1945148e0a3852297c710bc610426184c208aa599cd6516652776018803313b92d465a888f285a309b41688296966718a45f18b330d15327e35b89268603217443e8b2711c90bf64778c9f110d08d618082fd046a07ba723c32f119539164918535121d390e03f80309c6b14d44a142458c4e091431642038c56)))) (q (q (ReplayFast.packedGroup 6 0x147c09483e30ca60d5c0d789c11a61396e72d84c2946b0b5451a4c2785ce208451a807318f2149c28f812907c6194c0d78d931a6200d40408da680e7208468684c91c0e1f7c69d85211c8610ac1f18565026a01ca51ac82104da39ac3538c1b0b6a390a34fc95f0c1617fc30485e90d7a1b8c34f86e1023e309c46b8887129e250c4b1895b120a25844778639064628d4651883511461f9c1df86ff122e2e944bc8866984f255434f811f12be1b8437186bd0bfe182c3048e73095e12cc294808d0d5a223c48688e112b225ac559894d11f22ab461387e1115a1c8c4bc887100721384165816101b539d62ca8ce49ce7257c2ff86091ce31ab46f64e67802a032a4f9c4ef13e6396e2608c791a77147c69d852698df094c33d8c6e9cb319940d085e29c771ec436881ab0bc527a625a89a113be27a436b4e3783522fb271ac065002a10b4088852692cb08940938050818b101c4b280c5178125964b28031080d38be45d88b511222cf442a4e298f621b54711c1a505a11d9604287650a4e11242904c4599420f8c2188ca1188a364a68dc143029a03ba212c4250d961b3c68d8641064623ca28cce290a31386e09383568a33146429046a3867e1a8a28cc1dd0969100e28c84028f231e4436643058b6a10c41824a9f821e2a7c52d49a180962682707c28f103937ee71b84b49be712c42578b651b5d37a60fc8a5a9bcf089411081de84bf1974017825f1a7a18b46d5c4710d15187e083861f0e8118561368b3719d22ca42c2858713f913fe6a08d5285cb13d40b182e507921852172c16309fe36ac1724dd58402061a096c12b025a0a6256bcad70c29373e2c285871b9d13fe27f8c708d4707d40cf86a28fe3149c09987f09b9f111c6cf807703fe296a6e4c27b0631371e12183149b8707c41894dc19b5e12d2422c0111089360e52e896699a71ec428b8519068a07e46da86a50631332e13b8cca89f309d41b78d5d09f12f260de8b46864f0c9c669463d8c7a26045e44c938a72324a193c64d064e1b32223c5b7088e360c0074d93802e16d46c94d838d0a38ea0ccc19903ee08aa40ac8d713c623ba3a2c77b0a6a1d1231dc27d102a18ec006474184de1d040284d71821e09f440a89e1063635862c381ff001919862db827b0cc132e613e88148c97192c65c8981149525962da843112c934765ed86d699a72d9c10a44f9862a0c4c08384f881ab02d406a4cc5859e09b41f583e91b2e1a2471947df8b6a1f7a27cc1f900a10cc6215845884ab0954198440d89f21032535c5e9076629ac08f4cbb8432334a65cc3c10c9616fa659c7ad13b632ea41dc7b713b62ab441d89aa992f031c1f48034983b013c6bd4883983a220a644c0a30969316e62d81ab0f622d8262dc2250caa16bc0d18bdb085634c2627c6b11185312e2d78431141a3284622c52702522f824c7c323131d310e27f8978817302e40184c3784da178c14d85b10b6639ca5f1c5d70cae316a203c4c9080e130a4d0c0ab134104ee09e813a85f70c9417d413b827603625d3c26d17032a4c2d885b30b9a39cc6d34b338baa047a166c27505992c5e6a9852086b3041c1ac4b0b86f60de40074ae784f60c6c126810d001d296e13e8c96948f33440d587b0941b10c41d8862708ea20a24dfc2490d1526866a984b492cb0fa41d844298a42147c083842900a120ee29484190a3d2056087899717a60c542938d53070a04d43f8c4490ac91d6e13a875a8f971a140ff86288b87379c57343858a8a0e1224cc011178230aa223c42f0d06189a206c543095d0f866cc83e088072f4c6a943e3809e34721f0c30d09910d4e53e831904860812186c5b10b6600c2130c2e70fe10716008810d0a4d047e08f8261038a114c18681c506a635843e5811f074a154c1d385271a3213246bb4353838a114c08f82611ac21f2c1d383a512be35dc07d8dc08617244c24388fa860f229451d88f08577069414d426192be047c0e2845304c2172c1e88e2506a509865d98e0e847313941378219088d04be01a8031098d047e4af81c50a32145c2b384530a52047c1d985e904c235dc2bd85850b0e0c1c1f1840d081e100c301860d098a32241f08bc11052005400b812f0472154c36f86a717ce0aec1368de2857709fc53a84991a5908e62b28cc5009604cc09a8a0d1bc6314c16a8072825f04bc40a87b0825f14a42f48565025e04d4621830b04720aea1f1c3071aee16142bd895f04c2071428b856708a614a41d983e30b961814414802317c6154c36f8be71bc62a4c53a8ba6860f35dc2bd81c50a32047c2538d530b860f241a98bd3060e09f470445c3838a15346a9854f094e257c6bb857b04c2145c229811f0766170c5d98c7b16661314122883a911b357418b483b8bd2184c12f86bf0dda283418e839f1c622c2a2e1c1c51aa616144af8519023e31141e883f506a62ccc183827d00bd0fce43e8919122a23946d2889886170c2c6eb85bf132a1f8c18a826f04ea22346e48afd065e2ab447842bb8d7e0e7a130c95f038a146428b84530a52047c1d985e90bfe18243058dc7176631ec1f18023002a129c2a784ad1aa615342a18d770b0e20ec58b86a7048a098415d8e6b0dc6032c5f38a5a857725546f486e31cc21f8435687af0b85098655181f104de26fc6e4831704c20aec18e89cf0d9e20d41f987e11112) (q (ReplayFast.packedGroup 6 0xdf60c98d6e8577119448d424d85aa3392003c95f000e180c1264073966601ca005c8ad121a223c0058870800f378c4af80070c1a09361268d76840f23b446a88a112b224544a0886506c22d620eec9170387228c4a1886711de39245ac4123915a243448f88f9129a21c41df8487012a05844fd400783861a344af80070c2635dc20384f3018e34ec26083ab08da00d413b86a70b6e048a0e1c95f03861834305895f049a36fa0e1c95f000e070c36d895c8387257c0e1860906f9070e003895f0db6184a091c435009a154468c8520819b36744b540c5929a1ac445d40738c0a0b540668a92800f257c062800700e62ccc09185191591048e039895f000e0314599860512c61abc3588927117e315416a826d019a152c6bd8d5280e701cc003896112c603144ae88d712be17a44a786410386250c09188a30576336c30687e5120a1e946cb8927072e297c29483de8387150c27d8ba708162e7408f845508d238aa091c00712c201cc4ae894f0c82258c062895f0bd2048c30681c3120a256c340848710762ea2091c00712c2253c039895d0c82258c4af80c511ae17a43098887024613f43408667131e047c4778c43095e12cc01e85290a96028c3ee847b0d5e1ac42088927117e0fa41038b08818b001c48b80c511460774003895f0d86253c30189f315911b0e003896111ae01cc4ae895f0bd2190466d87e10f5e0aec3068a3f12090aee4ae864119b61f843d782ba83bb001c46b8961018a228c1928073122e25744af8e6515061f843d787890e9e07744a78605110e35dc5c786219bc6165443341dd928617a432081dd11460aee4278886818b01cc003896112c6235c4ae895f0bd203144ad86810c6a0aec31086050d8518864af800711ae01cc4ae896312c203144ad86810576245c2f4894f1496183448283bf106a0c8c3104a4b92be001c46b807312ba258c4b080c512b61a0415d86350bd21b0e443898f0c431b9447742bb92c218d448b85e91286399452587dd0fc22c8c24387af129e241464a86b10d5e18340c488bf15ae249a062c0c51bc507763068905077e136461140c5800e2b240398bed03ba0312003c95f05762ccc0038d770c4214662758519136918866f18d7712be0aec301807313e617263568e0b0b5e311472e42bb92be0aec6bb89b509d6001c2e48dd10a3117264af8b4305751466259807f18ea10362ca8de28817150c206840b17f2274c09f851887bf14645b58b9d0b910aee6f18ad512be0aec306800700e617a41ef8dd70dca255463387910fc21ebc31086c30b7e246c1df890887bf0f7c15d4ad580e6257c15d860d04c20f7e1ef8ad4978f148428f8c791c0d2b56650895f0c1a133c6bb8abb9942147c3538c790b6e13246cc8030946f1ab44aa897111c239a44ac496f87d60fa421a8d3a87bf0f7c15d45cd92de19dc4bb43df92be18342948073049a0f7a2c5c94b10de23dc4558dff16b1080e2db8d3b0992326423a8202899f09dc13c8c4088af115c33743df9bee1ab44b8891f12b2243426789308577378c003807312be17a44aa86ad1aee25c448f8959111e22b42ca8641146e21c2148c5b30b15070e4af82eb0c1a01cc0e18b9d1c4e047c28f83cd0cde12b46a041c392be18346cb82eb13420a440e18c8904e6028c15d8d5285231f7c71a83de800f001c6f1428f8d0219cc4b5412380e6184c091811f07a60f243378229044e29c40e1c8211881048e039895f0c2613f462184b3014612bc6a98ba7104231042da881d024610c4506828f0522149c1118ad5073e1bb2003c1c312be0b541368007166618140668c1d1aa6172635e84ae819b17342e48c36800f257c0e1807304da0b5455d8667023e2e9c00384fd1ad2310c25784b30fe6152c376820718362f1c0668cc51ad52f1e136806306ee07045e340079576199c08f8ba7000e184a5d3c54309f612ba003cd7718aa152c6a986ed034a001a55dc26d05aa208451a881d0c1a389c6208c890146354c0d28e2091eb0b545d341c39bc6257c6bb8c4b03861814301807305aa09b42ca8ad7157606ac60d80c704c2165413682d50dca13bc47a8d851b120a626f2c6e511f1312e0e1834f97da378a1a6c5af1cb6312c1a686a709ee36a41a784c8984f09c455d4bed8b5e2a4a0e1c1c312a92b5e16a8e748387070c310c6ad12b1093635e8e5a838701cc4af8c670386183412682610dca1b0c1bec6ad12e109863568e0a849b070c6bb81dd1bc5087e1df890c83bb257c410860d04da1a9c2da8c411b32031c63c826b137a149c03281d103ba2fb20e1cd771bc601cc062895f0c2613cc26084070bd21ab40648cc51bc90316309895f09e613041f483eb15ae101c6e88a3510421a9c69d80c50386390c310862504c20df4126816b043e088414e46c38c821ab448f890d11f237e4515469f83120234710407392be18245a186c312be17fc4b1860b0c1201cc6bb89f31cb613dc6fa407392be1b8434f895f0c1617fc3048d77184e01ca70ac6e311dd1b0e4af86090d862d0e6cb8d768d87257c370895f0d5a247c4bb894d0a6a17fc4708609121a385447c86c30fc2278a361c91f129a14d426c8b4312b101ce72d86c300e52ffe05482ed0a022ffa6cbc4eb1cb526e61df8299052e02340c489b893831abc43f435784da365c7194073904228d40398c790a4e) (ReplayFast.packedGroup 6 0x2aea091c4f309861b1469d8c591a1e28bc20b40e3800e00fc10180e10dba35dc36f80e31cb6103426584f7040e048c15d819911ae233c46988cb10ae224c4668677090e058404a83bf190227ec31885290a3e148436b8def024106660918007007e080c07086dd1aee038c72d84f70dbe07743568123800e00fc10180e10dba35dc071840d0dbe396c27b82070996247c470894d12e2048c46c852916ae32845a98aba81c71b7436f84f3098613043628d3b07d2343c215827f145e2d3c6b680e305ea2f0c0ed81d50a421ec436a86d1033208ac097862518ed09fe2d7865517261a9c04382a302f209fa206c5af0caa177456a85de85770aec46d42478b5e195462d85de81c303842068d768223250c4ae895b10762412070c0e1007e1b7436f8203000e04446bb85210a3e091c20c8121016a34640428127061a1b5c3538a930c620a8c36284cb0b92070e5698e4f0d5a070a2e4c91f12c621c44b588f9129a25c44568aa10e3e3092090c4c3024213221aac6d315f62f6a088c0e1022235dc290851f0a32091c16a826d1cd63884353819b075e16e2123c99b178d0446070803f0dbe080c6bb85210a3e28b4123804b1a32044426184c900ca13cc65a4247848e1b5c0938354848f112c33540e1807e001c2e482471bc60bb436a87b11c5209b436282970532067c0708c1a848f172401f86d50dbe001c6bb82471bc517266f18d111116378c01f86d10f6214a436e86df0406001c6bb85c9031206840d388df147e235c46788d31196224c46d885710ee136c0b0809504b617cc4b788cd144e33aa4b7c4f30986325c26048df923e21c445688f9129a0b144e5488b9bc6344401f85510a521b7436f8203111625cc4b78d76911700fc36e86df040e378c2948203000e0b7c36284cb1aee13cc46f8681147e233c469888b11b528fe35681dc857723cc1b082ba8b93177c2f285b1005213cc26184c107d617224b7c4c3098225bc72d49738996081c6bb84f31bea237e091897091b321c44568b5911f1002e005895891172364466883b8c663202101c6db007f35dc1018007007e13bc36284c31bc60a8c063830d0d4d1506356891711de228c4ae886712b60e5e04a8540807f00fc401803f13e60e5a40ac9e3182a2d7a2e4c5c91a751dee621834c8b931d945578435061a308a1cbc03f1aee28fc6f185950d5a0d3661b891e807f25546bb8203000e0e5c371834d1416382c340803f0d8a13dc01d85c91cca250c4ae895b120a18d424387dd0bfa1ac4443839d117d17261018d7714160e5c3718261069b35dc10183970dc600fc5058bed188a2f1c014834c873b06a4168839d03c911a623485f50be2222a234c9090be621ea1cbc95512ca1fec00382031aee1b1427b8a0b007600fc567853508d223bc4b18e4910ce0f7c40a832302c20b2c3f388870dfe0e5a234c6ad000e35dc36284f7007e2b3c29a88f910e2278c3f386ff1a2e2324136883b08d10e5e1c681a915d500fe4aa8d770406001c46f86e3141600fc70586c509ee0e5c3bd80898d5a250a01fcd770406001c46f86e3141616bc62286a7136205e4044827f0b9200fa044c089010e2784615477b8a6a1e0c35487e10fc61e243e18b3d12e50e5e003820311be35dc3718a0b119e245c489889911f60c945cd85af188a1a9c4d881790ef609e41cb4b9b923624645cd8e0c91bf35dc00386c509ee162e5678c371896162c46f4c4b986e310e3568d14986f23e4456897708162532611c44b0bb92e3e0d18c5c96bb24142438b8687330e640f14b438a0a32c2588c86f0582214a56bc1a313612b564a48a5f848a30d4316446988d21482525c2ed0fad28de588859e940316c42ee48d585e61f5a101c95504061b943fd8add1aee080c27788d5000e28044ae891711de19041918ca30fc21d3c6f1859510ce28e450488a2940335dc10184ef11aa001c6f186c505be0b5451b48d58dc2080a03ac14100e921be15c82bd10b111a629383e30892350c6958564840711a4101880310de28fc6bb486f9006259446a88df123a25dc47b8dff140228dc43788aa94030b5471648d5900625944f98a3705e61ab446a49f385aa378a101c46912ca080c376480385b6378a101c469000e080c4b08917129e257456486c509e62cec482420388d235dc4aa8de30d5a080c6338595123e25c445688710a6a2cf45008802840711a400386c509e609841018bc704da2aea101c821000e1b14279846907c6115c6c98c4104e61a9c10184490aca35d469544698dc611a46bb8a3f13e6188251fc2b71cca10341ef49f39aee11a437189551bc61ab42ca82d511a921be5ac82f310dd266e2798bc3098511a6234896592861886356894c88d31b8c2348d7712ca258448b88ef11462d5431049659aee11a437189551bc61ab42ca88d5923e1b0e47c840b115911a637184690d8635da41dc51905320a6c3c98964906b089402846c3800e1b1427b84f3178e09b429086a70a32369c14c8e6b034a386a28cc081024a02ba234c0070a520f8c3718d431aee25546f18595048e39843f087891a2a1ab448f894d10e22cf4456424785aa1b14279824688cb266c14c424784da0a6409980af002a3664063868904d626f412380650701102e5aa8870880f0b1c43843df91ae25844b1894311de39244338815182a2d721cbcaf9123d))) (q (q (ReplayFast.packedGroup 6 0x238448f88f9129a25c4438890d115a0c7c0b084db090e28e42ce87a50ea512f63568e4910ce228c5ac88d688d3030446984c50486092c63c8c990c5d0fce01f858517da16bc32a840d0d4e20a459982770a2e178c4c9822516c1010602086ec84c311a44ae88870bfa2412088cbc3019b149c690852081672b3c6fe890304c21a040884041808202cc6bb8d83019a13cc46041f183e2247a152c5850b0e12ec5a38a5282d713cc25e8c99075a294c0dd8060819b378c2a880b3008215846bb8275154629040b587cf06f22a7c25f82a5019909361f9891a819b258c47c895912e2223c4b5828f0bd6369406688ad03120932152cd770f9e00f455182a5148e1afc52d4a9f9626060415a4a5b88260ea46824a4786f22bac1208c6b139e183c3408a470d5a228c4ae8da5110d291e356895a854b184c36282d51be905ae551827509820eb45848181030a0a941f58b0b15ce0c4c110816a854b130c13a86130afa1b1436a82a506252906059804105be1b1430688c1959e23040f847cf8b0a161c3e74a1f84ea0de468548c18d02273c35681108aa335dc2a8883b8662378a3d8c95d110e1d963198acc8aa7224446088b11186369443a45519aee0bcc50c860d0b46378a0f8c96312b225344b8890d107625aa059c7651c4a16cc2d886a503e201046bb84f709e6310405985510aa61ec4014834713be296c35e82190bc902ce0878997190a161425d84350116013405947659c4a16cc2d886a503e201046bb8b09021e1d942c28587001a26fc6f189e1821e0cc4063837901160c5409880b2937f2c1c4c6c2df1bc51d9626084c30eca11b4293475b8982130c1d5861f9786149a020cd77008209bc4108a150d4e20743008c411ae2043c3a089e10b0e374c0068c0103fe296c62f833f0856187c315404180822b3a369c225036915f62608c790a3d010602086c70dd90c5e13e80c706f20dec5a382b084bf030450f406d89ee1654594837900d9010618b8d770082097c4aa433184ea165406082e1165216145858c1a84bf0cc4353825f09e62902198c6a50afa043c19889e10632358454f457d8b6e16d43528b09006601dc030803100be017436082b10af9097e12f86a715460314005898d0d621d6a12fc4f714821a9c40e85b7161202ec0878331098627846b08a5a808335dc52386ed1aee2bec18b825f0d4a16d42db804109e62c24087833114b62a7c18a81ff0b0e0e0a198c6d5068e10ac64240419aee0c5c12f85b70b6a00ec02086d30d822c2408789e100f2326419884c50982296c0a781ff17811b4e2db85b50d4a2bec4df810f13c201e41988a5b153e0c54013802f0b0e36ec0ef43318daa0d1c3698330937f2c24019805f0d7a363212fcafb0d4e09ec52086bd0d8213cc01d81c7004e06cc025865d1b6a097c69e842f137e078a57dc27515460b7c40e85b714fe1a2408780c706f62784578c9fd056129fe01880330561291e37682f309ee1b143068a410d4e20742db8b090176043c26289e104d5290613d827d16122636218898d13161b445ec498d860a334c4c645a389ee16540608aa30b0a326426243178dda168c2d78655068e0c5c36b4a0d8bda26e24d2c88f198e21c24a9c78914811f5e17887d692a306a46e5490392a6253c4a089571206320c4a848dd852a0c623a0c10f153e1d04293460184de0d0c3008de915e600cc02f805d006232b23a0c42b18bd187e3378457134911de2188a7f141a091423b8d0c8c031ec4668865b0c3d168e2d78657085609144148a7f08ee108c293810f11b907ee2d782d516e2207437685ff0c9e2e3c5e88e0083e309bc1a1860115e207ec36885510aa61ec45238e6318c2043c52d86bf13da07c42d185e483f70d0c66889df0cc61994083874113da222c0fd838302a21482578c601068609bc16a8073171e0a5c52389df020e222a300c5af0caa291c28dc5e3023e177a18bc7b103f236d4300851b062d134e2f88c0a8817134c67b84d0871f2f4c1024363881625da129c36304a60e3a575c27505592b562ee86310fb9236e2ff88da95771a4c547839094a709d45294aa19796097251fc507145f183466b41c588620712516c4310c5d0f8e1f18456935f10bc341881d135e0182513c275055e341c15a49fb855e0ad416f81c093d3141c30486c4933718145e849738dc2257246fc1a9171e071e0f281e10476071a46dc5af16f523665f68a3491a70b745b448cd92b219544b548cb948221c2449c6b7119120ee339883a80d70034008800f00d515a6472831f10fa0c044fb8b1888a3114413444cd899a15a208ac013022916f627085bc8b93004c449443f9c7627a2036c5871c31006e036801a8437054410d428f8d1a0a3a1a0c0e30b91094613c8d24848f0d04123406f80de0942038c071087d187e30f80508c77043c31d439d858a2d32167c2cf073904566ab8114912709e467a43578bd631ba1a9c2cf06ad00ae13783528037006c015421b80c6086a1f3c5f507cd222e1378af08473013c11c4877895a387a42bc4db184918561698614909338744cb471f84e2359a2e4c2291ae509fe3588d54848f09b46364203870e2c420eec5b31cb1076e2a684ae83ab09c46be419988762ff2091c3a71879038e114884881c319541db403f807e038400382030dba038c1238d770246378c1368a351c52) (ReplayFast.packedGroup 6 0x2c3718019001605ec36f80b282f7378c00586df003235dc014803f0b0e16142b382db0732008c2e4817b07b60d4c2d88a9287b7382c04489550d5a10543c1895d11ae39945ae439985b62c1c30284f7097600ec5fa8e57168e0e6200ccd77005200fc2c3858500161b7c00c86e307be200c1ed8de287bf200c50540199bc6002c36f8d77005200fc2c3858505b6006437183db9bba0dd4344876b188220742da843108ee0f8c54a8249809a012c337401980160b6c6bb8029007e161c2c285af0d4e2dc413b80191666377402f837508621f7c25f824880330f6c6bb85af0d4e09dc5b8800b0dbe2fb437182db005200fc2c286c5165a12ec4a488290cae00641ba824985660904124862e87b735dc2d786a704ee2dc400586df0dc60b6c014803f0b0a2c1c30284bb17ea1a2c509801886632024415884b0e2507ee01a8031099101ae36f800a805300a46f140198b0e16145a48d9f0eb201ac67f884500321d141ed85f1090e30c456a416b89e62faa014c00b06de00a436f827505b635dc594803d15d61a244f58aa3061a060453f81c1103a0ea41d6824106260c7437180b312ca2b3c279896f0822159c23d89551c1a14d43f287a50b2e136c090c61f10e100a66bb800b05b627ac064836f0d122bac0b58a1f19962d1c4ee842d07da149c28f81070dbe1594227845308f21f7c37185608017378c00581210db635dc014803f0b0e161416a833103f610a421a82bb09761b143048e7111de221c4338e6505960f7a21ac4f70c2910a613682d50bfe2e3c36284bb183507ee6bb800b005200fc2c28587066209b436d81fb14690cc630589c5097611a2090c1211bc5081e3058040824300a40058d77085204844aa8331040d0486305812088531b6c0054331897a1dea103c9551aee008c3bd817b89ee081a090c0410b1500a60148de2819f09bc35382a5006a043c3a08587019e003404582930177371c18c406d8986130405d83e9061a33c458440299aee00a4279800b0c121b1436d806d04ea2a8c16a8d6d02f6048452d8d8307d60fa401a8b0b030a0c4c54f8b01097e147c6868435088a2d3a090c27509e616c42d98b09024225ba0bdc2751aee13cc152881d12de3824090c9e10f9d00a66bb806d005201a66f1826f0d4e0cc416a85c919ca05ec53f85b11cd632ec28c88dc8053002c36d806d1aee00a448f88f9129a22b46f1833106c500a66f184290052002c36d8aa315a601b46bb806911de23ac47b88e311e2105429a8d4911da16c42d987670b8a0482034c06d1aee25543ad88a3113e225c45284150a6a352445085b10b6601a424c8121821e031c09085268eb702245aa861f8d5a219a014c06d001635dc01484291be917162c3858504ea33f44f087668933161c2c282751072278403444299aee01b441d43178db625da036cd7700da13cc1f98de2852b2c240658ada80db0c5c005860b1aee1b6c0368963123e25344bb8ded12b2243463f8631093209bc4e282eb1042010457d8429103a12ec01d80771b9e071c087829501151266005860b0db601b44bb894d123e35dc02086c280db01b46f1442984de207441086a70e8226bc02f805d09310a9613d8b7282d70b7c50f82a50f9d01b618b800b0db635dc03682df04ea182c5518afb0d8a29740b582a50992187c64e8189034a066c01884290a521ab448b894f120a25844ad83bf0c722ab44c085c48c3f35dc00586db00da1ab448b894311de219c4518b5512c10a9616f8a1f054901b616f827504be01b218bcd7700161b6c18b8de282231304261875b07d6044220ac41511f6136c42d441589b2138442e43118982130c63c861e805316bc46d864f12921f2c18885270a4a2d24014431784ea0b7c5518a1f0b6216cc53f810f018e1a24045837b062e21242c287f083871054209844d04d1002e0058de280e71834020c2f3143100ce30282eb11bd002e37680411aee00cc00584f3097a070c13682d519ca01cc35385c91cd605ec6c041c38386238448f88f9129a25c44478871115a096c18f8cf91a5d12f627980c105c228645608206801700cc0058d77008200fc2c385850f9213dc25d84bd05770aec4de47c98066008c00580411aee081c25e856985aa01cc2a8c6130d8901ce16a80730d8912f613081c312c6247c47c894d12e2223c438890d115a0a3c01c816109b6025460687c90e160b0c06d42078c2a030417085c9016100ce6bb803309e60fca019c2df001635dc020803f0b0e161401984f7097600ec1038605118111a64e882bb93fa2792103c207037a34041594207968e3632019c2df00162c1c460400b9aee010401f85870b0a002c27987cf07e611a451a8033040e0aec470891f11f225344b8888f10e222b418f8cfb14610aee04480411aee002c27983f3007e16142348a350c1e161c3e780330576081c25e88990ad2233a25ecd77001613cc020803f0b0e1f3c1f980330b0a11a451a84bc806713cc06082e1098a15442e483e9037e00ca234c5af0caa1a9c5b8882904ee10c458443f385be2faa005c0411aee0fcc2348a350c26002c1708a18801737d448f800b129911a66bb8041007e161c2c282df08d212ec5e4855185620acc352827704f20e04121824b145a017a234c2df1aee010401f85850ace1f3c0de84690aa2208413689d1103a031c53f45518386)) (q (ReplayFast.packedGroup 6 0x22ba46ec6ff05a31ac416848db919e34da465c31f1696291201ac03509d618de4c686c485a322ec448885511622c0c45740358dba1b7c275860d0d7e00d46f180c1167229bc4698473101a076c5f3858d14ea0dfc0e982b2855714a462a41f584f607d201ac60d09d600d462a88c103ae1b540d282d11bc500d635f860d0c0a234c46582ab04da00d40eb86d51c7d00d627586df0c0a183435f88d3018e032401a84c104da1b7455a80ab0c6e2f6c3f7ce3f00a118de1368455079a047c6688a7f0b1a332c0338abe806b2ecc1d283f5006a156422a8067199633441c042ab8c1a234c30288cb018e0aac6b58bb3009a15640128ab4855713ac302860d173a236c46988cb01920ecc35f86dd0dbe1b6c2b3882d0b1a019c15584b10a52156436883dd18f625fc551863712e225344ac890d12c621c44b58b3f0c661e843d78aa88557031c01d8025009a012c1ee8c7b04ce005c0d981df05561a9a31bc6810c1e1ab44338e491286228c46b86d90fde18da46dc72f0a9a2db2469c4eb177e26d2465c4eb1196233e032814f07ea35aa465cd37019612c400a855907b923062598c7500fe00544da8e53098915162808544862f36b43c4891f07ee087c46088cb119e253424e8535062d233e37088cb91820fdc10f89590f5e25c423488cb129a1b7454389769197247c3c4803f148624fa460c7af1196233c4608976919f247c26c82109197247c26c86e11299230648f895912e228ac4b1439b94ea0e6c59448a183420142425c6e311f121260d5805089cb09f42724845832617e43208baa90771d3c51c891e90731b7c4bb482b9a2624f44a5852b123920a620a890109be218a3e8c8a1126a1f444a0480f8812008a404cbdf01521b545ed83d3096d200e67b8de28baf175c3ef883101560b545048e210532176409a84b68fbf126c40c8a248ddf1adc51245d784da35e41e8880d09d62b2a26ec2d5112510fe05582ed0a02353c078400b83120e1c2c8800b12c6180c2ff85d7121a25c4243843f09ba1bbc41287df0b3e058440188708fbf17fc4b8825b0b22180c48685e90f421e8c39b87c319d630344388671051e13dc3ef8627098213142378b2e887f06ac4b181d718aa2092005c43f0015200e1c3897102c613dc48f86ef14c2159c59b882e8ddf247c2c8852b127e002c377401b8f16271c3b9879f0802006c2cf479b8f3e1e6c53a47fd893a247a26ec90d123e137426c897504231b744a6417b807e0bac456891f05be23241798871012a0bbc47c82b7127e025c4a686dd12ee0cbc298817a812f22b447c8871123e20cc408859102c22d54295873f09b625dc69689cb0f1e271c36d856f0eaa1bfc3cf8971012e094c1088a368fe3247c4988a2518aa2ccc362447584de0a6463080ab044e0142122c5af0caa1f7c23a868b18f209123efc5af18f2189a3e5c32f04b630141c447c98b5e2f842f181ab034634c422480508f07257c5998c55007d087e48f821f12b114f6323853c80e301c455547038e06398a3bdca8f173d1d9e04a86f8819b0434066475b91de24146068886830b00340c2475991e2238c62b88ec86170c2c48d43ab8756149a3a2c241062511b616287fc8107020c62043ab88da0eac0664199878626cc0cc47419a3a2f6c6a54441888210f42cb463b826218ea389c4870ce61a420d0c5b30342177a31dc9df00a21b5c11285de8217042c066433f81460cfa272c27b18810cfe13784e5067e086418c461597ae070a2e7c2750805171616188508b4709dc4cf458b865e05ea2bec7af13dd15960b7812b1a9915862d786f08aa717e463e454992ba1ad44614545813a12ca27fc50118e202a417684ff0a020bb44bc811f0d89150627e89f08a3f39b446b44bd8b9e047a25dc7ad090e2ea224cc12d02dd0c064898301123511de031805d04fa0e3a234c97112b217dc486444b84362b2a1c7c38f0635111647c843592e2223c5668958885b247c465893087bf013457f43db8fc21e2424e83bf03f507d60fa831886b323e4595888e861b02ec31d42219522154a0fdc6af11f9067e4d18e2e830b004400781fa822336944ac40b38cba1b5a036c06917820f7a034c2df143d00fe00c86e5003235dc2bd803f09de03ec370806d04de1a9c1d680b313e201a2059c0190af600fc13780fb09de15f463c85450a920e142938c5f021e398c0cf803480db00646bb857b007e1b7427784c301f601b408883eb07d202cc2b08d83006a09ec3538185030236f45e08dd904f62b9c189831b04420d62088c0191aee15ec01f86dd00da164c56784ef0afa14a40888dd71bc6168c4aa86cb0fc21ebc1868963121a25c45158958861b187c30782c50a81044600c8d770af600fc36e80b387b6378a036c57b01f613bc4b6830d00da0fa44b78111016600d2186c57b01f613bc2618c790a4e043c1868e24885317cc52c43e391ce1adc45843df84ea0b7c52989fd055d0d4e1a985dd089601421edc275103a0a94620810f1972149c2178dd2873325b413a8aa30b620c346d043538bc2089c2ee41c595b223220bdc2b90df102ce13e8a1480d7018c03281c480530bcc58340199aee00a401f85870b0a002c00c80b309e61b8c0bd806b1bba199c401816b0d8a047c6f184bd0b920dd401e876b18820fa42088d0f04d2113c026880e82f7002c6bb83df0167) (ReplayFast.packedGroup 6 0x23e44b88601890e272a2e9c03f0dbe15722e8c54f007d16a627d834309621bf4050c0a11881157e65089971881137641d87e089ab247c4898911061633ba268c03f12bd13366528c8e88eb09b416a8c1b00c605340e08cbe825b04b40b64293811a0a4c5c6849e88cb08046e444558a5a2ed457043439a6a361a19fc5df0bba06ac1ec805085c702ac2ab84b0844f089c0d742398d5e217a10ec6cb12ed0866480856d121908164ac89410ada24d20f3c3730625076e0a88ab083b30b8c5878d750fdd0406080852482ef1abc47341039aa637ea057c3d118e90216243852d0fb9017630187d907ae3164017c4170b522dfa015ca3919c222c2005c34304de1b7436f86db005e004c00a808500ba002c0518177053230bc16a8c590d7e1b0402784b3067e0f74084861500ce0e0a005c08500ba00bc36f800b04de0d0c0ec851900fe02ec3538d7700560e0c0328af5143a029626184f3193100ae1a1800b0dba1b6c0178061014a02140ec807f00261464015809f13163344294826f1aee12e416a89bd146a0a5c0e889c502d6062426586ad12b22894234821f139902166bb800b068609bc4a8803d015e018401780130dba1a9c50a802b0206021404089df0532304c66886bf0d82174c2af844f082e36ca015c26f06860c64015804b03b5029603086db0dbe1b74005826f068602940578a1511de219c4b18917128624dc340816109b614ac2b685990f3e1e7439487e90a261b6407989a2814b0294137802f00c2004c36e800b06862a7c0bb81d9011a146404f831903b600ac4c58cd110ce258c48b8943126e14a40b084db0ada079a0edc04f043a157c66841d980c200bc00986dd04de0d0c617804f0096157c3a0417780ba00bc03086df0dba09bc1a180a314e213ac01a837f1cd632ec1c1831900ce021464640a580c200bc36f86dd001609bc1a180a503b2028c0bb41d99242248c2ba84d1121e14ac4bc87a10f12127c0468177959602fe16a8298815f00bc1378343014629c414c81ab0d82075c25840a58dba01842ba802f001609bc1a18a9f0d5e253449f887102c21354052891f0a561adc2cc88c90f420b543c48464814b028c26e829880c300bc00a80130dbe00fc0528997190a32243008b4480bb00bc009826f068627b40408239185d00be36d800b04de0d0c02e8cd1005e01844f98299015e146456283190c3a3892030c06100ba33443328655068600bc0058519005627cc613406184de01746688c130ba21a9a017c05d19a20d0c01789df0cc602ac23a8c130d82176c25b402f80c2017466880bf005e334436d81770cd6115462a81db0e3e1fcc35f8a09159505de4c580ab096100be36d86df005e002c13783430d821af427e829708ea00ec0bb8cbb0cb6081412081e2817f018402e8cd1068602fc23a8455025f31546bb40bf84de0c6436084af09621154343406180ba33441a1804f13e611d202ec00b04de0d0c36880a5186601740eb821913e60a5a02ec70302ee086402e80bf00c216c435340bf80ba02bc0288299185e114c35f8a00814b153401f4061809604cc617400b84de0d0c176829901360a5c628803f014a07640bb82190dba002c05f8aca80bf09bc08980bb070629f202ec06100be017400640bf84de0bb414c809b014a314401f84f7017e018402e858d025d02fe13786a7162616d405f81130055076613783431115002e36d86df0dba09bc1a182ed0532026c0528c51007e0a5c0ec8abf02ee086453f8051156624c448f894d127e23e44b884cd1976223c4ef85b1079e002c2ee44cd92a228fc4ac890d090e1332559c26f06860bb414b86dd0dbe2aca55fc26f068631ac18c837b02252ace45481d999da13dc0a180c103b2203c26247f384de0d0c14b82990fe632ec055888b9abe31aa38fc26f06860bac38f8e3f053211d405180ab0cb6222c0898063029208146354a9f8dbe2a4630788f883872c540e14a878a562cfc3c38ab894cb190457049cb82c213842cf442999da13dc0a18ce90182074c40784c684cf19cc21442238caa16bc5bc41858446099a008c98b0dad003e29589ca801b33fc00686b31b21003653284ef001e00440068c39030a00fc2c64a65801e385a52ec2f314b71b1430586ec862311cc1f58310948f12cc2298ab4948714045174027804e00bc0ef4a41923e14d44bb4a3d84da351a24cc90d112e238c24d885b007e23fc295856d17e10a1e27582ed087e02a44ee80ed01e21b7c143414385da09b453a8b2902861262518c6ad127d28b63568936945725344c084e10bcd288e16f8b0694270f4425a80e30bc527f64e48291151a2c241e887c90df9231e2758c550962234c48e8d370b0e130245ac52d0a56231c01a88b48bcf096c2f88487007205842cf87a10f461cdc3b887c3039a0ffc2f384d293c32ccc5d349dd8a0210fc27f816318e2114c2b149d189f62eba4d7c04b0ac5268e1ad8a7c93271a7c06d4981961a25da4bfc7710f31255e55989769217303c250890b077e255a1b2c8b906ca23a24bcc85f12462994473494b85aa2b2a49ec60b1389247646983f500ca34da481c2e11672288c0608a6f04ee11cc1bf8af091bb2f4c6848314917722ec2b688b885a313ac168808d096214a473088dd0fcd23de35888b0915f23e44568a3d12ed0b4616887610d621d3c44888b1166a))))) (q (q (q (ReplayFast.packedGroup 6 0x16960b0873f0f1e1ad437f8a4511ad161635a88ee8407080c43788948af72b8c12941958c0a010401982eb0329158601a8ace833b06742d98c411bc6031c529453f806a00fc295850d0d5a14fa195c6db0a5614fc2b68bf1065623ca29fc0350db6025a28cc8f1128a21a449c88a50a562fc42b6896a833b00d43028967188206744d8816b02f60b7c571450d90ce24dc4a1873f114512ae0bb88f889271ab4447446b8e460362045c08b1881030e5f888668063030c0184447934a22b2203c2eb053110166d28d2286230c44362439b89ee0bb41368a7501820e6c0a185a50985070e0e184c08707005c2d98ad6835b16cc0d6437184e209cc620409f813e3102188c4ef0dd90b2613e85af007e0d1c2198b6108e2063c3dd862884fb16bc3168a5f0f760d1c0c78b6080f3157422c807900ce11ac11acc350c55089e4bf87a0817b0b7405e41f38c160b7c0f3ce050d8901de4bb894d127e26045708a7717f500960d0890d11c216ec30b849b137e223c0128631119a193c5f0865912ee25c4406832519b617f41d987e10e9e1dc403b84b11a6a253437684870cc621c4270879880ef02340538407050900964df85af050217741ec802512ee05942a6872f0c762d82012c5af0bbe06244df888f11c2126c01288710cc623e41618b910a5212c4053809d00ed009647083250b5e177c0c489bf111e0b1c1418b910e9e14a43f084b10d9a00940258cdd00ed03ce37086e512e2329c47c40258b5e177c2ee8281035a03cc0128164834313f42b041658b5e17742ef8a5f0f76048e09184710c5102be1408959015e05920b8c28102c902be14089590936336416f88c9054a285413e8c410dde02ba0b2c5af054a2854596827d07a2310209fc6c50c121bb2092c6830d0a3772012c631002e004c25585290a1a047c092813f009e012c0d083dd004a25643208971088e124c0b2857f0b5904fe255850d0c62047c0928529027e25643208971088e349c5b5413f89561434318811f024a164422180130a52126c426881107b201dc343811713a614fc2bf8649088e25c2092c591088618c4363849b109a20444b589570c7e068429f8117068503ce36484430a521b1c4a689810a7618c408f894d011a1b1c0b885b7027e03cc0928131014e079c438828513ea1d7c35589750d4e2dd40bc88c90bbe345c4ac88f90c822e6209fc6c702e218c408f84ab05020adc09f852103e6029c43882c90d8a25d20f9c631023e004c255807712b219044b881f3088d04fe36381710c62047c00984ab024a2d9403b89590c8225c42238b6b028e04fc0a58b9d01de10142638d7682e318c408f89571b5e0f640d0868681e718c408f8171002612ac046884d1022185c03b89590c8219344b88705088e1cb46f580f311c2043427140f3850a1d2c380823501e614840f9c5871aed079e47084651b5d076e0db81b911920b8406082b116a60fa44be41af84da0b845948ce9140e10a20a4cbb50d95033e28186ec817716ec3468435111e11742fc8aaa814b0c5c486405f814a079c137806703fe02ec189837904962f0c02f829d05320a9435380cf035e089c2da84eb009e07cc01f8432819f019c13782a50d4e13140d782270b6a033c027843303e5017e13780bb03fe0c4c1bc8bc300c60204092851900be13ac40e89b50af60a9470440a584de029414b829919760c4c18c814906223772052c1e704de0b543328cbb04020a7435385b51882390c040831506e237740a880a503b50dc60328382862302040928519022613ac2c28a351a71079e137849706720b9c65d82990626079c18c836f06e2377404081250a322f0c08984eb0622131238fc32f19511c0e1bc8c068dfb096c2fc81ca8da3140417680a901d9198e48f865b8a02174e17886c480ef12bc37e83d917c2228403b44a58a521fc458644998dbe0e7660688f885f323e412d816109b6164449f85750b321e7c3d487290dfe144c3e282f9173d0d96295893e84a7094c48f8d69006a2b2a129c49b02f6094a196c6df11f1094e0b58d76840b1e843cf878913b6242c6618c10834f1ad4451418f807e15740058593031e25920cac16b0075063e5678d77007e157436d85d3001614a40ca8097040a196c0c788f317e221aa0c7c03f0a52157400585d30db61b446bb8acf032a025c10286d506562cf442c832d10b6105453084a5093a1e7c30283b30e5217742f2851304a61a942d785b3034e03cc0c78314865b13cc1f982528657271c3cf8a61093213cc1f988f704a71ac4331409791f224fc4b88871058a1cfc04b89c711921e7c16f860102d61262102c56d1276218404a856d11d20b140b084db10461ffc2b9820511fe13cc1f988bb06ca0e74196832b093e1e3c4e386ff0f3e094c51b42058c02337c3d04195959e35dc01f855d0db6174c29481c905e601cc27b8a19160e17a43818205032a190e2b68a2c832b23e44b8890d12c6087c55c84d9090e273420e81950037190c00d47038d6e25c448683170f42298235bc6ad045f2574482822f129d19ae35689048ccb0c6418981490705198e4488bf110a9129633184a50931198e43287d111d9129633184a5114e2a1c44e44a5877e198c25288e9150e23ca331c22f10d5129604a816117de129232dc89d11d224cc5f888608c3b229c429889f112a180444b4615929a) (q (ReplayFast.packedGroup 6 0x108c62042878d4a0ac40c08c1a8163030417080230b92050c05840a7814e153c2584273887e0142068c0a905da1404011843f14f61b440a084d3050e03445ff827307b22f7441a829a89a71b44176850114f605042a2816301a112860548a5489070304469441b823e201c61f416f81820b8413a897d02de203c50c416f855e03bc0768d1b014e05ba143c2ed09ee31c414385ab14f510365408a3a87f718444b843a787661bda1ccc52d052b0cbc51d8a030fd5094601a8250851f1da43b6872d0e2201240f6856f0a5d01fe01f86c50bd201844f087d90bfe2ccc257852900fe25ac4bb8963121a25344b88635090e0a3c3ee407f807e1b1459984af0a5212cc03089e10bfe1bb43ec8b0700460a546f1808900fe001c6bb8567118229d40aa83990d5225521ccc7e50f4a166c3568b2280ff0dbc4f5807f07310a5601f86c5166612bc6a98061052a17fc3768349035629446f1438b848a184a14ac03f13c20a54370861286cb354c25784b11b5e0f4c343432b81522fca184c4fd027d0a563708244851b1edc4ed863919662ab430c826f0a52106454a427d89d624f2122c03f00c2199c13e85e90c1a047c0308ba712ca375c122828d1ac6315429486cb0fc61f0c14a896b12e2258c389890c852b375c340866b149e1842146c6af103109f64c68061007e09f41288d7684fb00fc27d86c484a313ac36282ef0dd9091603089548407080c42a8891058a22c2110c8f9115a255c4c2410b8216149c1c58c7482170054032810a80c3018401f412f85d625ea030c0610a9a04ba030c0610a9a21dc06ecab51aed018636f80dd11f205dc2a686df01ba23e447886db11e6018444a86dd006a13ac62a8ab510f20a346d7808d014e04340b7824504fa23b411081930df62a2206ec6dd0a9a1b7c06e896b04a21404257872f1b5e029c086816f052a0c2413ec0c104f90a5606e88a912d5094606e896b00c20a34275892881bb018436d80dd12e2094414684eb1921094606e86db12e2153428084af0e5e027414a832b18820ea4128432b9206152214ac6db01ba36fa146c54d1be509465518c4e81bb037427588a904a1037636e854d0dbe0184257872f1b5e041c0868b6502de03746f1827d85c22a8c36280ef081e12f206ec72f00c215342578daf16ca037436e8251021a1b7c083816f1bc629d4454425180c2153445687df095e36bc083824512b209444478da504f30a3c4b14251806a2c12122c3d913be356a111c987108a1f820cac6050329082e1b188f8801f253448f893f001e21c20f1c75f1705069e04a8a3b0fc21e2424f84df0cd62432065c15f12aa2b3c0628121019639843f0874f0b26060e1978a3882bf057c42c85c510a5057e0af82c7058a21e20afc895059621ca065c531146236da062c8e510b2238c26f88e510b2225428588e8812f0d9448f40878d5a21c2041c0330db616bc32a8083010e00fc04b86bd0dba031432a85af18f2088c5de8626818b1304262814f105a16342378626812f020c2d786db0d7a091450a8a93098213141398c4c810f195436d84eb142a021c62a88c1101a002c3e440878b5e0f444698087187209dc0c180cb0c5a18a40318daa8107195401986dd01c2025c06284eb0d8a28541468179010613943978164818b16bc32a85dd01c210344a4800b16ed025e2d786550bba03841e883cf074e1034005827c806700d430286dd008203142d8813d0076025c019865501c217741e783a704f904f600b801502d613cc1f482df098213140a78294812f00d45678605008200d436e88290dbe1b6c01f80c50b6200ec0198519034e025c09e81e302be14fc430415f8e7e057c47441e3914e312444e88970a56121c2f8861d093a1e8c1d987c315d1057e39f8095058a24ec47f84a10ce6121c2f883b30bc217740c486310d221f043a78a62827b1b6c01a86050dba010436f803f018a16c401d80330c42069a04bc6db006a181436e80410dbe00fc06285b1007600cc28c81c90b761e143c787b50eaa025c4a3886311d620044218933102e227c162813d0312177c31889df0c3618641058173016e1cc408b841b0e1104f6531889e812f271c3cf878f0e161e2c3e18605008200d436e88290dbe1b6c01f80c50b6200ec0198519034e025c49d87ff10462104474886111fe2274339885702c2121c2f8860109a61674241815f0a6e118409e89b6812f271c3cf80c50b621814020803b006600d436d803f0dbe1b74295861d03c621ac42d8a610ada025a0f1c6df0db603142d88605008200ec01989c70f3e1b74295861d006a00fc19541a791de219c49b895d122e250c482850d0a56069a019c60500660bac51e41958b660fea062cde3032a031401a86db007e1b7c30280410dba12e416f8a23037605ac2658c4104f21a2450a835b03c61ab4512893f10e2243429586150f421e2439f849f115a023471b41e391de2414433893712ba245c4ad8963090e05842b6852b0cea167c4ff86d8833b15b40b08cbc832b1b744b240c58dbe181436e819d032a03120cec0410db60b7c0b5803b03c6363411e876b04a231020cac0350db600fc36f8605008206542b0857b033a230c45888b910aa224445988b50e7e069e3c38600833b181402086df032a080c0ce8561006a00fc2c281a70b4a1ad443345a582c202542d288cb11a1) (ReplayFast.packedGroup 6 0x340c3178791040e1f843f680a50b5b1a0436c45ab8a92130c30945a98446223a261c4c30a932d0c6f144c389de00a401186bf1c620aae50d84c2854f18d4153420793b61eb4651875911c9034e3d689db0b7e1b2c1d982aa81a30ddc2a488bd01a2034c45f8a430bde21d2069c6e3116227a406982f305da21d45fb87f481a3152445988bd06ee22fc2f686e311621acc45b820701a22c7c43a45498a020b8437186c513d2182c01185490b262a441bb8add0a020b8436285e917ee124c44343778d8e0dda274c58109d116962c18bcc8b3b114c63d42d385a62f722c2c4eb05c20b54460457b89d61b1450482e1118115ce08f8ba686ef255c35683768ac304344c4454f8b0e377a1bbc94f0c72256a101c4eb1642080a1bac37506ee37722a4c0a90a0210fc3708bf2828f15240a380128a9339340a3801489e313c44be454581923312269c08d172d0cfe2ef833f0356068c26945199042028a285ca0b1aed02c627b80b089eb180c502445182aa29d2134c0c711a506b61eb845104d228142f2804f0359134651e8e37171e131e2d880a285a30b7c52d420389d6081c49e86e304061b84168448d94be146a23bc5010d89096626c85f7077e191412c8ccd0f7e293222ec5f70c8a06442e3442399d2204c0de8bac881b15cc64d440b8c6a19d404240ad815a119c2c084c0833f09840cf4395899e38e21c5c2c30f950a9e2f9839485230e2c4af4195802e065212fc27704bd069e0848476834309c4268412f84e204ba089c2750e05028e0518c408213042462040c7818e310204ec09d1881026e04d8c40821f043c62040818102310200ac0150225004e0098112833f221c433890512ba285c47741878596179a0b4c8810a6221f20b3cca5182104e61f584f5098d01de03b8d76825724fc464891f11f214c415c840c80ef01dc0048605069e029c32a864f0c620104095882b12aa059c51184cb09e61b2c3f087e30fca1e243e187a509aa03c409c8c0f133a1cfc2c94139827224fa078c0f110e1059e32a80a700ee04ac004834f0c9e18c4415860500821b2c3f087e50f121e9437682ef1416142c26a819f115a24fc438873f129904e649d8937126623fc33b8c868257002427789be80ef0024302834f17c2193c03b8d77008213ac4608a2311a609442ab8be5123a34dc2c18d6a815f02bc08340778c0a0682004c00909da193c5f08de3001204e41a786591aee134c0b3801309f6155c5f28077120635ac3e9812b08ce12320b3cde304ee16bc5f080090272155c6bb807718aa160c2c085db11a635941538186827304e432786550dd904e65f08de300120b6c6bb807789d620342ea86c4801319544aa8025069e348c0128de3069e029c32a86310b5e002467b8603159e1ab449b888701c6219c6478095058e1f843c4874f094614341d986e50bc223bc0c4871e80130094053864f0c620984004891b122e244443e88fb0cee30640428ad111c900263278261004600946f18655014e2f84318807700121ab4433816914ea2b1a004c6310c9e19545f080a71bc60094011826100ee025400484cd1276220449b867718322eda004c26109be1b94484890510f60024471407790561b2c3f087e30f121f0c03b80d3012a142c6078139127501de41586cb0fca1e943f187c301e20fec03b8139926e146449940f190b6218c1488b4080ef1f843c482e100ee1bb40b38a7501e2102c0468c0e80ef13dc6bb40259bc61954053834f17c2045c327863112ee258c456893f004a01dc48f85310272132c36587e10f12303c04a887102e313dc5824139927e25dc298890d115a258c4b886cb0fc21f943c487a5027225344128a610e7e159c59b8870827325dc36587e70dfe1f8c3e1897112c6223c2f9884d1066164437288f908460cbc60c82c304b61f2c22e867b034e04e41c84077915a009448686550c9e029c5f0863102e21754406849b00ee25c20b8c49b115a009448686550c9e25c4053863102e21b1403bc4fb00ee28920b8c8ad004a243444786550c9e25c405382b705c20b6c0b8887111f2041c27d8a2a804b029c49f86550c62180c29f84fd02e2009229fccf710e225dc48f85310a6e23e4365832f09b914de67b82db1416338c216452f812a137c6074519970a23fa285c4151052244a276c6030341134e2ab85a889a3068c0c3448d8d8216b2232c503091a105a211c5f315561f745a888f88523218c2b68860820b03cc43840e39b6e245a053c65901c60414053842305220062211c64f020a1954373438594822532148c5af070a2724148430d96e22dd4620419f8d62067a053c6550c9e041454c8be1061a1344053850109da24b2186c4d10caa193c08286591aa60c343738d7709d61f3c5be430d8cb2038c1c28d530caa193c0828be100ce1b9c5bf826b1aee13ac6dc88c716ea38f2148c29118810416186810516ea23121c2c43107a2040a082c30d0cb20e140828c411c223282082c659070a2f8408285211c220c3618686590cae1a1c4e8803e861b19641c28ddb0a41041e01288ac81c7038c083803e81c7038c70886550c9e1b9a083cbe1020e19646a98525086204ce2728a1481c72f8408380e308ca19543278659162e00fc32b8d5d0dd1038e5f0810713aa139432c86550abe108c62080e302660c32211c55f085e149c094810f00a2))) (q (q (ReplayFast.packedGroup 6 0x89e4b5896312e218d44868819157a17c449887bf01a633644ac4111923e258c12e81110556223a088c96b12c609e4412850112c625c436f88f90566044407389590c662a8435a88ad119209b440440e78c060f5c4ec80e71aa1044647c81c912e2089c45681ad02210ace4b181c90a02008c35a88c909062ce453a880d17cd09764b1894d123e25c413c88710556223c12e890d0dbe086212ec91f12c609e44b8896b10e20aac447825d0d66289401e82b3115a1b7c0d6811111f10ace4b18971111e17cc4a6896b04f21b7c47c8de305960584504860312b218cc3498abb0f820c743d78a8514a10aae01a882484bb25c412d832c843323e42fe839d05561f1a0f8c96b0616086412e82b3010f126c043825303e2256436f896b12e218cc4b1888f0be609e447c8de3154222b4005832b0ff507c60438253111e126c4a6809712e207c42ba86df1bc633dc4388d2d05f20d2a0f8c253111e253424d897109e61b7c47c825b1bc6282467b88ad10e234b459e85670f1e25bc38586ff04ee215c3e28b9f016a0c7418f835b0ff605fc15a408792c6126c0f888250066021a159c94d12e2322c4bb425d861625344b5897119160aca10cc49b007e25ac185821912b225c4319894d093609e4405897706720974418434b80161fea19cc49b043218340f8425d893625644b886330bd2258c12e88ad00161fec36f832b85aa223c4a68097127e25c4319884d102220cc47c8acd0f821ef43d781eb0b82159c2ba81890852339212ec88f12b209743d687bf0dbe111210cc49b0c0a180c4b18e0b007e2c14043c82f0dbe253404b890d111e25c447c80b10432021a185c2e312d625c431a849b0d9614c401f893e85c71b744bb42b380c225da155c2cb007217f40b084e1090e1c9c3ba87a501b61e64300808d14910a8e1708476853b13ac55a859d096509fe18e895084af17f412b8649149909e6340827881d714042b2809d01d509e613c8970849f0efc26f849c847b009c565422785da140421f832a843313840c3421583ba172c259413984ea207409c42138b9a258209ccaa316ea157c08781130a4a2fa46ee8deb152d046613a80c11652306c1438201161604e46cd846f0c5d03f627584f30d8e382a000c001017f28b449f400189ee04841fd84cb09d613cc27b84ef047e093c00080f1076603f448f821f07760efc0108567017e1f8436586311536207a05fc88f0bfa00e4275891f090e13dc26587890e6e1dc439f8c0f07fe22b404683e504da0b5461380bf07c20a6c0c484c9194e031c47c83b10d7a0d2c1a94021967e1e843cf87890ee2276c39486cf0d962a2c109802081fb121c2b68cef0f421e7c3c4877113b61ca436786cb15162994109864700430c7401085130a2204641d180fd107e0f1a07ec4870e7e303c04680bf106e21cc02480390bfa1df41ff845f08410006363855d12120864486887b11f6216c00080fd0f421e7c3c489db0e7e303c3678897023b023411e40fd8542166407e81611649000647d8909154a000207ec59902c2238c2cb847b107a1fdc40d83b301fa1e2439f8c0f112e023413680bf05360c7419c8d75031230443fd87db0e1e144420c84590c62047433a81ea823b03f43d7827f0bf2170207ec7950fc22a2c532827e800303c440d890904321fdc41e890d11f6216c24e8785138e1e243f4870f0f3e1f8408e85130a22165c20686cf0d9614f422d868f04261c1436c872b0ef20854210800101f903c6078885d0616246c43e84d50bfa089a078c49d0f16271c3b9879f01e20a744478b6f12e10a762b68b3f07f50a6630a890c84ff15b42888cef167e11041d1845b078a26cc210424f89de259211fc4eb09de0064689423d863a02fa119cb6511b9081e10381ab13ce12cc14c83d106e1081e14d8207053d088e3488699041e08cc37a41ad87ae180c27e84170826119c0d640bf84da02fa103c6a514260dc20d9c1d706a206ca0eec5b3098d06ce2ad81d713be06ac07d829d0d4a0dc41e885e281f7075c0d5855b13be12b42f181dd098d0136026868d065e0e1c44485f30d5a097a026c2a70925009e05284ef0336009c2d085550aae26d46b58bbb176212ca013c19b014a31545f28027074a0f740268ce71c86234a013c0a503362f9462a8b9d0dba1b9427780fb098a081c2c08583009a012c6ee8d370cde0f7463d80170366009c36282a30d4d077e3568223110d06f64bb88f912b216a44b84027811a00ec35f8613143e06f40ef859302421fec013824f047e18ac6eb823d12ee11b447c423d8c1e0c7c1b082c5050a27dc1c442079982339c71e41bb9a6e399c1ee84b2833713bc17180a5007606ec07d84c50b02160c2d087d51bba2f9469b82d51412184c0de8d8b047a077c0d2819b00a20f3406341bb89de06ec5048de2837713bc052803b0d7e081c3ea84af1a6a378c2d2861304da38fc6f381bd0376139a103c0a517660e942aa844d00ea1604135407589de0b8c37289b500ea2fe2052c0a509de081c01480230736378a12fc8f9111e2b0c4b1424392ee256410f893f0a6231f2103c0a519da0bb43098de304be108a052c6dd0b5602946f184ef0b4a204c2c0806c814b25543fd84c30a921b942d582f309de0fec13f81c50b4a03042788813055631e42b3858103a60fd464c8ddd05661f541ad89a90486) (ReplayFast.packedGroup 6 0x243443880710bc606240798ccf0e6901c6438868d0006017c4ac86dd12ee1b9447c88ad065e0054486807101760f4409940bb923e00fc04a84df02ce24fa038c3b30dba25dc37288f9115a0cbc44782c3002a24343fd8071123e252404a878d09be2f1437c8931127e14a472f4071802a017c4ac83d11bc609a46bb405f85c60054486888f0bfa1b1c2dd805f123e00fc121405f8d1a00542dd802716090056370897103da256436e89770c821b9447c8963111e17bc1fb8591102200544ca87ad0fc61efc05d8070802b258c0f686e10dba1b940de88ad10662044426888f0b220fdc4ac897711f225c4001861701ea09bc32085ef0a0627bc3d385bf03120ecc00a86cd063a0a5c35f82ed18b21194209805f07e21a9a00ac26f111e25c447c825b12ee190400189630bde213440888330fc61f9c3e186ff051a1a6405d86710cf610f4244877f0f021c443838137022e055c1998391071a0adc16582bf06b60a6c43888c9197e1984054809b038200fc00a811281eb096c32085ef0ff60c8c651898f06ae1f843f187db0cf21ebc3e1870113de1e9c2df8699031a10f4244877f0f021cb4388870703de0d7c07a82fe83db140c36e86e50dc225dc47c80030b5e009427a803f123e24fc29888310c06282467b88ad10e20cbc26e8a3a83d318a431684710865066e6e98312833306642948b7e8333134c2c540878dbe072424d8003010e33dc05881fa810f2b8c001c97112d6000c3f087af010e22b40cc806103d22434129888f15122564301819a83d3000c4b881e9111e17f40cc87e30f8609e40f6839d042107b636f819883d307a40cc80030fc21ebc4b5897112b2315c12e41e983320184302819a83332c140438199022225ac00187e10f5e1d3c0f488ad121a009c37288f912ee0cbc277897112c617c44df825e83d31b944b888ad12ee07a443884ef0c6a23e416288af011a12cc5cb83b312b22aa44b141e98dca28fc47c888f054e258a0ccc11112d625c44bb8635010e22b400187e10f5e00fc49f8199121a07a40f689590a7e20c20f6c4ef12e22a24517888e83d325dc45688710dca23e4197883a833300fc49f891f115a1e241fb8317098614bc438411192d625c44bb80030fc61f0c4a68111121a2af44b141118222223c306819904a235a456541998222223c4a68087115a000c3f08789123e0e140cc8245127e1cfc51f887083332354216817b02d5044604388ad12d625c400187e10f5e2a244ac8091070a25dc37689710c6a14dc418409183da1f5c376408780061f6c38787e30f721f0c3f087af109a2044419896b12e209e4043888f0432256431989ad18d217e40888977051a32544d38189031a064421d84970ff607a4372894d05563944348847f0122126c0cc828f078502464a689770c6621344088833123e0e14048803f127e15bc0f541118dba002c3fd827912d625c410c895900c2021c44785f90222126c36f832b1bc50866043888f00061f8c3e1896b12e209e410c890d0bfa0acc185849912990c2e13c896b00061f8c3e18087111e086448686dd056725c42fe82b285570aac4b842b392ee18d414686e50557293c4a6428d92e2296447c425d8dba044210cc60312c61ad446481f1941203f62798d76810f07c4110808700c2089c07e8b04810f07c411082270c0a021c10c422789de2c1210cc96b12e225dc31a893f03e2088400187db109a2044419827913021bb424a87fb01fa15d40f540fd81fa25da0f8c2eb00061f843d7896b12e209e44ac82450c6624fc6bb816b121a11a462b891f006a009c4bb80851299066e36e8087810e0442001c227043207c448f80030dca09742a0819b1609097612e897711f225c410c896b12b218cc1138c2104de07c448f8279111e10d42fc87bf01a6252c659422784ba25dc4b58971044e000a12ec6dd0005086600186dd000625ac4b889770432089e45685231bc908660f8891f000613ec10c822185d62c1a10cc00303e2247c27d8831009323d4504400383e2247c4a68111044221c400181ed0092089c4868971111e17f4243803909c209e44b589770c6a293c3e0877108020ecc48f821912c61ad447a88c88433258c40c86b5126215ec464404983e2247c0888221000607b448685bb10e225ac4b889770c6a2534426881104f222b419a83370d9614e4024876d0432223c113c60504a22c1210cc4e1090e17f401c8a4f1c960e820f6c7d90dda0b9c177803d0359000e110887112d625c40f8811112ee18d44a6891f109a204413c89590cce2994556893f0a5214ec29c8245111e17e410c890d09fa12bc1d9811f0b7e1eac3d687b50f7e26ac4d68b8b1ca21a44566870d009211fc47c87430efa107c00181ed05ee21b417386c4843317e431a8219149e1f043df87af151216fc45683b305ce2684146422192d625c40f8811112ee18d44a6891f04f2089c4478221121a17f452787c10f5e09744ac8aad151214a434d88ac84bb09e44b881f1022225dc4b58635044e223c110890d0bfa097417882ed11f23064456425d83e2247c280896b12e204444bb894d00fe1d2449f422183e2044448f82210c06196c376422183e2247c280896b12e204444bb894d12b2199c5328aad127e14a434d84af0442047c2e9422783e204444bb894d123e25c417982270fb225641228a65127d)) (q (ReplayFast.packedGroup 6 0x207455183190b6e02042594037911e256401688ad12c601e400280c911f2000c0de897104b60b0c2f78193002a253439e87550dfe1bf40e78b19037200dc3fd88c904ea207406c81d70daa07e45798aa306320d6c1bd85b71c9a2e7c075887081b313f406c831d068e0a2c1e9808d096d036613a881d00222dd405084b0819320e401688ad00f21b8c001897112c6223c4ac8193002a253432089ef0126265449f87e319b61fec41884f90a9604e203cc01512b2223c01688ad00f225dc06482c30659035e0ed88708193223c4ac802d115a247c01f8015000a01e44bb86db12e2378c001894d012e258c2f78193088e141c17086df11f2096c6bb81db0232072c3a687fa80f3253401f893f12c6064c049807912e1024e0498a6480f3253401f8097052a212a016c079000a00546f18d7705aa13cc09f86db005901e603c8de2812715f43f040798dc600b651a8002804314a42a587dd0ce21fe2002cd770046005400284f70042247c6f182a309060b845378a7501822cdc4068c79028a0a1c2398be704d60dd42c686e313d6005c16c81030006184c32c8c028043001400a849b00420014178849b0dc600544a6890d12e2121c016838512ee1364011849b09ee00fc49f8079181e023471880ec80f3271c3cd8de280eb00fc04b402d800a1b7c00a849b004302c46f14005800a1b7c6f18075002a0e144bb8005123e2534486887109c2223c16d802d0766087c1df83bb0dc625c400185af012622b4136803f184e24fc00080210d8a2a8c2b38be319ca11d460d84c1025a031c63c83ed00f237741ba8d75197e08ec1cf409392ee21c41638095154601ee3fd83250df1016e0c489cc805b001403a8015070a25dc4a6890d10e2138401f893f0dc603c2002c075123e00544a6890d10e2138425c888f109a204441988f9000a1b6c4bb83851bc60a8402d89591452087c047802c80b7005444782cb129a058448f890d007213842ff808f0e4202b406d80b5012a22b416a826d0706306a002c87111f20b2c4a68161123e243401c84e1109a20444198971000617f4243805b0106256410f85bd0f321dbc3bb87710f5a271c385873d0dfe1f0422e8093015a036c09d81cd194e2e7c1ce807b046e0634231800480b725342708385030e258a016c2cb02c200e427087210e6a1d7c3b7879f012602b406d815907fa1e642cc807b005a1184240871b0e3a1c1c02d8c29046e0952047c6db12ee247c4e389db16aa22b401f893f182204746074075911e24344388039002a2534270884d102220cc275883100ea13146b580b50ace032447c8161059602b439087250e461eb44fa87730f42035c36d897714ae16644b18529130214ec2fa8c55156a0ecc04683e701b217fc50488ad065e0a2c047818a81b30ecc4bb8b9d134e04e473740d7929a283c4b840c99ad613ac26280c909360b6c37186df13b225dc00a894d121a25c424385e90006159c27084b9111e184c01285af094a2a8c2cb87fb0f422e1c3b888ad0f3215a41d9858d105a178c033846f046901d6418849b111e24344388039002a253427084b907ca01d41d983a512c6234c2fa80b507fa1dbc3bb89db0e1602b447c82db0dc61b7c4ec800312ee184c09984a507b217643fd8b6301972a0c45640ad82c20b2c06c407589d612cc0468831111e24344388039002a253427089630af6161446085f504da01d44ac86130db61b8c4bb88f902c20b2c06d8721196628d44b5407589d61614136890d111e258c2fa857b18aa14a440684b307ca00e400a894d09c2213440888330bfe085407d8c1d12e2000c2b4897700a2121c012893f086e0ffc2f187730ee2068c3d187c108ea306c59f859f04ae12fc2b7856b02ba1c1c709822d130501c62758d6b098a053c0dd4015802a017e3708970802b089c346800300be256401280ad00ea01c400b86e50d1a000c02f89590dba16bc00a803f04f60804631862903d211c41ef85c30d15005603a868d0dba02b4372801512c600fc06580a5104902b6346800300be256436e89770dca23e403a88ad065e223c161807104b616bc01280ad03121eec0ba817901ae20c40838d6f0d7e1aea06bc17918c618a4238868b0496170c5ea84e2815b01c400b868d0006017c4ac85af0a36178c1ec80ad040207a2056c05f12b21a3400185af0bc60f642ef86bf0a3601c400b86e5106209dc0f481fd02fa0ab4158814d070101d603886e511f21a34001805f12b21b742d78015121a223c2fe80f5034609c42ef85e30d7e075414b808d063a04c408283d9015212b41a18871106207dc01c82cb034206dc0df81cd0e761ce4393876306b20d6c4f280b501ae135c49880ad1b6201d2082c5af0bc6005c5c9894918c61e4a038c68d0006017c4ac85af00e203d408b803f0209045e2eb833f06861afc0d582070bc60f440514105927e1a34001805f12b21b74038888f0dca23e412d89770b5e005448685fd123e14c408286bf022e21c401c82cb151a1fec41886f319ca32ac3f041178d1a00540794105923e03d4346800300be25642d78015121a223c50485dd0bbe0ecc0c48105014a2b2a082c871020a137c666873481eb1a34001805f004a2562038c68d0006017c4ac80250d1a005403880f3814a35da038c68d0006017c4ac86dd12ee1b9447c88ad065e223c16185af002a) (ReplayFast.packedGroup 6 0x3aa022c2ef160d007602286e5003a183a022c0450d1a007400f404593b6011472083fa808b02244e78ae30c220c944ed87570d9e14a466d863115de1ab449b895b060a16bc186401f8d5a38541fd401d803a011400f8ad2808f1b1425882b715c9007e00f8387008e16ec4fa828105ee1ab428f4047803a0bdc454860b040501164ed832509363024608803f0dc224ca00fc9db14761b1c00f849b007e1ab4071401f93b628ec4fa801f064a0a1404685290d5a35dc55a8916803f00744ed8a3b070e0a0415b82c3003e011443e815f110a140454e404593b628ec00e801f058a0ae415b86c70c1601143708a1908ee24ba022c85510ba219451186af0e29007e363849b0dc200fc415401d93b628ec38b83611422046c4c2844305f608341c3804313ea0c94140801f003a01f438687090e0a1ccc3a187190e5601141fd8987008e0a0c15b82c3058a02643798c090d5e014c0b48d1f02be220c43f405380a639145658b1b10be14145114053847e2c1c01f8934808f05cc05b8a3b02360d84308852306d62ee43ae80590cfe1fa407f850f146501164ed89851476110c38b83611422046c1068043064a27d417d801f011a14a406e401f850a0a24161801f02e60fec386898701b5010e02b805500a6011c02180450f9a1ab442640198032378a010c3c9198212ca00cc005003207cc01f4019800a00644ac8971048a03c42f4860d007e24342a6854312ee25343208487013a1a9426784310041027600c800501e200fc3068245103a1a9c04e80f5853a35da04ec00505be006412280f1007e354c5ba80f5115a25c4306890d0a862534243854d12ee152c29484a9013a296c43884f909c223840038567170d03d60d2826d0536207405140f1807e0064002897105be2564294854d1aa6150c1518d6912ee243401d86ed04ca07940c48a6c8033378c00c80f11b5a001451185a701ea000c2d780a70bba129c01f40f5800a1b8c07c88ad01ea03ee0208d7681f30b7c268803e81eb001414081f3069903c64af80eb81d60012076c03f0dcd03ae302895e81c312b425382068033151c2a680191b59036e39980b681b32604367897681af04d409881010862022a067c543021a15fc29040cb813a12ca064c0cb11c1013626786a6804b00943768591004a00541fb8005007e183c56780c907f601343568955110e253c12d85f90c82363c04f404d959e19d4109867d0cee36dc4438937129e17e4320809f02921f8c3e18aab087212243bf8c7d0ef20132064c3fb002a2b3c00280250c1e00fc2c883f712aa03246db8887126e211c413894f0bf215e42bb8641013e1f8c3e18a59155619fc388877f09120f042a940c98d5a0012012c6e50049027e35686411b6e1b2a012c015000a00942f4803f0dbe2b3c4b2882b005a25541fd89cf007e1ab43208887126e201442388270d961f843ed87af0e1e144c3258c7d0b820ee40c4818d0322125c07c87fa809b0ee4210402d8c862592012c2e714d222a400240158012001457182db0a150026301802d002a002401f8024802b00540168803000a00fc04f895502be0fec06780c911ca013448b40cf91e201344ad40c98c1e01341cb8866813f22ac44a8873114e226444e8aa7114a228c647866904cd00962d785df004a1772043c9390a622462016c603002a378c0678a08804b1eec1ea83cb03d100563018005002a00fc36e86df004a00b4043808f8d5a221a043ccf707ee021c57c402d95a61b74044802d00f31e2401bc6ad0a1900b63d086ad10ce24dc47784db033900962d780e10caa1eec2ee81230c59005630181f11bc500164478015129a00140168603006e25c400185af00f2247c01285dd0bbe0f5404786df013e292c0058c5b007a21c43fd8a5f012e0be469484f30385027e01b8005005a180c001808f0b5e00942ef85dd07960f5400a8079059200fc0b2408f805a00143018037000616bc01285df0bba0f2c1ea801500f2023c3dd803f03d1023e002802d011e33dc418408f802a00140168037000601e448f894d10e2136c2d78603004a17741e583d50bbe06ac02881a3013e0dc44bb8385076612743c487e10d9e0c7415486ec804b00b401b8025000501e62d78603012219545024037800a00b43018037115a01e427e83d70fb2175c62c865f082e2adc248884880f30054002802d006e22b437188f90db6180c4a68385007e378c67b82d5141221c450584cb02c215d404789f8806f212c36d8977005a001400a888f05860cbc01b838514761f8441d880310e100de36d8977129a00dc0cc88c8806f1f641eb84fd0db625dc197860319ee35b443884130966105c046847b091e1a8427a8ab70b660fc40c48b7f12de0a2c29485670ea61e9457b402d800a223c4ac802d115a064c4b185ef00f2032447c82c3006e1b6c304897710620a8c01e80d901ae1fec4dd8b911aee1d442948995074e315206cc97712b2255c5fb40d78c120a8c45688f90db625dc19784fd0586064c04083b313861bda040c2750966105c5b2848f11ba044c1bd8ddc806f0324002807909fa25644b1888f005a22b40c98971000606f401b87b30dee0ecc06b87fb105e12bc0eb83450101035e01688ad111e032447c82c3002a001403c84fd12c625640c9894d063e2c646bb875113ea1ce43af86fd164e035a040c27503f2)))) (q (q (q (ReplayFast.packedGroup 6 0x19042c78e4081ef190460b40d789fa09d440e839516ea0fac4b780c70b1a018c1bd80d681ab315406a8ab481e313ac62a880d0ac503b6357800281d71ab4001405585ce282c302804100760152074ca2d0005039e302819505d606a411080e3007603a41748da7053e0dc44cd85e104520f3c1a7866c81cb33dc27b8a230046003c058402f9ada02ea004c6e10012180c27e83d7005d038e0d4860505d607840f2823b187629440e340df82c229e206ec0330db600240d98b7e81b716c406480c70d8236ca06cc0330db601d400440d78296289a06ac8db11a5033e18d8241071d033627580a7144603242d883d115262302064c4cf018e306a05dc3d70826105c23383f10de102de46788d2811b2ad462a808d01aa234a057c2ed08ee0f4c207827280eb00d436d86dd035a01d401e40a7814e0f442c240a78b0a168c134409d8b6202e41434099809e26ba04bc5af014e1232049c6c10965021e6e28dc280eb039c0d6406b90e6225c2fe88a680cf21245b1406580ce0b5c1ba8262802f01ac03a8017021a01942a680610a42086c462406580ea005c035810d00c6021c032807d0895021e031810d00d6019403e80750a4e0ebc4b4407d8a9e0eac6b5406580ca033c375406b80ea01ac21885b516d6354c0fc8db5045214ca032c075002e0434031837300fa0e3c0438275075601940a084c9159501961b98561021a021c290854b111a2c5c10b807d00ca149c557833b00ea005c031838f04ea054c1cf809302161b04462409381ca037c25940878b0e01d400b844b00fb0dcc03a810d08622dac6998d5303f2223203bc3770d9501d608680770a42153458b84e517a60dcc06786eb021a01dc58b84e500ea2f4a03bc07d09ca05440a7840300ee2daa03ec4e5021a01940668151063614740d34077821a0c545e9842b09c6035c028407586f60dfc565405781220052021c05700860a3a037c04300ae0c9a02fc057008607aa02cc06f00af209c356883280a700d42758a5a808f11ac3d0401b8c0e06a414b86a514420dc200cc2751ab1003e2808b3914ea05142b24005879212ba001c00f0006140c00d80050dca23e4129897700320cbc48f803f127e30443f0883b145e21c200dc005000618340234019800a000c007850313e222b2001c00f00361b840018019069e22b200cc01b001e1b8400185af0dca0064002860500a625dc02b8871168600fc09580771661015e00786e511f2014c4bb832f003202ec48640538dba003a00dc00f0dc225c44ac890d12c617b400c803f123e003c36e82428033003c37288f90dba25dc00c800312e213ec0028053138a1b14456801b130e02bc4ac401b800a003c27d80530d8a0b7c46489c5115a1b9447c86dd12ee0064001801b0fc21d3c6798189076e003c00284fb00a61b1416f80190479014e0078019000a1814029401b803616ec0078053804e35da023c00f09f618dc002401b92b2006403b800280331b84007cd7712c6006c029800312e2003c4a6800504a200d42f486050c1a25dc4ac890d0c82011c00c84af083629ac33884ba808f014c4b8894d000a006c128860d121a121c3028959006a25dc32085e90006185c00781c9102220cc426893f13022994049808518fa034c3ed867b0cf20ef41da879f0f7e1c3c5268057070e18040234057841e088c0cb87470ef21c4421080f70ade145200dc05312e2003c4a680050392247c01f809700ae258c01489590bd6016412986df121a087c47c84d9090e2ae420e825900350166029897112c6003c0028057160a00a44ac85eb05e600fc48f816b0485015e438894d00b201d402b4059801e00140bd86c480af014c4b8894d000a18143068959121a00fc18b893f0f421f8414c8a651071014e007894d000a1b6c3718057123e014c105893d1159015e00281f31bc5014e002860b01f5011e52e8870801f1f7c07e8171008e1b7c01d8005008e0bbc48f897700a6181400788ad00ab0b3c46f405392ee24344a689590dc62cec4b84047923e132c4a6800511f2011c456805305d61e843cf878913b605c4284805512ee0e144f186cf11c20c74137803f12a2081449f4055800a00cc10f80750ff9011e0b888f9121a247c4a680050a12011c3d0831700660d8a029c90d0996378c0b88871115a247c4a6800504da258c01f80970c2a1b6c3058053063a03643f0878915720a4c71b895880a7001445682eb141a25444ac404790e2247c140894d0d8625dc36d803f012e0a62007c4cb008e35dc46486c7070a247c4a682810c0a010443886c3012a0af4371800301da16bc49f800f181e06243c485df0fc218c410e40478d8e0e1448f84cb129a0a0430282df1aee28644388095093e082c3c486e30fc2000c66a80c8803b257c023804d003a276c19286c712b2336c06c864100bd011e026801d12b200644fa87ad064a00fc02984af14d6011a029c04d003a25644ed80531c8225c2029c49b144a015c002404d803a27d4363805300aa00145ad823f126200fc27d804d0222015e0f98892809b00fc2808871000a181419280770b5e146c2ee804d0312232415e828280ab014c00e89db064a1b1c49f80d9182213ec48f404d87a20132029c01d13ea276c19286c700a61b1415b8cdb0d9e26ec14286310a52062404685df0b5e12c401f8087105618d402f4053803a) (ReplayFast.packedGroup 6 0x12bc25883d301420142039c03d0c061f6427e83d7008a02ec20982f507d236a40ee879680d722a40728ae2805700ac085405b846612c425984530ac604a44cc405584ea005c1528125027220742e881071aa5013607588ee808f000c015860e801313ec51180090fb100ae00186ad000600ac4a7804703be25ca023c02b00521b8400186af0d62358c0e28d69004d00ae01484fb137e000c3568de300521b8400184fb12ba221c12d80370ff600ac2948cd514761a044ad87e30c6a1f0c60c86950bd209845c4847b07ae35b420b402b800600a4370895d110e00dc3fd8de319aa00aa01bc04d03c500ae443895d0d02256c31a8c1916fe0982014c003004b2b4c000c025000200a401b80470d4a01ac28282ed014a1b1402d80550b6e16d404d86131b4e00ac0e880b880ab000c01b868109360ddc039803f000201ac282802905da1b142f48025006e02941fd800301d214c402a87dd18fa0fe40fd4073800200dc012806b014a2c6a035c05b006e00a4012800100d617a44c889c509de35da035c00300b60094335861f09be126c01f80e91bc614c403987e10f1201ac4e74073893600fc074802905aa000c012866b008e1a94608831d1372273a02dc6c7093600040128029006e01cc02385b10b66378c16a805a80e71b94073405b819235da023c0010dca011a02ac53107b6323c3208c90808f126c0888025006e000402a80a5008e000c02d87e10f12273c01280030a6201ae30f824f0cd5016e2988029006e011c546842480ab011c01b8029004a00ac16a80ed1256249447e81150c8217dc1df80e9191e14c43f087af0f12171c34f84a2808f378c0128037000203cc001860f093600fc074804713b61bcc08240478052126c16a86c7004a00dc0738ce50312000c39a86ad033d00a6012804700520004001849b0d8e00fc074861f0cd6164c298809509be242c3c487e114761b943074047804a000400186e1014a22a2014c0291bc500de3708000805703b46f88002805335dc01486050bfe045407480250002126c36386e5014a057c01b8047018a216413a8095142a00aa023c5ff0a6200946d187e10f12011c4358909012a137c24f40479b461f9c37f87e30f861f843a7832f0c0a17fc2f48531004a000c0238275142a09e4657808f0716096c60c836706d2394434b83910c8e241c434847d02b60cc2023c0030ff6060c5c18850805304540748531004a000400186c70dca00a427786e10622288c15b804710e62254453806b04b601542d78aa30ff63984723836118c9015645380030d02229457e86691ca100ae47188f3005623c2023c0010dc21b943638311056e2d0c298802500061ab41fd8867012a01ec37c8275142a0cbc47888e3005718d426f84cc805300043728b43022a000c015802902ee0b1411c402b963a000a014c0e90a62000c35784ab10be0cbc3b340258936044436380010a0600a402286e10936009400a83f307f6000c51f8531008e04f40158e61151604cc183402b8002000c363849b0052140c3708015008a0fcc0128a3f06521f843a786b111622154197802a808f2c7411c8531012a0f8c6d1858b0fc2254c45b40379a46000a014c0291aed00964f880248053000437086c709360004014803f01d214c42818003006e1b942c9860f14760cbc3f0874f07e601cc0e28ce1024100de363849b000200a400185930dca183c1fd81df139d00a628189f10dc20092000c9650a6a126c0018de300021ab43718029006e00fc45488ef126e228c443856d17e20a5443380e5129d00de01489650a6a000c00086e30c161ab424d803f115223bc49b88a3008215b4061402992ca14d40018de300021b8c35686c7093609b416a803f115223bc49b856d0052182c49e816b0082132c4338a6702c2081413f8a788053259400186ad0936378c000803f126e15b429a86e311de22a416a826d110e00a42ff80e514162e3c20a8867120a306c5338161059600e405a80468053259400186ad0936378c000803f126e15b429a86e311de22a416a826d0d8e253c0148a09143229a42658867040a299a014c2d5093617a43048905016213641df805b19c9000600188a91bc6259400186c7093614d401482d5007e03a42b6800102d61adc02a80e6800300fc16a826d0d8e00940008a091702184a014c0790fca1e943f087890f5e00a46f189650006126c29a803f01d20fec2b68a61006e000c1708a190bd21ab444388a30642253c320884e80f3378c4b280030d8e14d436780790dda307c629407992ca000c29a86c709361b3c18e8de3007e03a42b685930242314c51d873f0c1e1e14166870f14e500a66f18965000614d416f816b022e00a433589650006126c01f80e90ada14d41fd8a6100f21e82014c6c70936000c1fd84f7007e027c01489ce822f000c24d87e50f4a0fec01f866b005a298208ac49b007d044601f80e8821b0224001410b8dba2552083c65303f2043c3158113085e377205bc4fd17d501960c087450381015e275824504a20b445ba805704d2047c05b83cd17660d04124816d00ca2b7a02bc4eb18aa23042a5826d03b100266b68008808b1b94371804500ad02b601c80ac820b2a8c3fd4103824e051a080cc73000503fe454800281fb250c4938571000503ee2ac81d70a9a0d1c08a81f481730b7405c82b081f3)) (q (ReplayFast.packedGroup 6 0x232005c5930db625540118009000a1fec026801d0ebe000c1b086ad15c6003c6e6400980321b8400480ed001613ec2a08221004e358a004c01f009a0fec004802b10e5002600287fb021601340018009006e348a00fc0091bc613ec02440098012009c25583fb003e002401380050ff6042c001836106461abc43f80f71249007e00484fb056e1542004c4fb02161b1c001800500160024307808f057e0b2c0e2812104da128416980a91a8a089405784b68013002400287fb0216000c30783fb06460d8404780f7139d002e005810a801313ec085805d008e00246234005800a378a00ac6db00290036275800d09660f741d28070803300a408540178d6a0712009cae3000500463728964801b13ac523400b808e164a002c011000a002c09c854d0a86152c02a84f90dd9002e002801104ea018400682d505b60b84005823300262f4c6a98dc080270014030827500221a9c0098019001a0b6c17082d5001608cc14e8c2d056a060408783a90125002e00682d5000a006400982e1001609d400886a7002e0de46ee801f16ca03d200fc06112aa0ddc001807d17d214a403b87e113821abc58d889b11fa17ec5e740198022004c00680a701fd004e0068d6d05c20b6c16a800500c209d400886a709fa0d940258021002616cc3cb8603021e08cc05d837900f9004e002806112aa003416d801105aa0b8427e83650096004c67384b10a52002c001808f0d5a23bc4a782951145004e00682d505c2004427e800506ca012c0108e02801b002c002806104ea0044353800d0fb213f436283650c12013c333857306120dbc00c8d5d00c900360058275000a00443538d7709d6276425e8c55096620346a9800d00260eb464c847301920a442ca86a319cd004e0088005002e2b7c6b583790b9d00362d9809d0199002e0088d6905be00140f386050c160a42002c0111c0a0044002800d003e2552002c00d12aa042c009802d000a004436d80030c260a8c00580b91151002e00882750d4e002c2dc83a9118235da002c01104ea1a9c36f800b0db635a427e81b1000a012c01785b9004205bc6bb402f868a19740fc822b010e0822016c00d12aa0044005802d00ea1f6427e8603005d00b600689550022004c36f810b1aee0394066401384ea267c008800d12aa004c00fc0351aed004e009801104ea00344aa80790dbe002c001801f01d623bc4a7802d110d007e00f86d3016606d2016c9550db6257413c840512b5007e2db807a802709d46ca400d803e003466a82db13d600641b7827500261a9c2d88e4d019d004e0be817f063636f419e8012801b007c371801f012a0b6c4f5800d017e000c008849b005a25942c9852d1aee27642f4803106ee09e403b83fb139e35fc3ee86ad0fc21f8c3ed808518fa1efc3f6847f090a1154402895b0f5e1ee438783c30d2616b45d0863d192a08c40b98042806309d440e82a5018d007e00686c70dda007c0068003017e0044150803101a235dc27580890ada000c356894f12b602fc29686c705a2000c55687e50f4a023c35688ef10ce05842cc84e1120a0c2416a8399114500c600f800d0d8e004413a881d00c62a8c2db806d07be00c41e98b9d089a09a42c483ef00b60c4c18a81ff1c9a27ea02dc37b06f2026a018c06d0022018c3638aa30b6e09d440e800d010200c406584af00b62304227844906f60de42c483ef013500c6363800d00c6020403683df002201ac55185b704ea207400f84eb0a0216241f7803b006212d45b2823302260c641bd8ddd0c4a188c034403180221404275804f04ea20742278449095200c404586c104ea306c157860b196e0c3c34e862a806330b401881130137049423c8ddc80db2a8c2db806d1aed0206008830909fa18241708d6d010101b60088275103a003436380d704d203c2035c01f002209d440e86c7001a19446bb80d7187e03c2031c01f001a1b1c00882d506122a8c0088275103a00342db8519146a0a74203858907de317c031803100da04942138069891611e2031c27513ca0c0c045401f8d8e003437686c7001a0044031801f0219018e2ff83d70fb213f46b680bb169e1244078401f800602fc2b6852d002217fc151868d1aee13ac50486ad003e219c48288a3065e138406f404189c202b2006c6e50006011c0068d23002213ec5118048801b00344e78002801b35dc02085bb0dc2004427d85a5004e13a400683790056164c65f82bb0482026a020c6e5009900460128d770dbe0104005801101b22a8c4b680da80831b7c00586db002200fc05f804104f2000c035824c80830104279803f15460a942da896f018e0e541f5806900c60dec0848a2680d31b1c085858c80830044363810b0dbe02c40058df50005004601f82df00d2009436386db00161b7c085818f014a030c35e8d77006605ac020803b018a004436b804b030a32da062c345187632da061c025007e02941f98d7701732a8c15285b5018e39541ca40258d7202840128954814b000c5698003017e1b7c005806b8d5a00044aa86db04f2042c4a188ef1146256c2b6852b17e2219c03580010216250c2958bf110ce255436d895d129e08bc6d28a3f110d02860018974800b075c002409f84da0ac46648c1a80f3156c07d4005800a01e204dc2750336040c18d409586de275c1238147131101ee13d8dd480f3) (ReplayFast.packedGroup 5 0xb0c013400f9aee1ae4007802d003d003e004800112aa35dc01982df00160082004c0eb122e03ac6bb800b001200140018e49002a0a8c07282e1001e00a43094015801a228c0058009000a1fec6e687610ebe1d3c00e8955006a00f400f81ad0a3d003e6bb80090546003c2048a6e8017005400580031bc622a416f80288017002400180150db6255400680050ff6002c3568de31c92228c15180188017000c304800b1151005636d8024801b00c4006801505d635dc00d8017004300a4020401b9aee005436d827d0049005e00a82eb001a00ec3028b8f01c5005600680030d5a007c454400d801a006c00b82d50fb200fc00a80368037003430182eb0a82006c0d4803f06aa00da00bc017001a008456580dd005d008636d8955000201cc48b400d801a00ac00287fb01d623bc4a78867004207141ae82c10072221c02186db12aa0ddc69f89628087256c13c895d0ef61d9201cc2eb02d6327a010c00d01d6256c433894f100a23bc0158009000a1fec16a80210a8205ac01f891701fa02fc01b852b14ce1b6c3ce827912ba18cc02f402185aa253c004802112aa000418489168043221c006895b11de00ac36d827912ba1ec45478020801b378c00287fb001a00fc05f80310056002401c841500861b6c4aa882b0002239442e832302c229e42b68002808700e40068bed008300fc05f802b000601042958ad2808300ac01f80bf000615b435b8ad2807335dc16a816b141628d201bc009000a1fec4aa882b0002239419189e30fce1bfc6bb816b14d21824180400d9bc6003427685411469003601880370db635dc01a80831042184c51a800d13b2383c051403780121bb44f98d770052002a018cd77000a000c00481af15c500be00486ec805b1ab4050402b80120432014c00900a5009e12d837c804300143fd86b9173e0d84050401f8016008c00480050ff623bc4a1888712ba004c00f80211146050c4338b9f06c2258a010c009110e250c47780050ff60c7c1618b2705fa1144433401f80260024005895d1286098400287fb0ec21d7c3b1874f0f861d6c13c801f1146147c00e80e50106255200fc7370e46004c48288870012250c477800b0046050c16a8867033e0b2c0b084e10072264a005c0050db6255400585ff01d6000c7248de30002245c2758009000a1fec0728a09114600666e6801d0ebd002e36d89550002008c00480050ff6002c472891310fa00fc48b88fb122a2bb44f187e10e461d3c58c86b5113207140a182d5013e217405a804080171b6c4aa802300121ae400589dd01d623bc4a1888710ce241427080a102c20b2c00287fb174a20543b085290e46))) (q (q (ReplayFast.packedGroup 4 0x2c6bb8013000a000c01f8017000e153c27580010dbe00341fb801515c6015c0608bf48033000c4548013007e00341fb800109d6005c148807f16660bc446040178026000c000803f13b20b6c571401380221ae405088a90012164405f800d07ee000400287fb09d6000c2b6801305b61b7c37189d912aa14b407588a312ba0074243879f167e166c4338155018229bc59c80ef08e6008c0e98375017a1632006c00d0023000436f8024801b03b400680031ac61ab40088013002e000436f86e30dca02444b28003100a25744a78887003600143fd836d00021b7c4aa864105ce27642f480d300321efc4ca87e319262e8c5b3806f0cfa016200dc0010dc6257400886df12aa1b94048894f0c82004c17389d90bd2259400b8003000a034c3f68019132a1f8c53280bf000e23642b385ac8033000417389d90bd2005c172803d09fa17042df818907662d8c5288b95089e0e4c208854513c9004600b80010dc613f40088001008a005200bc00105de02da00ac59312aa000c00080050ff6184457186ad011e0b6c4a78b8901f1004636f8000801f13ac00082e7040e02ac4ec821513fa01fa006c66b0005002e372800080130044000c0130016003400287fb1aee00240008955001e13cc1f9800301b2184435688a311de253c4438e49063e) (ReplayFast.packedGroup 3 0x1c00680bf0a5a102c4ad8009000a058c4338b3f0f3e276c5328de117da253a004c0010016004427586df05ce276400986e5001a0fdc027804b0692026463880d500ce388c309400581d6000400580110dbe2554009895d0dca250c006800305ce27642f4840b12b60fdc002800901c212b43098b9d053a04bc22b8d3080130004005801109d61b7c4aa86e501d6250c296801312ba001c0068c71156a219c0558b3f00a21e7c1ec89db14ca253a003c0110002002c17380050ace002400a89d9000615b400380be802b0004372810080271b8c000400b80021b8c0098005003235dc00b80070016025c28b87828017)) (q (ReplayFast.packedGroup 1 0x4c000800b00221b94173800d07ee276436f8003000a13fc007861300ae2b8a002c0eb00262574000800b00221b944a186df12aa000c17389d90bd2) (ReplayFast.packedGroup 0 0x4af80eb1592))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1866862 : (runProg 6 (evenMask 217) (s1866862,get4 s1866862 0) p1866862).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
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
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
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
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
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
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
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
  intro h58 h59 h105 h115 h122 h125 h127 h128
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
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
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1866862 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z3923,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1048,Z1825,Z2685⟩,⟨⟨(R u65 Z399 65),Z4039,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1269,Z2022,Z2817⟩,⟨⟨Z610,Z4105,Z610,Z610⟩,(R (R Z1453 u25 25) u61 61),Z2265,Z3341⟩,⟨(R u65 Z834 65),(R Z1584 u127 127),Z2413,Z3690⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3960,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u70 Z1097 70),(R Z1875 u5 5),Z2738⟩,⟨⟨Z454,Z4056,Z454,Z454⟩,Z1322,(R (R Z2141 u41 41) u58 58),(R u128 Z2899 128)⟩,⟨⟨Z656,Z4123,Z656,Z656⟩,Z1483,(R (R Z2325 u105 105) u125 125),Z3433⟩,⟨Z878,(R u1 Z1644 1),(R u128 Z2464 128),Z3760⟩⟩,⟨⟨⟨Z190,Z3997,Z190,Z190⟩,(R u71 Z1148 71),(R u6 Z1923 6),Z2764⟩,⟨⟨Z510,Z4072,Z510,Z510⟩,Z1381,(R (R Z2217 u105 105) u123 123),(R u128 Z3097 128)⟩,⟨⟨(R u71 Z717 71),Z4140,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1513,Z2354,Z3519⟩,⟨(R Z947 u115 115),Z1710,(R (R Z2563 u49 49) u58 58),Z3828⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4023,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1191,(R u7 Z1976 7),Z2792⟩,⟨⟨Z557,(R Z4089 u127 127),Z557,Z557⟩,Z1411,Z2241,(R u128 Z3307 128)⟩,⟨⟨Z758,(R Z4156 u115 115),Z758,Z758⟩,Z1538,Z2378,Z3616⟩,⟨Z1001,Z1744,(R Z2591 u122 122),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3929,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u6 Z1060 6),Z1835,Z2690⟩,⟨⟨(R u65 Z411 65),Z4043,(R u65 Z411 65),(R u65 Z411 65)⟩,(R (R Z1294 u25 25) u58 58),Z2033,(R (R Z2854 u115 115) u127 127)⟩,⟨⟨Z618,Z4109,Z618,Z618⟩,Z1462,Z2271,Z3375⟩,⟨Z845,(R Z1609 u64 64),(R Z2429 u127 127),Z3710⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z3968 u115 115),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u70 Z1103 70),Z1883,(R Z2748 u125 125)⟩,⟨⟨Z463,Z4060,Z463,Z463⟩,Z1360,Z2156,(R u59 (R u57 Z3000 57) 59)⟩,⟨⟨(R u70 Z668 70),Z4127,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1491,Z2329,Z3439⟩,⟨Z886,(R u65 Z1676 65),(R u128 Z2475 128),Z3764⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z4004 u115 115),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u71 Z1155 71),(R u70 Z1940 70),Z2768⟩,⟨⟨Z519,(R Z4076 u127 127),Z519,Z519⟩,Z1391,(R (R Z2222 u105 105) u123 123),Z3178⟩,⟨⟨(R u71 Z726 71),Z4144,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1518,Z2359,Z3546⟩,⟨Z951,Z1721,Z2568,Z3832⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4027,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1214,(R u71 Z1993 71),Z2801⟩,⟨⟨Z568,Z4093,Z568,Z568⟩,Z1415,Z2251,(R u128 (R Z3312 u127 127) 128)⟩,⟨⟨Z778,Z4160,Z778,Z778⟩,Z1544,Z2383,Z3632⟩,⟨Z1019,Z1774,Z2647,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3937 u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u6 Z1074 6),Z1847,(R Z2695 u115 115)⟩,⟨⟨Z428,Z4048,Z428,Z428⟩,Z1301,Z2049,(R Z2880 u64 64)⟩,⟨⟨(R Z627 u69 69),Z4114,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1471,(R (R Z2297 u41 41) u61 61),Z3382⟩,⟨Z858,(R Z1613 u64 64),Z2435,Z3733⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3976,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1118 7),Z1895,Z2753⟩,⟨⟨Z472,Z4064,Z472,Z472⟩,(R Z1372 u123 123),(R (R Z2166 u105 105) u122 122),(R u59 (R u57 Z3012 57) 59)⟩,⟨⟨(R u70 Z676 70),(R Z4131 u127 127),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1496,Z2335,Z3491⟩,⟨Z895,(R Z1687 u105 105),(R u121 Z2522 121),Z3780⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4015,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1170,(R u70 Z1947 70),Z2782⟩,⟨⟨Z526,Z4081,Z526,Z526⟩,Z1403,Z2227,(R u128 Z3198 128)⟩,⟨⟨(R u71 Z732 71),Z4148,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1525,Z2363,Z3568⟩,⟨Z981,Z1727,Z2574,Z3862⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),(R Z4031 u127 127),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u121 Z1251 121),(R u71 Z2000 71),Z2806⟩,⟨⟨Z579,Z4097,Z579,Z579⟩,Z1420,Z2256,Z3317⟩,⟨⟨Z792,(R Z4164 u127 127),Z792,Z792⟩,Z1562,Z2388,Z3654⟩,⟨Z1032,(R Z1796 u115 115),Z2653,Z3908⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3954,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u70 Z1089 70),Z1852,(R (R Z2721 u49 49) u61 61)⟩,⟨⟨Z443,Z4052,Z443,Z443⟩,(R Z1318 u122 122),Z2062,(R Z2885 u64 64)⟩,⟨⟨(R u6 Z641 6),Z4118,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1479 u125 125),Z2306,Z3415⟩,⟨Z872,(R u128 Z1622 128),(R Z2458 u64 64),Z3749⟩⟩,⟨⟨⟨Z161,Z3984,Z161,Z161⟩,(R u71 Z1139 71),(R u6 Z1909 6),Z2758⟩,⟨⟨Z503,Z4068,Z503,Z503⟩,Z1376,Z2170,Z3052⟩,⟨⟨(R u7 Z694 7),Z4135,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1508,Z2343,Z3512⟩,⟨Z907,Z1701,(R Z2537 u115 115),Z3806⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4019,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1178,Z1952,Z2786⟩,⟨⟨Z552,Z4085,Z552,Z552⟩,Z1407,Z2234,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z746,(R Z4152 u127 127),Z746,Z746⟩,Z1533,Z2372,Z3591⟩,⟨Z993,Z1736,Z2583,Z3868⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z4035,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u121 Z1258 121),Z2005,Z2812⟩,⟨⟨Z590,(R Z4101 u127 127),Z590,Z590⟩,Z1431,Z2260,Z3333⟩,⟨(R u65 Z826 65),Z1571,Z2398,Z3661⟩,⟨Z1039,Z1810,Z2660,Z3916⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3924,(R u1 Z17 1),(R u1 Z17 1)⟩,(R Z1051 u69 69),Z1828,Z2687⟩,⟨⟨(R u65 Z402 65),Z4040,(R u65 Z402 65),(R u65 Z402 65)⟩,(R (R Z1291 u25 25) u58 58),Z2023,Z2835⟩,⟨⟨Z612,Z4106,Z612,Z612⟩,Z1457,Z2266,Z3353⟩,⟨(R u65 Z835 65),(R Z1585 u127 127),Z2415,Z3696⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3961,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u70 Z1099 70),Z1879,Z2739⟩,⟨⟨Z457,(R Z4057 u115 115),Z457,Z457⟩,Z1351,(R (R Z2142 u41 41) u58 58),(R u128 Z2903 128)⟩,⟨⟨(R u70 Z661 70),Z4124,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1485,(R Z2326 u125 125),Z3434⟩,⟨Z880,(R u1 Z1647 1),(R u128 Z2467 128),Z3761⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3999,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u71 Z1150 71),(R u6 Z1925 6),Z2765⟩,⟨⟨Z512,Z4073,Z512,Z512⟩,Z1386,(R (R Z2219 u105 105) u123 123),Z3098⟩,⟨⟨(R u71 Z720 71),(R Z4141 u115 115),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1514,Z2356,Z3524⟩,⟨(R Z948 u115 115),Z1715,(R (R Z2565 u49 49) u58 58),Z3829⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4024,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1194,(R u7 Z1978 7),Z2796⟩,⟨⟨Z561,Z4090,Z561,Z561⟩,Z1412,Z2242,(R u128 Z3308 128)⟩,⟨⟨Z761,(R (R Z4157 u115 115) u127 127),Z761,Z761⟩,Z1539,Z2379,Z3617⟩,⟨Z1002,Z1745,(R Z2592 u122 122),Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3932,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u6 Z1063 6),Z1837,Z2691⟩,⟨⟨(R Z417 u105 105),Z4044,(R Z417 u105 105),(R Z417 u105 105)⟩,(R Z1295 u58 58),Z2040,(R (R Z2857 u115 115) u127 127)⟩,⟨⟨Z619,Z4111,Z619,Z619⟩,Z1465,Z2275,Z3376⟩,⟨Z847,(R Z1610 u64 64),(R Z2431 u127 127),Z3712⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3969,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1105,Z1886,(R Z2750 u125 125)⟩,⟨⟨Z466,Z4061,Z466,Z466⟩,Z1362,Z2158,(R u59 (R u57 Z3001 57) 59)⟩,⟨⟨(R u70 Z670 70),Z4128,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1492,Z2330,Z3441⟩,⟨Z889,(R u65 Z1679 65),(R u128 Z2477 128),Z3775⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4005,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1156 71),(R u70 Z1941 70),Z2770⟩,⟨⟨Z521,Z4077,Z521,Z521⟩,Z1392,Z2223,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u71 Z727 71),Z4145,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1519,Z2360,Z3563⟩,⟨Z973,Z1722,Z2570,Z3854⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4028,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1215,(R u71 Z1994 71),Z2802⟩,⟨⟨Z575,Z4094,Z575,Z575⟩,Z1416,Z2252,(R u128 (R Z3313 u127 127) 128)⟩,⟨⟨Z786,(R Z4161 u127 127),Z786,Z786⟩,Z1549,Z2384,Z3635⟩,⟨Z1022,Z1777,Z2648,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3938 u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u6 Z1077 6),Z1849,(R Z2696 u115 115)⟩,⟨⟨Z434,Z4049,Z434,Z434⟩,Z1307,Z2054,(R Z2881 u64 64)⟩,⟨⟨(R Z628 u69 69),Z4115,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1476 u125 125),(R (R Z2299 u41 41) u61 61),Z3384⟩,⟨Z860,(R u128 Z1617 128),Z2444,Z3735⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3977 u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1120 7),(R Z1900 u69 69),Z2754⟩,⟨⟨Z473,Z4065,Z473,Z473⟩,(R Z1373 u123 123),(R (R Z2167 u105 105) u122 122),(R u59 (R u57 Z3013 57) 59)⟩,⟨⟨(R u70 Z677 70),Z4132,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1497,Z2340,Z3495⟩,⟨Z896,Z1693,(R u121 Z2523 121),Z3783⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4016,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1172,(R u70 Z1949 70),Z2783⟩,⟨⟨Z527,Z4082,Z527,Z527⟩,Z1404,Z2228,(R u128 Z3199 128)⟩,⟨⟨Z735,Z4149,Z735,Z735⟩,Z1526,Z2365,Z3569⟩,⟨Z987,Z1730,Z2577,Z3863⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z4032,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u121 Z1252 121),(R u71 Z2002 71),Z2807⟩,⟨⟨Z580,Z4098,Z580,Z580⟩,Z1421,Z2257,Z3319⟩,⟨⟨(R u1 Z798 1),Z4165,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1563,Z2392,Z3656⟩,⟨Z1034,(R Z1797 u115 115),Z2654,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3955,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u70 Z1091 70),Z1860,(R (R Z2722 u49 49) u61 61)⟩,⟨⟨Z450,Z4053,Z450,Z450⟩,(R Z1319 u122 122),Z2117,(R u128 Z2890 128)⟩,⟨⟨(R u6 Z642 6),Z4119,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1480 u125 125),Z2311,Z3424⟩,⟨Z873,(R u128 Z1623 128),(R Z2459 u64 64),Z3756⟩⟩,⟨⟨⟨Z162,Z3986,Z162,Z162⟩,(R u71 Z1142 71),(R u6 Z1912 6),Z2759⟩,⟨⟨Z504,Z4069,Z504,Z504⟩,Z1377,Z2203,(R (R Z3078 u58 58) u64 64)⟩,⟨⟨(R u7 Z695 7),Z4136,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1509,Z2345,Z3514⟩,⟨Z926,Z1704,Z2541,Z3823⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4020,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1181,(R u7 Z1962 7),Z2787⟩,⟨⟨Z553,Z4086,Z553,Z553⟩,Z1408,Z2236,(R u128 Z3301 128)⟩,⟨⟨Z751,(R Z4153 u115 115),Z751,Z751⟩,Z1534,Z2374,Z3613⟩,⟨Z994,Z1741,Z2586,Z3873⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4036,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u121 Z1260 121),Z2011,Z2813⟩,⟨⟨Z599,Z4102,Z599,Z599⟩,(R (R Z1450 u25 25) u61 61),Z2261,Z3335⟩,⟨(R u65 Z828 65),Z1572,Z2409,Z3663⟩,⟨Z1041,Z1820,Z2663,Z3918⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3927 u115 115),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1053 u69 69),Z1829,Z2688⟩,⟨⟨(R u65 Z405 65),Z4041,(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R Z1292 u25 25) u58 58),Z2025,Z2836⟩,⟨⟨Z613,(R Z4107 u115 115),Z613,Z613⟩,Z1459,Z2268,Z3372⟩,⟨(R u65 Z837 65),(R Z1586 u127 127),Z2419,Z3707⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3964,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u70 Z1100 70),Z1880,Z2745⟩,⟨⟨Z459,Z4058,Z459,Z459⟩,Z1354,(R Z2143 u58 58),(R u121 Z2943 121)⟩,⟨⟨(R u70 Z664 70),Z4125,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1488,(R (R Z2327 u105 105) u125 125),Z3436⟩,⟨Z882,(R u65 Z1670 65),(R u128 Z2471 128),Z3762⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4000,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u71 Z1152 71),(R u70 Z1935 70),Z2766⟩,⟨⟨Z513,Z4074,Z513,Z513⟩,Z1387,(R (R Z2220 u105 105) u123 123),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u71 Z721 71),Z4142,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1516,Z2357,Z3531⟩,⟨(R Z949 u115 115),Z1716,(R (R Z2566 u49 49) u58 58),Z3830⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4025,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1200,(R u71 Z1988 71),Z2797⟩,⟨⟨Z563,Z4091,Z563,Z563⟩,Z1413,Z2243,(R u128 Z3309 128)⟩,⟨⟨Z772,Z4158,Z772,Z772⟩,Z1541,Z2381,Z3619⟩,⟨Z1003,Z1746,(R Z2593 u122 122),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3934,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u6 Z1067 6),Z1839,Z2693⟩,⟨⟨Z421,Z4046,Z421,Z421⟩,Z1297,Z2042,Z2859⟩,⟨⟨Z622,(R Z4112 u127 127),Z622,Z622⟩,Z1466,Z2276,Z3378⟩,⟨Z849,(R Z1611 u64 64),(R Z2432 u127 127),Z3713⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3972,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1110,Z1889,(R Z2751 u125 125)⟩,⟨⟨Z468,(R Z4062 u127 127),Z468,Z468⟩,(R Z1370 u123 123),Z2161,(R u59 (R u57 Z3010 57) 59)⟩,⟨⟨(R u70 Z673 70),Z4129,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1493,Z2332,Z3456⟩,⟨Z892,(R u65 Z1682 65),Z2483,Z3776⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z4013 u127 127),(R u70 Z278 70),(R u70 Z278 70)⟩,Z1158,(R u70 Z1944 70),Z2771⟩,⟨⟨Z522,Z4078,Z522,Z522⟩,Z1394,Z2224,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u71 Z729 71),(R Z4146 u127 127),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1522,Z2361,Z3564⟩,⟨Z976,Z1724,Z2571,Z3860⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4029,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u121 Z1246 121),(R u71 Z1997 71),Z2803⟩,⟨⟨Z577,Z4095,Z577,Z577⟩,Z1417,Z2253,(R u128 (R Z3314 u127 127) 128)⟩,⟨⟨Z787,Z4162,Z787,Z787⟩,Z1550,Z2385,Z3641⟩,⟨(R Z1025 u5 5),Z1783,Z2650,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3948,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1079,Z1850,(R Z2698 u115 115)⟩,⟨⟨Z437,Z4050,Z437,Z437⟩,Z1312,Z2060,(R Z2883 u64 64)⟩,⟨⟨(R Z631 u69 69),Z4116,(R Z631 u69 69),(R Z631 u69 69)⟩,(R Z1477 u125 125),(R Z2300 u61 61),Z3385⟩,⟨Z863,Z1618,Z2450,Z3737⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3978 u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1124 7),(R Z1901 u69 69),Z2755⟩,⟨⟨Z474,Z4066,Z474,Z474⟩,(R Z1374 u123 123),(R (R Z2168 u105 105) u122 122),(R u59 (R u57 Z3014 57) 59)⟩,⟨⟨(R u70 Z679 70),Z4133,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1499,Z2341,Z3509⟩,⟨Z897,Z1696,(R u121 Z2531 121),Z3801⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4017,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1174,(R u70 Z1950 70),Z2784⟩,⟨⟨Z550,Z4083,Z550,Z550⟩,Z1405,Z2230,(R u128 Z3200 128)⟩,⟨⟨Z739,Z4150,Z739,Z739⟩,Z1528,Z2366,Z3570⟩,⟨Z991,Z1731,Z2579,Z3864⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z4033,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u121 Z1255 121),(R u71 Z2003 71),Z2808⟩,⟨⟨Z583,Z4099,Z583,Z583⟩,Z1422,Z2258,Z3320⟩,⟨⟨(R u65 Z821 65),(R Z4166 u127 127),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1565,Z2394,Z3658⟩,⟨Z1035,(R Z1798 u115 115),Z2657,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3956,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u70 Z1093 70),Z1869,Z2733⟩,⟨⟨Z451,Z4054,Z451,Z451⟩,(R Z1320 u122 122),(R (R Z2138 u41 41) u58 58),(R u128 Z2894 128)⟩,⟨⟨(R u6 Z647 6),Z4121,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1481,Z2317,Z3427⟩,⟨Z875,(R u128 Z1628 128),(R Z2460 u64 64),Z3758⟩⟩,⟨⟨⟨Z188,Z3991,Z188,Z188⟩,(R u71 Z1144 71),(R u6 Z1918 6),Z2760⟩,⟨⟨Z506,Z4070,Z506,Z506⟩,Z1378,Z2205,(R u128 Z3095 128)⟩,⟨⟨(R u7 Z704 7),Z4138,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1510,Z2346,Z3515⟩,⟨Z929,Z1705,Z2560,Z3826⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4021,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1184,(R u7 Z1968 7),Z2788⟩,⟨⟨Z555,Z4087,Z555,Z555⟩,Z1409,Z2237,(R u128 Z3302 128)⟩,⟨⟨Z752,(R Z4154 u115 115),Z752,Z752⟩,Z1535,Z2376,Z3614⟩,⟨Z995,Z1742,(R Z2588 u122 122),Z3874⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4037,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u121 Z1261 121),Z2017,Z2814⟩,⟨⟨(R Z601 u5 5),Z4103,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1451 u25 25) u61 61),Z2263,Z3337⟩,⟨(R u65 Z830 65),(R Z1582 u127 127),Z2410,Z3670⟩,⟨Z1043,Z1823,Z2666,Z3920⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z3928 u115 115),(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1054 u69 69),Z1833,Z2689⟩,⟨⟨(R u65 Z408 65),(R Z4042 u115 115),(R u65 Z408 65),(R u65 Z408 65)⟩,(R (R Z1293 u25 25) u58 58),Z2028,(R (R Z2853 u115 115) u127 127)⟩,⟨⟨Z616,Z4108,Z616,Z616⟩,Z1460,Z2269,Z3373⟩,⟨Z840,Z1587,Z2421,Z3708⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z3967 u115 115),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u70 Z1102 70),Z1881,(R Z2747 u125 125)⟩,⟨⟨Z460,Z4059,Z460,Z460⟩,Z1356,Z2154,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u70 Z667 70),(R Z4126 u115 115),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1490,(R (R Z2328 u105 105) u125 125),Z3437⟩,⟨Z884,(R u65 Z1673 65),(R u128 Z2473 128),Z3763⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z4003 u115 115),(R u6 Z257 6),(R u6 Z257 6)⟩,(R u71 Z1153 71),(R u70 Z1938 70),Z2767⟩,⟨⟨Z516,Z4075,Z516,Z516⟩,Z1389,(R Z2221 u123 123),Z3158⟩,⟨⟨(R u71 Z723 71),Z4143,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1517,Z2358,Z3545⟩,⟨(R Z950 u115 115),Z1718,(R Z2567 u58 58),Z3831⟩⟩,⟨⟨⟨(R u71 Z313 71),(R Z4026 u115 115),(R u71 Z313 71),(R u71 Z313 71)⟩,Z1213,(R u71 Z1991 71),Z2800⟩,⟨⟨Z567,Z4092,Z567,Z567⟩,Z1414,Z2250,(R u128 (R Z3311 u127 127) 128)⟩,⟨⟨Z777,Z4159,Z777,Z777⟩,Z1543,Z2382,Z3620⟩,⟨Z1013,Z1749,Z2613,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3936,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u6 Z1069 6),Z1841,(R Z2694 u115 115)⟩,⟨⟨Z424,(R Z4047 u127 127),Z424,Z424⟩,Z1298,Z2043,Z2862⟩,⟨⟨Z625,Z4113,Z625,Z625⟩,Z1468,Z2280,Z3380⟩,⟨Z856,(R Z1612 u64 64),(R Z2433 u127 127),Z3715⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3974,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1113 7),Z1892,(R Z2752 u125 125)⟩,⟨⟨Z469,Z4063,Z469,Z469⟩,(R Z1371 u123 123),(R (R Z2164 u105 105) u122 122),(R u59 (R u57 Z3011 57) 59)⟩,⟨⟨(R u70 Z674 70),Z4130,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1494,Z2333,Z3472⟩,⟨Z894,(R u65 Z1685 65),(R u121 Z2519 121),Z3778⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z4014 u127 127),(R u70 Z279 70),(R u70 Z279 70)⟩,Z1163,(R u70 Z1946 70),Z2780⟩,⟨⟨Z525,Z4079,Z525,Z525⟩,Z1402,Z2225,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u71 Z730 71),(R Z4147 u115 115),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1523,Z2362,Z3566⟩,⟨Z977,Z1725,Z2573,Z3861⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4030,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u121 Z1249 121),(R u71 Z1999 71),Z2805⟩,⟨⟨Z578,(R Z4096 u115 115),Z578,Z578⟩,Z1419,Z2255,(R u128 (R Z3315 u127 127) 128)⟩,⟨⟨Z789,Z4163,Z789,Z789⟩,Z1561,Z2386,Z3653⟩,⟨(R Z1027 u5 5),(R Z1795 u115 115),Z2651,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3950,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1086 70),Z1851,Z2700⟩,⟨⟨Z440,Z4051,Z440,Z440⟩,(R Z1317 u122 122),Z2061,(R Z2884 u64 64)⟩,⟨⟨Z633,(R Z4117 u115 115),Z633,Z633⟩,(R Z1478 u125 125),Z2304,Z3386⟩,⟨Z868,Z1621,(R Z2456 u64 64),Z3746⟩⟩,⟨⟨⟨Z141,Z3983,Z141,Z141⟩,(R u7 Z1127 7),Z1905,Z2756⟩,⟨⟨Z500,Z4067,Z500,Z500⟩,Z1375,(R Z2169 u122 122),(R u59 (R u57 Z3015 57) 59)⟩,⟨⟨Z686,(R Z4134 u115 115),Z686,Z686⟩,Z1500,Z2342,Z3510⟩,⟨Z898,Z1698,(R u121 Z2532 121),Z3803⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4018,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1176,(R u70 Z1951 70),Z2785⟩,⟨⟨Z551,(R Z4084 u115 115),Z551,Z551⟩,Z1406,Z2232,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z742,Z4151,Z742,Z742⟩,Z1531,Z2368,Z3589⟩,⟨Z992,Z1733,Z2580,Z3866⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z4034,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u121 Z1257 121),(R u71 Z2004 71),Z2811⟩,⟨⟨Z584,Z4100,Z584,Z584⟩,Z1428,Z2259,Z3321⟩,⟨⟨(R u65 Z824 65),(R Z4167 u127 127),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1566,Z2396,Z3660⟩,⟨Z1037,Z1799,Z2659,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3958,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u70 Z1095 70),(R Z1874 u5 5),Z2736⟩,⟨⟨Z453,Z4055,Z453,Z453⟩,(R Z1321 u122 122),(R (R Z2140 u41 41) u58 58),(R u128 Z2896 128)⟩,⟨⟨(R u6 Z651 6),(R Z4122 u127 127),(R u6 Z651 6),(R u6 Z651 6)⟩,Z1482,(R (R Z2323 u105 105) u125 125),Z3432⟩,⟨Z876,Z1634,(R Z2461 u64 64),Z3759⟩⟩,⟨⟨⟨Z189,Z3993,Z189,Z189⟩,(R u71 Z1146 71),(R u6 Z1920 6),Z2762⟩,⟨⟨Z507,(R Z4071 u115 115),Z507,Z507⟩,Z1380,Z2214,(R u128 Z3096 128)⟩,⟨⟨(R u71 Z714 71),(R Z4139 u127 127),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1512,Z2351,Z3517⟩,⟨Z935,Z1707,(R (R Z2562 u49 49) u58 58),Z3827⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4022,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1190,(R u7 Z1971 7),Z2791⟩,⟨⟨Z556,Z4088,Z556,Z556⟩,Z1410,Z2238,(R u128 Z3303 128)⟩,⟨⟨Z755,(R Z4155 u115 115),Z755,Z755⟩,Z1537,Z2377,Z3615⟩,⟨Z998,Z1743,(R Z2589 u122 122),Z3875⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4038,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1263,Z2019,Z2815⟩,⟨⟨(R Z602 u5 5),Z4104,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1452 u61 61),Z2264,Z3339⟩,⟨(R u65 Z832 65),(R Z1583 u127 127),Z2412,Z3689⟩,⟨Z1045,Z1824,Z2684,Z3921⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1866862 ok1866862)
