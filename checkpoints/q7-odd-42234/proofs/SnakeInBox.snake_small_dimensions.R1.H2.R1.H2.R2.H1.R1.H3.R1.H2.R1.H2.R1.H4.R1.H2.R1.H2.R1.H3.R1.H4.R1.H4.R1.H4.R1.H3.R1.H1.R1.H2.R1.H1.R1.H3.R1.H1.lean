import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s1849376 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 10201563160) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 132504104607917) (lf 16040845519) (lf 140203773485263)) (node (node (lf 7748434236364146507923) (lf 128657088397396) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 136902151184537) (lf 53332287234073) (lf 140203706269886)) (node (lf 14832378013) (lf 96716463925156082222497824) (lf 123710025195727) (lf 3211569)) (node (lf 26940786663433) (lf 99135754527527676485877828) (lf 1071983720075411622) (lf 11275378728))) (node (node (node (lf 319495) (lf 105565330604086) (lf 319495) (lf 319495)) (lf 12416606357) (lf 8855446076609772716176) (lf 141303419314353)) (node (node (lf 87421443301523) (lf 131956025983066) (lf 87421443301523) (lf 87421443301523)) (lf 855786745484361882) (lf 136904298930377) (lf 70926621089857)) (node (lf 1318945) (lf 9445602264933595545776) (lf 8265145767599913156766) (lf 3342663)) (node (lf 129204361732267) (lf 8560262142083443753096) (lf 136905372803273) (lf 15704563818))) (node (node (node (lf 1679517) (lf 123157785346106) (lf 1679517) (lf 1679517)) (lf 11437260579666835849238) (lf 121510599237781) (lf 827477)) (node (node (lf 84628054252196339615170568) (lf 17046683748) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 35738356211743) (lf 990912328639266970) (lf 3187075)) (node (lf 15235080355) (lf 8338874188302428700867) (lf 141302345490641) (lf 3440987)) (node (lf 12685025453) (lf 129207314768067) (lf 8389484645) (lf 14630838362))) (node (node (node (lf 663569) (lf 136352327729216) (lf 663569) (lf 663569)) (lf 66524816023593) (lf 122610110881943) (lf 2089087)) (node (lf 102815008776339) (lf 140200686117023) (lf 123709890928845) (lf 3326223)) (node (lf 56628540203047) (lf 56630687948871) (lf 1892455) (lf 3482023)) (node (lf 16040583343) (lf 990906280989769924) (lf 69826572574767) (lf 1187940)))) (node (node (node (node (lf 1204359) (lf 105564391079976) (lf 1204359) (lf 1204359)) (lf 8855301943827497320592) (lf 62128917192783) (lf 9372026984762366017742)) (node (node (lf 14295408787) (lf 119861129461846) (lf 14295408787) (lf 14295408787)) (lf 1414164371881812010) (lf 136903762043093) (lf 70927023841377)) (node (lf 86441664369572614550798358) (lf 96718788228420168508112928) (lf 140202833862871) (lf 3473719)) (node (lf 89464347826477860678565896) (lf 114912455614661) (lf 57731273498665) (lf 13422362629))) (node (node (node (lf 1368199) (lf 119858981978166) (lf 1368199) (lf 1368199)) (lf 12685090981) (lf 14295916691) (lf 1153054011731607728)) (node (node (lf 100615985488019) (lf 15033204832) (lf 100615985488019) (lf 100615985488019)) (lf 68723839311917) (lf 52233044189259) (lf 141304358969569)) (node (lf 35736342732825) (lf 9445602263833815416992) (lf 1843297) (lf 3490121)) (node (lf 102816082649251) (lf 58829979607107) (lf 1080992019110232232) (lf 1089660))) (node (node (node (lf 385041) (lf 131953878499386) (lf 385041) (lf 385041)) (lf 105015642841255) (lf 990910679573217428) (lf 141303956185273)) (node (node (lf 7969714099905612644488) (lf 139653412798566) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 34638576148511) (lf 53332555817037) (lf 3326211)) (node (lf 1351717) (lf 117111747289283) (lf 9445746397716005191840) (lf 3473761)) (node (lf 7449485359) (lf 5436448843) (lf 7584129069) (lf 15436144742))) (node (node (node (lf 1712273) (lf 119860189937736) (lf 1712273) (lf 1712273)) (lf 12416639129) (lf 972895731106496662) (lf 1720445434923434046)) (node (lf 837756402579759250) (lf 140200551866543) (lf 1826911) (lf 3424537)) (node (lf 127005338443943) (lf 118211393167559) (lf 1612345848116068390) (lf 3539321)) (node (lf 62125695688745) (lf 7449731147) (lf 132507192090855) (lf 100065759117336)))) (node (node (node (node (lf 1597587) (lf 123156577386536) (lf 1597587) (lf 1597587)) (lf 1466531) (lf 101553901350691461298487312) (lf 9372022478413690945710)) (node (node (lf 7822122132367603810436) (lf 128657222615126) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 103916399583387) (lf 136903762043081) (lf 70927023743041)) (node (lf 14966595743) (lf 106115691389105) (lf 122610245099727) (lf 3440955)) (node (lf 128104447385737) (lf 119310502125705) (lf 62129454227529) (lf 14362386518))) (node (node (node (lf 6198790635083801870468) (lf 128655075131446) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 103366442500244) (lf 14698569923) (lf 1859763)) (node (node (lf 7895918115861830975622) (lf 136354475212896) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12685107373) (lf 122610379350227) (lf 141303956250849)) (node (lf 8264866511433774596240) (lf 13624713411) (lf 106390194929471083827036192) (lf 3342673)) (node (lf 837765199746654370) (lf 120410416455883) (lf 129207851638955) (lf 11275395112))) (node (node (node (lf 1433735) (lf 116561118134336) (lf 1433735) (lf 1433735)) (lf 828762948696850582) (lf 1761367) (lf 140754200363192)) (node (node (lf 1269787) (lf 139653681234026) (lf 1269787) (lf 1269787)) (lf 106115691405495) (lf 68725987057749) (lf 3514795)) (node (lf 11611218085) (lf 954875284410613892) (lf 15772475619) (lf 3359079)) (node (lf 11879702695) (lf 6241787981) (lf 8389435437) (lf 1015815))) (node (node (node (lf 10403094675) (lf 128656283091016) (lf 10403094675) (lf 10403094675)) (lf 136901614297241) (lf 48934106603593) (lf 141304358887647)) (node (lf 4093911069) (lf 7084410014100092207262) (lf 69825498701903) (lf 3440927)) (node (lf 127005875298467) (lf 127008023044291) (lf 128108608643239) (lf 3359103)) (node (lf 91880723694654925561987088) (lf 14027448519) (lf 140203907735783) (lf 117657945423896)))) (node (node (node (node (lf 1122437) (lf 131952670539816) (lf 1122437) (lf 1122437)) (lf 12282388627) (lf 8265082710607389065360) (lf 132507192074449)) (node (node (lf 30238650343447) (lf 139652339056726) (lf 30238650343447) (lf 30238650343447)) (lf 855787295844221098) (lf 123709622493337) (lf 70926889590849)) (node (lf 12819095703) (lf 141300197744801) (lf 140202699612319) (lf 3440961)) (node (lf 8560118009301034107016) (lf 8560262142083443769540) (lf 136905372803303) (lf 819205))) (node (node (node (lf 368657) (lf 105565599039546) (lf 368657) (lf 368657)) (lf 1499191) (lf 121510599237843) (lf 991333)) (node (node (lf 1253401) (lf 15704342628) (lf 1253401) (lf 1253401)) (lf 864795044787617948) (lf 122610245001371) (lf 1157564758855778496)) (node (lf 11476967587) (lf 14161600707) (lf 141302345490653) (lf 3473751)) (node (lf 11879686315) (lf 129207314784459) (lf 129207784521898) (lf 13422878792))) (node (node (node (lf 1695919) (lf 12885721152) (lf 1695919) (lf 1695919)) (lf 35737953558569) (lf 12617996333166656798742) (lf 1056893)) (node (node (lf 50031738707987) (lf 16644014200) (lf 50031738707987) (lf 50031738707987)) (lf 106115691372719) (lf 123709890977997) (lf 3195149)) (node (lf 56627600613411) (lf 47834058006599) (lf 15772442787) (lf 3539303)) (node (lf 12819226795) (lf 14832738507) (lf 69826572574823) (lf 12215001142))) (node (node (node (lf 12013723795) (lf 117661971955796) (lf 12013723795) (lf 12013723795)) (lf 12416524441) (lf 53332287348761) (lf 140754603065566)) (node (lf 12684861595) (lf 9371810785588483047582) (lf 69825364451359) (lf 3457321)) (node (lf 8486322021408760414342) (lf 8486466154191170060422) (lf 1071984270166999238) (lf 3473791)) (node (lf 106114751783081) (lf 14966972619) (lf 140203907735727) (lf 126454038577176))))) (node (node (node (node (node (lf 1204357) (lf 139648178307096) (lf 1204357) (lf 1204357)) (lf 132504104607913) (lf 8781650092566125297862) (lf 140203773485231)) (node (node (lf 1220629) (lf 131955623329876) (lf 1220629) (lf 1220629)) (lf 136901614182553) (lf 66526963769369) (lf 2105473)) (node (lf 12684861589) (lf 96718788228421268288241712) (lf 140202833862875) (lf 3359031)) (node (lf 89464347826477860678582308) (lf 99135754527523827993837576) (lf 1908841) (lf 12214902838))) (node (node (node (lf 581639) (lf 109963377180726) (lf 581639) (lf 581639)) (lf 12685041829) (lf 14430150867) (lf 1153054011731804368)) (node (node (lf 100615582834835) (lf 136354072559706) (lf 100615582834835) (lf 100615582834835)) (lf 1548349) (lf 136904298930329) (lf 70926620958785)) (node (lf 35736342749209) (lf 9445602264933595545760) (lf 9371954918371161194654) (lf 3375433)) (node (lf 102815948431523) (lf 1663051) (lf 136905372803241) (lf 16107217008))) (node (node (node (lf 1679533) (lf 12483067962) (lf 1679533) (lf 1679533)) (lf 1396149973036613654) (lf 119311307415701) (lf 2039929)) (node (node (lf 84628054252200188107210760) (lf 128658296356966) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 69823350956087) (lf 999919527894007962) (lf 3195139)) (node (lf 12013887651) (lf 1613893) (lf 141302345474209) (lf 3375457)) (node (lf 12684992677) (lf 981897982156300482) (lf 8389484589) (lf 15033491552))) (node (node (node (lf 1187977) (lf 12885917760) (lf 1187977) (lf 1187977)) (lf 66524279021593) (lf 122609976533143) (lf 70927023726687)) (node (lf 120407194820755) (lf 105015911309487) (lf 123709890928797) (lf 3424531)) (node (lf 100616656707747) (lf 98531217821735768159698950) (lf 61029808136231) (lf 3252619)) (node (lf 8781505959783715651750) (lf 1695823) (lf 69826438324327) (lf 1015825)))) (node (node (node (node (lf 1335431) (lf 109962437656616) (lf 1335431) (lf 1335431)) (lf 8855301943827497287824) (lf 53331750395977) (lf 9372026984762366017710)) (node (node (lf 117108525703317) (lf 123159664394326) (lf 117108525703317) (lf 117108525703317)) (lf 105016045559979) (lf 119311441764505) (lf 70927023841345)) (node (lf 10805829787) (lf 106115691421881) (lf 123710025162911) (lf 3506487)) (node (lf 128104447402149) (lf 128106595147973) (lf 62129454243913) (lf 13422862408))) (node (node (node (lf 1630343) (lf 123157516910646) (lf 1630343) (lf 1630343)) (lf 12685090965) (lf 14698602707) (lf 9445818464106941382832)) (node (node (lf 118209782145171) (lf 126458870415456) (lf 118209782145171) (lf 118209782145171)) (lf 12953559227) (lf 1558297154291458122) (lf 141304358969537)) (node (lf 53330676293657) (lf 4765294659) (lf 106390194929471084095537232) (lf 3195211)) (node (lf 129204361715875) (lf 12175328513094859710530) (lf 1925227) (lf 17046741118))) (node (node (node (lf 647185) (lf 12483264570) (lf 647185) (lf 647185)) (lf 105015642841239) (lf 972894631594852500) (lf 141303956054201)) (node (node (lf 7969822186296669536392) (lf 131957099724906) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 69823216705591) (lf 68725987057755) (lf 3350935)) (node (lf 55528357437477) (lf 117111747322053) (lf 9445746397716005126304) (lf 3490145)) (node (lf 4228243495) (lf 5167996997) (lf 8389533773) (lf 15704580202))) (node (node (node (lf 1812127763) (lf 123158724870216) (lf 1812127763) (lf 1812127763)) (lf 16711622839) (lf 999917878962077846) (lf 1720445434923302974)) (node (lf 981871590655615122) (lf 140200551866527) (lf 53332690034775) (lf 3473689)) (node (lf 127005875314855) (lf 127008023060679) (lf 1612349146650951718) (lf 3187075)) (node (lf 35737416605737) (lf 7449731143) (lf 140203907735787) (lf 105563317338136)))) (node (node (node (node (lf 1597603) (lf 11275108392) (lf 1597603) (lf 1597603)) (lf 1466515) (lf 132505178595533) (lf 1974385)) (node (node (lf 1237015) (lf 131955757547606) (lf 1237015) (lf 1237015)) (lf 105015911276699) (lf 119311441666201) (lf 70927023611969)) (node (lf 10671579287) (lf 106115691389089) (lf 140202699612375) (lf 3350935)) (node (lf 6789194545579406164104) (lf 128107132035269) (lf 62129454227497) (lf 14630469637))) (node (node (node (lf 7379382255801213173892) (lf 131953610063926) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 101167016476820) (lf 14698569875) (lf 1728691)) (node (node (lf 7896026202252887867526) (lf 15033401440) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 12685107357) (lf 122610379350219) (lf 141303956250817)) (node (lf 8265006124671624773776) (lf 14161584323) (lf 106390194929469984315408416) (lf 3359063)) (node (lf 1053937981860438178) (lf 129206509478091) (lf 130857656139978) (lf 12214919222))) (node (node (node (lf 1695879) (lf 117660629778496) (lf 1695879) (lf 1695879)) (lf 855785096552431766) (lf 1540282755513507910) (lf 140754200232120)) (node (node (lf 50031738724379) (lf 136355548954736) (lf 50031738724379) (lf 50031738724379)) (lf 106115691405487) (lf 68725987057741) (lf 3547567)) (node (lf 774711505958748292) (lf 954875284611965060) (lf 15504007363) (lf 3424615)) (node (lf 12819243183) (lf 663629) (lf 1957999) (lf 1106044))) (node (node (node (lf 12013707411) (lf 131954818023496) (lf 12013707411) (lf 12013707411)) (lf 12953526441) (lf 48934106603545) (lf 141304358887615)) (node (lf 6241394717) (lf 9371810785588751548590) (lf 69825498701855) (lf 3522847)) (node (lf 127005875364007) (lf 127008023109831) (lf 131407277777095) (lf 3383707)) (node (lf 91882494649641645491191824) (lf 14966989007) (lf 132507192058063) (lf 119856968712216)))) (node (node (node (node (lf 1220741) (lf 11275305000) (lf 1220741) (lf 1220741)) (lf 12550824099) (lf 8855378520966094717072) (lf 132507192074417)) (node (node (lf 47830836387863) (lf 123159932829786) (lf 47830836387863) (lf 47830836387863)) (lf 855787295844221082) (lf 136903762026697) (lf 70926889525345)) (node (lf 14966579351) (lf 141300197728441) (lf 140202699579599) (lf 3506497)) (node (lf 1400875) (lf 7969930299079227113608) (lf 132506789404873) (lf 1089636))) (node (node (node (lf 630801) (lf 109963645616186) (lf 630801) (lf 630801)) (lf 1396149973103861798) (lf 119311307530437) (lf 991317)) (node (node (lf 48930482233353) (lf 16107044964) (lf 48930482233353) (lf 48930482233353)) (lf 1564735) (lf 999920078253867210) (lf 1157564758318907584)) (node (lf 15235063971) (lf 15235342531) (lf 123710025212065) (lf 3490135)) (node (lf 11611234469) (lf 120410416439491) (lf 1071985919098699946) (lf 14228185172))) (node (node (node (lf 927837191354318982) (lf 126456722931776) (lf 927837191354318982) (lf 927837191354318982)) (lf 35737953558553) (lf 1540282755446259734) (lf 1024093)) (node (node (lf 120407194837147) (lf 139654620758136) (lf 120407194837147) (lf 120407194837147)) (lf 106115691372703) (lf 123709890977949) (lf 3244301)) (node (lf 56628003282983) (lf 56630151028807) (lf 1053968771877191842) (lf 3375473)) (node (lf 16040452267) (lf 14027432133) (lf 62129856897103) (lf 14630469649))) (node (node (node (lf 14161207443) (lf 119860995244116) (lf 14161207443) (lf 14161207443)) (lf 16711622825) (lf 48934106505241) (lf 140754603065534)) (node (lf 14832345243) (lf 9371806279240076607646) (lf 69825364418639) (lf 3506473)) (node (lf 8486322024707362447494) (lf 8486466157489772093574) (lf 1071984270166999206) (lf 3506559)) (node (lf 132503030849705) (lf 16040714443) (lf 140203773485287) (lf 128653061865496))))) (node (node (node (node (node (lf 1335429) (lf 100066832859176) (lf 1335429) (lf 1335429)) (lf 7084346957107568115856) (lf 1712209) (lf 140203773452495)) (node (node (lf 10182981046451145187332) (lf 14228095060) (lf 10182981046451145187332) (lf 10182981046451145187332)) (lf 9150449853405433495704) (lf 123709622509781) (lf 70927023841401)) (node (lf 14832345237) (lf 96718788228421268288241696) (lf 123710025195679) (lf 3408183)) (node (lf 89464347826474012186542088) (lf 99135754527527676485877768) (lf 62129454243941) (lf 12483338298))) (node (node (node (lf 1122439) (lf 116560447045686) (lf 1122439) (lf 1122439)) (lf 12685041813) (lf 14698586323) (lf 1153054011731804336)) (node (node (lf 118208171548823) (lf 14630748250) (lf 118208171548823) (lf 118208171548823)) (lf 35738222026797) (lf 136903761928345) (lf 70926084087873)) (node (lf 53328528793625) (lf 9445602264933595480224) (lf 9371954918371161129118) (lf 3424585)) (node (lf 129204227498147) (lf 58829979623499) (lf 132506789159081) (lf 16644087928))) (node (node (node (lf 918828892453732484) (lf 126456320278586) (lf 918828892453732484) (lf 918828892453732484)) (lf 105015777091735) (lf 121510330671253) (lf 13872528070709319761976)) (node (node (lf 84628054252200188107194376) (lf 131956831289446) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 69823350956079) (lf 1810525) (lf 3219847)) (node (lf 15235113123) (lf 55530236715075) (lf 9445746397716005191888) (lf 3408225)) (node (lf 846773498580123812) (lf 1053955576194228418) (lf 8389533797) (lf 819207))) (node (node (node (lf 1319057) (lf 139650862661696) (lf 1319057) (lf 1319057)) (lf 12953526455) (lf 999917878962176198) (lf 70927023595583)) (node (lf 120409073901723) (lf 105015911309471) (lf 1008927827197264028) (lf 3227925)) (node (lf 127004935774371) (lf 118210990497987) (lf 1612349146718330950) (lf 3375481)) (node (lf 1450033) (lf 5436465227) (lf 69826438291535) (lf 1187964)))) (node (node (node (node (lf 1597575) (lf 117659019165736) (lf 1597575) (lf 1597575)) (lf 1499315) (lf 62128917192777) (lf 8855513644349823500462)) (node (node (lf 14295441557) (lf 14362116182) (lf 14295441557) (lf 14295441557)) (lf 105016045559963) (lf 123709622509769) (lf 70927023808577)) (node (lf 10805829783) (lf 106115691421873) (lf 140202833862863) (lf 3522871)) (node (lf 101716705222823) (lf 128107132035271) (lf 62129454243881) (lf 14228168788))) (node (node (node (lf 1122313) (lf 12214632502) (lf 1122313) (lf 1122313)) (lf 12684927125) (lf 14430134467) (lf 1153054011328954544)) (node (node (lf 118209782210711) (lf 128657893703776) (lf 118209782210711) (lf 118209782210711)) (lf 106115557187757) (lf 1558297154291458074) (lf 141304358904033)) (node (lf 106113677910173) (lf 5033730115) (lf 106390194929471084095537184) (lf 3342667)) (node (lf 129205167055019) (lf 12175328519692063703115) (lf 131407411962059) (lf 10200743943))) (node (node (node (lf 9961593105864873607174) (lf 139650460008506) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 855785096552530086) (lf 990909030104334484) (lf 136904835801273)) (node (node (lf 7969822190145161576584) (lf 136355146301546) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 69823216705583) (lf 53332555816989) (lf 3449251)) (node (lf 11342749859) (lf 918844288368394372) (lf 9445746397715736690848) (lf 3514795)) (node (lf 7449468967) (lf 6241755211) (lf 8389533741) (lf 16107233392))) (node (node (node (lf 1234000593027235859) (lf 13422592072) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 136902151184567) (lf 999917328870719638) (lf 14093889002892771967038)) (node (lf 981886983818403986) (lf 140200551833775) (lf 69825498701915) (lf 3490073)) (node (lf 100617059360931) (lf 118211393151171) (lf 131407277777123) (lf 3219847)) (node (lf 62125695672361) (lf 7449862223) (lf 132507192090831) (lf 109961363914776)))) (node (node (node (node (lf 873787397950718084) (lf 126455112319016) (lf 873787397950718084) (lf 873787397950718084)) (lf 12550856883) (lf 123709085573321) (lf 111225898279995991730552880)) (node (node (lf 30238247673875) (lf 136353804124246) (lf 30238247673875) (lf 30238247673875)) (lf 105015911211163) (lf 136903762043033) (lf 70926889590897)) (node (lf 12819095707) (lf 141300197744825) (lf 122610245099679) (lf 3375425)) (node (lf 8560118005452542083208) (lf 128107668906181) (lf 57731139051561) (lf 14630821978))) (node (node (node (lf 7379454313395251101828) (lf 12214829110) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 103366039732372) (lf 8043744303020015894674) (lf 15168323762)) (node (node (lf 7896026205551489900678) (lf 139653010145376) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 12953559213) (lf 122610379350171) (lf 141303956119745)) (node (lf 8265006124671490523280) (lf 15235326147) (lf 123710025212121) (lf 3408215)) (node (lf 3288703013) (lf 120410282221763) (lf 130857656139946) (lf 12483354682))) (node (node (node (lf 1433759) (lf 119859653066816) (lf 1433759) (lf 1433759)) (lf 855784546461073558) (lf 1540282755513507862) (lf 136904768684216)) (node (node (lf 50029859659795) (lf 16107143280) (lf 50029859659795) (lf 50029859659795)) (lf 106115691405471) (lf 68725987057693) (lf 3383707)) (node (lf 1368103) (lf 1630279) (lf 15504007331) (lf 3457383)) (node (lf 16040468655) (lf 14027432139) (lf 62129856929895) (lf 17046757502))) (node (node (node (lf 14161191059) (lf 13422788680) (lf 14161191059) (lf 14161191059)) (lf 12953526425) (lf 53332287348809) (lf 141304358756543)) (node (lf 10805813403) (lf 9371810785588751548574) (lf 69825364451415) (lf 3375401)) (node (lf 6715398561535624495238) (lf 7896134315035445444742) (lf 131407277777063) (lf 3408255)) (node (lf 97318524526761) (lf 16040730831) (lf 132507192058031) (lf 123155503644696)))) (node (node (node (node (lf 1351813) (lf 139649252048936) (lf 1351813) (lf 1351813)) (lf 12550824083) (lf 8855446076609906966672) (lf 141303419363505)) (node (node (lf 47832447000599) (lf 14630551642) (lf 47832447000599) (lf 47832447000599)) (lf 855787295844155546) (lf 119311307448473) (lf 70926889525313)) (node (lf 14966841503) (lf 141300197728417) (lf 140202699579551) (lf 3522881)) (node (lf 58827831877675) (lf 8560262138234951729288) (lf 136904835915977) (lf 15436128358))) (node (node (node (lf 9887797121271134814212) (lf 116560715481146) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 1396149973103861782) (lf 119311307530389) (lf 1024101)) (node (node (lf 84628054144109948558278664) (lf 16643981412) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 35738356244535) (lf 999920078253867162) (lf 1157561459784024256)) (node (lf 11476983971) (lf 14161633475) (lf 123710025179345) (lf 3539287)) (node (lf 12684992683) (lf 129206509461699) (lf 7584178277) (lf 14362402902))) (node (node (node (lf 270353) (lf 128655746220096) (lf 270353) (lf 270353)) (lf 31339772715033) (lf 119311441748119) (lf 1024061)) (node (node (lf 102814874558611) (lf 17046683772) (lf 102814874558611) (lf 102814874558611)) (lf 140200686117047) (lf 121510733455565) (lf 3162383)) (node (lf 56628540153895) (lf 56630687899719) (lf 827429) (lf 3441009)) (node (lf 12819226791) (lf 14832771277) (lf 62129856897071) (lf 15033573472))) (node (node (node (lf 12013756563) (lf 123159530176596) (lf 12013756563) (lf 12013756563)) (lf 16711622809) (lf 66526426882073) (lf 140754602934462)) (node (lf 10805813397) (lf 1581121) (lf 69825364418591) (lf 3522857)) (node (lf 8486322024707295297670) (lf 8486466157489704943750) (lf 1044962122311188646) (lf 3539327)) (node (lf 132504104607919) (lf 14966972615) (lf 131407411994831) (lf 131951596797976))))) (node (node (node (node (node (lf 1597573) (lf 102265856147496) (lf 1597573) (lf 1597573)) (lf 8855234388183685070992) (lf 53331750412361) (lf 140203773452463)) (node (node (lf 117108257235091) (lf 139652204838996) (lf 117108257235091) (lf 117108257235091)) (lf 1531963) (lf 119311441764553) (lf 70927023841393)) (node (lf 14832607389) (lf 96718788228421268019740704) (lf 123710025162959) (lf 3424567)) (node (lf 89464347826477860678582280) (lf 99135754527527676485861384) (lf 57731273498697) (lf 12885991488))) (node (node (node (lf 1237127) (lf 117659958689846) (lf 1237127) (lf 1237127)) (lf 12013838485) (lf 14295916739) (lf 1085498367650955440)) (node (node (lf 118209782161559) (lf 139652607492186) (lf 118209782161559) (lf 118209782161559)) (lf 68723839311931) (lf 1794139) (lf 141304358969585)) (node (lf 53330676293663) (lf 9445602264933327044768) (lf 9371954918370892693662) (lf 3457353)) (node (lf 129205167038635) (lf 58829979639883) (lf 136904835670185) (lf 1015813))) (node (node (node (lf 253969) (lf 128655343566906) (lf 253969) (lf 253969)) (lf 101717107859607) (lf 990910679573217476) (lf 141303956185305)) (node (node (lf 101715094462613) (lf 15436054630) (lf 101715094462613) (lf 101715094462613)) (lf 69823350956063) (lf 53332555817045) (lf 3227907)) (node (lf 8338730055520019054755) (lf 117111478853827) (lf 8302034753247350751392) (lf 3440993)) (node (lf 3288719399) (lf 1679437) (lf 7584129101) (lf 1106020))) (node (node (node (lf 1450129) (lf 117661166649416) (lf 1450129) (lf 1450129)) (lf 12416639145) (lf 999917878962176150) (lf 1720445434923434078)) (node (lf 120409073868947) (lf 140200551866551) (lf 1008927826794610844) (lf 3375385)) (node (lf 100617059377319) (lf 127007083520195) (lf 1612349146718330918) (lf 3449251)) (node (lf 35737416622121) (lf 5302214727) (lf 69826438291503) (lf 92369177608216)))) (node (node (node (node (lf 1335443) (lf 119858042454056) (lf 1335443) (lf 1335443)) (lf 1532083) (lf 101553310987325458780586000) (lf 9372026984762097385646)) (node (node (lf 14295474325) (lf 126458199326806) (lf 14295474325) (lf 14295474325)) (lf 103916399648939) (lf 136904298930391) (lf 70927023743073)) (node (lf 12819112095) (lf 141300197744829) (lf 140202833862815) (lf 3391803)) (node (lf 128104984289447) (lf 128107668906183) (lf 57731273269289) (lf 14362001413))) (node (node (node (lf 40134926082057) (lf 126456051843126) (lf 40134926082057) (lf 40134926082057)) (lf 103366442500260) (lf 14430134419) (lf 1859795)) (node (node (lf 6715326495144419672198) (lf 131956428636256) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 106115557187741) (lf 1558297154224209946) (lf 141304358904001)) (node (lf 7084274890716363292816) (lf 13356277955) (lf 106390194929471084095471648) (lf 3178833)) (node (lf 129205167022243) (lf 113813212455107) (lf 131407411962027) (lf 10201653272))) (node (node (node (lf 1302663) (lf 109964048269376) (lf 1302663) (lf 1302663)) (lf 855785096552530070) (lf 990910679573102740) (lf 140754200363224)) (node (node (lf 7969822190145161560200) (lf 15704490090) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 69823216672815) (lf 68725718605909) (lf 3482023)) (node (lf 11611185315) (lf 954873085387358340) (lf 9445746396616225063072) (lf 3539297)) (node (lf 11879702699) (lf 5436448837) (lf 8389435469) (lf 16644104312))) (node (node (node (lf 10134659219) (lf 126457259802696) (lf 10134659219) (lf 10134659219)) (lf 136901614297257) (lf 1777753) (lf 1720444884026638398)) (node (lf 2214830107) (lf 140200551833759) (lf 69825498701911) (lf 3522841)) (node (lf 127005338427555) (lf 127007486173379) (lf 128108608643271) (lf 3416479)) (node (lf 62126769446953) (lf 14027448523) (lf 132507192090799) (lf 116558433779736)))) (node (node (node (node (lf 172037) (lf 128654135607336) (lf 172037) (lf 172037)) (lf 12282388643) (lf 132505178595529) (lf 141303419363561)) (node (node (lf 47830433718291) (lf 14362312790) (lf 47830433718291) (lf 47830433718291)) (lf 102816351084699) (lf 136904298930389) (lf 70926889590881)) (node (lf 14966579355) (lf 141300197744817) (lf 140202699612367) (lf 3408193)) (node (lf 8560118009301034123400) (lf 128106595131529) (lf 62129453998121) (lf 15033475168))) (node (node (node (lf 237585) (lf 139650191573046) (lf 237585) (lf 237585)) (lf 103366442385556) (lf 1744981) (lf 1024121)) (node (node (lf 7896026205551422750854) (lf 15435874404) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12953559197) (lf 121510733373595) (lf 141303419248833)) (node (lf 11208532131) (lf 13624729795) (lf 123710025212113) (lf 3424599)) (node (lf 401453) (lf 129206375243971) (lf 130857655943338) (lf 12886007872))) (node (node (node (lf 1695903) (lf 123158187999296) (lf 1695903) (lf 1695903)) (lf 1515577) (lf 1540279456911376406) (lf 1153058409375531192)) (node (node (lf 50031738740763) (lf 139654083887216) (lf 50031738740763) (lf 50031738740763)) (lf 140200686117051) (lf 123709890978005) (lf 3178765)) (node (lf 30239321546787) (lf 47833655337027) (lf 15772442819) (lf 3506535)) (node (lf 11745452199) (lf 13758980293) (lf 69826572574827) (lf 10201735192))) (node (node (node (lf 10403111059) (lf 139651399532616) (lf 10403111059) (lf 10403111059)) (lf 16711688377) (lf 66526963769431) (lf 140203773386943)) (node (lf 10537361557) (lf 9371810785588751483038) (lf 69825364451407) (lf 3424553)) (node (lf 8486285992611741450374) (lf 8486430125394151096454) (lf 131407143526567) (lf 3441023)) (node (lf 106114751783085) (lf 13893198023) (lf 140203907735759) (lf 10201366552)))) (node (node (node (node (lf 1613957) (lf 102266795671606) (lf 1613957) (lf 1613957)) (lf 12685090995) (lf 8855446076609906933904) (lf 141303419314385)) (node (node (lf 47832446984211) (lf 128657491050586) (lf 47832446984211) (lf 47832446984211)) (lf 846779546229620890) (lf 136903762026649) (lf 70926889394241)) (node (lf 8191210140627843104918) (lf 7121298999747529801888) (lf 9371954918371161194702) (lf 3547567)) (node (lf 58827831861283) (lf 8560262142083443769480) (lf 136904835915945) (lf 15704342533))) (node (node (node (lf 1417373) (lf 117660227125306) (lf 1417373) (lf 1417373)) (lf 1396146674501730326) (lf 121510599237829) (lf 1024085)) (node (node (lf 84628054252200188107210772) (lf 1015908) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 69823350956091) (lf 999920078253801626) (lf 3162371)) (node (lf 12013854883) (lf 15235375299) (lf 141302345490649) (lf 3391835)) (node (lf 11879686309) (lf 129207314800843) (lf 8389533803) (lf 14630469639))) (node (node (node (lf 401425) (lf 131954281152576) (lf 401425) (lf 401425)) (lf 35737953443865) (lf 122610110881991) (lf 8389369917)) (node (lf 120409073885339) (lf 140200686117039) (lf 121510733455517) (lf 3211535)) (node (lf 56628540137507) (lf 56630687883331) (lf 6778560549) (lf 3457393)) (node (lf 16040452263) (lf 14832738501) (lf 69826572574799) (lf 819217))) (node (node (node (lf 14161240211) (lf 14227898452) (lf 14161240211) (lf 14161240211)) (lf 136902151184553) (lf 53332287332377) (lf 1153061708313116862)) (node (lf 12684894365) (lf 35738356162593) (lf 123710025195735) (lf 3178801)) (node (lf 1384489) (lf 1646665) (lf 1071984270166769830) (lf 10201636888)) (node (lf 132503030833321) (lf 16040714439) (lf 131407411994799) (lf 136349643374616))))))
set_option maxRecDepth 524288 in
private def p1849376 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13636e804c8e0313d422946c5899621ea0f8c1f1007a1b143804a99898a14b254bc4a50ca92a560dd8298910317044404a938bc6199a548c1af05312a3e1b28464951b144c3404a8b8dce030a544c5a30ca11cde3b3873708a92a1e10186248ea71ddc2ec85850ea528162d3865480ff01fc50248838b8a220a542c16b04991d4e3b387530acd2a0e477866915030afc4104a2f82e209524b0c09d145e29f217ac119023a2452179c2f500aa0bca399c25b0256279c18289610e6529fe27e866a94fb027423d84568eab1d543344a7b8ea61d9c3bb866894f3030405f812b102200bc4354a7786ea0fc41ff862686370c6c187824c94eb08cc1178103012129ce12c8a71857a08ea537c5a313b929b612c86cf82ba1b3c2b2496d805225b2535c5f914d30ba433d4a678922259a532c1d30c51298e21184890891298608c846c8ed712f425f833d07891b763b586dc94bf0cc41e248699146126c4344a5d85ce095252dc6a70c9d29660d785b894af0f042d94a558bf619e2529c2150c6929463bb86e98ece1ba23aac7550ef1293e3558652949b1acc4b44a4b8b62130a392c7670e4928962438a249493185c2d94a478bc627ea522c08904611c3638f870c948716c41504a4180fa03a251fc9090e7127e623a89f88ec3174c2d9475f8ec21d7a51ec58b132d28ee23a835d081a0e0251cc2130c6928de2118464946b0afc3344a338bb20d744d0c9a10ccd28c604e825b13ce0b0c517c9ef047910d60078013086928b6326832694570d74514c4530e721d563b087550ac9289e4b7852c8e971d343a54a25884623b2511c20f0c69288600880e713b1287e31983c109860a5c47c4a1d8c6216ca50dc12b13ce28663b9852c942f09b4193477393361d0a3b8c5d30c511d6e3b887730eb5285604680ce9427193c508c65504da1aea507c271019928362ea8564926f024c49b4a0b857619ea504c5d30cf5281e0448234850b02341424a0593da18d2367c7550d9e1c2411d45af8b5e0a82501c49513391b363a986cd0eee199a500c36b0b3a12441cf49ff892219524fec12b0a5927ee0ae856693f3103429549f78eee1c1e3b3870693eb1ddc4f9c7670ea527c62a885b293df1cec3a6870a93db003c008855a93d707bc0c349e984fa033a4f3c09d08a9279609d863493c7175c33349e1886603a24d3c693134d277e137825093bb09ec32849db82e216024c9c12b132527661e284c28e3b1df418286d38da61c724ebc35d13ab178c2b249d389de199a4e8c12b005e097c06249cf84d6083411749cd8bc6159a194c2650651272e04e8703857a08f236fc4c50686113236bc7030ee61b9a360c6df00991afe04e8456824f049c160830687531b5c01e419f8d821afa0cec19d033e12b425580d301b20ea41d288f693930cc41eb8350848f04dc1238232938f109425e49c580f202ba4e1c16b032d270600983710af215f42fa8174937f0f7c1a849b7936e26fc405859310d926fe2cb8591102526f643b8595118126de4db88ba937700bc06249b99132122444349b790e6165440c49b5936a21bc2ca8814936b161c2c4880a93670b7433e49b1857a0c12393c7610e4d26be2f8857a92ff0b2c4bc479f92fe1e7a4d6c27d0ca126ae0aa82508dab1b543998452935317ac48749a789de2696161866a934713bc4bc89a19252114a4cfc7670e6d267613e865293371dcc399499983de06224cbc35d0ac9265604480e701011b8610782ab045d1b2e02686cb0dc1264e20685308ea31d443b987229323039c261498f84ae194a4c6c32f06ed262e2f28666931309ac32a498792ae1b9a37ec6d30df91bde3b386f6930b17642b249838bb216142b3498186ba114a4bfc5c10f312556168895492fb05ac2bd497b842a0b9c14d497989de19aa4bbc51b12eb181433c497386d615e24b8c66712df24cc3a1496d83ba016a4b5c5990c9d25a613b86528ddb1d3437649678b42193a2b5c5e30ad525963bb86cd0e0e08ea4b1c70312c31dcc38a495f8b4e24d21f6c66b07da19a24aec2c30475256e284867c92b3083c14d49578daa1dc43354955842a093a4a9c26b0ca525463d3863d0f31253e106826b049d1be636786f8929b0efc261494b8b3e09fc32849498be219ea4a3c4890ca92516244865292871aac4964941841a0994127493f8846121449ec50908cd24ee21284d7097924e6247891c926f0d54234493584f61952499c7730ee124c6289846c925f09b4328492d84ee1942495c26d0ca51ca61b589228da31b4439449298e6e1d9c3bb492784ee1acc32849258bc619a2491c423090e11a2490c20d04d6094248fc599123b1ac4327491b87b216e248cc6a90946194a48bc2b500892456211848908cd24461ff8910922717a42dd491183c2016a487c6a70cf124360c187510ee61bd2485c70912131d843aa490785d6147434048ff8dae23fa482c0e70979240e04e823c9203057411d48ff8b9200f247ec5510c691b7e36f86d9807a1b1636286d891f717542b346bf8d7e000247cc557078216e247bc001007a1afc3b586d691eb1dcc38148f3877e145c25d48f1841e0aac14d48ef859619a2476c36b08c923ae1dd834082bf057c0b086c380020134361876d0dbd23a636f804c91cf171445748e5866a0cc42d948e3829a08ca470c08d0895237e31c863b10fd) (q (ReplayFast.packedGroup 6 0x1204579840b0a62135459941c9839207340c346d98b8e1b625aac25f16a704ac1834b5182b2159a5a7c331169b0f5c1a64b4b857e2c6a59fc6d30e9d0e0659f838086af0d5c2294b498846121c2234b478b8a22a25a2c5c510252d0e211842515912d062e287f6967f266c3914b3d8b8a21b259dc5c5116d2ce62e285d9116d1e562528794941f029c24a8a0e966f12444764b35857e19aa574c53115d22cce09286c0964f2c9c25d4b318866086431a4b2b899a2caa079c475081a27e40798530965f085c596c5590c692cae06984ac965300bc1c14b27822e1302592c6ef0e2d008e017838500460e1a56cc5e115b12c8e203835907092c8615f8b1c963f0f5420c4b1d854e2c6e09583048d8b13443624b198846112a58bc00b039d2c56005874c8817134c2054b138912127c3f84b118c6215ea035c06b08a925964b28668961f04f40d84b0d90ca0af441b4b0b8aa216d2584c49100c12c1e2ec885a95ef0a0457b4b05894a0182581c49107412c062ac81a50b692bfe04e87e695fb0034004802895f700bc1c34af98bd215e257bc4950ca52bd645585d9115d2bce20684810a552bc627480931229008e195802295df12243274aed805e04ac0614aeb814e119a574c4c90817102c2954ae7814e093a388c1ef0f1506763888741033a0a22572c77313f12b8e494866695c31b4c3be4adf8502195a56ec2cb04792b6e1ff837495b307a430a4ad78c62093a56ac5990ca12b4e24f82710ca523de06c88f6959b127c56640618b3a193a02ec06100ba14c2568c8a9111a13ac44e4acf83de1e1a566c2810ca52b2e2de88d48e43085c0bb400180021c82564cac91596226c27a888a959713b42778888959322d444c84eb114d2b1e0d085b6958b112c19784689587146c28e800c95830fcc1fe839e957f1c3c2e0873a957b023c15b82309577027422c4ab9906217044164ab7916a132c4534ab5822204c20b7c16f0b012ace0d785b495630fe42d94aaf8056009c2344aad823602d2555c3f300d12aa623d89e68a5f04ac2974aa5915a132c44f49c194ee2702540c2bf0596208253bc66b137e2a02517c9bf1066278c4184a21822e03a24e2c8d10b8223024e0c839134a207a3dec7bd1196170445d49bf859619aa4d8c40d005e0e124c6c4010c1e261602a852692271564291c2110c69147e29180570a3d1ffe029804f0a4d1f5621385570c691f4e08d80b08f9f27bc11f47cd86960e6a3d8c347073511de23b87b08f97046c05b47c98aa615e23e3c2110c6a04ec1174063846208dc108801c8033018c00c47c38f82201412d87e68f83097c12c87e88f7b16fc2e288b88f7722a4265889c88fb1fcc04e882888ef11dc445847d0fe91ee63db84e5088d1ede2258105088d1ed610984290c691ece055824e890706e42da447788ee120c3f8405b80b6132c3b147a3801e084c3d147b19162225423c87fe8f5f010407447ab805600a42c047a984ae09f413587fd106604ac4d847a5896616ca3d1c0890f4308cc11881c300391e7621283c1077212cc1a684468f2f126c3cac59d0ca91e4615e825906051e361e083408f1704ac12f83088f0f0af412c815d0476258c181415f8aa6057a3c2c68913a51e0e2c28984802b1e8c00a47818f221eda3bfc78d0f691dbe3c387b28edb1e0c3d847678f521eba3b1c7970edd1d363d2876c8e7f1eac3b3473b8f421d8a395c78b0e991c7e3bf873e8e271e7439d470f8f361caa0e7c7810e3d019e3c2871280b71e543874025839e019a00cc019004900c600c803080670064019400d801a016a005c00b00b50026004805a802b1f3400a47b78f7a00523dac7bb00291ece3db80148f631ecc00a47af8fa600523b7c7c300291db63e780148ecf1f5400a47638f9600523a6c7b900291cfe3d780148e771f2400a472b8f8e005238fc7b100291c4e3da80148e1f1f0400a405180a20052027c04f002900ae0158014805300a400a405380a60052013c0270029000638980008d8f1d8c36346e58ec61b92379c76d0e5501b63b3806c8de31dbc39f46ef8ede1c3a084c71f02111b8e38f86ee8db71d3439d41098de60422364c6f1021101b6371806c807b1b6c01e40018d920002363c6c70001057e00689c0804300840af4911805629da03fc07d00fd10862198a20848f085c123440f842e28ba0f9c05f03e50d8e2a889128047008c1b1408580c2103a00bc017010910460308410883f09dc370406780ce2a9220ec02b1319007e00f89be86fb009c4e2406980d2107a1bdc02b06f90dd6015837486f300ac1bc437780560dea1a7c02b06ed00d600f834e804b009401a441b80d2108220cc0690831082e034841c812301a420d401b80360242103c067040d08160338204825f019c105406580ca04ba018c025006104d6032813480670094019413180ca04c21a9c02b122102be01380ae8163009c05840b5804e02d2059c027016505ee014817a82eb00a40ba40b7804e02da104c067041104ce032813282f300a40bc417d805205f20bbc02902ed0d4600f8350869b007c1a64153803e0d4a00ec01d02a5297e1eb8a5e9393007c4e44aa7829a05440d94aa583720822551c21515092a861df85b8953f0efc2d94a9d88020fcc31543f58c4a0fd43164a9b877e15442fe85b290f70efc20140f581ea0c8a36ec1170535) (ReplayFast.packedGroup 6 0x2b42334afd8fc22bf2640cc9f117d0bfe23d82fe98a7096c62947b38d1e323a399c2190f65182e3f080f70089182630480590c1519b623c873285ff096417f45d58baa19b25c2c21517092cce3498b3296971a4c5a54b218d3e2c8258ec69f16392b162138ac498cf1a746404b2388ea2c8a558c4011561001e2c5800682df15540b74a598ab229625c1c21517052c3e0eb8b0e975b0fdc633414382862eb2601c13918052dfe03b8b7e96fb15445be4ca78fc2002c004800d0e2532962e288189947171442f4ca18fc2002c004800d0edd327e56588ce97db01dc5f64c9d8fc20024006800b0f5525b63f0896c95fb002c57e4c9b84ca0b741264c99859608ea3f2c3550ad11f863f287e0992f1ba437b80c31356061264ac21b0c69324e2118634992313b4265852a867b0cf41e14c8f89de278a646c21505ce0932645c475130132262778c8788b224a44bc4c85841a029c13482509907083453a8c51001e2c92640c2a70f3531fe0468279046531f609f817498f72ee43ac4adf8d662b7a63cc6ab159931de09c801c926310ac4984c7582c609323f2c63d0fc92bde16b867a8abf24ac57b80ae83131654017825f025607bc20685310e8e1bdc39281890abe2bea639c49f16ad31c62d0898898df08345c04c6d826e0072635c2590b1205742b387590e1a257239bc7370eed31a634984ed1349319e19b834e98cb126c4af4c6389de11e448189ef157531865af877698bf183c2da4721849e1c841294c5d86ba1b543914c5b8126253a62cc4310c692416219890482130b1c08449998b2e00bc12f899885530aa41814c57841e08d262ac3c10975314e161890298a308cc0378a74989f04942964c4d86760d3a625c0e7053d31263698710988f0cd41a84c4581ce1302621c335069919b62c58c2680f701ec03c8634859f0b3c2f0866c86b3266c1ac4c4182aa15f205bc0cf019a01bc05b4c3f91ca0d3261ec08d089130ee1688c3b01ee23c261dc265046130e62d18c3784de194261ac20f05312d364728b4c9867207c4268a47108d2c961288bd3049d1e4615e8791164a0a22618c20f045e30be15882b3008930b610d821d0ed930ae2cf8934985309ec13e8030984f11ec5154c25884612242234c23841e2e42610c1690af504b63598c21064604b40224c218d66307e1008320983b147460dc2e10cf9306630382df0cf5305e355894a8fb31f640058009001a1db260ac11b015d304e108821318091a3634288630d1a2372342c6850d322192538c863109629c441a4c118112023c0754b97884a2e5c4e347d78fae002c00680090e3d303e319824d04a204640584c0d922e08ec11e815d013a1fe248bc901111d000e001891696b7000c5ad498b8006262a57ec00315f9014600180508fff000c3ff404f8006013a013c003004d014e00180528053000c0144aaf80062aba015c00300551eae00187aa94eb000c53a404580060112605c10701f60a72604c4f50ccd301600186331809301e1eb83c2975b06f45d64c0589122aba601c1bb03613006080813097ff15442fd858097fb08c411a827b00392fee04e80be97f31684250864e97ef12840304bf589422efa5f9c5a30cad2dd635a8b74923b168c48e4bf18aa217fc5d44bef8bf619ea5f6c11301612fae1ae8be989d6114a0c1c34f08d9052e0f5814b030526ae04989aa97cf13d422a4be5892e1aa43294be389ea19aa5f0c4eb08a92f7e355865096f7167c5bd4bdd89762f6e20085b297b3180428b868097af074c1044bd58d02185c33e4bd383ba05da5e8c35d171d1abe35782dd0cf52f3e47a8900979b11cc4f34bb397661d3258cc40d0c29122e2458b18979706b41504bc983c20be25e3c1ad05d20a821acc4fb06b2114a5e2c10d016d2f0e2cf8654978316845cc4bbf8d66168432b4bbd82ea16025ddc42508990c2e119830b04692ee6386823e976f16fc00a4bb5862615225d9c6370ecd2ec6155829880b712ec02d420783aa081a5d7c4eb13f103c618380f106052eb614781b0934313ec4d04bab8a0619f231dc63b0e992ea60d685b4974f123c5d2c6b512d11dc62bc857d0bea05d21c3c15d04761c2437c87271212061c1c3856703ca10143b84ba38506194a5d0c1ef0305152e2a586470a8d1e6e0f78790800f0d745064005819e032c08681328007000c00380050f361d9a5cfc2d7173b1aac33e479b8c7a1e6a5cdc5a31733171400a4b9787f213025cac11102652d662428b58972709f45c8c08d04612e3e22b8a3f0ad10bfe0ae809d06ba163c0178a7d0e721cf437c86e30e1a061c06182ff04812e3604e880297170a6c0de82a097130a9c56742c1847a072c160804c970f04440324b8584d62484126806f05ca02c25c1c2e705311f763ee800b00121d8a57cc55115f12e06135824c96ff044c0574b7d8aa6155439d41cb847a072c11f4b7b82d609bc0ca4917957a245a4c5c00b001a009a27bc4f713152de62f4857a96ef11a41fe841c96eb125c4954b7389ea22325b8c2010c512dbe26b88a49343177c1ac89a096db2d1440c4b6b8d6a2b325b4c0c316cf1b8c39e4b6587160cbc1a64b63884a135c2244b618b7a22425afc9f3132d2d76397808496b7142c2838afc859b0b342f0866896b3108c22448ed891a23b25abc5990ca92cce12f8b208047120401141cd881a))) (q (ReplayFast.packedGroup 6 0x1192322c12f00ae004c0078351139200d4020804301d219142d084bf080233cc6b94645825e015c007801306a201040748351008601044e484bf098210043178d7111be1da2097cd9b084a35d410d8013025e16841a6804307ae0f6c4f28425097610045cb828d0436107c2d18059040a18a4324822e8c7322e444688b713ae21b2097c12f07f229642d2c76908ef18dc31c43ef862a0c44314428584ea2e42097cd751b362e5c146828501be0a5421280130b0612ec1d883bf07f60fbc1a68045072a166c2d284770a8a1adc0a7812e88ef0114009834d19ce086c15d844908ee08044f281c488ef1ae431481e5037e11dc342868c88ef36743b4808d186211dc12b87650c891da646688bd0b8223623b2c7650ed224cc3698b53124a364c3354b5390ba22b45a987fa9aef22e42f188b6850b2e5c06f8425002635dc1d8834d072a1694173804505ae1124142814f1861366e6ba80131b36168401a4d9b9afe366a6cec9c511b935de28b85f71aed366e46c86398c7222fa6ccc15d1399365e3de80069a4309ec690400790ea001c46a4d9591ba225c27788b29b0b36144464d93915613bc4474d9191ae224c27788ae800f237444b88cf1166231c67880069b1f23141ae88729b1b362c46b8689115d362e343869b116935e646b868b10bd35d66ba8d789b13225427788b09b0f155431a4d8589de22a25b0cb611125360e2de87f69b031a7434d88569aff18f46bec63f10fd35ee21286349af329646b94d77897610941a8803507b60e2c2014d75877e35ce3de8c8097332e643874d71808a0ee42d94d6f8232044c1504c55886231526b6c425172e297c2604d6b969a16ca342c68510c21a2c46d4cdd829a33726b4c3df056d359e2fd86809acb18d410882130055358e31882329ac3054411b448b811a122a47bc8330b8a20d2069c0d311ed357e2aa85530ed9357655c88349a37346c44849b1900223544d888b299cf121c6734d5b85da0bbc006453f8a7e14e42234881910221fa6acc8931a3222326abc3710055354e6a88d529aab14fc29e86289aa7047420081e10012003439f4d51880204740f0800a9a9f0b6c4b6820d04ca0b644c582509a9b17cc2fa898a9a97170445b4267841a099c5424bb7976e1cea6a4c37106e600240154d47801a002400587809a8b08341338d30875f0ebc20183db068108262e288c6832b065c0ca81bf0411350e1068267198135062aa8553004d34fe53a801b007e007269ec5c110e134ee1f883749a73126411d84489a6f05cc176824c9a6b0b8433d4d3394d619ec2fb898a9a6305ac128412f80b20114697812f038934be31081c4856f0adc15a80449a5b10944e384bb01be0ee40224d2b935a267425285a89a53122451b4b878b4e126c13786548a9f153c5c385449a4f126c2d08a5a99d30bb46744d238d4a348a67cccf90ccd27362f186cd1399349668e88969a3f108c68f4d2383de2d52690c14d045d347e68f889695b715ec56d857c9a3f108c68ec63d1119346e2e0888c8c3f171444641ab8356002a2a4c6070cf50abe30f8548855b0abc1568044874b0e943604d198b8a225a68bc62f0b6934562e088969a2717044484d1185a209320abc25902ae25723f0c7e10aae15640e747e18b6616e40ed85ed162d04b63f0812c98531f846144c318fc230c2001c7e100052d6e3f08b5a80171f8400540098fc20022006c7e100192b0e3f08ac280631f8401840338fc200ca1a9c7e106a501163f080449a1f22945f188dc9a1b1f8457e8009001a002c015857e9a171f8426f84dd0089342604680ff02022e443198448962b1f840068b149a0f19ec64f82549a0b118c5564d03858608f23aac5d90b161d524adc5490a9a0f74048438d8a12256c33c81e105e2333c087846b071a1532680c42f015d33fe3588a66985f1f846174cfd838633ee08382b8962f1f840068b1699571f84128857d195615ea498c3fb0856130c49884bb184703ec66346958d2a1a6442f493d8dba119c211842f00351b7603780ae8db3047436e440785860b2c431841f10950d6e1ad840707091906318857d0f920fae0ef817487030e0422b42a5891e24f211dc7e109c2138c02240f18d4a07bc5aa880104fa164c18182a30fc61f443d3815d01e2212c61181278c822212078c6a5024e0c0c078823b054a1c2448485690ace0fac2ee86d911d133e64fa856699ef13742604cf58b7216cc0ed81b080cf1f840058009001a019a679c5b30b6e15640ec81b08d1b1a3446c4cf18eae1b6c23a84ef130133be0ae858f0ad12fce13f86b317e528fe1ae847b000e28fc22c4ced87ee0cdc1e14ceb802202c2674c6070d01331e0898cc699cf0da42324ce58bee19e2671c3ef163d33861658242814302840274cdf8122151266ec1650329336e247846499b3178c6354cd7813a2e3a66ac3d90789334e42f8cd18b8a2162667c11905e1333626184bb01f603a2665c849199317144214cc780ee03a2662c7e10cfa32ac33c4cc384b60af458e498b8fc200244c546c58aca16242c28818899f1b1443e84cf113533060b3824c997f07642da4cbd8236327a65dc2ed196932e628d8cb78c0219e265ac6030cf532ce0f0860c99631f84005800d00121d9a657c39d073e0f6c1a84cad83a6065a655c11906a532a635385c51125327e0ef8afc991f) (q (ReplayFast.packedGroup 6 0xd1c2d085a70b3a2ecc13b82b70f4608dc118814f041a379a5d9c2f316e31aec4a94b4d825e1af61ef8d71084a2d3c35e834c957f2afc459869310c52afe345868910ad22f65a388b28d7b004407d459b8d662dc2122c12f1ae2135c12285171b8e145c33b8675023a35d4658800d0016002455f42459ae21094097824500220cc407d42459ae2109431d812f087e111426f84d707be0d341cb838b0eca166c35e874d0b3a0914355867907f6130c03f80e8848b0bc409982450f5e18d42ad89ed028202c449047af842e0864029474d88ee22f431e88d88d7b18ec52f800901f703ec261463b80ae045452f84c28b3704bc6b884df09ae109402c805503c20b7c52f84c301d219e403f859d0b361af207dc0fb022a03a21f7cc2f046904be3a6863b1b621ebc5d98ddd1bc20fbc0978583169a0d1c6a9c70f0c7a1d9a5a6cdb11bc213a421282bb169e37ac26085d30802354c14a800d0b721cac5a68551194e19bc3bb89f3132e368c6a3474d8c7636c43d78bb31bba37841f7812f0cee145c4728deb169e1c3c65884770e9937763d783ef025e07840ec8cbf1bba37ac31880e7077237c6617829e976718ec6d887af07de04bc62a890500a21c3c029863d196118ee3d783ef025e27244eb8c45176637746f586770802003401a80530c7637be2d0859d0c1d37ae2d985b70c5e0a542604ddd83c223940284bb3897612fc31782950b712d360048bb2962b10ac6ee48f3822a013c21984bc8f5f37ac09783ef0f5e36c42128ded11e600440048b9708022d4c46f8b4c91e737ac09783ef0f5e36c447982fb05ee10946f78395068e377402987ff16ea2c526f7cb4f098203a4020803f19e7310c67a48f39bd604bc1f787af1b621094479800d001232c45e0c63d0e1d1d365e0874c969b2d34679834c9bdb109425d84bd169e2d4c46f4deb825e0fbc3d7842503c237a44728b4d00a20e5404484488f5f27244eb8de90f5e36f425d8ab10802311c679c04319e51ebe4e487af001a13041a8862f008633d26f4c1e1158e33ca6f3c76d0ece1cfc39d8015039e1c4c3438dc11bcb27d44924bb7801a2edc6584de3920a355425d4de180120fe4622c4331889376e15b8a078426281a001c20d04ca000c1174dd390e2205c46188911ba61fea619c8cf106a231c523881a900f211461988068837106c2014bb5862a2ed26cfc8450bb2212248bc827122e20326bccd791b3e1a744324dd386ba2ca26dcc9f513a91dfe42e85bf10bd18ee31d877e848b032412280ce8b4b016417843ef825e35c42128db107de35b407382931aaa12ec2d282d305ae36e46e98de10ffd36e62888db88b4b35c421283ef025e35b40738d5509760a4c6d885a51bb60be40288de1866a18d26edc2e91b7e36e22d2c2e305ce16946e9c5011b7300346dc45a5884a169431a83350ffe368e2448aae962b11dc58a4d5594be0cc402943ef87de35ca242c20d04650db6242836c8d7310946ed84be87df368c6b88db107de1ae417d81e103a6374c6aa84251ada376e5a984488d7335c435c83ef16ea16926ddc2650f410fbe35c8da31ae236c41f782fb00b207840e98dc70c521acc2d243ef8d72368c6b88db1025e376c6f084431b76149c20083f307de16942d186b30c52080418680629b770b642888dba9bc316946efc6b312553776288800d00122aba6edc4250b4a16845a784ba86db119c51b898b01560db401546b98d7235ca6e4c08900a11ae66b88db11b460bdc6e981d303c2016417982bb0d7235542d28a518d62254a35cc4e9084a371c2938dc90c521a0c35c8a630b42168c2cc8083083a11a404980a71bb2233c43188dd118e206c459880110ea249412f848114a229e26ecc63d1baf210c42c88c1102622a43fb8da99b522cd26eacd4b1185374e6b8842500b2374652f84ba9b9f16046cb4dcd865e0dd26e5c8cf0bc6231a6e4cdc70c52191c35c4da39ae204bc6b681151b46145c33b86750a06371c6dd8d7583a635d26c0cd8110be1a7c4574dc787260f6c20c4da39ae235b408a8b53084a12ec1eb83311b45371655787fe977b167c5de4dc397321d9a6e0c15d11f536fe28b84bb1b7b10c421980529b7700340048db9957e32c26d3c5c10e1d1ebe00680090f5e0d425a9c07116a5369646a88630d4a22ca6c6cd8d11ba235434788b288c3015402c8dad08c2149a0e2c04100860ae2097c12f1ae236c40058da71b4a04bc6b88db1001635b4146842501be086c0e981d903c207142d24db791ba23543488862838b361c0098db51b6e34842d4834b008a053c0e24db78b4218a41ed834c9b6b19243e34da5825e35c46d88da5001536ce22f83749b63047408a89c69b5f07bc42c4dad85b209146d5c6bb0ca536a65708b329b4b36946d3c559197d369602a8d71084a004c0078d6d01d22d4c0208da391be0d326d0c2e905d6002a6cfc6871af1366e40988b7117220b449289f5148d35fe33586691b2217646c94cbf83c232fa6bac6291ae535c66bf8127117d275e08e8115097d191617782ed001504be097864513ae0e5402b8425001e2e5c5a984489863085c35b808f029e01125a9c0f701d127961fd862893af015c09786450026003c1a6804101d22e5a4e6c8dd119e273446348df872a1122466c581027e18d23b2c42b08c91ade15b868d84ca08ba342c3950716) (ReplayFast.packedGroup 6 0x73c21285a11b6e1a9c5ea8b4f008233dc33d85190a2e17e45e941cf884a073c5a7834d0b5201041ef81c504f629046fe8230839f2eac6d28425072a169c0e7884b117e22cc46388d51036218c71984451c5220d45398e35857a0964383871901e138ce2128aa10892244c0448766839f169c2128ccb039e11147148e2d1c632cec4624e2d9c5a38be31e88ba9c5b1714715c81310b22e244164e29841a09ac24286998c6a04ec3d041cf8b4e0e4c1c58395084a2a8422486991226022470781cf00a2013c3b78713002a253c5c487d8917b22f44574da59b02369270ace15112d290631984c1164e29025d5c6a9175538762ec8a349af329cc70e870894e705745394a8d9af22a341ff834e9bcf2b8451a4b07966a2c1c3334c33986627d46f34e27813a2b72423c847119e22b442e881716661fea24cc499187928be57e898b04a5274e51789d3108d01de03b8026961b2c344264e2590962104268883c9c13046c7044d89858620e246dcd8911b5382608984be93c7382433349d393c621223d7c9d3146a212c3d7884097bb0efc5ee4bdb877e2f6a583cb0710bd038e711850501c612f2711c3bf0a0212ea710cc9f04a5387e44789e70ff1363e43987fd1066363c53e41b7836e185207ac0f901e938764848cee9c370d746774e19907e209c42982bd122d385e4118981105d385644584d110f1384e42f82bd1065383670688249b5f36bc4094e118ab2383e03780269c1b0af442848f791ee20b2705c5b303b616e2704ce090bb220cc4df88489c1321144df882e836316dc02c81b09bf7180c56340e380aa183c0714ded89760efc2248ded1bf6381e02a860e9733002c5cc4e0582a208ba701c1f9064137c61088d8695432a846b68df10891380641c82c3103d37e6234806f155d06ae2ac81ab0b69038e06d80e31bf201124e9c86510a6274c42b4dff88d218d40558559004d37f625d8df1098137ee25e8ded0c1601c46fccb01009d37de44b88c7130221d26fac2bd106936ee44888ad1b7625e26f9c24f049a009c0b6898a9be3045c5a94deb93ea19ba689c88d1a26225a6f4c84b059620d25e2c0cf0f462f140654de79096231c46788350bc623ba6eec4bf0a8e042c35c4ddb90860afc42c4dcf969e0d341ef84ba9b77211c15f885c97a70024074401f89ae007a550c4bb1bda015c52f46218ab6051400581410bf219ec31081e291970af442c45d7919617642eb88c2919723142f188ca825f09dc11840b7816e04bc4c8c3350862288a097cdbb025e0f7c3a68db7016e2d941a8834d084a342c1c9859d034e2a845e986310ab2264425b8df0932316dc0f08def080226440294aa185d20bac34c8aa090f71094694887b08d136ee09783df0e9a35cc6dbc5a1069936c61748517001936b60d385b895432a845d9487b8a22262a31dc11d0c7521862a88d728d4718c42ac8db08d2f1a5c45988d90d46218a34cc5170c0221ea34bc69710c21a7c45846978d2e1a6442b4d798a261d921f7c20f07dd2f4e65f81a70b6a16e41df860e939304644c548d3896616cc200860e8f5f1e1441f46bd8d5625a207dc43101f51ade31a89130426013a07dc011078203ea350c4db00891a561088213155d16b66bc8db6863304140838234862b078433c43139482130a17dc313062a1532125c20d0d6d0926124869511a61a74430424990c6236435088d4848b09a424240b7825e091405b811d096637a412488e508020032124c245025e02dc2598de9023a092c6858aa109ae09241ef834d1bba0bec29382f70ffe10042db8c031bb50bee08e85171765092e1ef801f188e2ac400640b78492091409783df16ca1af41ca83970726272421284d709be11146858347049637742d6874d016e015c02a8119022a37bc580804f0426020205bc2f31a16109417d81e1160236ec1408acd063202da2d6c5ad0e9a169c2ce8dad03c237bc17b8aa1077e1ebc1368bd30986331c1284dad90f62c046d68d4f05ed36b665f8de900a236b46e745ad965e16b2550c1a5001615645504ddd8b421d326ddcddd05f535d61068dba8b5b046408a804f04320202125c12f048a1af44e483471a1611141c98397072a09241ef8b65049616b417082df1aea18046d1c00b176516b668584251b461d342d38de703c20bc408a84c3122616b43da804e9bcf342c26f84d7084a2c0433c86491bce1e8c0274de782660bc40678ddd997e37a402880b51b9f18c425b80809b6302040274da385de0bb46ba86010c8a2eca6bac87b16022ece6588b4d80122e624e4c9c9003e004421880fa849709142f5890f0e990926122812f07be2d94124811d096614446f4800d13160d44491834c849310ac09783df16ca09241ca8464849310ac1ef8153087e1192122c12f07be2d946b8842509ae111421f8d0b048a2d3408e874d0496149c02c83f308020bdc17d859b04da24ac1878249068e1ebc1184249988618d41248dce84971d345a6811d025e09146b88d0b087e111426b842507be2d94288896d08d2262c0f0824b08c20bcc5d98347182609dc15b823097672d9462185810b5209fc0a882b7046d092e5a68511023a04bc1ef8b651ae2109421f874d08d2262c0f084d71b8e091468585a10b36310c6bd824b05e529960f08a64969b09140978d711a1610fc22284d707be0aec2c1874d169a)))) (q (q (ReplayFast.packedGroup 6 0x23242cf8019066a111421f838709d2131405b88e511f22f6c2e981a7037a06e4293811b022203244c688d7972a235c45a8899118221dc432881d100611d40c44b958f5e1dec3a58dd9116621d444b89f911a927a668c8892931b0c94324831e9193007c07a8d0b03ee0d1c1c38583131a232400385d70b82234445b41f781ea12d405b81f6919303d425988e50b6e069c031401f870e03d4259801f066a38b43e5ce0b1ae507de03181a9171608743ff417983ee24ac1928179037a078a1c3c74d01ea12c41ef80b70b42168c6db81530032004421f84df088a135c3e583870a2a2b147148a4d015e2e544f447cb8d4e2a821c3c0f50e9a0f7c2d0815309ae342c22284df087e36dc00885a30032166425a84b1016e160c1c388c91c521f2c5268b95019206c2464c20f17150e1e07a874d07be16840a984d71a16111421f85a30032310c6db8599096612c427484c5016e0d0c2c188e511f22f6c52485d30c36069c0de81bb0a4e046c08880c9064a38a411b8257093222d444c8877119220745868837100611d4017838689331ebc3bb877b0e0e27cc3a58e1910761264723c38b116520ee41d880b10de208c539884e893311d44cb852d0932216a722c1db03ae1602721c5170a32152400641a98436068c15040f5835210c419880f5097539066c28e3f8b8222b2157c497055d081e3558325040e19ea71ec51510f7122443d4e2d8a0214140064dd391521a6c45d40f583520cc407a833517ba35ca69ecd3d10d9288641584d1104903d66b880b70352004421883310e9a0cd45ee8dd3132203d42cc85a30b06288424f84890c8e1f4c0d88aa18a2e146433d85f9001906c66ce894f036128860d4843106620cd45ee8991154103d635989690c9a130407a8a209c132afc46e88b50d3e21926e9c1a906620cd42828501001a382c3a68991086235c424b8aa0932326440d445e38cce178c62f42af855e151a465c8cb1085366e61782989b3321644d2882c992b0fcc200862898bf21744d2883097bb10c45938bdd1c160032468c88d10da230431c8cf11151175e46188d110e2224445685d719e2265a62ec6a714d505160a2863498670a5c2dc4a438d4e17ac33d44b98c6212e45214a9184362a42147c21d051e014462f439584360e525cdc5591b852c0625d84bd07ae037c0224a958aaa32524c2c5bd10b11f86464881d10ee226441b886505fe200a310c85b058620ba24cc12b0ff10e560d782a08353018c05b820f1ae206a41ef84451a1630bc54a83ee835335c42128063041e1d340d48395088619345a7834d046618d46228043027600743878b9b0ecd06a60318d71084a1d341078449011206a42cc8d871b8506a66b884250892022461e81a900c61d3410780b709322d3c1a68dcf19ee18844c287e10ffd2616288834f130a2dfc23447e18e9a0d0c0318d71084a06a461e80b7089212646e784e9169e188452c8d730b4602242c180e3129e3674511813b083e2afc3898b010fc2170440d88c71b3220d23f0c871115a1fec2408871118631746e94713905a21641618d9a8c4313a42128b270892022461e820f151a145c31a89850c421cac38787670ec61c4c38f87810ab61db4240835d15761ce448485c519de00542d187e08c4329643108d72893302240478c32835335c43a6849716c6022404780b7084a12640318c33169e0d346e78b2700860f6c28081a91b86168c358801d083e153a0d4c20f14b2002c0d482990556153c3588d729867083c1a585a1186537b610782ab050936ee55c82c319b321642e0885c986730bc02282990346370a580c88f101a214c4488cd9104d26164a7826b1c1237ca403c5b31c16183a031c74d1ae2018c2ce8b4f069a01041ef8a410b3e109434284430c9a361c3d040e39c1202c2031c74d1ae2018c071469980b22612031c5a1169e36dc02083df1482168c21280630d6609dc32984430d3208ca1c5c63d1151018e1ef8043169e071434284430c9a018a0d8cabf100e1ebc6dd89c10bc6364a071c0e30e9a35c401a838b169e0d34020804307be1094342848909761304593898d1442149c00781b100fd1a162128dfd08910e2e3428d7106961d342d38277056e1e8c1c584451a1608dc0a78dc2871735c41ca842508920e2c52f4685806a038c3a68d711b1a169c1ca86bb12a6073c664842518661a145804cc9918e22fc46a881b10c620d42ec8c6a960336340e78b011867363435d8d2b1bb12c066c98d911c5a3322342c4e90d09201e61987770efa27cc3698807108e170471b438b9ae20d2c1ca84250892023c02280890716038c01a8ded1602244c6fc4b018ffe263458041cf839e2372071c74d1ae2109400f849716c6038c2ce8e389c7705cc12640e38e9a35c424b8b63003e109407185a11c71038e3a68d71092e2d8c00f842501c638e65a78dfc81c71d346b8849716c60224212801f069600d46b980e31c46244c0288da29c6f20b41658d9a94bf10946fe8d6d14be015c5a94e338596318e12e8c628adb024402b83f30d71073e42688c911ae20744328b89106d00d63a680b7039e16745a7834d006a01041ef8425148237f431a84490ada38ca0e7c0b70e9a35c471b83950d7a073a71bc425169e0d346e7804107be33dc28c85171bfa28845e9844900fe180c719c6470cf5073e05b874d1ae2) (q (ReplayFast.packedGroup 6 0x20ea498c679126219f271fce3f116524c64988cb29c93109426b84ba984712ec61184c29c87231471ec85f106629cc40c4831918621744188a73102d169602b85a49c5b0bb434040e980ae00441dd80e9098538760e283c49bf7015c02a860c92630ffc4984df39be619f26cbc67d03c2365a6f9c1e10856060c1c783531262262a6f0c5b5037a0ae2066c10f023203326ecc2df05c232c25ccc00d00122e626e3c5690eae1b6c4c04db786ba35e20f9c2eb009e10cc0f94b5382162d4a6cdc3d9098534ce4e38bbb022a2d4a58bc2b1162d341e10a82e71a66341a387c00b001a1c3a5eac51317aa366a064c4b5019134be5dd87a10466053c6854c7790c622cc41a88971a5e20025eac42b18ee0e3c2af8bd50bf227225e9c05700b217dc178867e93b32f4c00689d89b3710ac2898c770abe2f542fc818302a5365e1778cb08307144c08c81150306130a6b4c81310b229cc4164d2f82562fea0c1c38f030534b6470805097bb155c1e08bdc949718bc0738a4b09cd0f3e01f83ce9a3308843ea4c9584f2033c0c8823698ef144c33c478d88621e3263ac88b112e20fc58e885298c337f45dd4c4b8eee1c1c629471d8e3a2492623c0e700a52e561e0805095d7070c0e081928d2b082c1cd4493885608345758c8515ce144428a896c850b124c2458285068e1a52142c48b172a35a41424c2d835e051a104c8c5041222da5edc8d510c638744254ba981fa03fc1184a8f951e1a5258fc629163e16da5cac49d18792c5e0d1814f1a5d2b1610d829e93c3076414d44bf8976278425f47dd801a1f72550c86709de21aa540c21718e9299620c8a6481bf085416882ad01bd295e1588151041e08ba524c053078928361dc8a589323155c52b48e18ab22aca0f9c21d03e50d862f283610ac9237e6858d2c91af342c21283cf011e237a469c20f185e037a154c009162d037e14d829901be0aa2403c093017d1cce132820d06d20d946a787331be51e362ab878c8fc3056c2f385668553069c02241eb83d60aa2398c1bb18ed1bfe40989fb10591a8605583650055186e6a7824e896302245dd446d893a1042051c0a3004d104621288e0871f11b41c78466879f109404784b087071b2c3988383070a0f3c208461182521b02304cd0b138d166e6f089048abf145c672453b90ea0d7444b453585ca0b8c005450198c2199a273c21d1895136e21883c1068216cc1ff88068963342c22643b5886212f425d80df076a011224cc8cf141a23520f9c0e7120a2e2c14d84c31a1607cc08383d909cd0d4610a8c2c851f17bc5d441f389b21a820c1cbad08d9054e006898b030503d6630878481932e2c68540b7809a1bfc0f9403584ee1e8200fc0350e9a007c2cc80b70192359c6b940c9806a1d342ce859f003203d41ef815309be10945a7801f098626446638445087e0d3400880e9021603245b28d2909ae342c2cc84c5016e0a3c47288f90ba606f40dc898d1b1a235c6ca83258c7a3614460428f8b3235ca0fbc431001a03942614035806a35c20d8ca811619018e406888f13f6209a01ac01f01ea02dc21284df088a342c3a680630cfa2f543408649036200d40088331098603a402b80550c1a23e40de81bb046d06c607a83df016e342c222820682f3054411940638e9a007c07a83df16ca34a426b81b109be10940bc806300220cc419a8347098603a402b88071b2d05e607a81b1016e35cc6858179034e23e20d8c74d003e03d41ef8b651a5236dc00885a10b4600645a784d71a16111426f843f084a02dc2c184c303ee081c66380e900ae01540858dc70c2203242cd81b0840f0fbc10781bb1b3507de3a685a1169e109400f84c301ea0f7c5b28d290b4600646218db709ae342c22284df087e131405b858311ca23e47058dad1492174c2f6861b037a06ec0068cc7021626340648e0912a608dc12b81f71bb218f46c287e083ef3824459889711ba13bc24c41a99c7e22a20bccd0b02f218c42ac8b8b01ce370a0bccdad034e12dc1df81a917160a3c14e401f81ea0f7c3a681f7003e054e2ce8152803f03d41ef874d03ee0c9400f80b702f22eac0a985a709ce369401f8101020e081a0bcc0f507be1d340fb8325003e02dc6c68c4702a60d442d380130d0612cc29a84db0a0214ec71685ad008a201c3048178864b16840a941f7803e1a0c3a680f507be02dc21f844509ae0c940fb85130a2a38246c68db70022157c56243258d0616742cc834d1c8636320fbc0f509ae342c26f843f0e9a007c34184b507be02dc258865311a6369463c827f156a16a41a3806303ee0ab40dc832491a72a846db44b181ea135c685801f0d061d3425983df016e38246c68699040216846218c951b8e149c2cd81110c220c941c3c1bd0b71007e3a680f509660f7c1c3801f0a26144425888d30b3a311c4038d7291a712c407a83df02a51f2e4858a728963007c28984ff01ea12d425880b7087e342c3e5834700c62e2c0d4821d1b891f2e07a874d003e0e1c25983df16ca310c3e58e3c919338bc46a41f7855a0a7200fc01f0a32145c1c380f509660f7c0fb8c4706a21f2c00641f7870e007c07a8d0b0a32145c05b84b5096607dc01a800d1bf635ca0fbcb8b0c6236b46b9401f870e1d3407a83df003e1a640fb8c4702a616744698d7283ef0e1c6b9801f01ea342c0fb83470e9a) (ReplayFast.packedGroup 6 0x1b3a0fbc3c103ed34b630181ad1a5a155c1e085ba98b3155c62c4a978b422a5a5e0ccb1001200340058bc08daf04ac12d89c50dae2fea70fc27b0b4e194270ec7f7105a384e4f389ef13893836703898b15fa2482703c2ed1b8536de6db8896963f074c0ec8b1e91070554637487f910621fa252c4a512bd37964488d47196b0b7c65a4ddd850212945df4dd785be370e35385f90cf51cae004800d00161caa6e0c1c10c5136d62d084a514b536ce725886a9b531fd434f87ea81e30964078446185da11826bfc6611afd1ebe55f87ae816f120405b483b885620ea58ac5151629368e2c38996987716346e046a38aae1a8a4bbc2b3187512362fd855117de25dc33c851d091932fe2fd86a90cf21544286867b023a123665f8c9c839b1a6c0e6438d891a0e323d7c6610f5d268e23a89a283131a246d440b78d4a062202fc05f016d0db6211836c94bf00346d148cd8aaa23323f0c5890fc1081e0218206888b111452f48f3823a23ca351c62f0d451906009864099231a246484a8f8c662a3a249c26909250a1621182849a5b180c69648d7807e235a07dc0fb18a936c608e8db09a43084469049db8aaa276a673c42319cd2fae23a8bea99ef109467b4c3b841a30ea0d8c2870361316e1fe8db2980f0cc46034c0f82c2159a5cdc27d17352e7670f882e8d43124423386a108c92e6e24a865487eb18b41fa8418970327dc56e4b1d906a29cc40d4a7589460a0c32b487d8b4a1a02412ce0d104a21443f7825b10fa21e442888250fde29b658e89ed92c627124e5c26b0ca1271612d89ca839f16b40e748fb821a0192468ccd90d3e06a241dc20d086610c460789c514e9006e03880f700351b3e14186548adb163c40942098ada3772001c003055e08222ebc2bb18b5018e031890b122d156e46a85d911b9136e45d85d9118111b602b8e0681d3155c5cd400793e620ec0314003855e35c40018007003e03a46b9438f84221f1c31a814115d5054e220823681d31d34212891304f6054c2d382af079e05e40748dc2800f1d3400185a71ae20abc2c1838f003e24c451a88d10bae1704003438f803e1d342d38a3504f6109415783cf01d205e44898dc282f312c4109808902f2342a074c78d01d20dda001c0031ae21d3415785a9071e35cc2c1801f084a244c24d893108da111c225803109ba022426d80fb0f1a1a041aa85d3173a36942ad86951096206c4008863106a097415e86ce8d2b171471588428ab7212440c883310be384c53644db8056014c34a438f9ae20abc6b9801f055e1d342d4849b084a112c04489131b86155c26d4003841a1d341358d71084a0abc00181530c6a0e3c4f6801f079e0cfc2ad8141027624845c0848505de0234058433f841a18d4074833f1ab6308c4a7438f841a109448986ff0faa169c6e7838f0c8e112c0448e0f005224821c7c67d0cf232ec3008dd6800708341358425003e24c4001849b170e11b4223844b12a61e8c26e86bb18622c941c780b10e6634a21c7c20d00aa0b6c0bb8b8080070e3c00f89310b0616a447d8003000d24c621284d7092e111a47dc8fb00071224612895309ba342c35d8151000523ee46885c10bad0e3e106826b084a244c37f87d50b4e373c6e184b10112342c0a88484830724844a781550576379447d415388561d34157838f0b4e1364323867d126219e40c18cb903c2054a1c7c42b0e9a0abc2d48491071e11945478c2306d20d9466286350d56192471b85591c3a36d271bce0f0f4138ce0df81c104691f2e3e589fa9baf0bbc64f898b12411c3e004870e93671aac4d94db98292020c2424d778b7e22e2157c2af18c722dc5dcc63d118d18e63ac825d013a2ee2157c74d0c7226a41578765918218f446e42af8c721d344d485a30b4235dc42588751ae210941578a351166225c1ae87650d063824212881b0dfe2b3441a8de918c620023b2c35d1166206c37f8765106935de31c874d135216842d180191ae210941578a351aee382431e8d851bae1bfc5e2c08d04fa127c5e24d778e9a168431c8d71146a0abc21285a30d6618f44368843102622a4446835d0dfe2b344168e330fed28d624484d8938b04dc01449a386ba268a3b2c97f13ea33ba26cc42b09b2119a37fc26b122608347148635164a155c70746399a961d3431c86b30c8e1a0c37f85a10b06271442588dd119e21d46e58863146a1ddc4f989d5132e0d543b28896938b18e43a686b30d061bfc2d085831ae227146dc863d10da35dc1ae888c9b7334a41aa863d1aef22e46dc8e4c8c73352c6b88d770dfe1d342d085830c72212c46e88cf10ea22cc6e58e371b2a225c1ae8475145138de46e8489122a34a4329809306aa095c4ea87590e1a2b744a988348c73160c3a685a10b461bfc6bb8d710c7a230445c884311521a2471b89530912361431c89f51525393645c8ddb124935de3a68d7116a7109426b8497003e111a418c011015d0abe21284d71276125c1578b53089113662328bad184512fe6bb88c08763015c02084d9076212fa37fc74d0b4616842c186a70cfa2f542af86790ba617e400f8d71084a34cc26e84df13b20bbc1708d4b0dfe20fc44b883100c51bfe6db863d108620c437f483b8e0e27cc41d4db7909621d440d88631b6e20d2725c69f109d20c63ac870d106217046b44d4b9186352c463483b932e))) (q (q (ReplayFast.packedGroup 6 0xc327406780fa018c6d284d9000e1094489860d00cd136657785130cf212246f984d880cf19f433d8bd90a32180c6588ca1194e0024154800d00ce1f645c480148c1b1094003891300fa18ec24d864f0006146433b82f103b21834223844911ca372231dc07d0b4a0ddc031800700fa10942d4864f0c5219e407d86031b9e0bc46678d330d6e045422086a28c531094489807d0a3219dc17881d90c1a18a4316cb4f0b6d18a63c684b100a1183625985b680c738fc00389a90a32018c693855f0032183462e8d071cb20d443958ca705522f1431c87d68c1b001c2f5867b135214642af860d05da2f02306c0071352140c69385eb0cf6157c03e8b1f10f5001e003855f1ae5148e24f8ba281ff09ec52b40078c52001c30686790a3203fa003c0630776001a031cbd515dd001e6938629000e30e4031867d0cf613a428c85d3194e1f5c3958d47055211ec515406385de3832003cd270c2618a40038e4d06a239647278ca70e5618e471f82a8800f38fc03e862910f6174c6938523084a15b43b68a3f0a3219f400182bb0c761944699825709ba018c20c8d4b000e1c645168ab90c5a0794532865d060529966d98da90d3e18e44084a3f994e1f5c3958d470fb218e4154487b921e19ec28c82f08c53148c6b98d2714d617e46e181d310f618942128629003e106422683d51bf928b642d87eb10a6213c404863910412536455869f10b521ee26e8a648edb36dc4634523884a135c49885031ba10eee24f899c85bf126c2d3864e80fb1aac60d807d18320c9c006800915fa002c16f802b17fd0c9e28b897485bf1aac03e8c190eda306c07fc00900162eda03ec6ab00fa145c5cf8003125903a631c880080fb01f407f8c1b18f21aac00482df0cf607544968089077501f63b68d7300fa1db407440ff89ae125c2818bab176a2f9203ec07d084a148a03ec4250d56306c07f863500fa0c9c3b68d728777109400f844d089630045164327996a002428b894c81ff306c21280ff0a2e014c1dd8b9f199903fe3b68c1b18f21aac19380ff196a297a39dc5d3132d0c9e60d86ab13660b7413685130cf61f4c71040ff8eda306c63c86ab10f609fc5278be50912126c07f800d0fae329c30687d91a8e1cac00a873b0cf202742748a3e81ff09fc35582df1c0607e433e832701fe2ad243dc76d0d5621ec4c5c5a9125921ee24d86bc8edb306c63c86ab0abe349c6eb8a8900160aa44c5800d00121cac3eb802b10f61e046108ca70e4218e43b6472185ba09b4390463986ba18e2610c5991d2d18e6677815d0c71306e3558519183517fe2ff8c20950b05ac1378cab150934fe69f87a09d3717fc2dd4e998d4e35ca74bc5f11a193a56431881b10ea22cc05b880082df004c00583750c0e05ba749c27d0f290e4613d839082672ea40994e919b5e0c0a747c6b3125d39f62a98e7c9d1b0154027821d1ca93a2e2cc89269d130394478406980d20f82743c863058620d2742c3fd080215e272ace55054107460ea81d10af514f629e85410c9d1086073842112093a0e14087949b370fec1fb89da8347068c14f44219b3610821a9ce6f12da0d4c2bd4e818aa639fe2aa8e7d96fa369c3b34e7b816604d408f4e79805200ac2be48eb86de23aa565cacb117d39de1b38640872319541c88196954709bc5514e6f8afa327c2bc4e638862004c62a8de29b430fec1fb857887ff15ec1ff857c97670bac1748da1001a2eca48cc27d1231277e660898b13bd29d635885a314e933061378cc0936b2c0c400456d936a15b44364e1b911a21b445b882d1c36204a2b6c56d116d070642c868b0e2506e610281b903820a6268acd151119380e13f8e0293bf085413789df12da093a581cb410ff90bfe44b88c710ea200440d82ff10690c862488e631cde3234018864916050b5e16b867c83fb07f416c8320939b231c40d883502ba2732360c7990f8a1f7c3604a8984fe1acc5444e63814e09c47318ae683f707ec0b381969ceb237458e8d0593ee270258ec84b163a218a525c42b041e18d4596802b01ce292c28a8d050012020411589e193c20a7a734c62d0c4607541024b2d84362cb2310c7fb0b821fda2f1c5e30c4219aa66ac42b08ca119c734836919a9399e215846508ce2eb4733439f8c3a065a105c39f073a0f6c1054e439c8621226c4c23d15ba3622739c92112da253a738cafd032939be1378a049cdb0b0c4b24cd596fe12f62618cd5097939ae1ce8335195d330610a82e3198139a6215846508ce0cdc733cb7f098539960ea81969cc725b41284e61804e00a41284321864e0c8407f81309cbf1cc414c4aa7954e1cc272ec8c109b61e126dec3bf1b7a130272ccc5d0d4e157c7268d4698d723746e58c6a9c7f1a9c5374a819c7e22a2506c2e715010a3e1078559035e0a3c2da85ed0016039414f8a0d185d292e073862f149639642614e5b9c12199a635c8c710c622fc46e881b18d620d2273c731003a070c2734e59877230ba515c58f1455392e4b182409633162c58c4a5d978e2f647258ca686a32bf4006898b0fb20d4452e4e57978e2f647258ca09cab2e2c0d94e538cce2372728c21504990d7e1af85649c9f1ff462e86a70abe1f5c726c5191a5b0bac33e49df842a277a5e3cd2d043a039c5e34e4b81ca0e540f9c0550a3207dc0f94e2b85d20bac65046cf8b4e) (ReplayFast.packedGroup 6 0x7e629080070a4d05a60b481f9032d189e44e88a917c22232306c2b71ac201122ffc42708521cfa2eec27715791596047827d093e3424067455f84b2057448689fa8a9314a422888a71592132c50d45238106146405f8b6717c114664538d71084a02245118a950aa61cfa08fc6710ce6047a241c4830c49145e3018e2c8a270b9c33e45038c0e19e225ec59f13b901e64258df500f1108602b80b31cf6047c02081010ed5105e1b88d64878b039425e43918bba303a1c7c13d02e90e2609b817c86e715543d04367919620b219fc12b0fd90c9e2a8859f0bfd0bc641e88251109001e0038d7083ff09ac1068d3683ef105c311413f827e130a0d9c1b31705078e1c486268357329440d4179917622a43fb88131b5e1e2c42c416f8aca231a09fc3f7066e12f2028c5530aaa014207dc88b1b4622a2078c1ff02a2066203ec08d046d01ce2a98555009d00562a988eb0019001e3a68015000e167421280730aa217ec47e85790af60d9c09f87b5005101e64598835112e206c425880103de27144b18b5480e700546938d72802b001c21280150a262454694837306e201cc03e85fb11fa359c03c8c0505ea06aa03ecc23078a12f40208cc680e7001c2898d2906e20dcc2448425152a03c42108aae802b001c03e8425002a05e42a885fb01e203ec28b851900e632746e68e450b6903ee2fd85511ace0cfc07d837517fe15e446681dd177901ce0bc80f1000e109447e85fb0aa2145c28c87a502de32742268dfd00e62e52078c007084a23f42fd8551165a2f1c10e81e30f5603c40fb4179802a001c03e838f1ae61a9c2cc85f114b60c9c33c867b0a320bc40ee817906a50e3e0038d730d4e157c2cc85f11c9a29a468641bb841e0fbc15881bb053d0dde19b87c886a30dd42bc433f8c0a21f2154c6a715a907ce46a837710bd068674a88be82f315fc2a98c5a80ff17c448740638aa6014a00ac007084a094c00a85510bf623f459887ab0782287200ac26b084a001c0318be504a601f403f8b4f0c7610fc6b684bb164e36fc5f680151b9a1944737867515ad01fe212800700c601fc0198be504a601f40bc81a10a2e146400a86510cea19c45178173162238ea00ac5190a2e13a42cf85990c8e07cc07887d719421f74154872b0e1e002405b801483e70bb42a441a1884a001c129807d19d207cc32886a7032a08341e787a3067e39820bcc007084a195422581a102f2145c28c87d31ce5094e10b8d86832b05ac0ca41f3800e166432383270cfa19e46ad864505de2d346cb41a1800e109432a87b7089605e4106833f1b0e39820bcc219166201bc2b8825080ff0b9c52982150aaa093c69b8bed1ca9018e003849f16ae35ca003c425000e1a9c031807f0a2605e43508b2f1ae505e603f85131a5212240318425146a0b9c529833b151901fe031842500fe2e1c37f850280ff01fc135806280ff140c0d0842500c6001c03f81f30dfd01fe03184250a061bfc00386a700c6109403f81a104a619541a88b2f041a05e43ea8e6086a310946e7843f18a9094e2d481f300050686212800700c601fc353849f04e219542d480030a2e146433a86710f3a28bc34281670342342a03fc23905ce2f1c5968bd900fd07d66b684b083e7145c28c8675145e059c129824d04321f4a078c5170a320032031c06303e6140c2128bc7165a03c40f18cb083e7018c00386a7084a35cc5e38b2d01e22e640f1c4250a2e18041df8a9f0986155c62340f180ae07ca03fc1f306a1018e20881e30006001c35386a90d0601f403f8489122a34a451a865501260d5412b80631096231c46a8863116620d440088bf057a04ac2c2823d0e121c1c48487190ad2348c1838155103607941c8406399a631940318695167501fe0f180070d4e1aa403e8425071e212c46388d510c622cc41a8801112e0af4095825b08f2271404e870b0e0e1bb438c88bf018603c4016881b03ea01fa1c7c07d071e216400386a700fa328c1c7c0070d521a9c291407f8d02000c13d807f00aa37ec0ca891302f901fe3408003071e2f641fd84c300fe33321c7ce71193e39920fac003084a09ec0fa8055022a0654304838f02f907d62d282f112da32b20f1c4110c1906860d081f503c5104624f827d082218ee00f86548c1b001c28984e90d4e1aa403e860d0c53217c66888628c1b148c42588b3106a200444b84791c25148e1bb8ccb0b8a22a43fb888d00ce20b2281ce99000d0dde3fe8833115e224c424806793da330a031c7fd106622bc4248e4312c6330a003c00700c6019c2818377197609bc32880030a2e146452f450380ce148c16f8063000e01f42128e4d178e2cb42818bab0cfa19ec5ec8e5714ba36943ee84e90a26174c00487d70e56003409584811a8e00542c5840d16be1d1c2984503800e10945968bc71c9a019c29182df00c601f428180ff11bd140e27485130a2e140c6d88e2b06a2329c00487d71a8e1cac3ee8da5002a11e4095835d081a2aec26cc7730a610dde26c806700c6001c70f89dd0006145c28c83770c5219ec3018a5e80cf109400386ff000e10940338b2d178e3934031807d041e1f54695860d17b2297a306cbc71c9a18ec33c85031b4a183231dc6011765183615d85130a2e38ac1a887d71a8e329c00487dd05521f0c095809d002a07bc0ae8e4b060d019e03384970a06)) (q (ReplayFast.packedGroup 6 0x11bc0318e1505e23894268880110c6365470940638b3224d42378a6f04f638fc4938c650066018c04a88dd1132200c0c0c0671099025604a81578fee18f44004095812a20fc04fcc4b134d025669289a713ee2712031c6830fd62194429883909de02744bf87770e0e267c04a8ce080bb16644938825004638fc13d8a6f0d0600ac49a846f09d22ab402e88630fd6219442984d1013a2144632803319ba018c0d889c10eee1c1c4cf8243012b2aec0aa8355073e15fa02ecaad0b32249c41280231c7e09ec53786830056017446e88991006134412d888718ca00cc66e8063036229b4426405d89d229bc34189a5104a38fc34c851f0b3229bc34184c5124e01743fb880109a21fbc21285c10ff601b65ee884880c7147c212820f0c6a154c4ca87fe80bb1df436987770e0e0b0c262825b0256314c1828c751c2a0a8c10784251a421b6431a81f90b36018a015c93508de131442b882b116a1fd4445802b00ba13a4035cc4b1349017641587f51116027445a8be711360b0c45988a9098a01ac38287070dde1ddc33489a50ba60174420865f0b820a24456819b16150176107805c80d7314c45a405d920a35c407f8b43076a361c3b1402b813a096c161873d133e1c343bb89c504822f8c33489a51082055444d85d309d224142bd857f0aa615540154023904a16644938d710046001c15486a714b617c4693825704fa2bbc237804f00ba215c41587f5111601ac39e870d138a21044a4890f0c460bac1f981f880d7279c274807e80bb11bc003864309aa134c26588690f7e1e4c414889d0fb61fcc42a880f11121654017812b013a030c37586e70e4e23d459185d100b70b041d4404f9002206c4598863106a229443a8897025618ec017809d16d1008e2628d71104a16644938e0900462d5c12b827d00b6013c400881b10c620d402e88dd02560b0c6ca889712ae11e404e89790e2a1b9c3bb830701861c1c0c08240809f008c02d8b5704fa166449388251c12132c035804f1592229c41488890fe621543ec8c4b0cd5013e2628d710046016c26a84d3099601ac0368b57104a10942248447011208841a388491b0e10946aa8dc5009e378c35c406d80b62d5c13e82570b32249c4128e09086e01b42128449088e0254044809f109237146f18444813f154c1fa4095884a37c2036c8a7105222243f9885508f2005a035c4c51ae2008c2cc805d82be304c53184230112361c557405b8b321cfa011c599124e20946b88e0908de127c244849b03a2016c503821f0046215c41588a9116a1fd444582c300ba18c4107821118a621043b88e790e0a197c2e083370dde0a24456819b06c501765038235087a18d46c385530ec5008e24d849f08de10dc0118865106e20744dc880310ee131c3e1812b005e030c37388f5138a21342918c568047132c5038489093e008c3f588211012214c42a825d013a13bc212803d13822e0441c403d841e18d46c385530edd008e2658a070912127c3e18023104e20143f488291abe13bc21281891446207a011c4d309aa126c244849f08de10dc00b8d1c800300bc09586e90e0e1c940618157070a2bec01180950656000200bc2c3134e13bc3bb877b0efa1c1c4cf874b0da6254402e8c530fce1eb43f6815703d60d5c01e86e50d8e005c04f806b00d9087e7048801103622cc431883511ba365444b8875080e04ac12d802f013a255c545405b9ae2122424d8599104a131402d80130aa6109c3b8832f089a089c31a405b898a087c31785510aaa0074021834d089a02243b387ff1492016a10fcadb18da04dc0df89110ee107466b8849b091216640e8864b043e08b411181c30f420dcc636801315b5087e6b881d10c961e8c244849f08de16644938825098a087c04182290d26154c2aa8da716f91a4e2cc84c51ae2074432587a3043e089421e86348cdb200c36b884c88fb229c41487f310aa1f6412d847c84532004431883511ba096c3eb421f8466358c3198211089a1dc41978e7883a30a8c6b8849b104a166449386510456087c11481d10cd90fd6197877083a307440218e3307e919b62cc865104ae35c424d8489124e20942628e09089a2eec2138b430f4a2be45408489093e190c33684cb114e1f6423e466d9002218c41a88dd112e101c33641d19cd20f6c1fa8c4303a2081223ec46f10d2229c44487f310aa203c23e802f0d26255c0958a8a90f7289c63448498b322be42a88913147200aa41ec29f053204545e447a586ea34ec3d248258b321ac4327876b892e35c20d8cb0d03623802337c6690cde13d43b547dd913a22942e0889e8fb320a416188548faf382441a84071b2a261c63b47a58be6188a3cec7f1111627f4429476b912e1a2c429454991ba219445a883711321524401473f8c9e1ac4723472b8b4624d220ec671083a015c36e470f91ba156c33346b78c7a2162351c71512661c6438389c115e2362234ac6450db91a0608d86dc8cef131461241a38436068a33ace05008919c6244842316ee2452322c05702361074694463b813a11e45f044cf8b8e23fa263c437093e2e344dc418b8d66259a067c4cf114a22cc2638884819b08341388b9315a6023424f8c7f0caa062c0c8824d063603340674611910615a2066c0cd0265079e181830503ce1842293c11b03f10d0631886330681148644e85c51141) (ReplayFast.packedGroup 6 0xff41b48e6680c722cc1a888c70912108c70488bf18d60d8c1078b2d0faa018c3b3808906ef112c1ef8a6286c7206c2c4883502ba39d458e84e90e1234a448487e480c712242118c2f165a018c3b3407391660d442448655084620042628e0911ba218c41a827b06c600c40af844b07be0d345128a0109d21014039852e86c7166413d83578112095c1b18357000e349c52d846f0912125c13b804e86c7154c2aa876686af209449382211166324c1a84199871206621a8c52900a7225c704805286670dac6578e6b00260ccc3e4857d11da077c5ad41758c4a05d4311432b88c6046c73743138576220a099c27d041a283c573810f02650bce2e288a485e30fac2be42298a8a15340808064843f041c2ab83df06620e1c022420589de13ac41b8007105107ee24486bc83eb07bc2c5840d005e04ac29987470e921bdc392875f13d60e142b18b1881eb17642c580f483d713d451941d18846127c2b28411091630f41ef84e48303125c5b141758832010c10240ff9b3a001c3ee4063841e003c044842900c6112c2248bfd07be03c601f84e481df199c4e08c5f0ba6083c2a888e10faa1ed43d540958c761fda031c4e7140d005e00b8d7080bb10ac2cc805c807b237427688a4805333b42d94017904a391c0148c730f2e00cc2cc801719ba03c45ab848905522094493803d159236542538d0b1a3a13a42778865106e200c0e88180807b00a45ab848918e61664328868308de0aa40118825124e03bc029803d0c7a2302029c095100100f62cc8927104a008c1548b5708de19443418c73091200a407787970066005c07880ff0a5a00f43bb899f00a318f422a87f7013a20b201ec9c112f201443ec84251a16018c1618a23007a154407381f480a30144634805281ff16644938743126618f46cc40ef9132214c413879d00e725bc4d24029802e31cc3cb803316ae12242cc86510d0611bc1548825041a099c542816b1a620aec31785510aa6065c0498bed0c3a15fc1aa8c5b027e2b2407f80291b3a321c6894029916a222c44d88ad03d62f8a00bc8251c8e190c2cc8927104a008c5ab82a90ca21a0c639879709121e8c0148017041a2b2423780ef111a214c4068b1310ce1e7412f802f0256165403940ef8b32249c02886430b32249c412802316ae0aa4328868318e61e5c24487a30052005c564846f01de05d4296812b02ad05d610687470e861ba44cf89330cd60aec637894f02e2024c3d08be701060bc2077c20d103a26f4401887704be04ac071c02f0a5a01ce3a386e9192e36e4062401788de15247238ac9086e11bc23e801710a6209c3ce896f18d1005e56480510f86013c039899f08a60d5407187750ef61bc43a584ab095a14b429583c901de04ac00b87e881c7396c4d385d31abe15e2039c7470eee14b44d3805382561fa2028c6b710c500a65ab848918e61664328868308de0aa44128927005201442e985e900a6154c6bd820f041a19040d8835500e619a43bb877d0e0e267c36988471a2a038c42b882b18a61fd2071c4ef08a502564318095106901ce0d888b510ca20dc46e8899100621343e18a6c80a71e8c73f84250f4601ca028c4250f46014c02880739be239e2029c4250912004c2a987c90af60cbc1b783cf00a607e46bd820f0625014e3d1848900aa05d410680e3088234ba014c7a316ae12243cb859900520ddc0288da106a101462aa807300a2014c68640298f2e2d3c1e784250f462d5c2448c730b320aa441289270ba617cc2fa85e9005207ec179821f01062eec25b84dd096610844ec41fb8f4607ea10fc48908de08a445a8865106e19b444c41fb884a083c6c38e7d144500a62e98797169e1094244820d1a5e020c1958b850aee288a011c02304d608346b881fb0f46087c0398d7b00510cae6ce8229891211bc3d787770efa1ba436988470452170445488590fee204c121cb33108508a6400881b1166218c4e8887481c7038c4eb894e8053008c1358d7103f61e8c10f80730b322624244879718e60aa41068825124e2b241118229048632ac0b88029084e18d2121c9cb0d062624237820d04d631bc4a781710052024c3d0808304861b9c499899b0cce11642e983550f91090e178832b0996200440d824310c50cae42b881104861fd2178c7f310aa203c121c25f14f108a655b88dc8447222c44b84cb1111087e011826b1ae207ec3d1859913121224639820d016239cc12885f302e200a41b787c883f7008c1358d7118e61e5c0198599131212244e58683055211bc10684c5104a249c1338a8502d634c40fd82bb023215446a0809305ee35342cd857f15920d5407f8aa503d619ac55b41eb8eee267c2e0862681ff225c687892908b101be08c8c6e80571e840378d3e804716640118935005601b62448d7080bb2be41b888488057008c2cc89350056127c6b8402b804638fc5378683098a20942cc89270056017441a8a21099620a4212806d1ab9018e212820f0c6a357c2588b4f188901762cc8927104a008c71f8a6f0d0600ac02e80631ae209ec2628c6501fe00cc66e821f044607ac43184cb10aa1094482803c8447131440084cb0fe60ed4482871e843f131444b84cb11120ed4482878083d7131404a84cb013e07462ff8519114e2c045dd409591ba365403540638b32249c41280231c7e29bc341802b126a))))) (q (q (q (ReplayFast.packedGroup 6 0x4407640eb802203aa007c00f01d502be00780ae8163003c05848e384be2e820fac25f03e9145e02c805503f2145a466c8a5116613ac44b4563807a158a298c4eb081a2ebc29884cb1111232e46a88dd118e229443a8801112e22d623d81ea908b199c5838d9e905f3a1c46e479b905e205442d879b1089229e5618464913f118c6968bc091371aac65a8899197214745e048998d5632d433c867d0c020b845e048899166218c095880081671aac495407b80f602ca17fc2ff10c51ade23c86b6910f2e7470b8455130202743f6443799760bbc21b48838f861c1c4cf8e191302131a3e1c7c30fd6202412e8820907f209c44b888f107e20345c4885290fb1aa443b82eb05d210da43bc6a90cfa19ec30184fe8f6b1ed43ea8d5290d311ec709486591ba212c41a889710361b1c40046e5918e2c744fb86e490ab391474d484d96622cbc6a948498bb222cc44b887519e228f210ec21b04392106228852909d621046c848478c6209440a08b2489bf022c26f84489083001c45048398aca011224ac019178a108c24a8a02848b02341224837814e19c2414cdad1a15207e63c8d70903b127c329449584fa125461e81d10a87150c50a4353823a0d4a339c5b50ce631ba305c4251a16111c2248d6d0696182a40bc08d0009203e24d841e9007001c4018d9c900b35c424b891d1ae51ffe2d187fe9007001c3ed84be8fff1acc54344bf9b9618f425f47f389121caa315ca930c5627523f7c48915de1fa632a827f0d7518ae27483551a510c5e3188a451d01099e4e1831704cd08164158205104d0cae24f828317850c8e1958972831b15ec0c6862a8223044419147db80c635ca1d3c211074d1f661378bc28faf09ec47147c986e21f223e9c98510bd140e33e89750a060bac5e047bf8a621dcc4f347ad83ba05ea3d5c5d91cd91e9628486788dcb2f6c463406580ca043c4ad406592b61b94032451b8a3633923d1c8d510c62004459835110e91e4e300860317811e062118d708427084c60a43a7841a084c6ab82f0874b0e9c1d247718aa22fbc52a811d156207e23b7c35d1b8d1d9e23d8a308ec7093c12687d3001e05da040c0811aa51cfe5e081f90bf2243a054c11d0cf5009e05480268e3f09ec118470f96e62272195c4910b3a0dac59b840106551bde3558af68dcb256c020810119bd07f602a81fc8db3205c2e088128d1b083434642f185e215e235bc4eb0d6d1b5e56884068d8f027412e89e713de2b7235cc9f513f50d5e247842084170d5c105846508d6015c680433f867e213a35bc6a514351ab604e87cf0c75143610882131aa513fe28684fe8d3319f433d8dfb0d2710040fc45ed857631ba254c351025612a4298450f89de024c64344ff8a1e2f02273c99713ea302210ec21d1aa5119e009855515b5107e32a86530b421aea1fbc5ed0bde2f021f5c05707d50f26107829e8713242c4fd40f78c5e16d41fd85b880370d8c10780f70792154431a8423085e14cc0d7801b046209ac1fb40f786c6083c0d689e105320b8c0f08b7f01ee08d41188d1700da01641078b2d0c6a11a400e85571496010c1e18ac681ef083c4f081ad05320b8c5bf82e900aa01c407b801b0712108c24487d5122a13fc5968dc48793083c1e4822f04621cc414c829f022a107c5e043c986c6083c13583f70e6206bc11a842f0c6a155c6a98e0f00e20a6c2338bc1023a0f24273446780ae0be428d8cb90c96119a1fbc299053e17cc08a8b7f1782146c3008cb90c96119c235862f07ee16ea20fc07101ee006c07584230912144437f893c86c7083c20f82ab04ee1cc411882990a320a7c16882d3178201c407b801b16fe03ac211848908d22a6c1b1442f885e10b46a946758cf219ec535866d823a2f0232fc62f0caf30bc11584490c830f7c225462785c62f2a065c49f04fa032a30ecae517d517fe276852305e622822fac873167a21d22f9c29f0532045417c459b8bb230221a8c6a5081a0d422bbcc55120a354a2b1c70f118d1526106826b164a015408c817718dd15165d481308a6706bc562452f8aa60dc42328507065711a4195846489c7023c27184488a47230445484ed1139146616a829889e30b545e04433886610c46a944e7823a29820ccc273157a0adc33a40db81b613020cbc5a3093e30e40198199032d13562fa85f31781134e27a88a489a315445bc44c7908a216c41789c50ff112de45f8593103512ce1078dfc89631ab4284867e894f2f8c4948be688fb2194003885488c7147428d8bc0888b342c63044379782143465b44218d52193a20cc2ef1781101e44688591c3a210a1fac5a50cf6100433e43eb80b20be21e4c467092231321dac26b04610ea623c8a1a873f1fe446288ab132621ba1c4c20f01d6278417c8958870712241b5859d144a0d5e560820a86732b6c19c857c86a304ac2408532834300bc1c141218dda1b6c0618455024213a44ad400d97ce13d4571400b8d62125c13d8656801300340058009034235c20c5c49b0315068624481a08197023406543078e0e1c6418341a188462aba039c35519dd018e13d8016800335c44598351106a108c1c48063000216645ab807306ae1122000c56110361144431880104b6237416188b30fa21e9c46a86bb1a462bbc58487190b0621d40d08481081a13c4000438984f60e1e3958daa86c7) (q (ReplayFast.packedGroup 6 0x3fe0028d5d05b60d740fd8cd90f7a11d434f80ff17d21ce44cf89090eee33bc4d286d9019b38fc6ce400585b60dfc0fd8cd90f7a080413582d903521a7c26887dd12c604ac31f862111020014066801889a30b640d480ff03f6336434f826b041a080416d835d000e36742b584718c7a22e207fc4ef09d603fa16cc7bd0d621dac4a941138f7a1a9c35881131b3908063de847508e211ec0d488810c421ac456941fb9ae218dc3b487bd04ee07ec69e849b177d07ee3de86370ed235c41828d1b06fe0c34310847b0c6e1da413b81fb0cb2098416c8739133e24243bb820117be367425f866684031ef431b87691ae20dfc18682db060a346c1ae82770b06168c2b486d902aa05746ae820118dd0c363598ad312de168c24a42d98f7a18dc3b48d71060a346c0fd898105b507ee6b886370ed207ec16c81a883f718dc3b481fb1b3a1ef42778d1b060b122452641fb8c6e1da400387dd1ae20c140d484eb03f6346a182c6370ed20b6631e82d885b709846ea40099bae146c60e800884c31ef431b8769060a17c46ce82db0d1209840d442db8c6e1da418682db19b10c3618285d30f7a17c46ce86370ed213446ae82c30cd21df43698017104a095c13e81a90cba2c6c31043058c6e1da42688d5d0f7a0c346ce85110d061acc3588cd91b7606a432186210256096c33a87dd18d21df4369865d060919d63de86370ed216646b885110d6206a43598cd9061a36742688d5d0c86188404f8d1b08461f2412d812b1b761a0c286865d060a1c6435187071a062a54049808901ce0202321c6370ed235c43de85990c3709f42a04511861a144430d87bd0c6e1da42cc89ac8c3736740d487bd0c6e1da42cc84d11aba18846b8892715de336404f8d24861b1ef431b87690b321a9c3118503108626b418686208a071a9c28183f30ce90c363de86370ed216642688927061a346c2bfcaef1ae114463de8637104a1da2053c093014e2bb431044d589aa25b42bf44d18f7a18dc194876888bb14542888bc0865309ac00b430d9aba20940d4806719b10c2e4fb897e85b73a2c3de42d984c235c41318621116e1ef45ba84971aba2fcc36c8ba704ee346c5fa86391a79098e321876904fa1da46b887bd18e620742a08a970d061a9c35985830b46367438980190009098641287bc822711442778e4080571d34089802b1ae6377413086b315a635c2130c4951ae104b6106861a822700ac12b8d73022622fc40d886304c209643b48d5d152e00640028126822700ac12b8d730db218f442c826104b21da46ae8a97003235f4002c08d093e2b4c2b286b1000900ae18586d90c42097c66c81131aba0c2c31086d904c61da412b8d730d6624bc6ef8ad50b061684237820118de253c0aa8093005631b416c8c830b821224461889117a221c2015c043056a04b401542d986161b6431082630ed235cc0898d5d0d6624bc2d0886d04ae2b5445b8201129e024c63781551bbe11bc2c18c6d190612245e8888c84030b6416d8bc10d662b546ef820d04010c2e0898d5d04ae35cc40d880104be098c4318769041a005c359895309a2353c16d8201805608044e7830b0496320c18684130882110c4f283e08403083400e8c6d02762484058845d0c6900ae3598017041a010c15a820104960ca40a78545164a2dd401544d19002206c12f88631ae6098c3b486b304ae134415a8c1e89a3044c6ae881b1002098c3b4894f012631bc0aa8d7304be218c35989cb0b4221d44a9846f0b06095c00b88c7041a31b4628848917a2225a089c1131036097440041138db2097431040eb81d6044c00740eb80ee044c075448389a2120c58742c789f20b1c335479584e21e524e8c59d142201823b8c48d0ee126f62488b0906d61ad4105803104fe2f0a4dcc497123d21362a8884c93570cac4cdce9309290c761358797041a0cac24f8ad3048a2e4c00c81c30aca2854022831d0389261e135820d049a248408c8cea82e309ac1068171130d265612f89ea9327083412986350aa602224c3c24d1242261608c80b08a9f244c0444091892e2e942118c2509c6153c1ed809092f3126c03044a3894626724b9c6b517ed10de21b887692df127c56f456b95261ddc4cf89f308b226ac2b54963899625623b9c77317d5256e3538c3892b313ac50c8bea92a309bc1c34843908618f442540ed8f6203b22a0c49f0ca90e762c584e6866712444af8031161228042ce836b13120e7410583330a82108c66d4929858e29fa48ec5e1058a19a2279c4f3189d244627f867c86a72fbc2d2835314a924362a985551c1d0fc62b78c4c812302441f88507146d242e1aa84e9146d24165f2848903f115c62b8817111ff086431a48f59166103446a41e784be079a190c21506411a8e11c86a2809f1f0c027484990922372443c6611cb51efe22888868f5711e43df46918d221eaa0fac6a503e903b60768dfe888b109422248a78a1a38da216c42d114d12ce31984b291db038474647d7885e37e226fc42509bd14be10887d6886310b429743918b0a0e4200ac43100291a8621786a09077109441d48eb943e0872313c2150c4d10a62fd89f08433109c10c40ed842e03b2044c0891aa5037606e8d5281c303846a940ab8156354a043c0871aa5039e0738d5280eb01d46a942198852354a038c0711aa503b610c8d528023) (ReplayFast.packedGroup 6 0x38e6c38088804b123c21180bb006619240d5853f0896111c11d802501c6058c4c985a882c708347028aeb02ce058c1b6402592621384676848f0846138c11d80610c922e94019893d00ae01541f882210b520d3c0a8801302fa064c6b9860f004a16da110c423082d06ae21180bb16ca0cbc27083db0a1a06ac28383f10c6906ae247842309c62e9448a88fb0a9502ee247899d173635c42118c3d091614e42708b651a5101960d5881280c31dac35480bb00c22e9448c8221104a181c30284ff00ca19f2110c6a90ed6194c13d842112a62e940308221017616a42fc85f70bd6186427f8bc10a9a043c13480ff0ed906764d480fe80c302ec03084ff0c0617e46b9406181761dac354819d1132194c5fc80610cfa0bec20a8cb2833b1dac3548bf9054a06745d982eb082a128c114419d8d521dac210858304c601845fc80bb0ba606744218d73086e18f416dc863106a231c3e5881a854b1aa433e426183c22722110c6a90a121e041528cc519b502ee35487a5033a02ec354876b12a6051e31e883481771dac5d2819d017618f443140bb833a1aa416d876b174a254c329827b0176051c5dc8cbf104a2d8448c82210d520b6c421876b12a602ec5d2819d0ca609ec0a38bb9104a0cec274887510d22002110c6a90ed60b6c4a980bb174a0674329827b028e09845dc41478ac218f43b640bb8d521dac329827b04ae10844a98919174a0b6c421819d17f216741ab863d017621dc43188c71036235441a82bd06cd02ee354876b12a6067431e88350ed610842ce819d0c7a231c3548bf90c7a235435482db0ed62e944a984210b06194c13d859d12320d5c12b863d0cf213fc0ec87ad0b4a0aec2748c29000e0e34207815d181a1c2438587070df2242436d87190ad20d544318897100207bc47189eb179a02740a4888508aa02ec18082a3028e0e6c3d88c070a1a16ec11a85590111051e29b8393089e111c110862f028e0862207c6a90ed6194c13d881a871b206c1b3cc0d0e12242461d88ce86af1aa416d838c867719fc2d2806485b719ec33c82e909fd098665f8260833b22fc0ce887d01fd067645f876b174a21640ce88bb0d3a0b6c354865304f6204c4a9882d12321fdc42185a5054e319c5678719116e1c1c5fb89c500ca1424446419d8d521dac329827b1026254c41689190fee2e9448f8bf9116e21b431c888d033a35c216dc8bf10ee03fa16ccd8f112509a63548c5d1221098e25085a7084108062cf897c83fb154410a8a5317e2086452c81af1b3614d45e08d6f081d07063ad8c0883531664359826d03fa1c844d986af0802149a0cec49714b6349c4dc86b1019a24fc2848bd31a520d3c41882f5021a12c430c854c82670d0c33b40ff8c6e1da410080051a7a1ef431b87690b4204cc07f8d9d1a4e220423f847303520d5c68d40ff8c6e1da40fd8cd90f7a06746ae8dbb04b6070444080ff0d6206a4095865d03f6336434582db0e3a11c20e0c1330c6e1da40028d3d0f7a11fc23981a919fe346a0cec0051a7a1ef431b87690b4204cc23789888267001469e87bd0c6e1da42d0863f1102126c4c486370ed21ef40028d3d0c7e22046938d9d01fe1ac40d480b903f633640958133033a13b43ee84e9093633520cec0051a7a18dc3b4849b0f7a06a40fd8cd91a4e3674345819d0cb614b20cec1fb19b21a2c0028d3d0f7a18dc3b485a104c21d0c49989890bc504ce31b87690f7a001469e863f1102349c07f86b1035207ec66c8d9d1a36027c6ae85a10227126c4c440ff8c6e1da43de80051a7a126c4b340e38a16323a002c0050e9901b61ef8c42805709a45c84005800a346c03687bd0e560dfc0028d1b014e1f7401580ff1ae2038c2118261098a132c5318c2503521074338868119b5038e2388d7104c20dfc2b686d90056357405387dd000a346c0fd8cd905b61e7c3de85c10f8a1f7c0e08d9d019a210c1b38a73054e35e4383890b033903363538c5d0a36227a015c02b000a01b468d402b814e1f740028d1b06fe07ec66c82610f7a083413589530e561a0c35386b10db200ac00c856d1b3a06a409984ed09961884095848101c5029e0028d1b03f633643de80071ae210ac6ce84890d1603340d480a70fe6309422586d90056131468580830226098c1358653092618840958481005e031437487190e8e2c84296884309d2294c58b8d2906760222131c4891311044e1308d71000a346c1bf87bd0fe615b40fd80071b3a18f40e040a78f7a001468d82611ae203340038d9d03f6336434580a7022636ec25f8668822735c4244801f131103365a98938814f1ddc06686e9000a346c1308d710912001c1bf81fb19b206a44a886d90056044c41b86710c421204053411383f6001468d80071ae212243bb80cd12a200ac36c81a90dd210ac66c844b0106124c310812b090226ea066cd71000a346c3de87f303f6001c6ce8dbb1aba27cc38382db000a346c6b8848908561b64015815d19de24dc120400583f6336416d835d000a357406687dd000e36746dd81130eee27cc67786d9100a06a404f88030c42368c131411383f633640038d9d0d1635c44d3866b0352044c4988497003e193a066c0051aba0b6c06686d90c72080631080ff8c7a098a066c0ff035200146ae82db06ba1ef453a862114fa267c3bb80cd03f633646dd868b17c5))) (q (ReplayFast.packedGroup 6 0x946128824f02aa140a219c43301ce130230cc8b1112a236c27580071145027e42c809f1151181e2ec897115e517fe24d8d70898f131c44742038406219a281c2bb0a0517ce0da805e81d303a440d45ef90da18f443a45e3902618f440d400b8b46002a2d2c63910d903a644b80e910e9140e6f5856682df231c19382690a761b340b7424190361a244084097813a097412040378a0600dc04b405b806e140c02d40f38a0600dc07943a5806e140c1d244cf806e133a0f3c503006e079a0d0c503006e06820f8c03703e1017e281805e81a7140c01b80d2858300dc28182c0839b140c01b81cc833f140c0cf45798a0600dc474404d806e140c02645778a0600dc3654021806e00822adc8bd0c52156c6ac456f8c7a1fda2adc09f1369155612e8b6c84c3215c13088528407213c04f87ec832f1acc3ff8bf304fe080c2f7849b032d14662c7899682770aac28c4139827604e448d847e8aa729641ec847e85df0944177824c886b09444c2824c85af04ec09b86971c120b5c6d28553086a25322a9ce091b4a231c21ac599135d0b5e34b8e09026e154c16b826b19190b5e34b85531b4a0844704813b0c6a158400386830272053406684351a4e125417f82d70aaa35442da88d08aab19ec15081170d25154e10886971c1204ec2b08683026e05346b88c931b4a349c00c82e90a9a0fd417f873f0aa619ec2f588d08aa7382408e89a911a115364908c6f05df0bbc058454b8ca2194c24885a887f701041fd450981d611a224ec50d0c66127404685088a63167474189d11379148663d85688a2316d40d78de08a071f4431e87c489a722343fb86bf10590d4e02a805703aa17ca193c4d3112d0bd647782050ccd06360c682f5065635c2100c5c515a106362cf85510bf6080460b80610d0636941a98ad50a06063217ac59f0aa217ec1938c17040215ec0b282f500c2001c2988511112e22cc4528863119a20d423c83671c26033c421821914451446003851100c61482288c53100c2167c2fd8c170aa208042bd832702ca0bd42888205104220ac41384cb025611e429687450de212ac1d184288a23305c288806319a51446298825b0a9614442cf83270bf615442bd816505ea01844458531013a15e41aa81550f9e115a2a5c5310b3e17ec2a8857b064e059417a84cb06ce018c29bc61f112514c640080631605149e45988a510c620d440086b7112d0bd62a885fb0af2118c6a48d6705ea35c2288c46f18550b5e341806105ae19f433c822905d617dc39f450b98ca17d219cc62f0671012e0258c7f029a0862025c08d18fe054469c4049842a3442023c20d193500de01b87e280771f942344039868e111a01bc04b0092011c01d8037007218f43604509868e112a283c3b30b6d14164508701112513fe4528701112d138e46e8dcb02dd13461a1844e897316dc0cd8a0b051112c633d87210c02149a241c4830b69128e3ea80888943039c14f448b841a099441d88fc890f2894394811b015d10ae10c848709162d2422587b70062022402283650855124e59381f90975087e224844b043e0d3206dc433020e040c06d83c10101123e26b80e50a0a271a23fc0130ab20fea162c7e10bce0b1453d42f39ab20bcc387447d8bfe22f2239c7fd10be20cc4e2889288e3087431a43238b3a108c1914455841a39dc28644378846195c00d442b87ba0e6a210c0b1114d031e0638670818704ac12f80c281c7108c2448d2908d2046c0714417810e1122207c20f0faa105c207441d822a003a20bc20f0ab2197c0448234882b083c207cab30f690fee2da85b907f60f0a179c4f505e507060e0861483bb0a6441e85f303ba15ea0eac29905ca0b8c5e0409b8d622fe204bc09b012e1b0a0b5c16b138607540ca43f182e208621edc2a30e2102464598875106a233440088890121016e04e825b00b50ed623a8530862f0c5c511435184be00bc2cb812b0902103437686d10e96031457d835101061b7a1d4c2710a8105ae5bd820102d609bc4e18631049a06fc5eb4393850215021b9c6310aaa154c0448372871b250c460406d88461224531806d08950db6135835686cf13ac1d44357928e35c21a7c47b0d8d0cee6b8830188460a92079c48109d603cc57442fb892e2e92174c27d093e159440b41f5890207d2152c9931c510a3e68580e7034e0ac414f4263842a316413142698ab6231a131c42514a62cbc2bb80e70c4e13045cb8bc111e612e2124c40d192108a6114824884c313ac277847c845316b40308d8084431d4c2cd41cf9af635c20d5c35d08f62aea0c9c42511a60a3c1dc84dd09822f74073417d841e35c40c0842509ae24c449d8d871cc601c20b9c20d076902ee33c867b05d2118a048c40d0f55009621180bb091e009457786530122254c13d84e10b52058c0b3c56f082d058e211848f19b611a428580e38dba20c41a6844a804b123c21184e3017600cc0128cdb08d2141c28585390a7e2f045ac86dd04d608344c480e30b5205cc71d890d04c21602071c1671a86074c0c98151029a01141a480aa804b1a0c2478ba5017601841aa80251312195449a825701c6058c270817d1ae630bc00d417d91ee210c0d881cf0dca18a42fa88c9054e1a8c3aa879a82c7309420e8b5881c7123c0128423086214340b180e316b1058e24784310a1a108c270834d0896) (q (ReplayFast.packedGroup 6 0x8a20b4c63d10da216440987f71ae2108c012816881cb01ac2cc8277119209f42cf859d1ae222fc4008863103621d40728423004a05e2072c06b0b3a21d413b886304d620d413e88010b32057c4648d711a4a039423d842505ca01843b283271461057e2d680611b49039613e880100d6167443a8d2508f609ac41a809d0b3e206c13b8863117e166446483a31ae205e40308765105e320451884a70aa2288c1938b6f0d0901ae3a680e50c9e19544c48c2b04ae09dc13e815f00d605ac400819508aa18d42a88c80832b206c4318835117e23246b8887502f20184012882f190234944b0855112260d5417841799ae222cc1a886fb0aba26620b5c8c90d0635c431e87f71026216406d8333004a21b40b4c8a906a21c6c32e817881b718f441687f71a4a036c053406b91921a0c6b8842508463494035863d014e1fdc41680db80c2036a035cd25117e200441a886302d201843b2832700d505a64008835013a218c45287a71166149c46688890c7613343d5873d07ca1c3416084ce82bf09f413b8c2b1312008c17641459ae2108c6928425012201843b280a710ea200441a83270ece218a053c63d0fee029c4094091919235c42118d25084a1a0c048863d0fee036c41640e58e9a35c424d848902d203943198219067210f409b823281cb1d340b486510d06005c6b8849b093e00cc2448d25092e11bc1d180e5087e110c0b586bb032a057c0a284930976218474241458eca34946b88ac9028a0dcc511886482bf18f443687f702be20b20a2c801106a229404e84a71bd20514155871e832b094c1338d7482d705a400b88c91ae2126c24f8033000e250c0b281ff032a0a920b4cd71093e122424b849b08de09dc135827b0286008c0298007009d050e13582771ae21224692849f092e23246d28165000e1d941c6863d02d61fda072cd710e9a126c24f80330ca2005c34188c901ca050c003894302ca07fc0ca41659ae21224692849f092e126c172863d0f761fdc233882c82871d3400b86511ae2125c35d814302a70aac18b41438e9a35c424b84890746039424d8165093e00cc32880170d7605a40a18ac904ce1a0c692846f10c21d9431a850d06820d54229899f0eee274c3b083528287005c6b88d73079e15442dc8a230f6a2904601814302a503963a68017119219443418d710912349424f8497093611bc1d182a506e60b3c31a8a230422210c178835507fe1d9435d840b088a124c15a8441046e1cc407282f50eee267c26984530c7a3652205cd251592114c432899f0c7a1eec3a388a913f221b21ffcd710912349424f8497093611bc003894305ca0eb631e86d6871b1aec4e5805286d717f42dd43538eca3634333409f813e1fda18ac84111250b3e02c863518fa0ffa04ac89d012a20b2069c0d30959090e0fc8bc1062a19f2114c8a910b2027c352812b0eca1eac0038ad082d7027c416405d8b0635c41a9863d0e9a05ac416805d04f631944ee8935128e1504436846f092e34943fb815f151238fc04f88c082bf18f445486830e9a22ec20680db071a13bc4d089e70f56267c09287470eee102c64887b3059e0eb4379857881b71a0c23386bb000e1eea02ec63d02d620b43a685831ae2204c22e827704fa1fdc02e88bb136e08a42c6849b116e193c1998d25014e001c03087bb08cd029e69282290c7a22ec42c882d0e9a230435d8c530e0e1c643bb8c671b32210c274817d0e1d017631e874d08ba09f43fb827710b2095c409816b105a160c6b88023116e15b40ae849b0136349c45488c11c12027c161895d12ca223438384bf0e3210dc12140238c7a09f43fb827710b230a4409882d1ae2008c4dc88a90d3e119c4468aef0912057c35388c100ba28941b58729090e13a408d8ac10fae06242928a6301b6210a02ec63d1ae209dc13e87f7004626e442c88a90d3e119c4468aef0d4e2304095886d0902017444e852310f5017602e80a688cf22a442c809f06ce1d94003889c88bb160c6b88655093615b400b89b682d71d342c18d7104d626244a3849b1a4a05ac2b68329136d05ae31e8d710b06262424d886d075200cc3fb849708de272c341826b128e064c45d858b116e099c0b541938c7a22a4106826b1ae2018c5448e3f116e2164460835d025636144d1856b12c60aec6ed88b90326227218cc31909c910660b2821887d30d744b043e7841a05c447f43c590ce163c447435388ee23641a983c5118d0bb632786b105d90f166b888bf0b0a161c2c488c910ea206c24d872a86a711dc46c8d71117e0d4c24d88750b2a164440d806311910d4e2c18c2b1312195425b827d04ee232441282ed94b60002172c451012105960b2846684cb0bb420c420990ea225c29d85190ea22ca20ddc3e907ce28a20d1c5590b710516107820d1bd104fe26b820881cb174c5858d7281b7342c26e84b5056206ec0d180888193083c16882ab04ca1a3461a824d03ae2a9a009c425000e0154072848f0192004c06d8145041e395408e811905ca271c304813f09ba06ec220808d08d603fc02942d5884a117409f8d28828b032421283c10aae20a459340db85aa3a22064c0e5000e08740a280c90c122e2c0d382d505620d4a064c145043a109408e811b0192036c5934145884a087402b83c5023a0394150814511d9036e072829b17160ee41ca80db0089) (ReplayFast.packedGroup 6 0x484692806107d20b0c3b240918e9a35c409d85e318ca09ec0348c6302c2050c11c81011002218c43a825b01220184012882f07d23492048c8630202200412d88750276178c0348c63028623243a6815f047201741d18d7111662224240819b000e22940b282e5014e195432988970e8e024437489f3034606e42258083017e024c234891506aa0ff462684631c1612620dcc3df16ca038a0d1ca63184a020c4038670833735c41c38489109105860a1813b047204043a680691ae20bf417d82771192318c2f18c6503362004459887502c21d946c688490912068c733851509d2181c2628a63184a1b7433841a380d2050c1348d8d0eca2324459840d117e040440087a718c604ec02e88a508fa158c30387770ef20f3426689f30ebe0e4458c81b703e105864598101100221d42408143119210340348c630e9a01746b880070d5622944a28d250a76233404e863b171e0e042ea81bb1452267c0b0832d07960eac2e9872d0dee19ec2bb88430576049406b86c88337318c4648d7105f618f46e987f7115221b4240819b1a4a0d7407a84d30eca267c003874715a21eec579419b8c7a21b46b882fb11521fdc6e984890d7a1d940ba8e6709d2196c30341758c7a22a429187bb0c0d050e09d874d02862a242f14143827604043a68143013f08e46b88d250bc6002c71f876500a618f404f414382761d346b884890e56178a09dc1010e9a01a409d814302ea18f442c8d710316066c63187f70b4a34920cdc3051ae105d66b8880110c6231c0c588750c720c1444b4143827604040bf874d00d201746b88d73028605d44008863118e09740ae819b112e027431c823f10ea1c2424d890913f61af4134419b8472226c3b2826912ca0d8c6f44175827618f442c863d028635cc0bf81010e9a01a40ba889b0eca318c0ae87f709b609744b282cb06c6210a0bac06918c605fc3a6806900ba05d435a86ab0c7a22f469284db0d7239720bacd711316126c4b441438e9a050c31e88c90d361a1c3b280611151050e3a6815f0d060404034805d1ae22004463815d12d211bc244849b0a76335c44b413b827635cc09d810104721f043a6806900ba35c40a18d27019b318c0ae82390f820bf40bf81750eb21c34539823f1086033469282ff013a15ba0bac6a718c6057411c817f1ae227ec2b485d306aa243c33d811d02ea0bfc31e8e1a82eb108c24480e3019a11a402181c5015e1b741be8bfc8287318c0ae8765097e0e244ae413f8d4e243c0ba83f30c4504ee09d810104721f040bf874d00d201741d18c63027e1c1438486ef121227ec2e982fd1ae216cc2db86310aae15640cd8731011208d43d082a302861d941618289108606b4207828b0372192c326862482870a8c2db86a7097219ec1458842827f0574480895d0576290c3b2413b820208e43e082fd0e9a01a402e83a31ae2057c46481ef0276318c0ae86910eca001c03081650b72068c2db862f0c62155c04485d30892112c2af83df02920c6209dc74d027605fc398819b119207bc17e815f1ae218c42ab8559011208d43d082a30f22210c32f864d028504ee3a682fd02be05fc11c806900ba0e8c6b885b303fe174c42182db03360bf40bf82391ae207fc421813f03de04ea0ffc20f035e23fa09dc2a70f2104063a6806900ba00166b8849f04fa02342a081390a5e0864224844b07be001415b81010c1900166b8808d027214bc24f86cf0432112422583df188623fc107827d0a82168c4ce8683082207fc030823b004a1d94285813b02de087c00241ff80d6139467d81018202325209cc27d1ae2127c4ce813911921ac45268a9700320ba209ccd7104fa150424f808d0822184c2d4849d172208cc3d081c3039e113c09c8d72839f09f42a0834b072e20e20e3c4e91a523642088c1111241051623682f6827f23144198819071238f2088cc6f130e046421040f1838e07c2053c40d095101ae02180f080d301ac1d18d71014e04fc3a6859d0c9a191c2cf8599092e12240bc814500d2083c0be850d0c9a167c1b98489092e191c60c8c7d0222160469a867906de2412088c50d0ae618141a0824306920b8415b81110cf901a66b8848902f20dcc24b8635087610e421e8231056e0aac0be83e100d22aac4ba4195834635ca0a2cd710e9a01ac2cf813f014e12240bc864d06e6125c2cc859d028a083c0e78da502ca23220a2cd710912125c6d288c902fa001c0b2413f814e35c424f874c827709e46b040e58432022422440a78e9a01ac1d18d710b3a167c2cc80e506e6029c24a8245063a0a9410685710e62394410c853506d635ca053cd7106e6029c21182a50c6a14341b883410692038a053c6530d0635c41b98d2502f204ec03082fb0eca029c41781450f86200441a886310ea18d45118961013a11ec2868355094e28c41a088a509d20d2409f413b9ae205e446486530d060dcc09d814501b6288c03c8862827735c40bc83730d7a05f410781cf05561b841188731079204ec608417d8eca3494421817d0c7a200443a8d9508f621920bec7f7102620b44368d85069d05e61f882a4824320b40bc888c81cb09f4135827700d6192412b85990b3e16741d18d711192057c072863d0fee204c416885910da00bc0b48d25013a11ec0bc80610eca314c518870b09d21c3c090817d076204fa0bcc8a9081a)))) (q (q (ReplayFast.packedGroup 6 0x1c0db88970a7611d45f587390e4e0e1401682e8805323546b8849f117e16f446785510bf635ac21485b50052309407d40298bf61544030800707b2139401487b70b0204f410c40fb8aa2111c2278219084e022c09e81a5008a16041d9837481bf03fc04bc09709d22264192409f81f203aa04bc09f15a2027c0db809715921a9c06f84eb11cd037e04f809719522b2204fc0070649018e6b884250dfd008e2cc80630046005a04bc4e9033a080406f824113522b2404b88431ae2193c24d80fa812f037c120820109d226a43b2819d04c20a1c4e58205012e174c2f487af1ae2364c3bb87070c9e29cc24f809e812f080404b8a6f04a5025e10084e901be09044d4820504c20a9c3b2819d012e09d40f28d9284eb0a1c2a8848283cb1e1c0f2862481bf09d406f4279857619f213ac279040a09d41298201033a098404b80070eca0b0c328864f0046364c492877713e635c4523849b0b1e2a8213cc19d139509d6537820084a720440d0880c848322b40d08890840322f418a85c5111a068627784eb0eca001c0db419d871606743b281a1062a17146c241a1833a1d941c584ef159213a42cc85a1000635c407d8d1a833b13a40ce838b000e080418a40fb8026109446f8b2d07ee069c4c888eb0b6e12846718dc081bf17045684097812e098434f838a812f094c341892d04a609d43b28689111613f427d86630cca362c6c68ac90d0613a42c185990b420abc2d188ab1ae221ac12080fb159a0d743ab87590fea1b44386847b0342056c04b820501fe037c02188de84eb09d427482531132346a13ac007036e13ac1c542538c6e186203ec27500f9093643580fb1155090e04184d0845318bc224421792a6272c569849b091205e42d4412191321aac4a182770d7a126c2d48bef05c2048448242118ab214420dbc1b7113907e618e849483e3309453186711ad62394708406f984a01bc53141bb850615020dcc423091230943db84e4836f18f4452419b95b21d6c166417584b6348c5e7871482df226c65a806105ba12c20b0c4d9191505161078bb080b3016402a81f882430fe421441018bb20e72060c25d120102fe31e87bb10b2227434f812b12b1019e41187ed10ce21ac033884e809f391c69285ef08ea0eb402740bd8a8630f2048c7071c4d01be34a867080d3120457d87230e4e24cc3a48c910ac5017602e8d7100d21d340808091017e318c0a3826b041a02f4400887502de22cc240816100de108c4a283050fe618d434186a710c6178c37f8e29108e1d94017825f119e020c0498145018101be43a8801116612041358c631a4a01bc3b28d950ede05546378921130e050415d88a713461a0c537406f90ea200445984811ae2001c4ad812100de05542a6821882c302fc05e8875020220040b788b3090202440a3820d0e9a09ac0348c6300ba23240ba8007114a0584692812117d605544cf80470e8e057c1da41618e9a02fc0488147041a35c42118c9300da05846b9417590ea23d446488b3117e1e9c6318d710eca09a46c68849084612244a389450b521aec0bf82fd03320f1c0ba847d114a158c30387770ef21334078c9f30ebe260c0db80f1163105d66b8801f09ba111a0b7c0bd117e02fc43a8091028e01a4631874d00ba0e8c6b88061092e2e940ca876504d2057c01289e909ce05bc5b78d73084a2d8c1318dfc817b02440a3820d0e9a01a463180bf020201741d18d710c7a1fdc43680bd02ea22a40308497004a2e943b284db1a4a057c2738c27113a13a47244175919218f44368c630a521a6c0ba8007113a1eec0cd8d250ee62eba0cdc63d1ae2108c0cd417591921a6c294863d10da318c6b8876502ea03d42128d25033718d40368d7702c3244c25140bd8c7a1fdc106826b18c635c40b08765032a22a4240868902ca349421183050fe61bfc31a8e2910b2178c45c8847010604ac0178093017a051637586e7121205120cac49714a1059634484ef13460c4c3b741618fee08341358c631ae2001c030895b0d4e22a44a284811a4a2b44037876f043205541774147828e20b20a2c9330c55050e0a2860104c9050610b84348243231c43a8897119a1dba05fc74d1ae202440908835170e126c080806904d608344a98141043223fc59287a1114e1bfc03783350d4214fc05f41418e9a024409088351ae2126c4c485a1170e0404034814118de248408c80b108461bfc64041418e9a024409088351ae2126c4c485a107460502090cd710e9a126c048810100d20e8c31e882d18ca26242d0812100de08640a181411241050e6b880690e9a04041d180910c7a20b4632812100de086424d89890b42083413580b1023209340a0c13d032901be106826b1ae218d4714884700de04ee044854919d501be058814100dd04866b8849b1312168463284230dfe35ca05fcd71184a02b4047820d084618d463280310936254c1358545017e139403583dd08560e6c3e381410e660da467d8321083d02fe6b8849b131216844a980070c16137435d82b51862092c3508b15037e11844c640a78c8a19c2048c74d028605840af813b047204040348d711192318c2f1827b18ca024431e88590fee21b412d80bf084612244a38025070e22a4003812b0902227405387470e9e1ba436981a30b7e330c0dc88b91086112c489820f094502fe42c825b0472) (q (ReplayFast.packedGroup 6 0x1bc26284dd01c60d543c187570e9614ac2748e6680b7016c19580e90375016e03c88c7001201a402d8ad30d0609c424f88dd0822083404682450f42053c09b8c85124231bc44b832701260aec6878777133e116c29d880f039e08ec227407980d2016c56982710752127c004859d0b32006435d8411041a07e404682450196159405e87a10e6203ac150853501ee3202034c05b075201a42ce8ded03f101a602d8b751166127c6ef83a90b062b4c138800911ba231c1348411041a02345c8803d0f420c6c123825080b7206c45f800911ba20d44cd88c702ba016c5b58acd11661a0c35988d5130624243bc84110ac5016e4cd861b0012237424a85a1199100ee2a8893109ae10940098e2308e20cbc73740219092235200dc1b70b2e01a4099860680130084004806100fe006c3538a67135217ac33d811d03ee1cfa00dc0090042006c0898d70803700240308007106a033c400801b0922126c02d88968037008449a80790042193c3558863019e20044638835117e23542c2807f0076002403088b3000e06dc40d803101b2057410580bb06aa006c2b482a318921d62067c8bf00f2231c46a85850009016e067805a80ff00840048061000e01fc40080fb0922126c44b80cf00b620d474c89ca81f7008452d8d7280ff00246da8c8080f3002403c80210f2a129403f85510bf615ec2da81d7071d01fe03f86a7190101e603f86ab10c61a9c46a803b0042002403088b3000e06dc40088890666233444b8d7108f2319424d8797103600c422a898904ae20d403c863b0f561cf420286e30da60e845fd8d230e220d2c04182bb0546397c1f7407f80420024030800712f22c24067889700fe200402d89cb106901fe582800880b700ec01080611166001c0db83671286218a01dc683004200242ff864e804300242d08d730012169c40d859d118e008441a815d0b42235445f858300c222cc00381b70f4e01fc431815f04b200ec466889700b600242ce80e98b06001201dc0090b3a160c002803a817720d4431825902ba210c71a8a708077002424880bb0b4e206c010883500fe218c12c85a111aa07bc0af859d118e05742c180611166222407485d30076218c41a884314e20af4183403b8036083c48382a305660c241088719085e1e844f986dd007503a6400881b10c620d446389fb05b61d6442586d307b6006a05dc0090b4e206c010883500fe218c12c85a111aa07bc0af859d118e057403088b30c9203a46958801111202ec301817508c609e205dc8630cf602ec15d830714e103a600485a7004201fc2d0815f0b3a231c45f88d50b06001c0db8061000a036644b88cd103620d4431825902ba22cc3d3805b90022224293863b0f5613341e887390e7a102437c870d0296016a03fc0090b4e206c2ce88c7004220d40ae80611166001c0db86ab1136225c03f8a4f131e0a04356880080ff17fc0044021801216742d085a700421aac136854b00fe05bc44c407f85ba1aac0308698804300242d08d730012167403f80210c92169c0308517019b001c10686ff019a273c11980a702060b9c646894f02ee03ac1ca40cd8dfe18bc3988673026e05da053c62f041a001c4e78233020607146f082b90c0206f419e85b880ff01fc00485a11ae501fe004859d0b4e1e0437f4021801216842d382171ae100260108e3f014e008435380cd001201fc4a482a91bb20c4454e40098012008435388c70ca23a3c14080e91069033640d80a700c222cc43a8009112e11d400388cd004203344638df70b1e1ce448480d905fe381c39d813e81b3008435389ac819b01842f8807f00b204fa053c061116621d4004889708ea001c46680210d4e160c2d18599103622fc4638df70a761dbc39e8a2902aa057437185d3106a1abc431826b1242024c0538801103a049a053c02f0185002601086a7001200b405385d30bee17e45e084630cfa365c1758843019a160c2d182da819b0084353857e815f02bc41888a6814f0084004802d10c61a9c487851b0cf6118c13281d3106a18942c185a31036280c066402d8d4e16642f8896b0052243c28d851d08be1352014c6a71291002601086a7001100860538021113635ca010c0a70d5600a445f802d11aa21d42c88061116620042408007036e1e9c4668897184e2fac3b785d30bb6282439a87390dee0b743788727108620d451d834500ba12bc06b80d90041029e0168061116621d40148801090223d4003815f111203ec6b8802d0ac2108c03080071ae6058430086031782118c0538d29184a2eb4626806b1226288c67a41619ae6018400381f102c2108c24483df07b2112c2d989130aae02220b0cc3f037103ee45988cd02c2225a016c8c71ae221d4014802d1ae603ec26288c71ae200a445f88d500c2001c2a8818d0bf63a546b58c25119900b640080611166001c0db86ab1596233c2fd802d0e72067207dc8c701f635ca0cecc190cf619e416e8463106a18ec44b40fb9ae200a4400887500c200b43a487a30d561dc2016c18d103600bc46a88bf0b220184459848111ea1be4393838506aa2ffc0aa8121132a218a014c029103e218a014cd711ae600a4016808781f601b42ab8559010d03ee07d8d6b014e1e4a07dc061000e06e461283d90b66382c30084631782029448a402d90ea235401488c70b16018445982fd11ea) (ReplayFast.packedGroup 6 0x31c443a40218a5200544638009001a016c01086831c1230e46ef8e8f031609b424485830a7636540198739121215a40aa8110807b261c453403388a6225a010c529002a231c006805b100222fc0048033112e12246ef88631112254440d858904be008443a803d005e055402687570eb21bb437e80c5030a020c1358149090901362448529001200346ef89511036005446388bf0b12108c46e85670dfe372a010c489004100f60198897091214a4004800d1bbe254440d886300b6200443a802f009a13a401e8d29122a024c06186eb12120d5400a88c7117e206c2c4800900c6138a026c05b1002003401988970912377c43185290012254440d825f1112005446e804d0bda19aa026c7770ef61ba43a58a99034500ee04984590e7224243084033802a231c019849b00122374228853b009a055401d404d924231bc15d850e8077005446388bf0066126c43a858700122374277876e8067002446e84ef08a20054463800d00661d0c36a8c710a7500ce02d8801001a377c43185290012254440d825f002a231c45f85891112237427784510a5a131401088750a7600bc36a86e70e4603141218b28804331c40064015801a00541948834802b00342cc8239124e00344dc859900b60024176848900a50036004800d1b1a0bec2d6400d80b600240068015091200842cf87d90fde2bbc2188025090e289419187291c1e14e41144021802a1224006805b001200c4010803b004a00cc000403b87062894500859d0a7900ce2448009004a2dc2010c00d002a0c0400a800d00b6108c2448277128e006e0b38423146e11a408d80ae802b005417d88d5003612dc40d800911ba225c006805b100222fc3d3886304be00840b8820d04d61e843cb8083011221d44c3802f08f605544f586f50df624cc1ac86ed12522474062804d0252133a010c01b1036235443181ef002a002446e8897001a016c4008835190220bc04e85510066167443a847b094e22942128a23004100ce2a88009105e016c400881b10c6097c44b88dd0042083c01d81ff064e07744ab82a30e2a0c0a010c5ab001220bc41a886311ba016c4008843138a1c1c3bb8be301de343c5b784e9084a060462a8df10111006e00a84971856003200ac897001a016c40088b308f2005440d859f0036252c13f8035006610640108835013a054c41a859f001223744218de912fe32243bb83550e0e35cc67085511881008613f859f04cd006e02d80090d7630dc02940158012365400688d500b622fc0bf80150d7625e474a401582fe00246ca88b3112e003402d880111ba006c2e98d730aa200842128179106a097404e80371096004c23883c111ca16ec0d68014806f0c2c56e4021801a002446e88971b2a006c6b9855111aa177c2f085d302fe016c40088b308f222fc3d381b70a3e008441a826d0f2e21d447a803709fe2f841aa809313b608646ba812d01120ef41d7841a806f267c3a385c901e5008644b80090aa205fc02d8801116611e46ca8239082a219200dc05b1002006c41a809d116611e439b80091ca5006e46a88bf0b26016c40088b308f2002446e800d0f4e09b43cb887511ea006c212866711ea235445f859310021ddc3928afb13620d0c1aa8d730f1a213200dc479036e30240e089a10ef607b40f4874b01e5003646a805b100222fc00488dd0f4e231c1348585004206dc034881b00fe006c44b859b04421ddc0ad815d02b227cc41a836106be2dd401b88b308f2003200dc07f05f6002446e801b0bea126c03f805b00d200c440d8021117e2354463858504d222cc2b1877713e61b144fd898306aa20d40aa8923146e24ac0568525041a0fcc18d87b10f9a05cc61880aa803701a440d80090042231c46a805b100223741bf88cb004a22cc47a847d003501fe034802100b6002403f837f119616a424480250d76193a03fc0691036002445f88dd118e008443182c511aa07bc0db858504d2016c40087a701761b145a8807f112e0bcc2cd81c106c20d7c3be83d3006e003423c80850e5e01340cf80d50246042205dc8dd118e0b1446a81ef0b0a09a448489f30ef21d742b184f7058e185402685c716b901fe211800911ba17d424d805b00d2206c43188d503de332401888bf118e16141348355146e13a433387790ebe18546b9840501d901a663280690042016c00488cb091200944a8800080d305fc0048021036e22fc46a88c70b0a09a402d880111ba1e9c17e827f006a21d44658025116623d423e85630c0e1ddc3bc84cd099203c201ac49b1409008600480210bea126c034803505be169c3f44035903601a400488dd004217d424d8425117e2354463858504d2016c400807f00c6244c41a800104ba05744fd87590e1a3264425820f0faa022401a407f80d2002446e80210bea126c45f88d5118e161402d88cf00fe27342748cd51b2901fe24d842512a609ac4c481830d76007c46b80c9088e112c0018cc71a1613746188ab5056a092c09d82d5037e118418f4069990200842fa8931068e0604212854e804322fc46a88c70b0a0024134805b10020dfc01088bd004a24c444b834308f6082440d8931092e007c49a402186fe231c00485290042122403480790b52284a03cc4890fde254400f8c2509ba08340cc406980120dfc46385290042122402d88010902235420688bf11ba))) (q (q (ReplayFast.packedGroup 6 0x35c11f87070d91010603080010d161d9201fc20310d500ce3f3863b1019007606f8aa91115003e007809e802b1224211807508960d3419780e2802714ac296840d067d003e6b88041007e000404b801d084a06dc0258219072a034405d81af0026174c0a2800f0cfa1d9444387750de2014c257400f8d06012c00e821915220ac40d78145008200fc0008097084a06dc1ca80f9001e015c06884270c6618bc00a8a59074612bc3a086f1133e1d14019846f0936127c21e864b0c8e0dd4297823318da15f43df82230f3900ce025801d04320e540688425036e010401f809714b20e8c257874113e6267c54880f9001e015c603862f0152015400985d3002a113c115808d045a195404186170aea05ec4af824d05b2171401940418096007410c8395084a2a4407c800f021602a405d84970a8e30bc1ea8a58803b00fc009804b165a0104051807101c21e4c1fb8043003a081c11d401d8eca00540a38207003a156c35d83ba8087004c5968041014603843c9876507ee11c4038803f002a051c04a844d0452125c24d834d008600742ad4041809602bc009403f8026012c00a8423165a011401f80dd015500fe21184890f6e00fc0208557068e0cc419780e31c1611a423284df011634e421680a508021492022c423165a004c0258081008a01d405080af814602ae10e85af08e1028e10787d4814301c43ea8557076e30ca040c04b0846122415881a705320a74318821d1b5a23e419b85088027083c009407791ca111c3dc83d90b65004e47087d500ee039424d8497091211bc02588e10faa01dc04a80ab11fe15440518013000223c405e4077809602ac14d88e111fe154410c87d50146004c0d681a7020e08ec022800107be01dc5e080af010201d422580a108de126c05e804b11e102be47084a280ef012c47080a3034e02ac14d8107008a08643ea801500ae153c10c8077010102ae05188e10faa069c038829117f9004e0d681a70026237c6858bc107f22e5c219829718b1028e02588e10146083c3ea80710541028e05580a307b216da051c04b0156302c05140ab91c2086406184488147012c10380448097012c14a80ab04320a4c3ea807111fe005408a80af0146031406e80e7016a0fac030850709c9031611480c3889a126c31640b5815e0054025829505261f54055821901ce01c408a80a30b6e0f0c60383d9089902be025829301561f54038828d025d02ae02582930faa0a545968559084a0fec20e40a9835e154a03bc21900ea02d424f8641012901d624483768097083c3ea804b055604bc29980750a9d012e02581b70002083c3ea82bb002a01dc3178219084607fc2998c2f082a174c6a881e10146015c08782eb0eca19bc3bb877513e61bc42a98a5907460f5c1ea80a9012e12ac26587bb0b8a22bc011837b049a126c6f783988153125c2a34077841e1f5400a8b2d1446153c040811900ee028c2db81a705162ff2051c793179101de2d883c9185e0f641eb844c80970054003842500262cb402582f903b20f2461783b919ed012e21280a91b7a0efc26e8d0b09860ab40d380af053e18c454f4015842a35c400a8425013e1f541318b2f051d009e00081571a4a064c2f74015842a009c17380ab04de3304506824f002a3954075803f01f206ca00ac001004e00541738215015609bc1278d71141a08645518b8700c21f5402580770146383c4bd80c3017e1122061c10709ca0f7c22580bf88de02f672381571a4a318c05f85ee8157009c1738215013e02ac47081af0f2635bc4a740ab9ae2085404f821911fa1bfa04fc0ff0001009e0138000812b086424f8416810b04340984027812a009a025c423042a1f5459680aa804f030c02581b70eca35c455f802708fa18a445e86bb09962b4c581812b010a356423c852d0e8e1d0c4cf893317ce175c6bf40859ae2012c01386bb0912254a013c02701fd01b602e84aa804f012c6b8826b101e02146b882150faa030c025862f0ab2153c37f806d0e3e147c1bc8c2f013e009c4ef83f70766104c201409f842a253c1468080810b35c410a88ff0c6a07fc07b8535013e253a025c0c31ae22dd405e8765036e085442c81950d16012c6b880ff0dfe18bc10c81ff11c203dc042860e8097065445d88b70eca2e1c285804b004a1fdc45a8d58818735c40fe80fe817b17146b88195119102161718084803b0aac1078235046209cc00e40bb95220e5408b80f9001d00e610c803901c9027e10a81d5013e0a82057c40103c219b2054c2d309e10256168894112ee03ac4784085842a076c0ef86270532027c12a4083843630b203fc5cd039901ce25983c10aa231545dd8ab1065e21545e04069841a23f202dc639116d014e1d18a58809b1a9c1fa80a90e7d012665c8463163e19ea019c0951119002624887650012278a010c4910011005637b86ab04da144c0248955080232f2006c0fd0269002629886bb161100066b880010042003402d849b0316168417640018042003402d88750066122418282ed0b4621d4019800d060a206c0108835002a231c0ae805b1002097443a803300de122400488dd10c600044ae84e10e12058c48480728067008441a8015118e016c4008897006618e440d40338042003402d80091512168c176849700a500860068021032a22ca010c00d00b62004010846f0902) (ReplayFast.packedGroup 6 0x2bbc13d80250b51003600080290046002c341800d0d76005401380610049009e00687650d060004014800b0076014c013814680770004341800d0eca002c06f86bb0052012400a838708de00ec3bb899f00a2009e0008683001a002c35d8029009200541c3846f004d00ee011800f10862cd44e0866b10b6214c427885905760d742c3803b129d0126000800b01be008c014801100c600ae024800080231d9400781b10f86004200ac765001e008c005825704f609ac01281b101be0046682802a801b1a0c00080290046017c005800f1086001c0db86a7001a09ec135801500ce07cc41f80df076a11d44418746801b1a9c011800d00ba1224008405d801e19542d48151029a086402e844b08922d3c1ef8cf280bb089c2514011800e00a4011846f0002002c05e400d8002001c01480230016003423784890179003600380290046002c007805d001a023c03489cf045e005431886330a1a01ec0088077023e1e4a034c08f000e003c0e2822505721f540de847f0111017611982370c660172014c00b001e09f46b882e90a82127c0468029003206442978237043201760e2821e8053023424f827d0a82002c174800f093a0e5c5c8823319fa113a011c0290002008c0388536804701742cf833b00ba167c0388023001601a435d8a0302be00040b488c880931d94007884300160122034c02300ba167c00c8071000218fc005806905d221fa034c00100ba01a4324848d01fd01a602e859f1ae2108c2448071000205ac329405d86da017413d835680bb2e6c0388001007e001c0db8d710846251c02e877f0aa20e9c47e405d8f8635c4000805f0996051c0af800f10860a9c02e806919861f9c63387a880d3003c42187190e2e1c1c378870315e212aa01fc00b0d7615fa011ce930b3a00fc199802313fd00fe74980010c7e00a443c8c650f2e25e4038826b01b500a66b880710052001c3b2800b1c121094007808100be068422888431ae615440348635028e29dc28687770ef61c1c3a58473009e13144fc86bb12f200fa027c3c1084a2c9c039402980e2020c014800f010211440058001009e063406d8770809f020c007808108a2002c35d84bd12f2013a041c0290aa2003c0408451041a05c43da4029801e00a4040c31d135500a602f802908f21fec0388d83119100a62288029012602046a28178810300a402f81a108a2003c0a3809d0ff601c446485bd080d01c6011801680531f6c2288179036e017c5f0873d0e1a003c42181470f862b74381823d0eca217415d80290fa5008e000826b004500b6693802d0049019610687a102762c9201ec9210a9a00f2030c00b09120e1a02fc00b1c8d015e4578b470001015605b88b6808307bc00788430f160a9c00040259ae2318c01289450d4e01043b28019001607440078843000203fc03180498c7a216445488130fee148c0c44041804a2514353800b00aa051a012c451001609ac0a3804300a9002e0078061000218fc01286830082057c42889b90016026c24b885b1012213c329825704fa09ac0a381b1120228b4384806f12121384677835502c500966b8800f108600040308765092e00944dc86b10016193c3298257032a09f40a381b1009200ac38387190eee29dc1f684e9000606dc38784f509f2174440688530f1e1fc42e782a703cd00ae0078843028e303456e8aff1c310096015805718ca00946ac40578056125c0078c6500ca00040308765092e00ac6158c650bea06dc46485c5020222da015c00119a6017c02b802b004a003c421800100c21d9403881b70c3e0a9c15f8be30efa17143698e9080e3003c015849700cb10945b184d71c7224c202bc8c9000233440158065001e000424b82570caa16a412c825f028e0c745a0402b892e000400780570c5223245a2825904be051c4da820d048a00ac0468cfd0386073c2274057800201843b280570f2e18a4007884311920a9c15f8b450b8a07bc45b830309b6379a02bc05700bf38bc000405780c2003c135814704fa210c000876500be015c30f405f801e210c1358147000201843b286a30c52319c5a2405799a22d142e28c670fee024438c40498d6225140058cff1372000411c804909c212540b1835518c6003c421863d0bc617bc6bc885880ab08e402a84950f85015670487650472125400786a3047201bc26281570c26003c42182cb00aa215c42788090902163c0ae80c1005e2594384870b0bce179437c874b030a061c27985f280ab000400788431986391a029c23910a61fc412d800f1086214c153888b012e2d2c5708a76808708e4021809f002a203402981970089014e11c809f002a2234449804d8b8a000200ac061000e003c211808700de01ac00a810509ca0f64489854f0aae33d2024c4890846112461280c700dd010e024804309d201840258489122a34a404983551ae605740bf86a7131e15b42904049808613a40bf806104722264024804b81be0002021c17f00c208e4007809f00860114024888b10a6224c352883e8093108c02285a9128e021c00a8d190a9d0116030800f13521a9c2f580490099010e04f85ab02ba05fc0078843000e06dc030823905fa1aac63c889b0fe2219c44583c504ba00bc0218d590c2617ac69a867b1bca0aec1f189170e121be44848187030a06d402f81c90acd010e09280990592)) (q (ReplayFast.packedGroup 6 0x1ddc0b289e2801b001400b835d001635c417d800104ee251c06f865508de250c3b2800d001205fc2b08013133e06ac2828d7300c6051a00bc00b1ae20bec0008277128e037c4a1865508de24b4341876500120014006802f0b1e004c007884311261e3c44585d9081a199c0cd87770ef61c943a5835b00fd003600b8013001635c417d8277000a232400687650fea000400c80f51626195200cc013000a0dfc004817f0ac216a200bc00902fe158409c4009801635c417d8277000a0dfc00480171626195400f8d1f004202340e880750032064415b807c8043004c4da4017801200343b280131192002c6b882fb000a005c0db8411000203d43fa40178ac2002400680170eca004c464800b1ae20bec00280210d0628cc23a88bc804300343b280131192002c6b882fb000a2b344b487f508de1a3c0f5400d800a004c464800b1ae20bec13b8007036e1aac63c86bd128a1fd4589800104021a6c265861c801302e42b0800b1ae20bec13b800506fe003401086ab1286010c4a28147101a011c10682dd031e17740044021801a1584009800b1ae209dc002837f003e251c2d4800b1ae215840068765003e004c17d8d8d0002005c00288bd004601e40db84cb0041008e05c8561002635c4002837f00de1314010c6071191007e0098d58802f13a43b28013001635c417d8277001e000406f8947000611f2006c00b1ae20bec13b8005001e210c228847b06ba00343b2801705760b2c0a3820d18de093c0aa809308ae267c3bb800101be004c0058d7105f636343b28005146622bc00f85870edd007e0098e5d00010036002847b001635c417d84510002037c4c08735000e06dc378800d003b002c6b882fb1c8d005e002847b08a2004c0058d7105f6005c457801d009628ca00ec6610026002c6b882fb1b19005e3308013001635c417d80051b1a268a009c00b04ee005c631800b1ae20c1469280130016293423789270b0635c417d8001060a037c13b8017000a0dfc18686b314de00740a38065028205543b7401d800a002c6b8830505f60dfc18686b314de003c11c817c8027002c13b80171ae200141bf830d0d6629bc493830505f606a40a38013003a1fdc02d88128027002c6b8800506fe0c3418282fb124e1acc53781a9028e09dc00b8012803b18f40004015803a1fd2002c0051ae10026005826d049e021450b4005801600142f7818b002a1d9400f82fb1b1a0024010802500462322012c20d18ca002c1428031093625a46a7830f19ce0da41f9812f12461f343d88c311c1d008e00585d904ee251c2c18c6f129e055405687331a5213a467c40218016062c01088c516760002004c00b031600840008e310eca003c42181470596002c0c582fb050a26d40008d8d18ca00245a285d902ba09744b240098eca003c42181470596002c0c58277128e160c17d8285136a3634632881902ba0304384870712121ddc2b4800906aa071a010c00b12e6008200fc00b0316356200ac49b0d7a002a006c4cb00d900160058005001a0bec435400d8936002c0c582770016194c35a88bc800b11440058529000a09b42f7818b006a126c3cb80b30caa00043b28583002a06dc464800d16890056005849b04da003c01a87971256083432a84110006019402c8763028204dc18789ce801b000459c87850eee1dd42e285cd0b9627cc3788799116e0d7c5a881a1001e210c26580d2800b002c0068acd0d6617d400583930b063a0c002400d802a003424d800b0316051c35e80010a52003c42187651b1a26d404e8555006d00360a38015001e210c0d0800b101600343f68789013a097400f81b717c21b1c39a873d0eca1bc438686ab1656240c11f81cb05760b240ae886f17de21c400084cb0956170c1d2401f801e210c003876500021a2401b401580162a2413f803510e6013443640138086223a008c00d00221fc2006c475001900462408866801b11e43f6400b813e35c40148023001e0034632849b0026002c13589531312007c03285a10c5e050409e816d0b6a050c4a780b1019a11b2005c023001a00a4632801300be002c007800101be004400381b71a4e132c0af81f3107e00543a0806c802b051c02f800f10861c1c4cf84c7006618ec53987ea8023002c06f8e090021004e006849b18ca00a4011800b001e210c211801f002a004c01680010eca38240158c59122603942a78d0b089638cc01387770e0e009463140278b42003c42189c1150613a42e981e31a51009631e8d68803f003463280230dfd004e014800d0936004c00ac50d151e0d9410989228027003424d8423122600e400587d50a9e112c009806b000e007c01f4013801e33ec5fe400d8052008c005800f002a0034704815f1c7e011413586ff00ca0b5c053400d802a00340148023001e00940138013008a09ac37f8065007a04dc0534013804e000402f8007036e132c00580df0046003c421803b0026254c0a3806703e61874021403b80be216c40a886f118a01543fc401388de017c265801310a6219c589889303ea2032009c05f0996002c06f803b10e61fb4427880b00262cfc020403b80be132c30e88c8804f0004003800b004609ec05f8652804b0004005801501be003400780290046017c3b2804904f60e1c53786291ab211bc42285f50ef61d2c46480f5073d00560068023128a) (ReplayFast.packedGroup 4 0x3a6800b1ae2004c004809f00021d9460b81208003005c0a3800b1ae20004007800901020034001801305f600144218661059636343358777133e00540088017028e004c0058d7105f619846c68003001e210c165866b0ef61d2c0008007036e001426589f91191004600b81470026002c6b882fb0cc23634001800f10860b2c335877b0e96000400381b700120204006800506fe222c44980110491005e04f80090aa235c40078081001a0f9a003cd7100160bec00b80131192002c0008007003207ea003c005081a35c40078009010200341bf80110026002c17d80071b1a1d940018843028e26fc3bd874b0a56131404f8d71084a00242a88635009e143200ccd71001e0024040848b001500260008009003100360008009001a00660098e30801b002c6b8848904ee251c211800f010230ac180801a800735c40058277001e13a400e800d0912108c4a38d290d7a1d9427681b702ce000a00bc01300ad00360058d7105f6012a004c013000a0dfc2b0800902fe16a400280090b1e1584009800b1ae20bec13b8943125a251c3b286830002037c00b800d15ea1402006c005002e002c6b882fb000209dc4a380df1286158432a846f125a1a0c3b280090b1e004c00780f5001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1849376 : (runProg 6 (evenMask 217) (s1849376,get4 s1849376 0) p1849376).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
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
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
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
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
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
  intro h54 h58 h59 h90 h114 h123 h125 h126
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u26 := (R u90 Z1269 90)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1849376 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4030 u126 126),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1204,(R u71 Z2004 71),Z2846⟩,⟨⟨Z417,Z4118,Z417,Z417⟩,Z1420,Z2241,(R (R Z3263 u123 123) u125 125)⟩,⟨(R u70 Z674 70),Z1608,Z2410,Z3546⟩,⟨Z957,Z1820,(R Z2646 u123 123),Z3906⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4064,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u90 Z1298 90),Z2063,Z2903⟩,⟨⟨Z501,Z4136,Z501,Z501⟩,(R Z1480 u125 125),Z2266,Z3282⟩,⟨Z739,Z1635,Z2430,Z3651⟩,⟨Z1034,Z1851,Z2690,Z3930⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4082,(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1347 u59 59),Z2156,(R u58 (R u57 Z2954 57) 58)⟩,⟨⟨Z551,(R Z4152 u114 114),Z551,Z551⟩,Z1540,(R Z2327 u125 125),Z3318⟩,⟨(R u65 Z834 65),Z1687,Z2469,Z3737⟩,⟨(R u70 Z1097 70),Z1895,(R u54 Z2758 54),Z3962⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z4099,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1393,Z2203,Z3211⟩,⟨Z618,Z1570,Z2366,Z3390⟩,⟨Z916,Z1763,Z2594,Z3830⟩,⟨(R u71 Z1156 71),(R Z1952 u118 118),Z2815,(R Z4002 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4035,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1213,Z2019,Z2853⟩,⟨⟨(R u90 Z457 90),Z4123,(R u90 Z457 90),(R u90 Z457 90)⟩,(R (R Z1450 u25 25) u61 61),Z2252,Z3267⟩,⟨Z709,Z1613,Z2414,Z3577⟩,⟨Z977,Z1826,Z2651,Z3915⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4068,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u90 Z1306 90),(R u121 Z2100 121),(R Z2909 u118 118)⟩,⟨⟨Z512,(R Z4140 u114 114),Z512,Z512⟩,Z1496,Z2278,Z3296⟩,⟨Z751,Z1639,Z2435,Z3658⟩,⟨Z1041,Z1869,(R Z2696 u114 114),(R Z3936 u126 126)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4086,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1359,(R Z2166 u122 122),Z3096⟩,⟨⟨Z575,Z4157,Z575,Z575⟩,Z1546,Z2331,Z3327⟩,⟨Z845,Z1724,Z2484,Z3761⟩,⟨(R u7 Z1120 7),(R u6 Z1909 6),(R u54 Z2766 54),Z3968⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z4104,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u90 Z1404 90),(R Z2220 u123 123),(R (R Z3233 u59 59) u61 61)⟩,⟨(R Z627 u69 69),Z1575,Z2382,Z3434⟩,⟨Z931,Z1777,(R (R Z2618 u49 49) u59 59),Z3864⟩,⟨Z1170,(R u7 Z1974 7),Z2833,Z4017⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4040,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u121 (R u90 Z1251 90) 121),Z2035,Z2858⟩,⟨⟨Z469,Z4127,Z469,Z469⟩,Z1462,Z2257,Z3273⟩,⟨(R u71 Z721 71),Z1618,Z2419,Z3593⟩,⟨Z993,Z1834,Z2659,Z3920⟩⟩,⟨⟨⟨Z188,Z4072,Z188,Z188⟩,(R (R u90 Z1318 90) u122 122),(R u121 Z2107 121),(R u121 Z2943 121)⟩,⟨⟨Z522,Z4144,Z522,Z522⟩,(R u90 Z1512 90),Z2303,Z3307⟩,⟨Z787,(R u65 Z1673 65),Z2460,Z3696⟩,⟨(R Z1051 u69 69),Z1880,Z2745,Z3946⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4091,(R u71 Z309 71),(R u71 Z309 71)⟩,(R Z1372 u123 123),Z2170,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z580,Z4161,Z580,Z580⟩,Z1561,Z2341,Z3337⟩,⟨(R u90 Z882 90),(R Z1744 u114 114),(R u121 Z2525 121),Z3784⟩,⟨(R u71 Z1142 71),(R u6 Z1920 6),(R u54 Z2771 54),(R Z3975 u126 126)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4108,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1411,Z2225,Z3245⟩,⟨(R u6 Z647 6),Z1581,Z2390,Z3463⟩,⟨Z939,Z1786,Z2624,Z3880⟩,⟨Z1184,(R u71 Z1991 71),Z2837,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4044,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u121 Z1258 121),Z2059,Z2891⟩,⟨⟨Z480,Z4131,Z480,Z480⟩,(R Z1476 u125 125),Z2262,Z3277⟩,⟨(R u71 Z729 71),Z1623,Z2424,Z3616⟩,⟨Z1003,Z1846,Z2678,(R Z3925 u114 114)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4077,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1322,Z2144,(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨Z527,(R Z4148 u114 114),Z527,Z527⟩,(R Z1531 u126 126),Z2317,(R Z3313 u126 126)⟩,⟨(R u65 Z824 65),(R u65 Z1681 65),Z2464,Z3721⟩,⟨(R u70 Z1086 70),Z1886,(R (R Z2751 u118 118) u125 125),Z3956⟩⟩,⟨⟨⟨(R u71 Z313 71),(R Z4095 u114 114),(R u71 Z313 71),(R u71 Z313 71)⟩,Z1380,(R Z2195 u59 59),(R u58 (R u54 Z3169 54) 58)⟩,⟨⟨Z599,(R Z4165 u126 126),Z599,Z599⟩,Z1565,Z2357,Z3373⟩,⟨Z902,Z1751,(R u121 Z2532 121),Z3792⟩,⟨(R u71 Z1150 71),(R u70 Z1940 70),Z2811,Z3986⟩⟩,⟨⟨⟨(R u65 Z408 65),Z4113,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u90 Z1415 90),Z2230,(R (R Z3258 u123 123) u125 125)⟩,⟨(R u70 Z667 70),Z1585,Z2398,Z3512⟩,⟨Z948,Z1796,(R Z2641 u123 123),Z3884⟩,⟨Z1194,(R u71 Z1999 71),Z2841,Z4026⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4031,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1207,Z2005,Z2847⟩,⟨⟨Z421,Z4119,Z421,Z421⟩,Z1421,Z2242,Z3264⟩,⟨(R u70 Z676 70),Z1609,Z2411,Z3572⟩,⟨Z973,Z1823,Z2647,Z3910⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4065,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u90 Z1300 90),(R u121 Z2093 121),(R Z2906 u118 118)⟩,⟨⟨Z503,Z4137,Z503,Z503⟩,Z1481,Z2268,Z3283⟩,⟨Z745,Z1636,Z2431,Z3652⟩,⟨Z1035,Z1852,Z2691,Z3932⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z4083 u114 114),(R u70 Z279 70),(R u70 Z279 70)⟩,(R (R Z1348 u25 25) u59 59),Z2158,Z3052⟩,⟨⟨Z552,Z4153,Z552,Z552⟩,Z1541,(R Z2328 u125 125),Z3319⟩,⟨(R u65 Z835 65),Z1693,Z2477,Z3758⟩,⟨(R u70 Z1100 70),(R Z1900 u69 69),(R u54 Z2762 54),Z3964⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),(R Z4100 u126 126),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1395,Z2214,Z3219⟩,⟨Z619,Z1571,Z2368,Z3405⟩,⟨Z926,Z1772,Z2613,Z3854⟩,⟨Z1158,Z1958,Z2817,(R Z4011 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4036,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1214,Z2022,Z2854⟩,⟨⟨Z460,Z4124,Z460,Z460⟩,Z1456,Z2253,Z3268⟩,⟨(R u71 Z714 71),Z1614,Z2415,Z3578⟩,⟨Z981,Z1828,Z2653,Z3916⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4069,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u90 Z1307 90),(R u121 Z2102 121),Z2910⟩,⟨⟨Z516,Z4141,Z516,Z516⟩,(R u90 Z1508 90),(R (R Z2297 u41 41) u61 61),Z3297⟩,⟨Z758,(R u1 Z1644 1),Z2456,Z3663⟩,⟨Z1043,(R Z1875 u5 5),Z2700,Z3938⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z4088 u126 126),(R u7 Z287 7),(R u7 Z287 7)⟩,Z1360,(R Z2167 u122 122),Z3097⟩,⟨⟨Z577,Z4158,Z577,Z577⟩,Z1547,Z2332,Z3328⟩,⟨Z858,Z1730,Z2485,Z3762⟩,⟨(R u7 Z1127 7),(R u6 Z1912 6),(R u54 Z2767 54),Z3970⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4105,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u90 Z1405 90),(R Z2221 u123 123),(R (R Z3234 u59 59) u61 61)⟩,⟨(R Z628 u69 69),Z1576,Z2383,Z3436⟩,⟨Z933,Z1780,(R (R Z2620 u49 49) u59 59),Z3866⟩,⟨Z1174,(R u7 Z1977 7),Z2834,Z4019⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4041 u114 114),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u121 (R u90 Z1252 90) 121),Z2040,Z2859⟩,⟨⟨Z474,Z4128,Z474,Z474⟩,Z1466,Z2258,Z3274⟩,⟨(R u71 Z723 71),Z1619,Z2420,Z3613⟩,⟨Z998,Z1837,Z2660,Z3921⟩⟩,⟨⟨⟨Z189,Z4073,Z189,Z189⟩,(R (R u90 Z1319 90) u122 122),(R u121 Z2109 121),(R u121 Z2944 121)⟩,⟨⟨Z524,(R Z4145 u126 126),Z524,Z524⟩,(R u90 Z1513 90),Z2304,Z3308⟩,⟨Z789,(R u65 Z1675 65),Z2461,Z3716⟩,⟨(R Z1053 u69 69),Z1881,(R (R Z2747 u118 118) u125 125),Z3950⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4092,(R u71 Z310 71),(R u71 Z310 71)⟩,(R Z1373 u123 123),(R (R Z2191 u41 41) u59 59),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z590,Z4162,Z590,Z590⟩,Z1562,Z2343,Z3339⟩,⟨(R Z894 u114 114),(R Z1745 u114 114),(R u121 Z2528 121),Z3787⟩,⟨(R u71 Z1144 71),(R u54 (R u6 Z1921 6) 54),Z2806,(R Z3976 u126 126)⟩⟩,⟨⟨⟨(R u65 Z402 65),Z4109,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u90 Z1412 90),Z2227,Z3246⟩,⟨(R u6 Z648 6),Z1582,Z2392,Z3467⟩,⟨Z942,Z1789,Z2626,Z3881⟩,⟨Z1187,(R u71 Z1993 71),Z2838,Z4023⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z4046 u126 126),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u121 Z1260 121),Z2060,Z2892⟩,⟨⟨Z481,Z4132,Z481,Z481⟩,(R Z1477 u125 125),Z2263,Z3278⟩,⟨(R u71 Z730 71),Z1626,Z2425,Z3618⟩,⟨Z1004,Z1847,Z2679,(R Z3926 u114 114)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4078,(R u6 Z257 6),(R u6 Z257 6)⟩,(R (R Z1344 u25 25) u59 59),Z2145,(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨Z545,(R Z4149 u114 114),Z545,Z545⟩,Z1534,(R Z2323 u125 125),(R Z3314 u126 126)⟩,⟨(R u65 Z828 65),(R u65 Z1682 65),Z2465,Z3722⟩,⟨(R u70 Z1089 70),Z1889,(R Z2752 u125 125),Z3958⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4096,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1381,(R (R Z2196 u41 41) u59 59),(R u58 (R u54 Z3175 54) 58)⟩,⟨⟨Z610,Z4166,Z610,Z610⟩,Z1566,Z2359,Z3375⟩,⟨Z905,Z1752,(R Z2537 u114 114),Z3826⟩,⟨(R u71 Z1152 71),(R u70 Z1944 70),Z2812,Z3997⟩⟩,⟨⟨⟨(R u65 Z409 65),Z4114,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u90 Z1416 90),Z2232,(R (R Z3259 u123 123) u125 125)⟩,⟨(R u70 Z668 70),Z1586,Z2399,Z3514⟩,⟨Z949,Z1797,(R Z2642 u123 123),Z3885⟩,⟨Z1196,(R u71 Z2000 71),Z2843,Z4027⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4033,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1210,Z2011,Z2849⟩,⟨⟨(R Z447 u26 26),(R Z4121 u126 126),(R Z447 u26 26),(R Z447 u26 26)⟩,Z1426,Z2250,Z3265⟩,⟨(R u70 Z677 70),Z1610,Z2412,Z3574⟩,⟨Z975,Z1824,Z2648,Z3912⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4066,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u90 Z1301 90),(R u121 Z2096 121),(R Z2907 u118 118)⟩,⟨⟨Z507,(R Z4138 u126 126),Z507,Z507⟩,Z1483,Z2269,Z3284⟩,⟨Z746,Z1637,Z2432,Z3654⟩,⟨Z1037,Z1860,Z2692,Z3934⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4084,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1354,Z2161,(R Z3077 u59 59)⟩,⟨⟨Z553,Z4154,Z553,Z553⟩,Z1543,Z2329,Z3320⟩,⟨(R u65 Z837 65),Z1696,Z2482,Z3759⟩,⟨(R Z1105 u118 118),(R Z1901 u69 69),(R u54 Z2764 54),(R Z3965 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z4101,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u90 Z1402 90),(R Z2217 u123 123),Z3221⟩,⟨Z622,Z1572,(R Z2379 u126 126),Z3415⟩,⟨Z928,Z1774,(R (R Z2615 u49 49) u59 59),Z3858⟩,⟨Z1163,(R u7 Z1962 7),Z2823,(R Z4012 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4038,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u121 (R u90 Z1246 90) 121),Z2028,Z2855⟩,⟨⟨(R u90 Z463 90),(R Z4125 u114 114),(R u90 Z463 90),(R u90 Z463 90)⟩,Z1457,Z2254,Z3271⟩,⟨(R u71 Z717 71),Z1615,Z2416,Z3579⟩,⟨Z982,Z1831,Z2654,Z3918⟩⟩,⟨⟨⟨Z141,(R Z4070 u114 114),Z141,Z141⟩,(R u90 Z1312 90),(R u121 Z2104 121),(R Z2911 u118 118)⟩,⟨⟨Z519,Z4142,Z519,Z519⟩,Z1509,(R (R Z2299 u41 41) u61 61),Z3298⟩,⟨Z768,(R u1 Z1647 1),Z2458,Z3670⟩,⟨Z1045,(R Z1876 u5 5),Z2738,Z3943⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4089,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R Z1370 u123 123),(R Z2168 u122 122),Z3098⟩,⟨⟨Z578,Z4159,Z578,Z578⟩,Z1549,Z2333,Z3333⟩,⟨(R u90 Z873 90),(R Z1742 u114 114),Z2486,Z3763⟩,⟨(R u7 Z1129 7),(R u6 Z1914 6),(R u54 Z2768 54),Z3972⟩⟩,⟨⟨⟨(R (R Z391 u25 25) u41 41),(R Z4106 u114 114),(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,Z1408,(R Z2222 u123 123),(R Z3236 u59 59)⟩,⟨(R Z631 u69 69),Z1578,Z2385,Z3437⟩,⟨Z935,Z1783,Z2621,Z3868⟩,⟨Z1176,(R u7 Z1978 7),Z2835,Z4020⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4042,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u121 Z1255 121),Z2042,Z2884⟩,⟨⟨Z477,Z4129,Z477,Z477⟩,Z1468,Z2259,Z3275⟩,⟨(R u71 Z726 71),Z1620,Z2421,Z3614⟩,⟨Z1001,Z1839,Z2663,Z3922⟩⟩,⟨⟨⟨Z190,(R Z4075 u126 126),Z190,Z190⟩,(R (R u90 Z1320 90) u122 122),Z2112,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z525,Z4146,Z525,Z525⟩,(R u90 Z1518 90),Z2306,Z3309⟩,⟨Z791,(R u65 Z1676 65),Z2462,Z3718⟩,⟨(R u6 Z1069 6),Z1883,(R (R Z2748 u118 118) u125 125),Z3952⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4093,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1374 u123 123),(R (R Z2193 u41 41) u59 59),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z593,(R Z4163 u126 126),Z593,Z593⟩,Z1563,Z2345,Z3341⟩,⟨Z898,Z1746,(R u121 Z2529 121),Z3789⟩,⟨(R u71 Z1146 71),(R u70 Z1935 70),Z2807,Z3978⟩⟩,⟨⟨⟨(R u65 Z403 65),(R Z4111 u126 126),(R u65 Z403 65),(R u65 Z403 65)⟩,(R u90 Z1413 90),Z2228,Z3247⟩,⟨(R u70 Z661 70),Z1583,Z2394,Z3508⟩,⟨Z945,Z1794,Z2627,Z3882⟩,⟨Z1190,(R u71 Z1994 71),Z2839,Z4024⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4047,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u121 Z1261 121),Z2061,Z2894⟩,⟨⟨Z484,(R Z4133 u114 114),Z484,Z484⟩,(R Z1478 u125 125),Z2264,Z3279⟩,⟨(R u71 Z732 71),Z1629,Z2427,Z3619⟩,⟨Z1013,Z1849,Z2681,Z3928⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4079,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R (R Z1345 u25 25) u59 59),Z2147,(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨Z549,(R Z4150 u114 114),Z549,Z549⟩,Z1535,(R Z2325 u125 125),(R Z3316 u126 126)⟩,⟨(R u65 Z830 65),(R u65 Z1684 65),Z2466,Z3724⟩,⟨(R u70 Z1091 70),Z1890,(R u54 Z2754 54),Z3960⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4097,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1383,Z2200,(R u58 (R u54 Z3176 54) 58)⟩,⟨⟨Z612,(R Z4167 u126 126),Z612,Z612⟩,Z1567,Z2360,Z3382⟩,⟨Z907,Z1754,(R u58 (R u54 Z2559 54) 58),Z3828⟩,⟨(R u71 Z1153 71),(R u70 Z1946 70),Z2813,Z4000⟩⟩,⟨⟨⟨(R u65 Z411 65),Z4115,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u90 Z1417 90),Z2233,(R (R Z3260 u123 123) u125 125)⟩,⟨(R u70 Z670 70),Z1587,Z2401,Z3515⟩,⟨Z950,Z1798,(R Z2644 u123 123),Z3886⟩,⟨Z1198,(R u71 Z2002 71),Z2844,Z4028⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4034,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1212,Z2016,Z2850⟩,⟨⟨Z451,Z4122,Z451,Z451⟩,Z1428,Z2251,Z3266⟩,⟨(R u70 Z679 70),Z1612,Z2413,Z3575⟩,⟨Z976,Z1825,Z2650,Z3914⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4067,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u90 Z1303 90),(R u121 Z2098 121),(R Z2908 u118 118)⟩,⟨⟨Z510,Z4139,Z510,Z510⟩,Z1485,Z2276,Z3295⟩,⟨Z749,Z1638,Z2433,Z3656⟩,⟨Z1039,Z1866,Z2693,(R Z3935 u126 126)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4085,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1356,(R Z2164 u122 122),Z3095⟩,⟨⟨Z556,(R Z4156 u126 126),Z556,Z556⟩,Z1544,Z2330,Z3321⟩,⟨Z840,Z1721,Z2483,Z3760⟩,⟨(R u7 Z1116 7),Z1905,(R u54 Z2765 54),(R Z3966 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z4103,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u90 Z1403 90),(R Z2219 u123 123),(R (R Z3232 u59 59) u61 61)⟩,⟨Z625,Z1573,(R Z2381 u126 126),Z3432⟩,⟨Z929,Z1775,(R (R Z2616 u49 49) u59 59),Z3861⟩,⟨Z1168,(R u7 Z1971 7),Z2824,Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4039,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u121 (R u90 Z1249 90) 121),Z2033,Z2857⟩,⟨⟨(R u90 Z466 90),Z4126,(R u90 Z466 90),(R u90 Z466 90)⟩,Z1459,Z2255,Z3272⟩,⟨(R u71 Z720 71),Z1617,Z2418,Z3591⟩,⟨Z984,Z1833,Z2657,Z3919⟩⟩,⟨⟨⟨Z161,Z4071,Z161,Z161⟩,(R (R u90 Z1317 90) u122 122),(R u121 Z2106 121),(R u121 Z2942 121)⟩,⟨⟨Z521,Z4143,Z521,Z521⟩,Z1510,(R (R Z2302 u41 41) u61 61),Z3299⟩,⟨Z786,(R u65 Z1670 65),Z2459,Z3689⟩,⟨Z1048,Z1879,Z2739,Z3944⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4090,(R u71 Z308 71),(R u71 Z308 71)⟩,(R Z1371 u123 123),(R Z2169 u122 122),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z579,(R Z4160 u126 126),Z579,Z579⟩,Z1552,Z2335,Z3335⟩,⟨(R u90 Z876 90),(R Z1743 u114 114),Z2487,Z3764⟩,⟨(R u71 Z1139 71),(R u6 Z1918 6),(R u54 Z2770 54),Z3974⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4107,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1410,Z2223,(R (R Z3237 u59 59) u61 61)⟩,⟨(R u6 Z635 6),Z1579,Z2388,Z3439⟩,⟨Z937,Z1784,Z2623,Z3875⟩,⟨Z1181,(R u71 Z1988 71),Z2836,Z4021⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4043,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u121 Z1257 121),Z2043,Z2890⟩,⟨⟨Z478,(R Z4130 u126 126),Z478,Z478⟩,Z1471,Z2261,Z3276⟩,⟨(R u71 Z727 71),Z1622,Z2422,Z3615⟩,⟨Z1002,Z1841,Z2666,Z3924⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4076,(R u6 Z255 6),(R u6 Z255 6)⟩,(R (R u90 Z1321 90) u122 122),Z2117,(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨Z526,(R Z4147 u114 114),Z526,Z526⟩,(R u90 Z1519 90),Z2311,Z3310⟩,⟨(R u65 Z821 65),(R u65 Z1679 65),Z2463,Z3719⟩,⟨(R u54 (R u6 Z1073 6) 54),Z1884,(R (R Z2750 u118 118) u125 125),Z3954⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4094,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1375,(R (R Z2194 u41 41) u59 59),(R Z3104 u122 122)⟩,⟨⟨Z596,Z4164,Z596,Z596⟩,Z1564,Z2356,Z3372⟩,⟨Z900,Z1748,(R u121 Z2531 121),Z3791⟩,⟨(R u71 Z1148 71),(R u70 Z1938 70),Z2808,Z3980⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4112,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u90 Z1414 90),Z2229,Z3257⟩,⟨(R u70 Z664 70),Z1584,Z2396,Z3510⟩,⟨Z947,Z1795,Z2633,Z3883⟩,⟨Z1191,(R u71 Z1997 71),Z2840,(R Z4025 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4063,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u90 Z1296 90),Z2062,Z2902⟩,⟨⟨Z490,Z4135,Z490,Z490⟩,(R Z1479 u125 125),Z2265,Z3280⟩,⟨Z735,Z1634,Z2429,Z3620⟩,⟨Z1022,Z1850,Z2682,Z3929⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4080,(R u70 Z277 70),(R u70 Z277 70)⟩,(R (R Z1346 u25 25) u59 59),Z2154,(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨Z550,(R (R Z4151 u114 114) u126 126),Z550,Z550⟩,Z1538,(R Z2326 u125 125),Z3317⟩,⟨(R u65 Z832 65),(R u65 Z1685 65),Z2467,Z3735⟩,⟨(R u70 Z1095 70),Z1892,(R u54 Z2755 54),Z3961⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4098,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1392,Z2201,(R u54 Z3178 54)⟩,⟨Z616,Z1569,Z2362,Z3384⟩,⟨Z913,Z1760,(R u54 Z2560 54),Z3829⟩,⟨(R u71 Z1155 71),(R u70 Z1949 70),Z2814,(R Z4001 u114 114)⟩⟩,⟨⟨⟨(R u65 Z412 65),(R Z4116 u114 114),(R u65 Z412 65),(R u65 Z412 65)⟩,Z1419,Z2236,(R Z3262 u123 123)⟩,⟨(R u70 Z673 70),Z1595,Z2409,Z3545⟩,⟨Z951,Z1799,(R Z2645 u123 123),Z3904⟩,⟨Z1202,(R u71 Z2003 71),Z2845,Z4029⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1849376 ok1849376)
