import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s1831831 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3162443) (lf 286739) (lf 286739)) (lf 129205167038635) (lf 963883583378350274) (lf 62129453998121)) (node (node (lf 118208171548823) (lf 3391869) (lf 118208171548823) (lf 118208171548823)) (lf 1080969475564880044) (lf 6375989319) (lf 9298240007368016167116)) (node (node (lf 6375612447) (lf 105565599039546) (lf 6375612447) (lf 6375612447)) (lf 11585104751532957843482) (lf 52233044189211) (lf 8389615675)) (node (lf 125905692565667) (lf 864796144299327646) (lf 12986944728738600517664) (lf 3277077))) (node (node (node (lf 630813) (lf 3277149) (lf 630813) (lf 630813)) (lf 7315365933) (lf 119310502109321) (lf 16175145161)) (node (node (lf 119307817394325) (lf 102264782405656) (lf 119307817394325) (lf 119307817394325)) (lf 11363716799950966136852) (lf 53331750395977) (lf 7449960527)) (node (node (lf 14966579351) (lf 125357211287616) (lf 14966579351) (lf 14966579351)) (lf 68723570860085) (lf 1810525) (lf 16980484285)) (node (lf 56628003266595) (lf 12953559217) (lf 7181492323) (lf 3309863))) (node (node (node (lf 5570207763) (lf 3359079) (lf 5570207763) (lf 5570207763)) (lf 7449468971) (lf 129207314784459) (lf 129758144315562)) (node (node (lf 120409073885339) (lf 1376296) (lf 120409073885339) (lf 120409073885339)) (lf 12819292311) (lf 6107586579) (lf 1974385)) (node (node (lf 106113677893785) (lf 1884262) (lf 106113677893785) (lf 106113677893785)) (lf 103916399665309) (lf 1135030266232520860) (lf 138554573062336)) (node (lf 26940786663461) (lf 55530505183301) (lf 130307497435301) (lf 3424565))) (node (node (node (lf 85772108734610) (lf 3441009) (lf 85772108734610) (lf 85772108734610)) (lf 35737416622121) (lf 13758980293) (lf 68726792429645)) (node (node (lf 4093878293) (lf 126455917625396) (lf 4093878293) (lf 4093878293)) (lf 101717107875993) (lf 53332287348809) (lf 1007715)) (node (node (lf 1351843) (lf 125359358771296) (lf 1351843) (lf 1351843)) (lf 35738356211759) (lf 123710025195727) (lf 3211529)) (node (lf 6789194545579406164104) (lf 47834057990211) (lf 131407143297191) (lf 3408193)))) (node (node (node (node (lf 1597587) (lf 3342673) (lf 1597587) (lf 1597587)) (lf 837765199746654370) (lf 44535120453701) (lf 15638257893)) (node (node (lf 963857191877664914) (lf 3506557) (lf 963857191877664914) (lf 963857191877664914)) (lf 1532085) (lf 14966989007) (lf 9298240007367613317292)) (node (node (lf 4228112407) (lf 119859250413626) (lf 4228112407) (lf 4228112407)) (lf 12819325099) (lf 104576584825608357357961242) (lf 8255266907)) (node (lf 125906229469349) (lf 1581121) (lf 15101321437) (lf 3490073))) (node (node (node (lf 1679533) (lf 3408225) (lf 1679533) (lf 1679533)) (lf 15906218155) (lf 8560262142083443769480) (lf 1925227)) (node (node (lf 7969822186296669536392) (lf 117657945423896) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12685058213) (lf 12396644407632502292552) (lf 110620845065368920025317422)) (node (node (lf 53328528793625) (lf 138551351017536) (lf 53328528793625) (lf 53328528793625)) (lf 35738221977629) (lf 68725718605901) (lf 210014909087838)) (node (lf 127004935774371) (lf 1597507) (lf 106993846205060452603936802) (lf 3506473))) (node (node (node (lf 10134659219) (lf 3506535) (lf 10134659219) (lf 10134659219)) (lf 11879702699) (lf 129207314768067) (lf 68727060930667)) (node (node (lf 837756402579759250) (lf 126455112319016) (lf 837756402579759250) (lf 837756402579759250)) (lf 31339772813353) (lf 12617996333166656897046) (lf 62129454063665)) (node (node (lf 1008894837821505688) (lf 119861129461846) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 106115557138589) (lf 6510338139) (lf 3219847)) (node (lf 89464347826474012186542088) (lf 125907840311491) (lf 129757741613220) (lf 3408183))) (node (node (node (lf 47830433718291) (lf 3539313) (lf 47830433718291) (lf 47830433718291)) (lf 62125695672361) (lf 14832771277) (lf 132507057873125)) (node (node (lf 10537361557) (lf 102266795671606) (lf 10537361557) (lf 10537361557)) (lf 12953526453) (lf 1549287205854838808) (lf 8389566565)) (node (node (lf 1351717) (lf 138553498501216) (lf 1351717) (lf 1351717)) (lf 4362592287) (lf 122610245099727) (lf 3260685)) (node (lf 8560118009301034123400) (lf 12027736546106405347394) (lf 1071984270166769830) (lf 3522881)))) (node (node (node (node (lf 40134926082057) (lf 3424599) (lf 40134926082057) (lf 40134926082057)) (lf 3288703019) (lf 114912455614661) (lf 132506789404841)) (node (node (lf 18143619768341) (lf 3408255) (lf 18143619768341) (lf 18143619768341)) (lf 1499299) (lf 16040714443) (lf 7584211047)) (node (node (lf 10805829787) (lf 128655343566906) (lf 10805829787) (lf 10805829787)) (lf 855787295844155546) (lf 122610379350171) (lf 68727329366109)) (node (lf 1026919682362613922) (lf 11806208975238779568160) (lf 123709890961569) (lf 3277083))) (node (node (node (lf 148439304618014) (lf 3514795) (lf 148439304618014) (lf 148439304618014)) (lf 15906218149) (lf 58829979623499) (lf 109412288176132714901618730)) (node (node (lf 50031738724379) (lf 128653061865496) (lf 50031738724379) (lf 50031738724379)) (lf 846777897163456660) (lf 1080978823360118984) (lf 132507192058063)) (node (node (lf 53330676293661) (lf 126457259802696) (lf 53330676293661) (lf 53330676293661)) (lf 68723570810925) (lf 12839366271999406604316) (lf 210014103650366)) (node (lf 100617059360931) (lf 5570617411) (lf 107598678076773038304280612) (lf 3260715))) (node (node (node (lf 1237139) (lf 3391851) (lf 1237139) (lf 1237139)) (lf 11745452199) (lf 5436448843) (lf 59930565189677)) (node (node (lf 1286173) (lf 100067638165556) (lf 1286173) (lf 1286173)) (lf 31339772715033) (lf 122610110881991) (lf 13577312605488242360368)) (node (node (lf 2885984291) (lf 128657222615126) (lf 2885984291) (lf 2885984291)) (lf 9298023808194401697964) (lf 6510338127) (lf 3326211)) (node (lf 101716168335525) (lf 125357748953282) (lf 61029808365607) (lf 3522871))) (node (node (node (lf 30238650327059) (lf 3473779) (lf 30238650327059) (lf 30238650327059)) (lf 11216124826914795126824) (lf 15906611405) (lf 130307900350669)) (node (node (lf 14832378013) (lf 117659958689846) (lf 14832378013) (lf 14832378013)) (lf 12953526425) (lf 14564384969) (lf 1908953)) (node (node (lf 55528894308389) (lf 138553766936676) (lf 55528894308389) (lf 55528894308389)) (lf 4228309039) (lf 1008928926708908190) (lf 3211535)) (node (lf 58827831877675) (lf 127007083520195) (lf 57731273498697) (lf 3227973)))) (node (node (node (node (lf 11275534473) (lf 3277145) (lf 11275534473) (lf 11275534473)) (lf 4094042157) (lf 119310502125705) (lf 16175145189)) (node (node (lf 84628054252200188107210760) (lf 3539327) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 837769598329962642) (lf 8781650092566125297862) (lf 7584210991)) (node (node (lf 10671579287) (lf 1572928) (lf 10671579287) (lf 10671579287)) (lf 35738222026781) (lf 122060556427418) (lf 14020088513050675347516)) (node (lf 56627600613411) (lf 12953575613) (lf 6913040483) (lf 3178789))) (node (node (node (lf 13825851550) (lf 3391845) (lf 13825851550) (lf 13825851550)) (lf 3288719399) (lf 12175328513094859710530) (lf 131407411765419)) (node (node (lf 10404368998033204142098) (lf 100066832859176) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1396146674501730326) (lf 6107619411) (lf 1080995317913796814)) (node (node (lf 106113677910173) (lf 1753174) (lf 106113677910173) (lf 106113677910173)) (lf 106115557187757) (lf 123709890977949) (lf 2072769)) (node (lf 1035923583082487970) (lf 13624713411) (lf 107598678076773038304034852) (lf 3244337))) (node (node (node (lf 1243008891927830546) (lf 3285391) (lf 1243008891927830546) (lf 1243008891927830546)) (lf 16040452263) (lf 6241787981) (lf 62129722662989)) (node (node (lf 6241361947) (lf 1474612) (lf 6241361947) (lf 6241361947)) (lf 35737953443865) (lf 122060287959190) (lf 8892402629997261095088)) (node (node (lf 6644129827) (lf 125358956118106) (lf 6644129827) (lf 6644129827)) (lf 35738356244535) (lf 6376087583) (lf 3514795)) (node (lf 101716168335497) (lf 56629748359235) (lf 13208337187768711561254) (lf 3522875))) (node (node (node (lf 10256777031044749778962) (lf 3449251) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 132503030849705) (lf 6376005711) (lf 132507057823949)) (node (node (lf 1302559) (lf 126456051843126) (lf 1302559) (lf 1302559)) (lf 34638710399019) (lf 14564270233) (lf 15571026104)) (node (node (lf 10773348927599370608674) (lf 131957099724906) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 106115691405471) (lf 53332690051153) (lf 3326223)) (node (lf 10994736874783114616866) (lf 118211393151171) (lf 57731273269289) (lf 3342663))))) (node (node (node (node (node (lf 548883) (lf 3195211) (lf 548883) (lf 548883)) (lf 129204361715875) (lf 1035941177416278210) (lf 13282128667113555558440)) (node (node (lf 118209782161559) (lf 3416479) (lf 118209782161559) (lf 118209782161559)) (lf 1080969475564880040) (lf 7449731143) (lf 9298240007368016167084)) (node (node (lf 2080595991) (lf 109963645616186) (lf 2080595991) (lf 2080595991)) (lf 12819341499) (lf 51133398278171) (lf 1007723)) (node (lf 125906229436579) (lf 864796144299262110) (lf 12986944728738600452128) (lf 3227927))) (node (node (node (lf 147339658756124) (lf 3342685) (lf 147339658756124) (lf 147339658756124)) (lf 11879686315) (lf 8560262142083443769540) (lf 16175145129)) (node (node (lf 119307280490633) (lf 105563317338136) (lf 119307280490633) (lf 119307280490633)) (lf 11363716797751741415444) (lf 62127843418185) (lf 7449960495)) (node (node (lf 14966841503) (lf 126456722931776) (lf 14966841503) (lf 14966841503)) (lf 68723570860077) (lf 53332555817037) (lf 16980353213)) (node (lf 56628540137507) (lf 12953526449) (lf 6913024067) (lf 3408169))) (node (node (node (lf 1812127763) (lf 3408231) (lf 1812127763) (lf 1812127763)) (lf 4228243495) (lf 120410416439491) (lf 130857655943338)) (node (node (lf 120407194820755) (lf 117659019165736) (lf 120407194820755) (lf 120407194820755)) (lf 855785096552431766) (lf 12470404365078690807826) (lf 62129856946281)) (node (node (lf 123705863938201) (lf 1917034) (lf 123705863938201) (lf 123705863938201)) (lf 139100906021037) (lf 1135030266232406172) (lf 3162371)) (node (lf 31339370061863) (lf 1459208065542299714) (lf 129757943210180) (lf 3473717))) (node (node (node (lf 98966248267922) (lf 3457393) (lf 98966248267922) (lf 98966248267922)) (lf 62125695688745) (lf 14832738507) (lf 68726792429613)) (node (node (lf 6241361941) (lf 128654940913716) (lf 6241361941) (lf 6241361941)) (lf 12416639145) (lf 53332287348761) (lf 1007699)) (node (node (lf 11476983971) (lf 126458870415456) (lf 11476983971) (lf 11476983971)) (lf 35738356211743) (lf 123710025195679) (lf 3178765)) (node (lf 8560118009301034123428) (lf 56630687883331) (lf 130857454854342) (lf 3440961)))) (node (node (node (node (lf 1597603) (lf 3342675) (lf 1597603) (lf 1597603)) (lf 1053937981860438178) (lf 99135754527527676485877828) (lf 128108608659657)) (node (node (lf 963870386017198226) (lf 3539325) (lf 963870386017198226) (lf 963870386017198226)) (lf 1482915) (lf 16040730831) (lf 1957999)) (node (node (lf 6375596055) (lf 123157785346106) (lf 6375596055) (lf 6375596055)) (lf 12819325083) (lf 104576584825608357357895706) (lf 8255266875)) (node (lf 125906229502117) (lf 35738356260913) (lf 15101321433) (lf 3162395))) (node (node (node (lf 13691617436) (lf 3440993) (lf 13691617436) (lf 13691617436)) (lf 11879686309) (lf 8560262142083443753096) (lf 59930565173291)) (node (node (lf 7969822190145161576584) (lf 123155503644696) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12685058197) (lf 12396716465226540220488) (lf 132507192090855)) (node (node (lf 53330676293663) (lf 1638472) (lf 53330676293663) (lf 53330676293663)) (lf 68723839311925) (lf 68725718605853) (lf 210014909087806)) (node (lf 100617059377319) (lf 4765294659) (lf 1876069) (lf 3522857))) (node (node (node (lf 10403094675) (lf 3539303) (lf 10403094675) (lf 10403094675)) (lf 11879702695) (lf 981897982156300482) (lf 62129722712141)) (node (node (lf 981871590655615122) (lf 128654135607336) (lf 981871590655615122) (lf 981871590655615122)) (lf 31339772813337) (lf 12617969311018801217558) (lf 13577312605488510992464)) (node (node (lf 1008911880453079196) (lf 123159664394326) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 139100905971885) (lf 53332690034719) (lf 3227907)) (node (lf 89464347826477860678582280) (lf 125907840344261) (lf 1062977070777794724) (lf 3424567))) (node (node (node (lf 30238650343447) (lf 3359091) (lf 30238650343447) (lf 30238650343447)) (lf 62126769446957) (lf 15906513101) (lf 132507057873101)) (node (node (lf 12684861595) (lf 105565330604086) (lf 12684861595) (lf 12684861595)) (lf 12416622761) (lf 123709622509769) (lf 8389566517)) (node (node (lf 29139809902627) (lf 126459138850916) (lf 29139809902627) (lf 29139809902627)) (lf 4228341815) (lf 122610245099679) (lf 3293453)) (node (lf 8560118009301034107016) (lf 12027736550504854511682) (lf 130857387475110) (lf 3547567)))) (node (node (node (node (lf 145138219417609) (lf 3473751) (lf 145138219417609) (lf 145138219417609)) (lf 3020251173) (lf 119310502125765) (lf 15638257865)) (node (node (lf 31338296188951) (lf 3441023) (lf 31338296188951) (lf 31338296188951)) (lf 1499283) (lf 14966972615) (lf 62129856897103)) (node (node (lf 10805829783) (lf 131953878499386) (lf 10805829783) (lf 10805829783)) (lf 1548349) (lf 121510733373595) (lf 68727329366077)) (node (lf 1026919682631049378) (lf 11806208975238779502624) (lf 123709890896033) (lf 3522847))) (node (node (node (lf 1433759) (lf 3539297) (lf 1433759) (lf 1433759)) (lf 15906349229) (lf 58829979639883) (lf 131407546245323)) (node (node (lf 50031738740763) (lf 131951596797976) (lf 50031738740763) (lf 50031738740763)) (lf 1499191) (lf 1080987069898670284) (lf 132507192058031)) (node (node (lf 53330676293657) (lf 128656283091016) (lf 53330676293657) (lf 53330676293657)) (lf 68723570810909) (lf 12839492372788972978204) (lf 1720442135247568958)) (node (lf 127005338427555) (lf 6644359235) (lf 107598382910851810972958756) (lf 3309867))) (node (node (node (lf 1269907) (lf 3441003) (lf 1269907) (lf 1269907)) (lf 12819226795) (lf 5167996997) (lf 68726792478797)) (node (node (lf 2214830107) (lf 102266661453876) (lf 2214830107) (lf 2214830107)) (lf 35737953542185) (lf 122610110881943) (lf 13577312604388730732592)) (node (node (lf 6644080675) (lf 131955757547606) (lf 6644080675) (lf 6644080675)) (lf 9298023808194401697948) (lf 6510338079) (lf 3350935)) (node (lf 92919941079177) (lf 125358017388738) (lf 61029808136231) (lf 3359035))) (node (node (node (lf 47830836371475) (lf 3506547) (lf 47830836371475) (lf 47830836371475)) (lf 11216124835161333678124) (lf 8707854109071898132676) (lf 130307900350637)) (node (node (lf 14832345237) (lf 119858981978166) (lf 14832345237) (lf 14832345237)) (lf 12416524441) (lf 14564384921) (lf 1908921)) (node (node (lf 55528894341157) (lf 128658296356966) (lf 55528894341157) (lf 55528894341157)) (lf 4228309023) (lf 1008928926440472734) (lf 3244303)) (node (lf 58827831894059) (lf 118211393167559) (lf 57731273498665) (lf 3293509)))) (node (node (node (node (lf 13423018121) (lf 3359067) (lf 13423018121) (lf 13423018121)) (lf 7315267629) (lf 128106595147913) (lf 15638241481)) (node (node (lf 84628054252200188107194376) (lf 92369177608216) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 1482805) (lf 1712209) (lf 7449960551)) (node (node (lf 12819095707) (lf 117660629778496) (lf 12819095707) (lf 12819095707)) (lf 68723839311931) (lf 999920078253801626) (lf 14020088513050675216444)) (node (lf 30239724216359) (lf 12953575609) (lf 7181475939) (lf 3309861))) (node (node (node (lf 1204243) (lf 3424613) (lf 1204243) (lf 1204243)) (lf 4228259887) (lf 113813212455107) (lf 130857723322570)) (node (node (lf 102815008792731) (lf 102265856147496) (lf 102815008792731) (lf 102815008792731)) (lf 11437260579666835849238) (lf 5839151171) (lf 1080995317913796782)) (node (node (lf 123705863954589) (lf 1785946) (lf 123705863954589) (lf 123705863954589)) (lf 106115557187741) (lf 139103053766861) (lf 1974497)) (node (lf 1035927981128999074) (lf 13624729795) (lf 130307766132933) (lf 3309873))) (node (node (node (lf 86321931657363) (lf 3309935) (lf 86321931657363) (lf 86321931657363)) (lf 16040583343) (lf 6241755205) (lf 62129722662957)) (node (node (lf 2214830101) (lf 117659824472116) (lf 2214830101) (lf 2214830101)) (lf 12416639157) (lf 118761685827734) (lf 1007733)) (node (node (lf 10699552938607316860963) (lf 126458467762266) (lf 10699552938607316860963) (lf 10699552938607316860963)) (lf 35738356244527) (lf 6376054863) (lf 3547567)) (node (lf 97318121808009) (lf 47834058006599) (lf 13208364209916567142438) (lf 3178813))) (node (node (node (lf 10256777044239291965458) (lf 3187075) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 106114751766697) (lf 7449747535) (lf 132507057823917)) (node (node (lf 2214846491) (lf 128655075131446) (lf 2214846491) (lf 2214846491)) (lf 11585104751533025091626) (lf 1008925627905540248) (lf 1024123)) (node (node (lf 95119098552483) (lf 138554169589866) (lf 95119098552483) (lf 95119098552483)) (lf 106115691372719) (lf 53332555800657) (lf 3424531)) (node (lf 10994736881380318609451) (lf 127007486173379) (lf 62129454227529) (lf 3375433))))) (node (node (node (node (node (lf 141841429446674) (lf 3342667) (lf 141841429446674) (lf 141841429446674)) (lf 129205167055019) (lf 1035945575865442498) (lf 13282160193960214593576)) (node (node (lf 118209782145171) (lf 3441021) (lf 118209782145171) (lf 118209782145171)) (lf 1080969475564863656) (lf 7449862223) (lf 8855504637150434525356)) (node (node (lf 4228112411) (lf 1523770) (lf 4228112411) (lf 4228112411)) (lf 12685107371) (lf 51133398212635) (lf 1007707)) (node (lf 99517413531813) (lf 864796144030826654) (lf 12986944728738332016672) (lf 3375385))) (node (node (node (lf 1417373) (lf 3318163) (lf 1417373) (lf 1417373)) (lf 11611234469) (lf 8560226109437932765320) (lf 15638012073)) (node (node (lf 6789122479188201341064) (lf 109961363914776) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 11363716799950764670996) (lf 62128917192781) (lf 7449927759)) (node (node (lf 8191210140627843104918) (lf 128655746220096) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723570860061) (lf 68725987057755) (lf 139104060407996)) (node (lf 56628540203047) (lf 12953460897) (lf 6913024035) (lf 3424553))) (node (node (node (lf 5570256915) (lf 3424615) (lf 5570256915) (lf 5570256915)) (lf 7449468967) (lf 129206509461699) (lf 1941613)) (node (node (lf 120409073901723) (lf 123156577386536) (lf 120409073901723) (lf 120409073901723)) (lf 1515577) (lf 1761367) (lf 62129856946257)) (node (node (lf 123708011454617) (lf 1966192) (lf 123708011454617) (lf 123708011454617)) (lf 139100906021021) (lf 1826911) (lf 3187075)) (node (lf 57727649128487) (lf 1459221259950268482) (lf 129757943210148) (lf 3522869))) (node (node (node (lf 98966516703378) (lf 3482023) (lf 98966516703378) (lf 98966516703378)) (lf 62126769446959) (lf 15906480331) (lf 110016382146554406048989228)) (node (node (lf 6241624093) (lf 131953475846196) (lf 6241624093) (lf 6241624093)) (lf 12416639129) (lf 48934106505241) (lf 811091)) (node (node (lf 1368227) (lf 128657893703776) (lf 1368227) (lf 1368227)) (lf 4362592311) (lf 123710025162959) (lf 3195149)) (node (lf 8560081976655523119240) (lf 56630687948871) (lf 130857454854310) (lf 3473729)))) (node (node (node (node (lf 13020446866) (lf 3359063) (lf 13020446866) (lf 13020446866)) (lf 1053944578930204834) (lf 99135754527527676485877768) (lf 128108608659625)) (node (node (lf 963870386419851410) (lf 3359103) (lf 963870386419851410) (lf 963870386419851410)) (lf 1482899) (lf 13893198023) (lf 62129856929895)) (node (node (lf 6375858207) (lf 125356808634426) (lf 6375858207) (lf 6375858207)) (lf 105015911211163) (lf 104576584825607806998102042) (lf 8255135803)) (node (lf 810742502202319010) (lf 35738222010401) (lf 15101321377) (lf 3195163))) (node (node (node (lf 385055) (lf 3473761) (lf 385055) (lf 385055)) (lf 15906250925) (lf 1663051) (lf 109412288176133265261609034)) (node (node (lf 7969822190145161560200) (lf 125354526933016) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12148056213) (lf 123709085573321) (lf 132507192090831)) (node (node (lf 35736342732825) (lf 117661166649416) (lf 35736342732825) (lf 35736342732825)) (lf 68723839311917) (lf 68725987057741) (lf 210014908956734)) (node (lf 127005338443943) (lf 5033730115) (lf 59930162274341) (lf 3162411))) (node (node (node (lf 1220755) (lf 3178857) (lf 1220755) (lf 1220755)) (lf 12819243183) (lf 1053955576194228418) (lf 62129722712109)) (node (node (lf 981886983818403986) (lf 131952670539816) (lf 981886983818403986) (lf 981886983818403986)) (lf 35737953558569) (lf 12617996333166656798742) (lf 13577312605488510992432)) (node (node (lf 1008911880453079192) (lf 125358687682646) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 139100905971869) (lf 53332690001999) (lf 3260675)) (node (lf 89464347826477860678565896) (lf 112163609419970) (lf 1892455) (lf 3473719))) (node (node (node (lf 47830836387863) (lf 3391859) (lf 47830836387863) (lf 47830836387863)) (lf 62126769446953) (lf 14832738501) (lf 132507057873069)) (node (node (lf 14832345243) (lf 109963377180726) (lf 14832345243) (lf 14832345243)) (lf 12416622745) (lf 15101272279) (lf 7852564533)) (node (node (lf 55528894275619) (lf 128658162139236) (lf 55528894275619) (lf 55528894275619)) (lf 4228341807) (lf 1008928926708973774) (lf 3326221)) (node (lf 1400875) (lf 113812943986883) (lf 1908841) (lf 3178821)))) (node (node (node (node (lf 145140367032329) (lf 3490135) (lf 145140367032329) (lf 145140367032329)) (lf 7315234859) (lf 128106595147973) (lf 15638257833)) (node (node (lf 31337759285257) (lf 3473791) (lf 31337759285257) (lf 31337759285257)) (lf 1532067) (lf 16040714439) (lf 62129856897071)) (node (node (lf 12819112095) (lf 138550948364346) (lf 12819112095) (lf 12819112095)) (lf 35738222026805) (lf 122610245001371) (lf 68726792364093)) (node (lf 1368103) (lf 11806208975238511067168) (lf 15101304993) (lf 3277089))) (node (node (node (lf 1695903) (lf 3228003) (lf 1695903) (lf 1695903)) (lf 8707709976289488486564) (lf 58829979607107) (lf 131407546245291)) (node (node (lf 50031738707987) (lf 138548666662936) (lf 50031738707987) (lf 50031738707987)) (lf 1396149973103861798) (lf 1080987069898670280) (lf 131407411994831)) (node (node (lf 10625612834976808796184) (lf 131954818023496) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 95509714830349899919622172) (lf 123709890977997) (lf 2072817)) (node (lf 127005875364007) (lf 6644392003) (lf 107598678058756990325784612) (lf 3178801))) (node (node (node (lf 29138736029715) (lf 3457387) (lf 29138736029715) (lf 29138736029715)) (lf 16040452267) (lf 7315497035) (lf 68726792478765)) (node (node (lf 1946378261) (lf 105565196386356) (lf 1946378261) (lf 1946378261)) (lf 35737953542169) (lf 122609976533143) (lf 16175194349)) (node (node (lf 2886000675) (lf 138552827412566) (lf 2886000675) (lf 2886000675)) (lf 9298023808193998979228) (lf 6376087639) (lf 3449251)) (node (lf 101716705222823) (lf 125358017413317) (lf 13208364209916567371846) (lf 3391803))) (node (node (node (lf 47832446984211) (lf 3342709) (lf 47832446984211) (lf 47832446984211)) (lf 106114751783085) (lf 1695823) (lf 139104127639757)) (node (node (lf 14832607389) (lf 123157516910646) (lf 14832607389) (lf 14832607389)) (lf 7084382990303170461848) (lf 15101272265) (lf 1777849)) (node (node (lf 10773132750418941878306) (lf 131956831289446) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 106115691405495) (lf 1004422578034032798) (lf 3260687)) (node (lf 58827831861283) (lf 127007486189767) (lf 62129454243913) (lf 3342661)))) (node (node (node (node (lf 13423149193) (lf 3391835) (lf 13423149193) (lf 13423149193)) (lf 4094009381) (lf 128107132035269) (lf 15638241449)) (node (node (lf 101715094462601) (lf 98966247473176) (lf 101715094462601) (lf 101715094462601)) (lf 11363464596172608667668) (lf 53331750412361) (lf 61030076833871)) (node (node (lf 14966579355) (lf 119859653066816) (lf 14966579355) (lf 14966579355)) (lf 33539064504365) (lf 120960977551514) (lf 14020088513050138345532)) (node (lf 56628003282983) (lf 12953575601) (lf 6778806339) (lf 3162407))) (node (node (node (lf 1543675923) (lf 3457381) (lf 1543675923) (lf 1543675923)) (lf 7449485359) (lf 120410282221763) (lf 130857723322538)) (node (node (lf 120407194837147) (lf 105564391079976) (lf 120407194837147) (lf 120407194837147)) (lf 1396149973036613654) (lf 5839151123) (lf 1080995317913600174)) (node (node (lf 106113677910169) (lf 1835104) (lf 106113677910169) (lf 106113677910169)) (lf 139101174472891) (lf 139103053766813) (lf 1974465)) (node (lf 1035927981531652258) (lf 111063963566275) (lf 130307766132901) (lf 3375413))) (node (node (node (lf 99516071190675) (lf 3375473) (lf 99516071190675) (lf 99516071190675)) (lf 8781505959783715651750) (lf 7315628109) (lf 68727060930637)) (node (node (lf 4093911069) (lf 123157382692916) (lf 4093911069) (lf 4093911069)) (lf 106115288719529) (lf 122060220711062) (lf 958563)) (node (node (lf 11208532131) (lf 128657491050586) (lf 11208532131) (lf 11208532131)) (lf 35738356244511) (lf 6376054815) (lf 3383707)) (node (lf 128104984289445) (lf 56630151028807) (lf 13208364209366475784230) (lf 3350935))) (node (node (node (lf 118207768879251) (lf 3219847) (lf 118207768879251) (lf 118207768879251)) (lf 132504104607913) (lf 5302214727) (lf 139104127590605)) (node (node (lf 2214846487) (lf 131953610063926) (lf 2214846487) (lf 2214846487)) (lf 11585104751533025091610) (lf 1794139) (lf 8389615723)) (node (node (lf 99517145063587) (lf 138554572243056) (lf 99517145063587) (lf 99517145063587)) (lf 105015911309471) (lf 53332555735073) (lf 3195157)) (node (lf 102816082665643) (lf 127008023044291) (lf 62129454227497) (lf 3424585))))) (node (node (node (node (node (lf 1335443) (lf 3178833) (lf 1335443) (lf 1335443)) (lf 129205167022243) (lf 1646665) (lf 132506789404901)) (node (node (lf 819742003801809042) (lf 3473789) (lf 819742003801809042) (lf 819742003801809042)) (lf 1499317) (lf 14027448523) (lf 9298240007368015970476)) (node (node (lf 6375596059) (lf 117660227125306) (lf 6375596059) (lf 6375596059)) (lf 12685107355) (lf 104576584825608357357961290) (lf 1007675)) (node (lf 125905692598437) (lf 860289795624386718) (lf 12986944727638820388896) (lf 3424537))) (node (node (node (lf 1679517) (lf 3375457) (lf 1679517) (lf 1679517)) (lf 12684992683) (lf 8560262138234951729288) (lf 8855486620552901755048)) (node (node (lf 7969822190145161576596) (lf 1245208) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12416622757) (lf 62128917192777) (lf 7449927727)) (node (node (lf 1318945) (lf 131954281152576) (lf 1318945) (lf 1318945)) (lf 35738221977645) (lf 53332555816989) (lf 7449862207)) (node (lf 10847144907794660253730) (lf 7121298999747529801888) (lf 7181459523) (lf 3457321))) (node (node (node (lf 10109185061857406386195) (lf 3457383) (lf 10109185061857406386195) (lf 10109185061857406386195)) (lf 7449600047) (lf 129207314800843) (lf 62129722712165)) (node (node (lf 120409073868947) (lf 125355600674856) (lf 120409073868947) (lf 120409073868947)) (lf 35737953558581) (lf 12617996333166656897094) (lf 62129856913489)) (node (node (lf 864779649745649816) (lf 2064508) (lf 864779649745649816) (lf 864779649745649816)) (lf 106115557138605) (lf 53332690034775) (lf 3195139)) (node (lf 89464347826477860678582308) (lf 125907571876035) (lf 127558718357668) (lf 3359031))) (node (node (node (lf 1237015) (lf 3506545) (lf 1237015) (lf 1237015)) (lf 35737416605737) (lf 14027432133) (lf 110016824868412175078228012)) (node (node (lf 10805813403) (lf 138550545711156) (lf 10805813403) (lf 10805813403)) (lf 106115288703145) (lf 53332287234073) (lf 1666398940121808978)) (node (node (lf 1400995) (lf 131956428636256) (lf 1400995) (lf 1400995)) (lf 4362592303) (lf 123710025162911) (lf 3244301)) (node (lf 8560118005452542083208) (lf 12027664488512367419458) (lf 127558852591782) (lf 3506497)))) (node (node (node (node (lf 1122313) (lf 3408215) (lf 1122313) (lf 1122313)) (lf 1053944579064422562) (lf 99135754527527676485861384) (lf 16175145191)) (node (node (lf 1253401) (lf 3383707) (lf 1253401) (lf 1253401)) (lf 1532087) (lf 14966972619) (lf 7584211051)) (node (node (lf 86441664369572614550798358) (lf 126456320278586) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 12550758555) (lf 122610379350219) (lf 2072701)) (node (lf 1026915284316102818) (lf 11806208975238779568176) (lf 15101305049) (lf 3244315))) (node (node (node (lf 647215) (lf 3490145) (lf 647215) (lf 647215)) (lf 12684992677) (lf 58829040083011) (lf 109412288176133265261609002)) (node (node (lf 1269787) (lf 126454038577176) (lf 1269787) (lf 1269787)) (lf 103916265447589) (lf 1008921229322191048) (lf 132507192090799)) (node (node (lf 53328528777241) (lf 125357748158536) (lf 53328528777241) (lf 53328528777241)) (lf 68723839311901) (lf 68725987057693) (lf 1720442135247568958)) (node (lf 127005875314855) (lf 5033746499) (lf 107598678076773038304280644) (lf 3195179))) (node (node (node (lf 10403111059) (lf 3211625) (lf 10403111059) (lf 10403111059)) (lf 16040468655) (lf 1679437) (lf 68726792478821)) (node (node (lf 981886983952621714) (lf 138549740404776) (lf 981886983952621714) (lf 981886983952621714)) (lf 35737953558553) (lf 12617996332616565440534) (lf 13577312605488510795824)) (node (node (lf 2617548835) (lf 126458199326806) (lf 2617548835) (lf 2617548835)) (lf 7084401006900703232156) (lf 6510338135) (lf 3293443)) (node (lf 97318121824421) (lf 1026932878649893058) (lf 57731273252903) (lf 3506487))) (node (node (node (lf 47832447000599) (lf 3424627) (lf 47832447000599) (lf 47832447000599)) (lf 11215908654132681343016) (lf 15906480325) (lf 139104127639781)) (node (node (lf 10805813397) (lf 1490998) (lf 10805813397) (lf 10805813397)) (lf 12953526441) (lf 123709622509721) (lf 1675407238955302964)) (node (node (lf 29140078370853) (lf 131956697071716) (lf 29140078370853) (lf 29140078370853)) (lf 4228341791) (lf 1008928926708973726) (lf 3162383)) (node (lf 32438747504683) (lf 118210990497987) (lf 62129454243941) (lf 3195205)))) (node (node (node (node (lf 110512261243017) (lf 3539287) (lf 110512261243017) (lf 110512261243017)) (lf 3288703013) (lf 110514274869385) (lf 128108608430249)) (node (node (lf 84628054252200188107210772) (lf 3506559) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1532051) (lf 16040845519) (lf 7584211023)) (node (node (lf 14966595743) (lf 109964048269376) (lf 14966595743) (lf 14966595743)) (lf 35738222026797) (lf 122060556427466) (lf 14020088513050675347548)) (node (lf 30239321546787) (lf 11806208974138999439392) (lf 8302034753247350751392) (lf 3391779))) (node (node (node (lf 1695919) (lf 3375461) (lf 1695919) (lf 1695919)) (lf 3288719403) (lf 12175256455500821782594) (lf 130307900137643)) (node (node (lf 10404224882845128286226) (lf 98967321215016) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1396149973103861782) (lf 1080987069898653896) (lf 131407411994799)) (node (node (lf 10625756950164884652056) (lf 138551887888456) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 106115557187765) (lf 139103322218715) (lf 2072801)) (node (lf 819750800968704162) (lf 13356277955) (lf 107598678076771388835266596) (lf 3211569))) (node (node (node (lf 29139004497941) (lf 3309933) (lf 29139004497941) (lf 29139004497941)) (lf 12819226791) (lf 5436448837) (lf 68727060930661)) (node (node (lf 4093878299) (lf 109963242962996) (lf 4093878299) (lf 4093878299)) (lf 31339638497305) (lf 122060287959238) (lf 16175194289)) (node (node (lf 6644097059) (lf 123159932829786) (lf 6644097059) (lf 6644097059)) (lf 1564735) (lf 6376087631) (lf 3482023)) (node (lf 97318121824393) (lf 1630279) (lf 13208364209916567371814) (lf 3440955))) (node (node (node (lf 47832447049751) (lf 3252619) (lf 47832447049751) (lf 47832447049751)) (lf 106114751783081) (lf 5436465223) (lf 139104127639725)) (node (node (lf 8117414157133615939732) (lf 125356540198966) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1531963) (lf 15101272217) (lf 15638143161)) (node (node (lf 10773348923201055662114) (lf 138553901154406) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 106115691405487) (lf 1843297) (lf 3293455)) (node (lf 10994520702001000833058) (lf 127008023060679) (lf 62129454243881) (lf 3211591)))) (node (node (node (node (lf 368669) (lf 3490139) (lf 368669) (lf 368669)) (lf 7315234853) (lf 128107668906181) (lf 128108474212521)) (node (node (lf 119307280507017) (lf 100065759117336) (lf 119307280507017) (lf 119307280507017)) (lf 11363716799950966136868) (lf 62128917192783) (lf 61030076833839)) (node (node (lf 12819095703) (lf 123158187999296) (lf 12819095703) (lf 12819095703)) (lf 33539064504349) (lf 122060489179290) (lf 16980484317)) (node (lf 56628540153895) (lf 12953559225) (lf 6778806307) (lf 3211559))) (node (node (node (lf 1812111379) (lf 3539301) (lf 1812111379) (lf 1812111379)) (lf 3154468903) (lf 129206375243971) (lf 1071986469458493610)) (node (node (lf 120407060603027) (lf 109962437656616) (lf 120407060603027) (lf 120407060603027)) (lf 12416639127) (lf 6107586627) (lf 1080995317645164718)) (node (node (lf 123705863954585) (lf 1867876) (lf 123705863954585) (lf 123705863954585)) (lf 103916399665325) (lf 1135030266232520908) (lf 1843393)) (node (lf 1384489) (lf 1613893) (lf 128108474179749) (lf 3391797))) (node (node (node (lf 99516339658901) (lf 3408241) (lf 99516339658901) (lf 99516339658901)) (lf 1450033) (lf 14027432139) (lf 68727060930605)) (node (node (lf 6241394717) (lf 125356405981236) (lf 6241394717) (lf 6241394717)) (lf 12953526455) (lf 1777753) (lf 958547)) (node (node (lf 11476967587) (lf 138553095848026) (lf 11476967587) (lf 11476967587)) (lf 4362592315) (lf 123710025195735) (lf 3178761)) (node (lf 101716705222793) (lf 56630687899719) (lf 131407277777095) (lf 3375425))) (node (node (node (lf 100615985504407) (lf 3375485) (lf 100615985504407) (lf 100615985504407)) (lf 1080961229026328744) (lf 7449731147) (lf 139104127590573)) (node (node (lf 4228128799) (lf 138550679928886) (lf 4228128799) (lf 4228128799)) (lf 11585104750433446215706) (lf 52233044189259) (lf 8389615707)) (node (lf 125905424130211) (lf 864796144299327662) (lf 12986944728738600517712) (lf 3227925)) (node (lf 129204227498147) (lf 127008023109831) (lf 57731139051561) (lf 3490121))))))
set_option maxRecDepth 524288 in
private def p1831831 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d3625c893a96971b345a4c719168f27e442f4a298796170a341c03116321d7a33dc67b14511a0634080290d052d1637e89ce968716c42d9859d07852d062cc8b3f8d22175a59ec5fd15092cee1b582fc967326543958b3786be23aa1c0c027004a1a121bfc38100660dfa59ac885105614bc38d80dd0b012cce1b98b318aba1cb2597cabb13292cb603784e509952cae57e872a908f176c42388650f9a0ad21a7c02700520d3a594c12307052c9e253868d0bea19243654b258b421b9a591c91106362492590c2cd06b20ad2436c86d0dcd27b60b889ed15492c7e08f84dc963b00240058298963716642cd8972963321ec3b749ed93da0a7a58bc3b9089928d62ea8a350b5d2c56376893e962702ac056804901192c4637e864f0e2d2c3e37d8a76961b1bec38b4b0b84da1b4a584c5ef0b5d2c1e43c883a8f0f21e43c34afd95fa2252582c6fb0cae288455f8716960721e43fe4b01910a2a3c15b4aff8fd61f4257ec9bd0ba92bee381872a95f3014c0644af780120ff404384dc95eb131c2ea8813937a204a579cae50fc92bc62f78a21151a1cb254bc4e1152d2bbe546872895db18242f24aeb86561bac38d4ae9912a2b9e3688ae590ca218a571c1890c1a171a570c35f0e552b7e3238ad695bb1a441ef8adb94761ca256cc06f059e2a1c1b287cf056d2b5e2cd85b095ab0adc4df82b48ee71dcc0184ad3942a1602568c82b0b0d20be418882e959f1bf4324871694fb00240638a7c959b11244ce830f0a3d2b2e0998a8715861602564c6450b892b1e1828640958b1c04190871a94031c045004ac3901a209a560c6910e512afe4ee887e957b222c4f8829e95771b2c55cc88d156f223c42e4ab58d7e18ea559ca450e352ac65228728955f27e44144aad85ca02aa555c68d155316842ea4aa780ce136a552c6ed02e2276a540c70315012a8e0e086cc954319142d74a9f87ee184c2788428953b13c437c4a9b8266160254cc19f0bad2a5e253857e952b0d9451f8a93856a2a464498a8f90f21f2a546c893151721e442247cf902a20c43e74a8984da072a543c06f09912a1613686cc95070b8c52f4a818d1e1ca2518c59b0c8e1a3c51885b094ff04a42c24a7d889a147a53dc8990fd30e443adc75b0fd129e634d85d494ef153c3944987930e20ea53ac4a70d9529ce25386d294e30b8c0f54a6f8d36175a536c3c10b5d29ae25d874294d30d6415b4a678c9e1c6204bc12d00ae025a3a3c87d0e8d268e4d180308c6301bc15c44558c6218bc22a843694cb04ac1b1839494c7015c150485b862a0e423a2c76300451d0e3a287428d530f7c263443580621aa43bb882510b507c60f881f50a12141c05880b5086a10c44cd472f86be1cba400c87b10010d4e1dc846107a50d461a9802506a11d7637d871b10fe1d74446899494c301440434a5f835e07a2235c46b08ce170a528c3ff14a1297623683cc94b7179c35981b694b311b41e94a5794ae296445f85fd125d296630085fb118d295e4b789350bfe23324d8c53d136129561fa85e293971acc4e54a538e0a28fa528c6b10bc5293e32285c2949b16340554a4b86d6286a524c3650e55291e38b8a4593d621fa521c6450d9d29062a78a3f86ca1cb251ec54f143628ee4f384c6947321e4408480d911e203251bc26d039928d64ee88368ef30f7c2ea447b88f211ea3a9c0310ea61de2519c32105f928c65138728945f0edc2014a2d8d4a1ca2515c2db0df128a633c802a8f571d6c3d547a590f21e92513c9eb106d289638d8a23930e1f02510c691143f16642ea45b98b3217622d9c5b30dba16e250ec1af0bc9286e2a7872c94330fdc2f14a178e5228564f588269427095c01c47db94221f8223dc47b0e510cd63ed83349423220c3df4a0f8abe136241cc883107128364ee882694171a6c2ee4a098f8e223c3ef478b90f61e2a503c62513dd281639684850e55280e01880b90ee21e3643e878c8f4f112428e47578f4e0e3c3ab87e494030c6c38d49ff8dce1ef4447886a93fb15a4223851e93f719fc01549f9910622024fbc9990f7927d62a284d893e715ac26e49f18eb61f124f7c2eb0df127b641e87c293d7223c44649e98a4a1c6a3ffc2fb0fa71d743e947598f521d643ff49e7902221e444949e587ee179a4f1c3f70c26179a3d8c79110b21ec24f0c321053d277e2d184bb0dcd2776447884093b716642d849d98cba197c0114755911a224c3ae87550f7a1f7c3e582a10722024415b49d7846e07da4eac5c70b8a11bc1e649d3892a27124e8c2070c85273e2cd86470c5d27360d486150bcd272e35880389393166c327862c938f12444e2c25b00712646375899093870c1c28c49c183fa0c424dfc07700ea26ea4dec865108d26ee0d181a51317262c00249b9818e146241ec757107926de03782b6936b067c15a49b38b92170c30e818c936314ec0154345868a265a4d7c345068600aa4d6c29513570a5c00649a98c7a190c11989a788ca00aa4d2c4410055268e3b889a180461d263a48764933f1a342eb47438e8600124cec4490c81266e00280230e8621ec3b14999911e1f1a4cbc6770cea00aa4cac36b0e55264e32b899186561c624c7c3f709ad0fb61f6898d88860ef24c5c0310e8e21f43b849898ee200c24c3c755110926161dc863a930706a42f349818106136a4bfc1af0bcd) (ReplayFast.packedGroup 6 0x178c0e78b85125617ec49f89ad076e171a19ecb87067a251c00986c3066e236437583130d161bec38c887f111e223434789430d2e1a6414788ef06760ce4015839f0bda1cfc49e8b7d00621dbc43d884d0c0617ec49f86398ce218ec23085c28c071a4400985ed037e24ac30187c70b5618e449c4b878d161a444a0873f0ec3004c2f682ef074e17942f181ad170a1be44d683fd07f61d825c2c3f1135919b6335866d00552c6658c803095530f7c55443c5881a103c1d583c4970714bc199871a97031c6438b8333066214b40114b7f848e091415a4b7d86e62dee2a9872c96f3015c19982a096db038c150476b804620943b54b498aaa12e426349d98dfa26a632487188fe3149449d4761807204f427d475f8dd61c5614488d88e23129c55d8b0e812b097c0f5401590c6219441640138fe224e400a892b037e1cf439c873f128a251c49e84e1094e153c3af8b0f11262254446887910ca223c3e087fd10c6209c365857f0c8a1c4432b852f0e2a24fc4ec82890c3a17142e1876511b205a41df887d054a103c3b0829f012a004a3afc7f112721cfc49e854f002a24ac270873d128a0a3c47782ef037e1a2c34c86910d2e1a3c4a089430c2a178c2f283d7032a06b414488d9149e229c4d4875e949f01bc16582b90f9e13324d4c33b060a26a23afc73f127a1cf44a284a709c226b404783d707f60eec01c863b01f204f43228031074e1dbc12f887b0da61d7c430801310f21ff420649f796921b2a3f8cb6d05de0054495828f11de1cf439c873f128a251c49e86fb094e0a2446c86eb13ee13cc37888a705961fc4527894093ef27dc37c861512812dd65408a45159d293e00a801b11b224ac49e84a716ea0c4c19d8339074200ac0f481eb035205a40c9829f0f8621944d688630792293c3654b75802a006c495893d094e0a3c477811304be1b44430885d10f2223c3e5888d0e5215144d683fd0bce13740ca80670571044e0f483a7035a26b408983fd0bc6137408b8b648fe32364477892b094e17344fb84f30de2229c00d87f10da21b2c593825f0c8a195c4a181e903d624fc0ae8187136606f44d6825913091fc637586fb10c2217c42e88791106223c3e087cb108a2204446872b0e520dc41b9855100621dc443e87f10eca06540f3816905460a7c02b833113b2008c296871693ef27dc49f8b718c3a1be24fbc6fb0cae1b2c430885d10f2223c422888d14420f5c4fb4b6d8d161cf44a28691128218542f18b5f87fa26b200ac2ef00292d6e37d87189667166449f49f796be1ca23f9c3ab0fe51d1e3a380048fe71b34365826f08ae1eec1e188250fe51fc615c85d70bb6019c37083d70e52151426e474984de008c3a487b68fdf21dc3f847c78d161a4450c89408f7321f43f744138c8e250a1d2c04b01d201920a4c15f032500565ba828f11de2d6c0a487b9127e0a2446c861f04fa25141d2825f080e1ce439f86830df2251c49e88a7002a104c0ed84210b8d005614488d90dd6073c56480148827137c30f81e702d227dc4a085e50bce1a2c2098a4f0f8d27de165806f0a9e1bec3758691161e224c43c87c10f96204443782a305720adc26689df00aa0dcc1f289ba8f7305245ba828f11de2d6c3128b6d04fa25141d2825f080e06fc39c873f128e24f43dc865712821a0c45380150f8e1a2c2f247c7961e1efe55c86cc802b01bc27186fb04fa251412f81bf032a0a2446c82cb05721f243e680151106219444088630e2e15f43694683802e13e405545d38dfe172e292871682930a3c4778b5b02920a2446c87c706260cf419d8339128e00ac1e586eb0c3e1cfc37c893d09be13e437d88a700de0b2c3e884190ba606540e982b90b961f243228b708ba7153c37581e302d20a7c3e287bf0fd6220c40b88990f92133458782b90ba61a2c34147d183d607a40b48195053e27dc15c47c7851e23bc0a4828911b22d6c3c2c3a7024e1e123c4c5210b011e1630f8407037e1cf439c873f0df225144a3893d09be13e4453806f0596005415c819503d2003c20c80990f1220c444b8b0f0d161a44341c5e912810056037854f0df61f1c3e8888f0fd6209c3c288990b0a02645878b33093e005434c868282932d6c312814906260cdc19e88d90c72251a518c06f114d18e614788ef127e2db439e8b6f128a229c37d865700de0b2c38c888510f21f043e5829f057205a40ca81e282930e9c49f862516da0a3c4778b5b080e06fc39e87390e7e2dbc4a28947127a05243dc86fb0a9e250451883a702920c444d686f907e210842f385e3077a06b424886390d7928c649f81eb03d205a40ae8a3112860c44144820103252dde348894096eb2d6c262828f052e022c3128b6e96e726b41f885e296e3220c440871896df13e437c4b6d8dd22d6639c89468f731a441c487390e7e251c49e86fb0cae2c3c4498891112a2d6443c888310ca1fc441d88451102218c43b89db16821c6436687b9034a08741374b6b8d16178a5b4c1a30b4a175a5b3c69b0e512d9624b803896c70fbc26d4b618c92250a089c11314c12d7e2a284d696bb0fbc26b4b5b96a624e25acc6910b32224c44a887910ca20ec42288630b5e2884365845707560f0a0a4c11101ce05225abc5f516ab1cf44a24ab788da0f52420cab710812d4e3128a9c96a31cfc49e4b4f8c4a1be2222c4450779)) (q (ReplayFast.packedGroup 6 0x1dca59bc909164b202c4484b1788fa0fa400287f890ab0c5442a49578e0e26524a4c94912ae15544a549498a92153c4a444898912124c2144b0586b20c6c1c74ac5894a127c4d14aa580de1332537c8fb0c9e23da533c66d0c75292e01b848f146b190c114820894431c0437e8910896b122425a4a0b8266160a4f0c5a114dd26564f0899493db0d7c1b588ea93c31cb44848b3693bf242447e8a8111f5275e346862c9393047406449c78c9e16ba4cac901147e23a24c9c59b0b5d21ee43d89790c9e25ba484c36b0e59223e2538011081922362b684970ae200cc09086bf0bbe136a441c4970d7e15be01985728adb15bc01a856c91030484046418f85620a2c0c7487d90fa22e4167889a90fb0b64166889e90f7192432b896c90f323dc43688d090ef1bfc380890890eb0c84380865710da288c38c4873804e0322438c63b04521a2240ec15f103921be44e82e511a121b60b887c690d717bc464486591ee0b9445648598c261be242ac2d302e20a7a41ac359059a0e3a418c4490779209630d86f8845318ec1148642903f04cc16c8396903b08940c6481b86b20b340cf82b514120e3a40ac5f310a920462f78a208fbb1bf440843a184920e82011c7dd004500163ee800480632094018474f904a1d3a3b4c8590ed11d4642c87508e9b21643a645a990ee16a23a5c8770e951e0e43b87828eff21dc3bf480390fa200a3d7c87d0f5d1df643e877c8f5b21ec3d6479d90f61e723bbc8790eed011e43c80469017220c436415b9106056a3f5c88310391f5644187d48eeb223c3ba47d9911e206a087c7eb021d1e5e3f587d88f2720c440f477b90622052377c8750ddd1b9e43986e68eef21bc373477590d61b9a3b6c8710dcd16a641a85a88987202c261415b8f2e056a087c793021d011e3bd804680631ddc01847698eea00c2011c76d00451d9e3b380228ea31da401140058ea200123a7c74f00091d363a680048e971d2c00241f18e1607c2431c5ef16091d56165875490ab1bb44f648518b3228d2426c6e9132521163758b7890771bac5c1409785aa025a397c7070e5d20463748a6690031c1c52547fd8b42282a3f9c5ef16811a0e17986828fa31bac56247cb8be62a923e3c6eb13c11f1638389948f0b1bec4c847638dfa27223afc61b1539052611281488b9f08444eb43a388c22c5a1d0c22305010e7e09982d507210d5607a854300520d521cecab90e550e6e20486ca86eb111c35a863a82272a1c45340138226004c1bb837900720d5c39e87390e7e25144a3893d0ebe1bec1ba872b1122220c440833d0c2a178c4e384970d6a250c56785210a4a145c49d437580260ddc1bc8039022618545b5833d87f626b2089c94100260e6c1ce837511de0ddc1ab8389037e1cf439c873f128a251c49e86910ebe1bec39588931122225443c888310ca20ec3e587fd108a22044318113127e187414486f911b2137c19e892b094e17d436586450b8617141df817f081e06f400781e8867b2a7427c8939114e09f616589b682271bec34885ef1682166432b89db1442069436585af0e32087425387f28027004c2f6828f067a0e7c2e7892b0ec62504089825f04fa09dc4a285fb127e0bbc37c83a10e721cfc4a3893d094e0e8c49c8b0f112a219443186cf0c8a170c2e281cf135a0edc2f343a389e61e1401a86bd074617140e78b5f0bcd1e1601c849715ee26b2089c5cf12561d8c4a080130f0a24fc1cf833d0bda0a3c47782ef0e721cfc1448947127a236437586fb02260c4c19d833900561f1449c8b0f1122220c44087190c8a170c1e489ac8f8b1be427988a700360b2c0f581e90fa205a42f08067053e13743e285450fd6226439441138e72251c39e89450026173c49582ef0e7e24f414785ed0df2137c253876312820cf41d38127022624e42a78b0f0f8328542c2411385de13cc00d81128f0b17ec5aa476396ae004a361c86510a90e8e33986350ce21ad41d183108b9f1ce439f8947067a24f414788ef002617b42e782ef0df20a2446c84df09e213e449c88a70a9e2c3c03782cb112621e43e58811057213340ca83d70bcd173e14788ef12820cf400985ed05de1ce439f8947127a2a74144893911b2153c587889310f21f2c40886f909be13e445382cb00de13342e782b8874700e405d802a873f004c361827d128a0e7c1d1443793d62a021d1c6c3074209f44a283a304f6097c19e80130bda25042fa85ef125624fc39c873f153a0a244a3893d1272236437d86eb161e224c448889510f2220c432886f1102214443189df0f0a250c32485a1164a2b3c5c086cf0c5a12e42968763093e200421b47858c7200ac3c286450e2e1484292893b01820c4431b851c8f0b170c3b8c3c713591dbe43c87c08ecb155449d476191062142361c33d002617b439e87390e7e25144a3893d0ebe1bec361892b0bea17ec4a0893f0ec2178c189833b067200ac31c89430c921c6443f888f111a2c3c5af89388d871cf44a280130bda1b0c49f85ef16e62502361c739128e0bbc3af873f127a1bec19e80130bda2a7449c8b0f1122220c44086c306260cec19c87190056191451446c385de0a2446c80130bda2a7449c828f0f0a23ba350c1cf0bc90cf619e8b548c071bec5c186a100621dc443e8765170219543298022867b1a2c009833d0d2225041cfc5ed0bca) (ReplayFast.packedGroup 6 0x28e43b78021003e05bc06d835f06da0dac1b7835711de2514453893b0d2e1a4460e8753026a25043be87f90b0606d402c84a7127212f400140db86da0dac1b783570fe223bc4a288a70d2e1a4460e875312821df43fc81b500b224e425e800309c216a2010c041111220bc383887f13d61ca419088850ede1f4c58381c30e0e1ca41af836d06d60dbc1ab88ef128a229c49d8a810d2e1a4460e876912821ebc3dc8795036a24e45e58a970042036c495858309f21b1c3628825127e05c45a141c38a5e14b45c08697128901061af836d06de0c8438387d110761c642968525128a197c32b8ac517021d4449f86970f2a1ca44498895112e2a2c0208ae5105e309426f88030df2209436886091256070c4a083dd0bb504161b6836b06de0c8438382d7108a0414442887f11121dbc3e987d913d620bc43687c705422f7c394816b00aa23bc4a2893f05be2a0434b8691183a2e044a0878d0a52182460984df0df1041638382d7108a0db419087d10e3214b429289450c92197c5c0876b0d2e1ecc394889311221dbc3ea87c7020a0bfa40cc6a507ba2bf451648038bda1be23e1cc1d1702298c134865f0f862b94367442f80aa05ac21744e98ed2307440c87af100613a406d813489d3160c2c084a7094a13a425c87770a0e0ed421c4aaf8fa22abc2bf40db803e036c06982a505ff0bfc0b581f8989704d42c24c479182311c4a34c498c262862623c7070e721cd44a2891906be0c54169826d071e1f8c3f087df0ede1f544f582a1053e2f7c17e872d0e56281406a816b020e152434c868f0f1a2622622c7f707cd216627c8858955b020c2798aac988713c44c74c4186be2462531c2d714c62f7c4d04c3f86be2e3e18a8b8e987b0d7c396431d939214720b7c31d02dd30b66168516987719a42e14c398b9230de40e8640986b20742e24c0f981e0bf21f4c52707d130ce1af8c31862a0e7a617c4e1094e2a5c06f8584899f128c32586ca87d302c4284400380b2000c01e83e9099d30b608e851c97972b145e54135826a30ae3b487949853161422c8580881f1f543f043eb802210341f5840e984f182c50c4b6d8cde1c9218fc31f16d9309609a8ac50b09308e22e89a097df1ebc0fc4a63863e298a0dac08305860a4414981b5001a2fbc1fe89f2984307b431e4c1f86461c6410a82fa84c71a641314c1d86de0db44c44c1b893a0f6c2064c1986be305e18d8c1582660e42609c54917ce15fc4c489a10e8e114425f8506982314942a487d1148a1cb2607c103008602e2606c10d0a9a2622605c5990be616d2082c1050ffd1ef619087d10e3211743de882101b2038c17e82a10ede1f5a410c5310ea22082604c02d03f12f56152803f00b12dce1908b72979318844a24b739076221443f876f0fa62f52329c4fd0642194c396889311221dbc54789f90faa0adc3e882fd020614b43ff465389fa153c32986a3127227e445384f313e9211641d8a2310891a8e2a885530642194c442887f0ede1f4c4f582a105fa0bec39580551791194e2a8855306421f4438c852d0f7a26843b5898910ae194c395889311221dbc3ea87ff05f9194e19086a304821a6417d86650fae1dbc436460396e60162250c52d094116a601e84bd099105be0b782a48b4f12742c2404186421dbc14f816b10da0a845ef836d06de1f4441d87190a5a1ffc3a887670e8a1e043d68b1900b2000c020877718120bfc3cb88990e5228b430185a8885f0db41b783210aa21c9c3b989890e9626843c6842f0ca6169c3164c098c5607e2603c8ef114e301449c47ff97be0a843a8803f0f2202e23decbdf042a1ffc3de4c0589e62ed2601c9bd0ed930062ad8a3b14592f9e2a88be697ff239434888e097fb238c34788e497f7259c347896497f32e0c1fe89d497ef058c10449f58f92224415b872d00ce27d25fac56906f600e23bac775106e16c25f9c29117e30a4c0064bef97da13742b4803897db0ffc01c4beb815e1462122c23d048a071a03cc2b716fe1e0c03c4be9877e17225f3c47b0afd2f9634889228f6302e43d881f8977b24845de86190d22249a5f1c9250d1e249a5f0c2f105be227a5efc31d17bb05bc14f4bdb89e210aa5ecc1ff0c792f5e037889a97ab0a8406a82fc8f1b1e343d781f905fe00fc05c4bd38ce617225e8c011081d2f3e30385c4979b196425286ca979704d42c145b382e216ca5c5c8990eb622443ea88930ede0d7c18a8b8a979309045014bc7891e0e8a5e2cbc105f92f0e35585e297831e5c44c4bbf8dca16c25dec9210c12248a5ddc4a709ce15fa5dcc4c10e950fae1d583ea976f129c34786ca976b020c26c4bb38b4e2ec625f880a975f148c250c4a10afd2eb62e385c304620632257c46b095d2eae136838e975309b440f4ba7833e27825d2c4c1097e02cc4c54ba392f2129c4994b8d8c1218645c684a712e92e86417857e973f05a42e34b9d836e002c0ae89d4973724f4270892a9733279c3944b978d2225125caca1b073e2e4e3ad889895eb0f7c57a4b918c3217125c7c26d05a60e3a5c6c6090c3624c25c5c2a105fa0e7c1c880d3007e03ec05c80590efe1e3a5c4c36b056d2e1e24a8400970718242f1426384c61b425c0c36f06da268a3a6c0590e9a1e025bcc0b513352dce3bf8766903709b440d4b57800a1fd25a0c0fd0086034c05b47838f06))) (q (q (ReplayFast.packedGroup 6 0x31d613589a298e703d4076831098e31c142aa8728860b11842254227844e0c12637c0eb01912b26112820888f311e45644c6d8aba0da43984c6b8a9e15fa265c4cb09021322122c19d048a175a634c16d0545319e35b8bca86bb15ac26c410f81660d740874c6189723182632c25f071d318e0ca81e698c315542644c5f8e0a15543964c5d8972151c264499f8c2a267a080c517092e18ea07fc0ff02021cb262dc6eb04da0cac5a54c59871e1c6462bc9f90fc1314e38087188487090c6294c55829e0a7a629c239071d266e01e899a98a309b4627c4a70da12f761938bdc989b0c9c14f8217071d311e1028642986b0cac1b282c711262264615c76f151e1d6c14f82b503823096195838e86c70b1c1b18077056d0f6e2ad83db098d216e163835910b530763478afa982b185437c4a4f833e0f7c5274c13836e17aa608c373056e042c39646c786621b1a604c37300d60ada0a2c4f702890f062fe83c097df0bc40524b7b849e09fa1b7c70706de2dea5f4c39501ba0e3a182c305041101062ad804097c3151c54b4bdf894e161a5eac1ab06f60b0a5e5c2050c792e2e1b282b495c31c1c5704b3f8df62baa580c123023a0c4256dc1e703d6092c1404ad78de2165a511c26d1069262e1ef8aaa90db2a5c4158829147227e426386e30e2d218e35a8a34900f045c0a547cb82e62b5a3dbc6730ce200aa362c3e307ca262a2bcc34b069a00aa254c0c10a39128e2f785990f96067c41b89dd167d08fe18d881a83ef08fc0aa81f688f706242e2445b8dd20cac16981710735115e1b28b010f09114e2fe859b0d1e16bc204cb3d1072217a1e0c6ed0b3621b4511439b8ede0a7a137c72f15722cf211dc4530785087643685ae82eb1ba419886630e31043637d86570dd216642f7869102ea1cac394810d047609bc2ea885110c6210c545845b107227e443089db0e321b2c072821d0e8a11ec58c426f8d221bec0ba872b04761ca42f785990cae1ba4137886110be2c1c4fc89db0b5e1c5c38c845b01ca0874251426f8df61a440ba872909020e6c395823b021a17bc2cc86570dd21b2c58c8753100e1fe413785af107a221c38b84590af212a2137c4810756115c1f3854f095105d634885ef0b321bec32b86e91126224444a8b07151627e457289db0b5e1fcc36287170e321b3410e814f08b608e407289a10ed61edc3cd826f0f0a05d21cdc6910bde166437d86570dd20f043948893112a2c1c572839b0b5d0f0620486910bde166437d86570dd2218442f885d160e27e44f589db0b5e1c5c38c872b043a0f04072823b0947268456d44098d2217bc2cc86fb0cae1ba436586cd094610242d78837107a27ac443872b0e2e1c6411d8adb01ca08644d0423b8d2217bc32b824304761fcc42086cc96e704640434adb89022b260868988945f0adc12182b8933f06bc17181e680ab0154150480386560b543b786e9053d1f4e2d0899e828b051405647bd8d5617922abc1690f8d084e24a8a2e803f007c46041f982a2084c0fc40418d2e0f6c56d401f80821a8c40189451686007c16987d08a530364410416b82d22b2200fc3210e0e15dc2ab8529110a21fc3b787d313d61f1c5ef82fb05fa0db4395816b020e007a294c7070a521ef22abc7070aae281452287bc96870d7c3e84803928a200c3e8c73f123114a62ac855706421c1c3e887690a0214a429582fd13421e5c4c4889906d92bf643f87d90a0d2a8e3cb888a8083230438386a315461cfc39b897d12520d7c18a82d300810f3e20a83b7079d2b7e2fe8a229547298c4a2891910070b4c4014a638e7e1a8a511c17115bd27ee3948a810d2225ca3ffc5670aca00e2020c0410ffd263e17c872a90db20f43b6436d8e0e0db434c872a908b19f44fd48338c8e16ba401c70706be1ffc5c9872c80831f8c3f087df0ede1f544f58bdf053e0bf402082fa8fff0c545d544eb89d6263a3e1c4e107be1ee62ea86e5098d1ebe30786f88f2b0b6460c43eb89ce0faa3c6c7690efa1d14296865d0e2d1df629783250e351da619186c78cbe1c62362c7f30cae2a8c4ed46a380062362329c2d902660e52305c65b0d9906662d281990bad13a6337860b186a18f2217c35f18290bfe1ef840a83871d6c41941b582d22fa209bcc2b026d05be3b782a08007000c49e410589f22092020ca050e5605ac0838241003f26243478bee800723046238003003e1cf402087071822246449d82d317162dcc3968a1b0ca61514603404185ae1c1c608891900822e2c396401f803e04142a785450e0e304449d8c0705922dcc329410586421c1c396889311221dbc4fc87d50fa220ec38c82fd05f6307c29687f10c8a07b43b389450efe192432b8943127e2674320844101b605a45ea40db8b8a172430d83cc803f1c1c608801f0e5a010616b8707108a3044351401f85ae2114190889311221dbc4fc87d50f8e2f7c3e8871905fa0bec4a2816b0a5a19243b587ff0f663022001c35f12320dac39e80030a8a153c00f8c068043288c150401f8e0e0b5c42285490642007c3e88885110e21fc3b786c30fa61f1c1508bdf085d007e38382d7108a1c9c2a8852d0af21f0c4a2400386d60c840828be10082000c292887f13d62214444882f0fb21f4c38387290ede0d7c1b6836f128a2a0434b84e880070104444882f0e0e21fc4f58729110a) (ReplayFast.packedGroup 6 0x1a7c2eb4cfb82fa33ea6a3c28d001935163068d4382fe27526a0c18505612de630685e4816302c45bc4c2387ee308a69fc64918b5102635d8647081134f61908bf715472a8c17e46178c2e0fc44bf4d3b80fe0b0a69cc3fd001934de1fe85ea938b125c09189c4810b021426e4d358d6e1ad401c4d338892345203dc26d169500f601e807a93330c6c60b87e113f22662698c1e903ce08ac1404d2f81e60182611c6170bd1285e00e80aa8b07285c2c149a582ca05840f24799851a1746145800c868f0d241a3802a847b146428b80c1134907061958243071e1bac14f8c4d0382069c3cc817681c71bec1b285d10b46038a06fc32b0df61f8c4428893184a0e443c28aeb043608f406f8c229a5b190c1148ac89a571f6c14f499b85ca0b8c00c40e386561bac163872b1126224444c876f151e27e43ad82b5056e2bac4c88c4d05423154071845d133534a60bf85c695df1a6c57789e09a4f09b43294d25885e2e4c52949ff90aa1bb42cc89fe965717945c385e68407080c01c433b86760ce401549f18862268a0cbc2cd032e2e2a4f4c6e90dd6237a4eec6ad0d5e00e24ccc4fd10ee27a241fc4b90a8e1aa22d8c59b0b61015616a80548f571bac02a45d986ca249a0e5c26d03961e943f18a228b6b1b7436d86910bea2caa24ec6eb003d120e11982310561103660c8c5719610e2e3098425084613e400c4335932e18f2151cb470d9509160768cea84330f7424e840c82130b240cf85f30b321bb40b885b5106e20fc4ee89990f5627c465f85d9056a0ae412281c7053e0a8c241810904320e2c0708b190669348e2f385e31a4309640db4d1f89c21aa268ec731151a32fa660c69119821fca68dc3650e612b66371854f15b1346637d870512bd345e37d897c9a2b190431d82550411344e1298208993726f444a88490ef61a44270854f19361aa2688c54f15b9343e0cf85f90bb1204e1ef84e51316204c2664d0d891a0eec2254d0b8c2a17924f2c61713c9342614a800c99d704646754cf78c0e17923cec12319ed1e663ce87989a0f0cb4135838e9a0b097c0f441df83be0062681c36b05792ac637d8ab11619340608688e499ff13c41134cfd95c229146584cfb8352079a67cc4ed09ad33de2b0803899eb32c43ecca45187911fe34d8cba886b27ac3ec872d0e52141c123847f0869271e2cd89c699e7118c2264a69858e29a243cc879117133c616382d3117133be28f851701da0322676c0250a8533ae02780c899d32354468889d11a60b3c1ac8c1699cf195c4a24ce58be217bc49a4b098b322c2263ec8e518fa2382671c7f11279121e12f81e288bf121c22f84b299c30d4c28f851701da11b42a14cdf824e1a0a601c70918062aaa663c14b029a03bc00b80a8996b191431d887a995b09340f44c99802e07a2649c25900712fe63f887168947195c251478d8e021e32229c64708a52b7e1678cac8f9718245fc46518ca21f2a35dc6ed15bd1ae6074802a8a831ae401b86ba8a7f14fc0138540803f0a6c00f4c1f8e02307a4efc70713bd10ee21d8c9887371bb41cd4457858e115a5fccc2717f1255e17b895696731c1c59c4c698b36324a61ec70718791b1e37586c697bb0b4c5ee477d8e021df23b4c7010ed11f2e37687ca87d31c341f44c1b89c2306a58bc3af162d2ece3848bb29497125c5254a798b4229e25fbc701198d2c463748b10931717d44c54bd58d362bea308c6b30c212cee3768c6892131c1c48448558dda21521d6c70716750b7616e8bd484770eb411d4ac984a22fda113c48d1969059e0b3822682bf057c5644b73809e2dca52aca5500713376172810499b70dac15a4cd98dd60cac66bc2c7053d33561b2819f18fd30d63758c3499a728546354cd18a9214942bf41cd80220b640e64ccf8a9e2a02666c4cd13ce286a5dbc601176d332e37d8a4088f3268423c4a238636288a664c3650eaa28fa4c1c4011305331e37583210e3133161b28c7e9987182437c47498a5e1d22660ca8d0e612ace559872a8b5b17fc00882d9026609b42538585105620b43d28b0315ca07345e885ad14e5088610d8221072d169e2a885a6997f16642eb4cbd8cb61d1265dc2cd0b3217cc0cf85d71973212c57f8b8a873b1a3c1ce8b3c996f14945298a451619294e2a48a52996b0eec2014cb385ca1be263ac26518e91576036855d099128de00882d9146d32c6380831b0e3132be0b489da995b0d944db4cab8892145a654c60d12fd16c632785b0994f26f444a8b0e95a704cc5694ca590be27e45674ca3951a1caa650c80b0f9226da64fc4b9164a317a64ec165036d0f6e40689eb07b61a5c64dc6e30e51326633883c90c7612541de4c9785120a1c4758c95863623a2649c6470c5932464748ba71221323e44c875b071d103e0798a5d001201821a0c359106a103c17d4207840e190219fc33f068200aa646c61513dd1ee64ee880d0f71322e17582ed0031322606080f6990f11c407a802a977312fc5dc48758dd221d2325c6dd0db6192c218862c8c231844642c1ad0bc929b6374866114d90376250857f0b02127406e89a299070484043423d8e56281407f823d13113206146828b001a0a1c1448a3508ca0ee41dd85e30bd606dc57186110d1131fe16382b498fb1a344714c7b98f20ad415b819f00de22ba63cc9b5129d31de0f286f703c1)) (q (ReplayFast.packedGroup 6 0x11b46f78a21076e0f1c16085890c12048c2b98037070e0e0c14387391b210b0630c8c970a8a14841ab855f1bea0b04279872d1bef225c417892b127a25145ddcbbb114d37d630e86190a8603cc07a8dcb050e0ac4174837e9be714e40154df1824615a4509803904b617aa6f7c399144200241dc8d969bdb24ac4a2893912820f7c2da4de99bd2250a6f5c8e5159e238a6f4cbd512810e1e01a8386964f2d1c5934de79b1623926cec97b126e25544bb898b12f9292e1a38d48944310542df839908da036a20ac415073236742878a21024629640058a4a9b2b1a8c6ca89149b6f0c8418d88d49b2724345008920870f00dc1c349c59b4e364a20fc03502360e8c28f4415873211b41a9841514b20f54004841f138a379c29b851f02460b042b980371b6d0b0626d82c10e720dfa6f3c39908da0f542908357077e17b46ab870b0c42184c4a38da71aed114e464845312d536761cc835314b200246cbc9c50a3d35de58d8717110a21fc58389eb0b5e35dc3954d93907227e438b8832938b03b408d80c88733367430d8d930732376c4e24d939b260e646cb8cab137200326e8c8fd119a249c61a88e49b7330d451f4d9d9b72364a4e2c9c50c75364e1cc8d9f1b2e364c6ccc1231497292c01c4d93873236646cb8cab0c36376c6c983cc9b330e646cb83531b32288401c8a4b0a2d364e0148d149443096c31d439994420e6430d8ddb1b2531565468bd48f3b26e46e28516838331540e043999b3a1e741cc87248f3b367451085bf1b2e1e7430c861d1ba237326e5cde10d46372c48a4dd19ba20e1c01b83a305d232441a383c91a8d354e3968893112a2a2c5728de51aa6250c4a08ba7118137964bd88ff12ee2e9c4674de3928626a44a24de1928e1bac46c4ddf91b2007c4824dc789ba135c2798b7299230ac4025851c97eb243c64888ba8f3b36741bd8dd11442365c304861b1b8e2fd4143879d1b21377648a801f11cd376e23083b90799375e4878691122531e64788c79118537564b3896312ca23d46dd88c49b3b37441bf8383006e0e8c6ce87250a3a03ac14980c89b3b37542a28a2106ae1864304861b1bae36744a34dd9920e127446d4d9d9286241448c892b128a24e44a083df0b6a36726ebc55f0e8137566e88383006e0e8c28b4813928624e4477892b1282229c40989449ba7246c48b89231316249a6e8c035074636626e7c31505f937364a38dcb91b212744824dc9924a2f544914dc78a32145c0298dc5877200326e1c6a313d327a46e1473392f623fc473895512ee22d434d827d15221cca6e1c9710dda239a6d6cdad187937061db84009b7f25ec34d8976982718546094dbd818e00326ddc19f0fa528865108db986a6364e185851c94430d4c6cc8a211b2636de39c83829b270d4c6cc83871b260f4401c85170ac218843098625128e36ce1438d949b270d4c28e4a2186a61474510803300a631bc3924c978e0e1c0c4884a2180660d4c28e83d10a2e15141ab83bf0bda355c6db8a2106f6184c3128da88097012c6c94a2186a6147428b8d5700660f442a28357077e17b41bf861316360acc385872d1126224458389f9106636d464b8db28e17288448a870b12f536de019862107a1022602780891b2602b243dcb1b1aae1cb44498b07106621ec6be483392e225ec419897c9b6b21ec38c48738d4624121e8c3d107aa0024439441d883a119c1ea4415882a0edc1e84db390f627a4396889311222c1c4fc85af0e3236c6490832b11bd293e4ba88cd126a23f44598a4f12a5204e03788129b5f09b44904dad97261e526d3c87b1b4e25c22d8c6e90b61365e14a8d969b5715146ab8da99af22c6c6d2872d11262c1c2d7887b1b4f25ec323897c9b4b231c4b5896d11ee2f546d1ca8d174d114e4ba897308a6248a6cdc94311de246449f8945128223043478cba9b2f366c30d8d969b431bec38389149adb1cb43958d6b0d2235b26cfc25b04a618f26cbc00b07a60d4c0138d969b3b192467a4d579aae251a6cdc00b079a009c2308d979b2e3666091811b0a35365e00380c90a3936564f486a3121a243c08689129b2703a40644d918bda186430e8d651b1e1bac3518903120e243c488890b12260f7c64d8a789b1f238446d88dd11ca235c64d8d8a9b1b262c4208b269b17238446d88e31316235a6c4c8c9121e248c5c788e081df02a405580ef00c9361e2d085d69b0b258c487892311c230c44574d83928616844a04d8192862bbc4a04d7f91262c1c6bec5af127d35ee4b6894d12d624bc1ef8a789af31bec381897a9aef25b434d896a9acb24dc6b2897c9aeb2c6c43d86fb10a227ec4498b07151627a42d7896d129a25ac4c5892e90a321ec4ba897912de254c6af869b0dd22142084c97112ee233c47f810911cd35ce0cf8d1c9ae325542a789689adf35b40868d599ab225326b6c9630a9e253a6b5c9530a9e259a6b4c3df12a1359e4918963129e23244b988af199e2e4c6934d6592aa25ec4b489771ac7326c4c54d6192ea2bbc4bc4d5f92ea0f7c49a4d5d8e062bba58dcb1b12da16844b54d5b8d1e1c426acc54f12c1355e374893e9aab24e445384e31279354e47688fd11f623e459388f49aa3264448c4a67805611045334d4f84ae0e126a6c119009e02326a5c0ad16e200726a4c18905ce0ac2085c1290b02042c04c469f833a) (ReplayFast.packedGroup 6 0x24fc2d9883713d62a044a14d658a8a0efc2f68039092e15a46be86250c3a18541448d649afb0a3c6bdc3b70016304c6bc83bf0bda398c4498b071af6369c6ab8b1b1af935ee2f683bf078e2e6c17f8940908f102c1dc8c2d0ac200e4080824d1af2157c28e80c1063a15141df85ed1cf2211c312861d0c2a369c6ab8b1b1cc6224c5838a8b0b5e35ea423c3b9185a158401c855f0a3a03042a283bf0bda211c6d5cd571af2151414782891cd6264e6d3889311222c1c4fc85b312e236ac4b745b38b66264c4714dab92da237c72c89209b4b355c2298dab1b4a392c08685d8908f35e400585ed078e18241e4828f0a8206ec0158e6b1c0207f4449889504ba2a2c572825f1b3a0a246e886cd0c9225cc46588fb033e211a73dc24f049617aa2d9c9930b66232a73cce751aae369c2a285ed077e24fc4a18993106e10dc4a24e758b7e0f2413ac33b04ea00aa18ec40b077239d4310861900120c7273bc6a312290c761ea8027063939d620583b902021cf430786230c3217b4147847f1b4939ce4f58e3c8c6323bc31888a69c7b38f43944e7186ca2342737c8d902e22302736c33904e939ae3968e191502176213ac1fd04e938664928a3f11f5040661681011c3139a647288fd0bb2249c163838e95d32ba43944e6792e624cc4a8896512f2380464d8778906735e458d8e010e52224c4488b0713f236d4419440b935a102a732c30f0c81398e70087289cc323ec1b289248f7f2a0434787be9cbf124c24b85ea9acf25d472d8d669a2324cc4bc8d1112c9397619589188bb3176447e4e5b92460d9447c4e59865626a26d2c8f712420d946d247dd9636369c6ab893f0b5e20f441c888710be1f74467897712fa25ec494868d16791f763ee894288ff25044608919128611fc4774e4f86ca2462423c925126625cc465895111f60f7c1668846840f081c0064d758c76384c35f4d6f8d4638d471b890d1176234c480868f081115be01b856e9acb35944288d6f1ae9392e4bb897112fa233c49488ff19771a4465d4d5f9aae377a537c88510fe2c1c54589eb14de1f145fa49e193da2412205ce5114b20d4c72783d285ff2c0c5458dd5081629e44f082ff1abe254a17fca8b16060bfc725819f07be230a72bcabf159d211e1b288469cab22dc54c88d09ca7249447d89731036232a55ace1302022ad2728c5bf01b6186c6ed8a5d1c9f009c57c4e4d8c3a377a527c93512ce254c47284e1149d392e4998dbb117d2e6e5cd893895f314746168af88fb31f645004e498df61c6a723ca01148a2b82722c69115c1390e37d871b1b6e234c59f89009643067c5904e1f9b6e387c4694e418e361c5c5918649122628044934e3f8e0e30f45f2872899d337945468ce8883f258c485841f123d38f639683990d3638c271dc649165d365e32486cc93bf277c6cb89109c7324444f0890e9c6f244c00f88e49c6b244400f88e29c67013c0064e31921e0d7c4914e2f8242046428d4e2d9c221ca26cbca81122529de53b8ae1122a365c4854e2b81ce2be2080c447020109d613a82349c53153c4834be597ca249a18fc31f1041389e0758af89ad309b41a0440b92e624cc5d18d69081538964a88a871161388e368821b0d95388645388c11752246270fc32b12010bfe47688f511e2129c17f4e1d937a343a63cc90711e2246c1ac8c7885ff23b417f88f89c37250449c893d1a3e24aa70bce171209386670980389c2f0c8446c4daf9b5e231a70ac0750d89384e31d82550c813846708869111fa24244894e11921e242447c4e0f80661afa706c0c30019382e32b8bf69c1323dc08688fc944f043449349c7944e271a703c90106ca23a2702cbc105f50126024800c8407080c31e4dff817a030c6ff802a94ef246c48f8da114ed012e28b804b0a3937fe5ec800c9bf325444b283991435364e1b588ee809704740254d77922a0dac47f49c794de0dac4e34ce9922a25dc4bd88ff0d361f124e3c9c7121929be53788f6938f271c4884a6f91f629bc4c94bef8376083412e4b65922a0d7c494441f8d362b821ccc91106be24921c2cd930e362c4459142c199d22372126c5ed073211b41608dff07722d9420f8d770b7e0f1c30c86090c3a0a3c5f78025049a00e41c287390a8615846fc4e039c021cac5468e029c033804348868f12e5380e395889515ca1b444ba893512a62aa44bc4e0192ea1a6c4bc43039bce2afc6f5424d849a0c0a5f7c01d001214841ab89b1005635e406080f301e2147c14485451bc21cb44498891151627e46f28deb15d624641bb80390ad202345f788129aef0b046ff8b65083e0ee41cc846d077e0f5431086250c2617b4700852106ae0a3c7018d571af2369c58d8d77138a210c6f24e03851e1ce41a183851b3237f2700c357136200ac6ab80c10a3e0a3c2a28da89bff0e642368dff0b7e036a6ffca59073136661448d989bfb094c12682349b3f19244934b65877219046cf8985061a147c0918b649bf716bc41e8839110e217c366897d162225e26fcc30b0a3d37d61008640883f048c20f4d99852a064220ac95511ce23fc13e88b4870f367c100863d0c82111c35f430991f6192447e430386120c0c11a42c1873211b420a85bf0582367c06d800b1b320e1a6f7c50f0c76125c35f4d97961e241a510ca091a4d0e1e00484491b2d0b0620a85bf0732)))) (q (q (q (ReplayFast.packedGroup 6 0x111c356863a879f0cc438d43858d4e2c62139cb190f6a09ca141c443007109760148cec841b0834236840b021106ee01c80c50a3d06e626b84ef15ed04260dc87390212083423681bb07aa0f4c312885106a6147c29b853d0012097406480351aea31ba12ec20d08da06ec1ea885103721ce43128353136237d4126c28f1b3506e612e820d08da06ec1ea862510a2355c1e9800b00120d4c0848521049a0efc2f68ce10a3e14e467580c9006a00cc6ba81b9192e1bcc39f82c319d23804537838484bb083423681bb07aa18944288d57083a0d4c1e781090a4209341df85ed19c2147c29c80c5005637d42a08499007207f439f85411b4e35e458d89c51c02114c421885f0bae065412e825f1bf61b344b741bb841a0a0c29b81bb1ca204241db853d0772147c67584dd08da214400480c9006a14846ba8e010fba1bde49e854f12710a0e106846d021216fc0dd8e5107720edc1e388510dee187400580090a4217b428f80ed019200ac2a18035006635d4107873f192e0a0c11a8351050e33a44198e4113c237b2419ce01110a21fc54589eb13f62b845fa46f799f2135c2a186f701e603d415888328b27230c4a7895111e2067c6c342ff927a129c49541bb8c3216fc084820d08da148412683bf0bda187430d80db003a376c1db828f0a3e03b4062802b1bea0a240dd85370e72052c37886f31b8e2c4c5cd8d6704ea164c17f86e10e06399a17fcb9b127a0bfc2a788931cd5164e6b3894b125a246c45482ff094e04cc56842759ad6293a0ddc0ed0a8200ac29085ed0a8633e46f081bb067609d401c84990936164c4e4894504be251c5548e010da12aa642f89f913832b3c4a141bb8a82002c0dd85211bc22aa424c803903fa097412f89471af20c0c4c9888511162a2c3ad89fb19e20cac734838f1c0227045a54aa99bc2148424d8945128e35e44c98885110e21fc5458ae513d627ec700872b0d9627061b2864911f5264e38d87171bd621241958d9e910723040cf88ee9093238c59f8924907b16643bc48078a3e0a5414b8dc48817182430983d482130834288850f0a8a11b412683bf0bda2704205855f0ad215ac403861b0c4a184c01c8d75021232442a18d57004a03cc07a89931b2a0b6c0c7410982120d0c4d841098a4217b42a180f101ea31cc08482491391201e205856b0ad2157c4e0820d0a22143c2a2846d0a4209342f683d50b7e182430e80391aea007441e89b10a7a1ce41a18807192e21245568df71cc521ee49e8bbb1255212664b88c1128223bc0cf8d80908f23344ba88fd033e358241ec61d0c1217b42a180f301ea20f4419828705620ba443d483d81ea03c46bc85210bda31cc14782491392398c4498891151627e46f2871515d62462416c33b062110264a288c1128624fc48c840911b11f7630d85ed127225144a1894112562aa4424882f152e24f22d7cae7105904266ab893f1b4e2c6c2d7883d110e0bdc144828f0fba04246f5832b16222492205c9c1041a11b442385370ade102c1ea86250c2637bc4418c918e7231be5a282871b352d166b789c7962a2362441c28f0e72366a205c20d108e14dc4d8840b001615bc4e0854508da16fc304861d0c3637bc7008883192e083c394889314721ce414182350af2377c36f8e1a9107083442389c10c12151430d85ed0a6e102c2b78def1736187400e80090a7a0efc144828f0e72019444086f10de602a46b38a4f05fe224c7318a810dc2399a423c9c1041a1514236824d108e271c2b783d307aa150c00586250c2600944418def041631cc6ad49c98de60e9a4e3c84713820834287854508da14841df85ed1afa0f546ab8e130c262c6c6bc8e63138a2242423c9c1041a143c2a2846d0c12187430d89c7110615bc31d83cd108e356a4e3c58904192706106846d10a3186431083d48b67240c45f893111da2c8448b445b84aa09442f543438686270218ec45b11090836205800907720be4106851685f31c9428e8c2d060e31ba142c93d1c422512106c5b3063a151420583b9020209341df85ed05f200cc10688511aae0a14312861313260a1c6ca49938e1636a467489c71cc521461dc85ed0b7e0f1c304861d079220cc428828710f71c2c4ef889315162fd44f68d5290a30ba41a38c90906718746e5420d85f20ee41df820d050a18943098d570e1615142f6873f1b4a398c1438992850b00cc1e8851c841b0be41dc800b00120f1c30e855f0a8a17b4304870b1cc6224c5458d9d0e7e151473188931516150428e89c9004a0834142825d032a06ec6b08e39050e12746c542f98e1615141df85ed1afa35fc6d58d91128e355c6ad86250c2a2c6c7008e6310a220cc4828e6710f6224417c8761168a24fa6adc5ed1b22251c6bd8d5b0c2636ca6adc947050e356a6d5c5690ad600e26c8c61d0c120f1c6bd82871b21356e4f48da70d46376471a8e371206356c4854d7f892e1af26bec5611acb158c01c49fb9ba624922d9c5b308160ee418e854502020efc2f68d6513f618541478d7910f6176472d8947021a24fa6b2cd790bda182430e828f05123784735889311222a2c4fc8de511b239746f149fb877e17b46d548478c3a35f22d9c84708160ee428e80c1185a0c742a28101077e17b46bc8d651cea369c6ab85b30c2a2c6c4a28d7f13f516ce73a8d571b4e0efc2f68289128a) (ReplayFast.packedGroup 6 0x153c253826d0f7221743684b8d97361a8c49589390dbe1c1c56e83df0a9e16d41af891e8b27186c5cd87390c32187453785ed050e3a5464b8945083e396c464896312462e341368e02883f380464b8d110b42164c4498e6b1672107a74ac66f1d1d3a2e48288d9123227b44538b3919770c543aa4bc999762512462c98f0e6e23143128e8917913a1e3488e85920a236449e8919180e2b84734cb9318652f2649f88c50c4a2f244a085ed195f1a4458ac92b127224f464d8cae918b2f244628e4d1629399e351890e962b1b0448688df162a007a726ce4d0d82377a5e4cbc90c4625125e4cbc9131e1cd43134e51921a237c58a80029c9b1bb446c48c5918a2502707cd730e721cdc49f86911c1e241c4818e4d1215383e3488e671671231670788c51d1624fc4c786250bda241439b87390d2239445708e6791262a2c6574e518d22245c48d891f1c9b326c41e4d3f9a7e120a707c98f1ae71cd44a248c5931e1cd474387390e6e251414388c5121a22ec4748cbb120123166b98961118a23d465d891e9ae717b46b988c11c1e356447b8707033e0b3454a4e0f91de067c59087cd137a1fca6b9c921123623ac45e8be513da153c6b9498f931e250269fc04d00c12d86461891b1a7e254203dcb6100f52cb635188d2931f2cb44c78e851bc239324ddc359137537b628c8517044e371a6d1c69112f9363627b8595014d324601a8e0e977711c43444593951639a42c9423f847e2412591c943125624f46c68938931f251c4c78bbb1d0a187430d8b2d0bda0a1c385ce010e161cfc67c83d713522c8c3248aab137a2a2c44a886116723942591cb2312211c2e70089a90e16250c48286491c022d0e47782ff165d26a64bc88cd11fa368c648498f928e2eec742861b165a17b4495870b1cce25147008b61131e37b45a18904931f24e448289430b42262c42189bd13f21d8444a89a9131e18ba733c70b17362514688892b0c92380449e87111271344673389510dca3442749ccab0f31050e17684f700be050c6a54bbb9d0a2cb45dd4e919b2637b25ddca6f17761e62747c5c910a2060c6a34e8d951628e449e89390a9e1f0a745c6251d131bc453b4e878c4e13c45ae42a385461c5a03dc701118201ec48c423f928a2304477823f12313a165968e799b0e24fa596ce791281205e2a78dac85772cb403782d10576205a73cc73b1cf11dee3bd86e69d0705740064e798c3218843788a77127e343e30c8623120a370c1438d0e947b0f7c51e4d0f8c4224ac49e85990c46230449c88ef07be20045468d0e81eb0a2c14380f5044e147c28b80ed04ba19b468a4a779cf2136207ac28b19c213746e38831048a1464024844104ba150c07a818e8d3737e434d8a769d0322145ad4e7f9aae251c48c8905128624fc73a864f19f9364e6c989049cfb13b45078e7989ae089c1224e758d36250a734ca8f15161de42d942458a2e091428f4e5d9516176a551c701063632c41ac8aa29ca726c438f818b0b913946487891312221a3448988bb150a2402722c491089939064ba892711fa2c844664e3992e6249447d8b2111952fbe0058bef050538de4b28133116126de49f89b71281032601a80090886032428f49b78d1a31a23d8c359136d08de1c78391046e03ec3d84b239646394a4e2c49509222712714c25d0a3137ee5f98c0d995609745a54225844a26725a5c44919562d2c10145a58b4616943a386c5181a131a4ebc5a113ad37de22382289be7111c4384ceb8a32165c675814316e505f6173817d056137ae3808d3c9bcb118c28f4dd991060ad447749a38e02268a6e9c66d07a5308618d870113f21f5465882fb0c8a30826d9c1a30e8532be4a08939107a24aa629c905127e250c3278cb112312f566db8c5295df080431e41018892040203ec07d001908e64de8ae50d2a32fc11c86cc94f729ec5ea41e18c8e1c0c7318aef0f7e224c0ca825f160e32bc0f04da9951a20426d2c7071015367e1b38ac4883f38a420f4d9589361b426c8c97d1252391448a4b5d96ba1e626c5c8a11146280445a4d87928a04344a34d8190960aee57f82ba96cf1c0c5b349879362143c6fa41ff83fe0032328c1ab007105d6328898702e9354e296866116190e1637d85510aa61df46a98745070a1caa191c66306462d6a699cbf7120907fe1e981ff0071080e0058d3283ff1abc101417b82f607fc11a4d7b889208a26b7c44907a6114c0dd4a7f804626844048a7e9acf1a941f285d494ff26242558a7e8fbb11243ee4d6188ee17526adc5790e49354e3be8b809a2f1bec2a8855313122684297832f0e352a860ce86a7197d0efe4d8823c821317b41df8aa1021116c673785b099db33b40c589b116d933b6117866f030615e42208d149377373c5348103008626ea65cc2ff0d95324648987c511f931be2b1851897971b0c44a4bbb889221446558b4b8a3e03b43db4ae780d21b1203dc31b00f52b462de86710f6e0d1c556c05f05612aa634888f88987001426149a386420bea096c12d134529be2dd8108949f291c68b86fb12ee23fc49486911a35291e39687290bb21a4472d49c5877a00324a7c30b0886147a496c19f19722e9a428c449077a18ec24a8d749067291c39547dd87de0ef2356c5190a2e030421e802a87db0fb400644ef98e6150a229c6af1795107629a8df287a7)) (q (ReplayFast.packedGroup 6 0x164c37c875f09e6006c24e88c50e7a100c385897712fa24dc2fa82871a7a33a2385c9410806085407a8593118a1274143873d0df213cc3af801b1a7a1c2c49ac9350bf217d44664935926a17dc45f4d3d851606240f581e704ee06f2606c92b128a250c47784a70bea38ea462c49d042a03d42c986f909e61d7c00d87411d2e231448a89291b7e2b844498a8f050e25dc13c8b2791fe2c8446748c58b2603d410a875f093a1d0474b86f909e6006c4828941127a246445389431cea0c6c1af8ae1026629ec44c82d90eb623041c980958312025224ec49d128d100e10a80f50b261d7c60689d502c20034029805113fa100c26e449d8b2603d424e86fb042a1cf46f0875f120a250449e88d9125625141908691164e30344ea8161001a0a4c6f6852111892c9e4a28943164e378a24ec21501ea164c37c84f30ebe251c4828941127a246446c88a71b6e04cc16a8741063e0d7c53d8942842b085439f849c954b11942e142bb920a250449c88a711de364c49588c1110601bc1ef8d0305761f343728e1c893b251c07a82151a7a1274089c2e90df6250449e8939128a153c3488729112628e46d9892b154a1b7c0898e8d850e23ba089c105127235540894aa592720a1c5524a6b897a29aa552c905128224f447789451b2620042a7889311222a3c51c89f90f1a2a94739cdb3020a24aa6d9c6910bea3a32552cd55114e2a940378a8707c60af425e8db29bf7171c1e387989a7b251c49c88d9120a085407a8d3d0e7e1cf46f083210df6250449e89450a9e1a44394889113f237ec6f14d3d842a1cfc69e427d8df6250446c88ef128a364c453869104fa2a443954d3d928e241449c8941093a378449e88d911de251419088010d22231444885210faa2fac1d64cb38f8a23d224ec73d042b08544a3431f9d4a39ca10ac31f050e241448c859301ea085418f873b19663a9c69e849d1d4132ce7488941047e127627a8a0684f30624175828b03d6079c13c81bc863f241448c8593042a0c7c74c8e9b11b20a4c24e82e30df2163c1488cab00191d7627b8cb2863f3a646f08215120a24644a0857709fa36dc46c88ef13da2514348875d058e037c67e845d0ede197c18f4e9b9bc23a9a63ec8e518fa3a6c4714ea7928225144a18e751d37192467e4e998e760852739c6690b86171434dcddb186d09c66d282cf113908564a389410e8224142c980f51d32085474b86c109fa09c416d86f9005f1bec5cd893d12722464495831b06be153c34d8a3d1ce6224436f887f104e1f543be84a1183e00ba74bc6690b8617146ed818b03063452138c6fb173624f449c892b13da09c436f8a3c842b1d0448285930d82378427e86a31d2e0bcc37c8db71bc21bec49e89391232236474d835f0a9e14bc296802f143633d410a88910faa268a752c6690b8617146ed818702fe3452751c18313a93a860c4847b13aa19cc5a54e9f9bb63a76709815f0c813a662c98e991d3a390e27c8e429d3b24141438c169d3324146f085930d463a5c701c4f9090909c649e89391c0614841384e978df63a2649e893912322364453835f18662e4c50d4e7f85da04126c3c2f30209305e4f688ef1232229c167893d1272246447788a7182e28243d840f5927e250407a8d869c870bb437c4797858e1e5a3d8c2cf0f6103d639d80f49b4b0b1c16588a28a53307c29482fc90eb24fc46c894510ea23026c0c657127d34f611f8940981f24644f68e8911dd20262fa892e895724fc3b18942870b39e44a0421b858a086a07ac9411cf2250449e894709561cf407a880907092f162788b7309b124363bb80de90130b1416d82eb05da1eee74c8904895712ac49e479781be19865478a6882df05bc06f44ab9282251c255873d01ea0e1637d8d57120a24fc48c88d906be14640578a331a7a1f543cb86610cc62244445838518791ed66d288908b731bec6ab8905127e24e448c8e9b0636153c297852d19ea198c01744ab928203d425585930df213c41438dec8957251c39e86c11aae164c27e86fb0f6a241449c893f0a5e14b448c854f063633d4331802f0df109c628c80af0b7100be01188090ed61eec3a2878b123224e42a78c3d11321d6c44b882f11221f544498a3906be137c486840709f2205c45381bf026616141c984ab005e09c2486c93912560f7c60784cc8f6b1cf474b45b98df623bc48c89ed19960c6c5e240f5928203d449e448585e61be207ace9f0e7a14842c980f509b2135c37c806707ae121448689011d3a0b1417582db117623a42f98365033e36042dc44858b2603d437c873d0a423a742c980f50df20b1439e821b85d60b6c1768e98842f2e2445c40f5920a3a7c279873d0a42355c7218e9f09e613c437a873d0a421b046ab8947127e246473f88a712560c6c50087d906be391c07a81330be2221444584850aa61a9c0df8b070eb62c641c987b504e2086c10b89da9d3f1cf42908e969d3b355c482898f05e6390a74dce0312093a5e74b89049c87251c453891911b2390c62b8c329d33251c4f688c1114e24646ec8a090f293a5e6ab8e029d130b3c60b4e03928e24e448c854f0fb1205e4a388c11272229c40b8918931f370c48248c5928e24143ae88ee8b27263c39b898f118a186c74487390c32187430d85ed0b2625144a08d1197361a445c689071176240c485890107be) (ReplayFast.packedGroup 6 0x15cc09081170d051ed63da8e3e97b70b5444f485b8a8a0a6c48c89450e0e0d7c71f8e89112622646d9875b1256216c5c784f905ca2d3c460474d858e335c150816d0e992f1648c8315118238843ed8854965f02745978bc18e6a251a597c9050e021bac2a284fd123224e449e87d9187a33d41af852108ba14bc44988910eee27e43ea84bd0806307c05787450a3a1e2c24780b901f215ca56cc5390f6d196e32d817313b5169637285a48e6735e4399499985ee26621cec64707392a863828c9e8b5b139c2d6483d8be220f253bc3fd1be128f62fb8dba886b1c1421a43018e020c02436c4e110d928ce2d08c02873b1c0c1ce455b89c228f20e5c2cd03950f6e2ad83da87cb0f9460049678e0e2cba496c70712cd08e62f78238907f0b4c49641b987fa06e237ec6fd1cb1022608c80888e4704146a541758dfa05d2191c6e906451c2e2f98aa08d3f002c6a245938b421a7a22fc00b1a4510ae2718ad8883f173470044038e0228ca1e9c4e1107d09c61c4827086cf0c1c7134111822238aa182c3b906090d4e1198c86834326843a2898903421d0a15fc66f0b89068634a81a10bad077e1b386a70e6105ee2a78b6681eb19a41e9409d920a03d420f87390b26100c39b809d093a1c2c0bd8a77050e37b40ef852109e6137c4a0893d1232229c17f86910266161c50a8ae083bf100c4a2417b89e2136437c82451916117c1a9842a813b250404e82b3080603d439c87370e1625142628e86813b100c07a841f0e72164c39b870b013a29dc2798945171a271c26289410d223a2c742409d8e6e1ce427884d909ae1be412283ef08be110415f835317b6266c04e82f516e6077c28c89b10e461c7c0bd805100190afe33780db00a20afc0b082988e17100c07a841f0e16164c5c68945128224fc6728cae971b19bc2e18e9f0b891c2e2c9870b1c8603d438587390806251414389050fa725043488b8c8e1703d420f87390806164c3e9866f0b8a1c2c7018945103a18f43458cdd18f91f4e20185930fa6380c7288e4d12891f4e07a870b8e7224143838e88893b19bc67685c4883f100c07a85930e721cdc3e9841f09e62d9426c84d714ee0bcc17683ef07e61c2c5a2441f883e0a1c4a087d3083e0b9407a85930df213e439b84031b1e1ce4700849d192e25145e08bc51216241c4888d6312052f165f589669783247c48d89fb1936245a4b3c35f15c22f046e7480982fe003220fc9410fa6259c1768809020a20242c980f508061ce439b8967093a2e6c5e28189126a107a5e2c5171bb6171a534c2ed1ce520262c980f508061f4c4b3894505da2dbc4044967920a250420180f50e721cdc7008b3911321d6c44989ed0fa6251442dca8f123223644778c691b6629a442d892b00ce337a3e9c49d01ea1cdc39c840312ce131428c8bc505660a1c3e94c0589b233fc26e4967980a0a1c4b34bc5978a37b2602c905080603d439c8e01171b2ce458ac893151e26a649c8919114e1ec4477496781ea1cdc39c8b14893b03d439b87390806164c4d8871f093a259c176828716ca2b4c48282ed128a380459c8893151626a2404ce0f0bde20224d4c941127e26a46cd87f3030a005c6314967893a03d438f89b10b26259c569c18b0b89259e24e80f50e6e1ce4201859312ce0a1c4828c97128a38044a08943127e366c2f7864713de13c45a149678a421cdc39c89051c0235544b38a319aaa24f449c8919114e250c2a78ad3199d259e4b38927116635ac5698ae0893b03d438f89b10e6e1ce42018593093a28c46758c0519ba30644a28b8d121e24d46884b8d971a2502518c49d01ea1cdc201859319d6301417286f909f228c2675c0f50e6e1ce424e82b308062c5426287d39c023a1224ec0f513621c7c39b87390806164c24e87d318322514674ce0118fb24144f68b3911262264547875b1b1231a648c88d919e2376260cc1870b891f4e5a282f30fa62d9627986f88fa72d1417989450fa6005c4d447d3938e25144a0893d1272250c49f85ef0a9e078224ec0f50e3e26c439b8739192e100c2c9849d082217140c382f50ebe1f4c487890111d222ec488893510fa24b23e9ce01128a27b459c889311322a3c545875b1c72361449a88830fa5127664b80f50e6e1ce424e4b5d86be29ea58acc97082128c64a289a9928239d449f8ce5162919864ba8e011351127649f8411120a100c7008945192e27b459c88931122226454587610eb6361440883d71b8e147c2168c6912851046744890488071cd407a4215946224e207ac215080613b407a8b5d1cf903d610a8593080613b437c84d9057e085420184ed09b2019c07a85930e761be439f8cf9093a39f4028829902c2171c2e284110ce61074675449d9bc20b1433082f31bba251471a849d0c922404469845711d119866f08661122a25dc49488e716ca22d447f8cbb1b21198624e890111a6244c47489110c92115a24ece0118322ce463e8cfd1126198418444038806127417782e91bc221ca24ec403042a127437a8b5d14ed30664f688eb1b922a965488b88918b280462b8c188e171c2c12247bb8f7624f224ec403042a127437a8a768f2f2504482893d1232229c4a18db706be04cc53d470b87462a94226449d842a13c44a38403042a378426c8067093a0b8c439449d920a246446c88ef1b261e5a201c21501ea))) (q (q (ReplayFast.packedGroup 6 0x199e4418d5c80ab199c39e80548ccf00bc02a828f0e722504009893d11b225144a388c111de220c34882c90bee1bec587866711260dcc1b88a8f15160ae40cc8e150bb5199e5498d6c8cab03043db460585e20412197c3650df62df451f89891a2e26844458131065e1fa202ac02f051201522eec919127e25144a1839d118116be700873084431ca437d8929044223fa2d2c449156a21447098def19c115f601380250d0d10ee4a089451646251a103c6710882384c6ba8ab51bde10ec28f80c7040d14ce2e4820d0b89015602a8938870f26c41008df5070e1156289831087c717d462743978a420e3c1ca83130afa290c392429d86c209941ca4267894e31d436842219ae2346a0e2c3df111d038e30c8c3a80af0b1c071890c80ab1d340178941038a0154449869100ae246210fc54f1a35015e02b893c80ab00bc3a68941038a1a44017874d1282071448c8055128217dc4608db31256087c2428d54843f00bc49e89410bee230402b88990eb6225c4178db31256153c46c819d090a229a0cec2d5026616143648397072a0c9c194809786d2367a02bc54f191501563a6802f128207143b78db312560f8c387893d0a9e2a2c51c8a8f123223642d584fd00ae2304169826d0332025c0ef8cdd114e355402a86dd0dbe175c2ea855d0992067457341df91820b4c47788831715015649e854f1232229c0998055064e077c194826683bf12942d78c2880ab01541cb87df13d61ee463681df0d89025e54285a510b9015e3a6802f128207146d9892b07c624f42a78a3911b212144538d5500ae1b7c5438c8680af246449e88a702660b546aa870f0a9e1e1c2d584fd00ae087c1108267012e01bc64342678ed6008c42b88230cce14cc3148a3084431774614421f844216943ef4057923224f4453813305aa35546d9892b0c361dbc3c3821f0652025c02b826700de0a7404d825f11de05a40078a70843f1c3c49e854f123213f4453813308aa087c1938023104614cc2c085dd904e16964f58c8a843f24f448c854f114e04cc22a82d504ce09ac10f4455894a30a400a86ca843f06fc49e854f123216ac147821e87c71b043a042678d9a2bcc1cb421f8ea21e043b5879b14722a3c3b788ef058e335c15081770b52068c02c808f0c61071646c8919127a251439a8de1128e07144428893167e1e146658b0f0a4219144778e7502020a545f841c5928a1cd44a3832b0c321dbc0e28e750cd217140b48454838b2a2c51c876f127a25142a78735128e1bec19582f709fa2c3c4488897113227e43b0882f0eb62cfc3c2883b0a5a087c46082d3186a23bc13385f9125633744538d5502661eac40f839f0b0a088413081c506d229fc2d284770bb9099e5458a390a9e16ac3e183e31256099c66e881f114d087e4a28735128e2c3c44889f9167e14b429086fb10761e143b786190b56326c30286450656087c32a8cd7128623bc080829310121712302c1bf151628e42a789a10ed61d1442788570c0a19941ef8d1f0ffa29ac0d18c869937251439a8947161e22444fc8b3f0a5a1bec41d87850ec22a2c3b7854f065616ac17b84fd07c6087c22accd7190d0f8e3b580230f66215c40286650b42357453c8d6703ee0f8c22a474d8e9a2362097c12f0b012b5609585848e9b1d340178939128224f449f89450d22153c2f785991232322c4498a8f151620446b383e3190e0d941638ad49917346c643c28f11dd121627c8625090931f622481ba98c711243214c0384ba2eea3a6c73511b200bc4a38939138e250449f8599051e2464195893d11de2cdc6658365121a1d542978893097612f43b7874c921b1bec1b282c7121930064dc8beb995634225b7c62116dd2cde49c893d1232251c4778ccb148a2cfa534ca6912812c4e70488fe94d31ce473c423f847e24123bdc2cd171508fe46c877b0e6e2504143873b013a151471f8893151e08fa513c61d08f508fe4a389a9047e13dc42dc61d13dd205e27a88248ef71dec4a047d3944e24823bdc7370e7639e22dcc707166d086e0c4828b022707ac0f3824b037900be13e802f1282236439c89470e7a1ce40898e78805f2504017890481eb22f451e88ea814f2a1c3e787b080b71dec543402f813a151413e891911b230f4449802f0e6a251402d893f050e2a3c53489a880b70a1c48c835f128a15146608c3d112636cc49587d317d6220a017c741127a027427e821b127e18640178e970cd203d42e185c508f615cc1e583c70306062c40b8121022e003401582ed09f2016c053402f850e1b044a389190a8a30f44498a8f182e23bc1768b2111822fac0178b7084371b044a3893d09fa16ac2dc821b1a1e1be22adc4f9140d14a62c68b1281c7038c5c5427d920a09f439b809d04fa151439f857709fa0a6c6f08919128e0c5438387d906be33d461e845d112227e43ea852884fb027442d8941120a1b84372855b0dba1cf414d86a30a8a24e44a286910e52224c51c827d1c35156e37286dd0dc20a6c4828919127224f43518e8906be2fac2ad892a90b7250404e885b12721cf42a2829b120a251438386910e52224c6d9892b0e7237846ef827d97d615144a28691120a1c1c394889113f21ce44828707053637844a3832104fa39245fb8de30a4219140808bf2965f2914484485b920a2cbc42d809c97d713e400b86250912) (ReplayFast.packedGroup 6 0x2742a287b511262264547875b130e198420d41ab808a0124084802f029202742a287b511262264547875b130e106c0d5875f058a24144f68dd8842f10a42138467096506ae0848149013a15143da8893151e01140178049112a2b944bc88990eb62a2c20d81ab058a150410b822f0f7515060a48045009202742a281090f6a22643ad841b0dea06aa10bc6910b66213c3a0849d1baa2fd471c83e314f203d413683d7042d106e4b189231c62232469388ae8357012401781490212011404e85450f6a224c547889515ca25e42d98897105e2a2c34881ab0e8208be53786910b66213c74a86f11baa2fd471c83e314f203d413683d710fa085e55382168357213c37c84df0e8212740d58dd501ea129c2c28c510266226a024c049005e13cc0228109029202742a287b511262a3c117854105da1be420d89879c82244a20dc7b511321d6c4498a8f083619866c9893f1106330220dc9231c62232447c890f059a09b45c4839500ce049c26d841b0155150648c8e51138e1a8c73388bb179223a2117c149013a04240248045005e186c73f89450e8233a42b4866f057e35d40b0818d0a1e08ba024c0450212052404e8545005e01243138987096b0bb45b2404982120524022809d0a8a1ed44498a8f0b6622545728a8b109e007425a802f09e60dfc2b58a0d05da1d0437c8a6f05163a5472986610a8238046ea84a70d961b44322825f0e4a356c1a6834b08e6052c5f780ad009202aa506c1090292011404e8545130f1ed44498a8f12f325046c98c68808b0524084802f008a13c450384c3013a151449e87b5125b22643ad8d931232229c46c8c3112091ed670889571c0e1cc2261c62507430bcc5b242539232229c16788ee83c31874175821a83570e844924045927a0524022809d0212151448c8945114e23bc17f892b120a04cc48484e70f8101160a4809d0212151401784f305e62d945b885ed008a325c700893f128a250c48286471685068e48c82b711b1011626284fd008a0a2c4a085ed1b2624fc4a288ef05fe241434889670e0e1914578820d07ae136c418807c808b24644e389411b2624fc4a288ef11b224142cc8cc10d221c1c3da81a3125a2bc41d88045098504263a08149005e04240d5825309e20784143893d12f20b144128b4492f324644a08943114e23644828133062a2d720f0c4f101060b945b281e10836136a129c109005e052404e854512f213cc1294979835600740848149013a151401781e104a7246449e89451282250c45382ff125604cc27387aa83c30a1c04182e503630a4c07741ab805e06ac278865083570b8c084802f029202742b585690a8a078427984d3003606ac2f6861d036106ae01c81ab195a0b0a0f0c2e30292042464b802f013a15145b886f9163617b470089411cc6224c54585d507ae136c04181b1850e006c4a089c7127e25140f08942821300bc08484f10ca2052404e856912f20a1c2b58dab036224fc4e3894504a61a8c485425391b22f1448241b189e2020c17284db04a60a4c1f781b1001925e633782931aea0a44498c449001919461718b4e8213052404e8545005e24c408482870c4e1944450c2e516c9194649f89c7128a1a8c4858901120622ec2d688a0821300bc0a4809d0ad615a417181090707134c328825385860a44149838304a6096c631800c82130b8c0178149126202742a286f9050e271c49f89451282241438385ed0d2216643948893160e2a2c08485d507ae20c45f94931813a15a4143866f171a35d453782910a1e17244d9822f845e2db20a4c1490e81213e49a897511921804498480992f6239c4bb88cf107e23fa1c3cb73033b147c679851882930e1c0ce829710120a3c6cd802f09e2250427984df029215142d78897105e24641d0893d128a229c17f81330f550e864b28e37174616120a4c02f09e213cc26f82971bda148429d83a1135e0f5c0a443a191de2c6c70083a11232250467285d5141a213c4b6c365111d213e4b28e371746161a1d0ce0112d624844b788f7125e0d942fa884e829313cc278801b1b8e13740438033023e0c4414a828902920e840de8c76921b145c24c853b096d20261c3819d005e2024147890d0a8a15ac04384db07ae16bc408c8931516250449f88111289243626c84a916e6021c28f8519006a33ca458c96512f224cc45885ad1195223e62a8a78909f25ac4b68a79151a2bea404c19d070e00bc4a08919127e25144a18e750c8e17bc14788ef1b360d941798de916ca22543128ae519711ff616382cd116d0ade16382b68f57161450a8b668b5f16bc72d85af16ce39820cec289070e00bc1478295052e250449e891911b2251400689431cea23bc1b282c70e062bec02a8895112e22644418ae5105e1d6c30e87ab0f721fa426f84f309e237b432288a705fe15140ce86ca85f30be4392843d135d1fa62e18725079226ba3dcc53d1362211460c47ab8c3a0a5c14a828f16e200341798063095215ac0a6808709b60edc2e188450e421c7c64444a989ae13641dd8b730a3d0e1e1c384a907091d3626b82270a2d1b2612781e88d8b11bc1ea44a9852a0a5c00684490d8a265c38f84a88d8b04044c38acc870f0e1c3a04655956a195428e4387840e19bc4d783870e49115622a8df4805f00bc49c405595261caa010c0210e3500be02a8289005d)) (q (ReplayFast.packedGroup 6 0x379a045c28f052a1e7428c80c10a2e26e4045802f011a0034221843d0d5a12c411882890c3a2b5c1d2801d028e13dc37980a88b230f7c2fa896c89a700bc6008539083a1edc6fa8467852a0b7622489aa8463171c11885c2811700bc39b808b070908be442887f151627ac4fd813f9c02292209dcb1311f1022e0178737051e031409f813b040e35e4045835712323804117408b818a0a5c04581250b221462103c9ad006600d463e413b805e1cdc09f80c5027635e4700820706ae2464117c72b1126224454589f91b3a31bc2908aeb0512379a103c28f018a0a5c04581250b2a146209dc03500661afc103822f02761edc577802a827f00bc09f80c5052e13dc13c801d0a32147c14a85391bb60a240328bad0de602b213cc2f316e108be01a80330d7e081c25885970a7210743db8aee805f011439e802f10120e12017c045005e09e439e822f013a15a42a2873908cd09e6022873d008a29a41178279192e011439c82dd1c02250449e8947181a241216ec0450e7200bc117809d0ad615a416e82871b950b7616f8b7109a60b7401c4279805e08bc04e85690a8a011439c82790e7a0e14233c4f10ebe181430d82df05d20bbc6f089451cce1a8c00c86911b4238b445d88e9042e224c0cf85f707ae397213cc0450e7a011439c82790709103e47088e71a02237a13cc0450e7a09e40228739045e119c6e682e905160a342078a6f1d1e1edc2de8349056203cc498804a881f00bc022822f013a1ce413c84671b9a1694146828b05d215a437c84d1001a11244188d75079217041a382b1081e012a2d2c2e916ca29bc5688e8e88cf011439c822f013a151401782ef16e21874279801b03c237846d5827703d2065412882590c7a19142338e170df61c6443f89eb1c59119e4bb88e711fe22d46d18da11aee0dee165805484f3011439c822f04f21cf41498291001a11242d28c0315f2009c012868884f3011416f802f045e02742b5856905260a4413c8a6f007200341bd844910621354233427984f200bc1488045050e0b7c117809d0df22eb42698ddb1b560dec233c2c304a209643214279805e011416f822f013a2dc426982dd1b5508be017822f0ad6199c404828f008a1cf41c284f1052a1814233422f805e199c2788809045e0a3c02282790e7a19aa357ce751281199e14780450f7608bc35785450e7a213c4a0866712851f7655f8a788d5f011439e8809005e0a3c6f6825d045e1eec1c285b3052a0a240c685c514de26ca2d9c4710d0d08be022873d005e0114404822f0b660a5c2b584f1051e0a54229866b8c0a0e122d9c4f109ae0fbc4d6422f90120a3c017822f0cd616cc4d6466b852e0a54357866b1ade0032117c809070a00bc1478809052a08bc10382970d5e15ac2b480450fba00bc1478809052a08bc10382970d5e15ac2b48045067600e4102800d0622112428886548d5f00bc3578dec90131ce4022480386f21f761bb80388f77004c0224797806a00cc06281bb0416118c41646af8a860e0e06089310a3d042639e8384809327ac4ca4045821202742a280450e6a01241c189411b4226544498a8f1b26246446088ef059a3762213c915164e24a21c1c049008a1cd40178109013a15140ff8da1132a22643ad893d114e251c607890480930a1c02441ab912227e46298946809300bc084809d0a8a011402487351bc206ac0ff8e770d461bec5968919117623a461a899483ff188c1d041ab9b4224f449689948093042404e8545008a00bc0d589c70706109c0ff8e770092314a0ffc62303fd109e39a8044870706ac0178109013a011439a83830212263a1c1c56b0ad2188c17183830df106ae0178109013a15ac02286190e6a37840d581ff10e50c7e20d893c83ff0e844a387971232229c16a88d88357186418f80e30cd20a4c1e381fe809321fc4f5804912810426144828f084e011408481ab0d5e11fc49f46af8c421a9e14b8295001a0f1c5d6454192ee239c49488cf19aa23fa0d5c02f084e13c402286210df20a3c08482f50e6a06ac14a8541135616ce2248dab0d5e311a2a0cce109b21f7403e442785120424213828f128224644a188c111de24ac46c85f9107d12a64bb8929119e24dc2fc8808884f0424022802f045e1cd42138947051e246449f88a711de2364737825306ca200c06f4427808a1cd4084828f128e1bec2138545123223044778db911b1109e01784f31bda135c26c825d044e02044ee851f0182299a084c02f008a188c08484f107420a3c14a84270ad6119e14b8453801a021c5b14427895226aa084c28902110fce6ab8b5b065f250c327893e8293371c28f4109851e04240a4804482e727e44fa41499282188c39a802f074224f46ab8919127e229c477892b128e2364129859906ca17c437d838701be28143958803160e1a9c0b98a6d065d042601780450c460e8439a828f029213c450381ab1af209e42a283f30212396c39643f3923223bc1b283879bc2229c4a388d906561d5213cc4d709b212a41f9838683571dc40714149805e011431183a10e6a0a3c00d8279029222643ad81aa883724ac27388a6835706ac49e4149808a00bc0a4822f81c619a46ed84531cca36ac28f41ab923223bc1b288a7128e2364195839e8293246447783651bd104265b38e1880932d9c4a14045808a04240d580490292) (ReplayFast.packedGroup 6 0x146406287bb0fd10a0e14b8207070619b210fc73504ba08fc30785e70bc61acc649820b018a0a241aa8310829708fc14b83ed029600d41ff84d709ba13cc147808682970a5411f814b0e720fb414b821f09de3384231828289df0a5c11f820718062faa10fc2970c120a5410f8d390a3216bc42843ed847e052c39c829707da16c427782950f2d0e2e1fa838a8f2f08fc0068ce10b670fec4c644ef806e097430486550f2e16cc2e285c302ba11b410584ee8f2f1ad414a8b8307f600322d8c295100e08fc0a58739052e0fb412e85b3121a369c6ab8521001a1e5c01c82890b62184c5cd8947161a22244178939127a251417f8c6a8b6321441f88943128e24fc5888885160e064c4968a570b6124b617781ad04ee078a486c6090b86214441fc3b71359201e1f6823f02961ce42d78c03040d16be10387b7018231cc31b851e87db24b41f64513928e0c4c1f9887f13d624e449e8945199e250a1f6c14b047e145c28c80c5180200e44d687390d5a0eec42888490c1236643408e6c829708fc2d7814b07da144c14b8c0319c220fc1ba8806907f08fc0a58513052e16bc67083ed1806081c403c29508c709740068d39077a118c2a18c7308b6082a289c23f02960fb42d7851307fe135c278890c8a2714ec100828f14fa0a544d6821f1a72201c289885087db26e4141c519043f0a3c14a8d391b8d052e10f8037006a16bc11f82830c260fd452a848b1262052c14b83ed0016273452c838a87db33841f6414b926208fc10f8037006a0a0c3098a550d6a1a2c32a81950e9a14f434d814b051e147c6a682890d06250c38188ef12320cf6138883e8507087c11f8931067a16bc4868037006a26b41418ce10779243611f8037006a14ec1ea8295052e26b44e283fb05062432498c21f125b26b401b80350506145a476cb3711b1081e1038c670071087e10f874090a3179c2f182590d79212630a81ad0bcd211e1f8845e8a2726c410083bd0a260d0c1dfc6bd1825087e1df8201043d20fe1b28054877f0efc10fc21f0b5e1f76144840908ab250c3478944843f087c11f86150fba08044d683f1107e179c0d681ba840314ec4d789b10a7a265c10084548fbb08fc30a87dc9043153c41048098df210640f447dd8a2e146440489ac877f0efc4e186770e49087e11f86150fba148429e828f052a0a5c0068813043e20fe4d883bb0a26178c1a186bc843f08fc30a81bb035a17943458919128a2e6c4778939127a0bfc669821e904328ec10f4413882624fa409c99715991f7630a89b90fba145c28c8809877603143f4c5e71926178a3eec401139a00322d7c23f0c1216bc1478295052e003469c85e70bc6052422f81ad0922112435e45af8b5e1d023e9c3f1078e20c23ddc3bb001916be11f86090b5e00dc32a874d0d361ee428b474d892212342f1469b851e327232ac5e5092a179a2d7c23f0b5e182432a89b10ee208c232ac519018221142e18725079626ba2d7c23f0c1216bc32a823f0c1214ec4d8828f04620f346e0845e8cab26e428c80c1108a17142e187e91b823a0c2f345bd8cde0afc34d85c28b5f08fc304869f0f7226e400686ad0cfe1fa2221c27117b509f631282f3193108f60148535047908fe017873f013b00bc045855f013a1cec144802f0116157c04e87371bc20e142af8cf9052a08fc1f789aa847f0a542af873719f20f5c276874d044e148429c841d0b7a147c6bc80c7001a0edc14782310bda187409f844304f9022e017823f005e1cfc017873b011516862d0862e8a8317dc542413f9af225dc4be8929119e23fc4bd813f151a28f2045c2890115119e4b8897d1252233c1ce897a865b25dc4be892911fe15044678da30ffa1f342fb819f137a175c370805484fb051c44889f9132506f6233864281cb17dc62d408b8b5e03943dd808a81cb06f401787370116186c27a86510caa0a5c684857709fa0f1c2e182310c8a107435686870a8a113c6bc8de1149e09f444889f916b61c5c0728919065a208232ac295135611241e3885115b219520dec08b037a1eee30d86a68f3b1a4402a41bd99ba186c01784f5002e0bcc0de8033052e023407741bd9a6205940de408b805e1cec04547338df61cb45228b5a8cd7246419588d88ccf1bec5594457842a115a2e0c41d0d59162603788a28953002c5d6427d925223fc1b28732811700bc045823f84fa1cfc11f408b805e1cfc01784a90b12022a2dec2010f6e1902254c4a90b5f0e1439b802e8b4b1c0c4a14529950a2302254c08b0a8a12a414785a5102512a601787370116158c2a284f70b4a09e46bc801d109e0a3c25485af108e224c54589fb0b7a0bb429445bd912227e44498a8b1bc2379c3c286fd061230d446545a5852a0b7432a45958462269c2e1408b805e1cfc045459193822512269c02908ca26ca258c6fb106512a64aa897712fa24dc494897b0b2223fa181c41d0479022e017873701160e12117c7d31245051e700872a811700bc045841d0a42134c39b828f05120c0c30e81870b8a19146f08d79028e396c2ec8e61128e1c5c442822f151623c44c588ec8607213c6f08d791c0212a418184b11cb61764730844311822d8432483df18b6245a258c4a91c0235e40a3872b0612374411786491091110e72d85d91cc21f7456741479c021cac4498891151627e44fd8d9d0f0a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6f414b800d089230b43e981d7076e171c2e18bad0f6e0d4c1778c73074e18d435041d78e72179c22f83bd05de0f245b8833b0a8613ec1d380f303ae02920dec065018a15ac06081fd0e720a242b180350a8a081c0de8401077630b4290825d177618ec3458200837b0314060828f052a08fc01981bd0bcd081e14a8207135508066f089470df61ca444889f9128a080449f4207818a08fc060803307e2179c14780131939080632b8b0c83fb0a5411f80c100ca03140918739022e15ac2b1803303fa18242898b011392088c10541fd818a0a3c11f8033018200d435e85e5037b004c0db40c5818a08fc0de81fd07da00e20fec23f00ca03140fe8201037a00e40de8615040e397a100c1910fd22d7c2b941fd847e0a542b082dd1ac903160608739052a08fc06286090d0208340608065040226b400485b3007207f469c857284031cfc06041fd86ee116c1de8515087a20b2062c295047e01940c8829701821cfc18140c1852a08fc03280c10c1e064439a8289018a08042b181fc843f24a41b288fe84030b7401c40c5847e0304144873500ca08040198563052e003406283bb185a09741aa820b1601031611f80650182080406281230ad60a3c39a860f0512158c0c885450bc6179c10f868b032a14742168bc70b6208844498891151e1d8447784ab11ce331449442019356183c0c880090e760c0a0c8c493092e178a060c295047e064414b80c100ca1514147823100660314091800d04021af417c8c130c120eec12a8c2c840308043d342f983220a3c03280c1046208fc14b800d0066151435e88510bca0eec0db8c2d0f72095629d89af160207b42d28e6b127e22443b0894512861a3c4e74231847e019414b8231001a00e439b85731a7229dc22d82f906860c444d88255135d0be611f82970a22145417c83bd061b11bc2054255887a1472118c7370605064614a823f018206443048255046206f401c8307852e00342248c2d180618ec10685df1061095611f80c100ca08c46b281bd8d6e08140de423180ca08fc0c886090c2a0a242a2828f1af2378411882551b6a36c418388e511c6234446a88b706ca0e72183c2311af209546d38d50832306443a043038ae634e43f441fd852e00341478449185a14842b588ec832308fc14480c100ca158c3f48d6505ba35e40fe8297051e00341db85c30c8a064216ec6b7040a0b7432141fd851e07f2125c24f0496179212ac87f13d639aa11ec25104aa17920fec0651b4e35e414481918a8a251c735889113f224643c288d88183019411f80371cbe124c24b85e30c2a1a6a032c0c10e760a5403240c787fe33e2032c23f00ca03040c88737018e1824340820d0b6626b2063c0c10e6e08fc0328289032200dc01a86550e9a145c28f8535083a031c1d2800d047a0fec1de85e3091607f4103c28f036d07f629081951bc235e40d7808d06fa251c0dd801b07aa061c2e28645045a1c5c0f58885058a2a3c0ecc631127106ee27a842903b21be20c8c4470d6a37dc0a5c41d0a2d0196060873b052a030439b8207047e019430486810c2a0a240a58191001a06ec2e08e6d067200e4062828f03f908f669c8cf88377030439b823f040e052c00680650c2a182414481910d02369c6ab85ed1af208f4147823103fa031418780390606148420e8717046a222c12f875b037617644728927119a23f41668c2483771c5c43f89eb110e2b940dd86cc86071ab428b8235077639ea0fec14b001a1854304828903221cdc340851f0a320eec20e83bf03fa37f4188423d81821cdc11f8289040e18246d38d570c2a17b46bc8313051e0c1c4e1851f0a4210b4118871b110e21fc57286c313d606ec11e85d90d9a36bc3b18e6084630c0c47f41bb861a1772032c20701821cdc11f88510512052c69c800d07060edc1dd83f10a7210740dd851f00ca0de4118873f01821cdc340823f0bca093c345841d03fa14841448d7906ce08d41478169032235341be801b03d20b14234866b128d11a66f089470e36199c442876f053e119e738891886fb0bcc6c6436780660d9a1bcc1fd00660a2412581ad175a1a040c8836704690c363938e6a860724a41b28466840f0a54103423d8df61cac4488dd113f236045ad420781821cdc11f823d060611a414b8207001a19cc22480390d6e21c20a5c0c7061a26e2060c2950181047e48f88f518fe2372060c23f0296183c06086b10e9a178c28f83fb1b7903060a58735018208fc307846306f2047c1be80c50512147c28c82970a4200341dd89f311d916c630786d50b85052e14a814a8b5f0bc442c43ed888e0fb2277c59b0d1e095a1f6c6b513a1052e060814b052e253c006430d9bca29f20a5c2950182200c11f84ef0c12052c30a87dc829708fc304814b01820fb4063830d001a32ac601899c89df030411f846308d22144062851f077626b2234c0c507d9118e3f48a1313a617921f6c2dd0a3d052e060823f052a052a12dc25b0d79095e381862d17962bea0a5c29702960a3c18585190a3e14f41f6800d07760efc12d82570bd50fb6409800c829700341c1830b0a7a147c40983bb10a103060a58297047e183c06086b10bc60fec6844283927224f448c8a4111dd030639e82950e6a0a5c11f860f050600341c1821f077606ec28f86b3018217942a1824b08e211a436c43838a2e) (ReplayFast.packedGroup 6 0x1a6c25a84f100360e4a211c3190ac10e4e48c8947120a108c4538a0106be0c6c462813311160b643ad88c1072606bc682469b8e761bdc34d489b8d361cec403c0c10dc724f42a4893a8d371cd44a3873d00920a0c39a8d5705122414329c7d912310a0e143873b0092183c39e823705d627bc39a8283074213c46ab87a111de006c0608cfb120a2f043298b2f18a62f0c1fe87988ca71e8429085450a32371c1468d3885071cd44a3873b127a1cd439d87a101822414383873d13c224e40248d570a422464141831b0a9e224439989f90c8a314c08087988a5f224c5478ade897b1ba44a8864f0ca50fce48c88ef114e2414692893a846f1cd40cbc197046e0fcc4a3873d1232183c25a88a70c1e12d439d87a10092355c47781330c1e24fc49d854914a632dc44b864f105e250c2c08bc307ee106a03cc04300f1108e48c88a704a6231448243f38c1e1cf406089e1046e01246ab8197096a24144a382fd12321f8418d89f907e61aac61042fd981e229a0cbc73b127a24e439e819701821cec4a4873505fa246468c88ef1482229c44889f9112628e439d87a10092181c30781bd1736131c1eb8bc3128e24fc588894285fb065c06087351a321cec3d0873d0c0e252411b8919011e35540998581104e27ac17e8a3f11e10bf60478d55159623ba11bc73b1279065e39a873d00921cec0cb869b0845065e4f088c10e6a24f44a3860709fa241447786df0dc6246449c8283127e0c6c16684bd0a9e224c448889919ea1f644038a8f0faa1d6c32786630a5e065c11b82fc88471cec024860f0e7a1cd449c8b9b127a36846ab89e10a9e286c4498891147227e426383d7178623bc62984230b72245236ac8eb192a23fa33dc8ef1272085449d8c6113ce1caa303cb4d12710236395872900ca155449c406591e60d9448e404985160a1c6a3808d07fa351c04683b715c6183c2e186d519ee06dc39a80e31af20f5c4a7873b0e7a01243d782ed0ade181c03284aa8c0f2e6c48f408d8c1e181c44d88e880931cec3078d47129e13ec37a8b9b0e6a002439e8ae301c6170c474801d1af219ec36a805f051233dc0db80330ade023405281270a721e844a4893d0b020124413494f878e0fc457188e8926322a44a58a9b1235247e49c893b0aaa12e42638a391126246451f88ee921b2c344a348ed93da0ad2474ca5b0c0d234e44b882f0b022464458c133114d1c763968893112228e44fc84c70e3a255244dc6d508f5221e31189ee818b28fc1b280c5112521d647a854911e520f6735889311322a3c3ad880d17160ad41b58900901b203447a48139672381c395480d91a2227c4758c3311d10ade46e891f11ea0d9415b47fb92b615244b143999aba0e6468e47f7972630c22d4c06f09c631722bdc659197914163fd880d07a511de0d789e487cf05c41cd412f8a4e04ba023c4a708ee15ec51c85270a46273c4eb815504220ebc28289a10ece2b143fb874b07ce16a402347a199c6251a0b7c32b02dd1e7e234857e8bbb364c2ee465391e2241c551891a84c31d34226412d871e0e44130812c8a9b04842b9442587e20f1c21244bb8056211451443e1835a09dc0f4435b868e350401541a784c20d6c3294031834e1e7c3d08747006212ec2a683e1098d201e3838e0512ad200e3378b8d100612542ef86bf044e384a401c63b0c7a0eec1138ddb0c1a17243cc881c8fbb0cac3758365167e037c615888a8f4f2a3c06f479782ca19542f286b70c6630b401c4225844a080a3b1c56909a22142393cda505691c0e306847a8d9336dc46946b190ea2412356cac90c791a864a3890511de2514460831b1446315c38e469b837a12aa03dc94500f6251a200c3bb08011a566ab8947128a24fc234892b0bf60a8a1b3c9f90faa314c1b346078c0e178a0d1c1a311dd19b64f686668cd7250450f893e8bb31a542ec416382c606da333c93d1232236461888a68c6326f454c44cb8ece1d143a584cb00ea28ba135c26b0c9a1b322ecc1a5197d01ce56286d0808f01cc02345c1835e2de2265cb190e8601d426545b1835219522d6c90b12d223d44b2891f12c2193c5514563899e099a18bcc7513420c5c1c74561862e268229cc3bb19dd14d630487e88a2b30843f045138de2285a288c61504a912ae4828c17128d11a617f89448237046c234851e8927187c6944469891a0eec0ce442392f6166c4b843ed87e20ef21eaccab0a2e146422080bd0cda37fa1dfc15f0c790e8e4a5883d12c10e0e3b48c571a0d0d9e1b388e682d72f540b587c6830306042e2437d825631d2061c0c303390de63a683a30b8615f42ca4377930600321b3c9151b9e24a21aac13107210d0e1dd85e286730b4c44d430d8072324c36443078966108a17cc88511161dbc3ad82c106560a7a010c6eb0041071627185f703890b760c8874d0a3d095635b8c84848b10043f4423193aa2eb40c680290799088e4aa87b1116906ee32a83f5095a06ea110c74d07761fa2105c615035e0b8c685800d0bce274c1dd82c304160912106c23f061a0832105c58b0df1081e35b86428403147c28b80ed019107f6458892483af2464460892b127e16b445341bd85da2162062ca8f056d0306060873d00ca03140fe8295047e030439c8563037a182418341bd80ca0304062828f024607f414a8289022e04842b58563047e)) (q (ReplayFast.packedGroup 6 0x4c639a873708d224ac49e87391232251436e86db047e250449d86910bea077422787291032230444a889715ca20bc1f186cb0c8a059c26f841b04f2271c0988d5a82cf11a4495893d128a076c2c28baf0a4e0df2038c4bb12ca059c11f893b128201c44e383d91182113e49585f90db61cd439c873703ba2514234891904da1a4457443d98cea18742e185c5171a0f240bf89aa80e312ec495896502ce08fc49d8941089e1b7c36e86db05121ce439b8905123224f414388ef13da15244ca88931122225444c8a8b0fd62b941f48735128a11a42fa86910b6a1b44711881916d20f6463a87450256043c03887428977259401380290976271c39b8167128208fc3f482eb16a6121439a89391aaa0a1c4c147e982ce259401380290976271c39b893d0e7224641448905047e24ec4a088c1050e23bc5908a8f0fd112ee30d84ba92cb355c33889650b920f243cc8de092cb355c6f081830ce2259421f8d4692cb0a2474e446d905e156a230c88300a9059e0b38de11aae19c430485c30b8a11841e48183001a0a5c74e41678cea259430486390b861adc230846d0c82059c3924965938e259421f879893830bfc2c249658cea0a24014828b1a291656304859485c30b8469d495980162caa43dc305092218f243bc6f90c421d02254c6550bce2cac6e084a88f3f2bf438b469389ea1d02341c5ef0d26358436546518e5629145ea46258c7a190c232844a8b072c9451f41b584da180458586450369101627c80170c4a03bc3418009198e00d42028216826308fc290893b128a24ac49f89410b320e1414487370e720774482893d08d2246434888191c7e22542c18ae5025604c432841dd8e6e07722a3c5470f3d0e7e144839f11b11c765a9801a873f21dc060853f0e6a004c2908919127a24ec4a287050a920e7c17984c309e62d94495846916e230542f6893f1282166434888190b061ca40958131112a2b94328cbcd04cd0e7e49e80c1127614fc39a89450026246443b8521073e209c4f58a53190d0e7e45382d5127a04cc2a4870510f6282c27884a5093e1944477836514a6031444c806b0eb60e7c38e839490ef030400985211292181c43b8d55123224f449c88a71596321a43bc28f10ed23b63488c7090ef030429f89490e6a004c2908919127a24ec4a288ef1272294c44b882f152e25923f4c89314a51e7e495893b127a24e43038b9b17c22b0c354471d865231d234ac4a712a11a262a48ab08ba335e473145a38c0e386a2adc93d127611a466844d58b462ec2241cd3100660c32238c3fd09ae15941adc4db09aa135a1a4c039036e397a030c1910fd1017602e861505160cdc173828900c10b9e2328d0d1381018602e828b05ce185437c873f00c211bc146800d077a0fb41fe84fa80c3017414583370e7e144439c82e711da005630a86f90a2219141468a35055a0034030868b004a1a2457183c7003607ac12f84df128a24ec4a38469127a334400a86ce866f1854288873901820a340068863089230b42388d2f11d907762a4893c828b25842a4895880bb1ce417386450ab60d243db8d5700ba0c4c1a38353066e119430a86f907421cfc26f828715f2181c4a487a11a321a5434585e307ae1c746bb813d10fe27ac482890911dd04f643b871880bb04f402e85d1027a0ab40a241db8f3e24f20a2c145027a0b9c0ed85df0bc2079c05189ee83b7342c0a283bb001606b41448a34828b051430a85e2828b156c39c83490f6e1b1431983bd0f3104f60a2813d05ce1ce4241817d006e1ad4640417d8a2200e20a2c2e70e720d241ad846505621edc2418bbb0ab619140be827703ba073c0ed85e50caa029434580391c5e051434a417d85ce0e9c0be855b05122be468986430d161cfc34acd190f421a521a4c027004a0d2402f8d490d11271669c85e3138a21424e8c5e50caa1af24e1c123163d218e01c822110c5270631985e291db0b9c2418a4b0d121aac6404375960a282447640ed93fa111c2b4851701da1ad41ba82291ba6265c5dd445988b22c2a301c19500a9038662f89e718c100060b686ed00022cec14f80e10c0526e656486428c3f187c0c48dfa9367145c616858b0605091e39482470e59269e3078615003d0a8e2538525054526862b38086933b31c4478499391d61b544f08c8f1025263e14d89c7062a0a7c737893e931b019c0d149839276251447782150e0a1a443ff4979912628e470d496d99ca175a4b2c4851255174e39c89188913122410b41cd8dd2195c2e941b5839a06d45e849518266139c2c349338a9230f2352c92f0c8e24ca240ca2d0d4a12042ed494f8d1a150248fc66f1871183630685e6923b265c392413597ce04d42c048e9833e01523ffcc610aaa2e62275c4b90e0a155456e416f8dd60d94163816e85fb0bac1c942838df2188c3a0425987ee178c2f384eb04b21ffa0b5c76f0c1205ac141874082d724146f0816b07421a8a0b5cde1120a251c17e825311b21f844fc816a89ab135409087e8846f0e4c16d8236918b0fdc54f8c490916214244dcb831a42179a3d7cca90ef30ff45f9469d85c62dc234dc4330d3a18b2282cba1112d071628281c48ac31bec34885f509c215842a786e515b91586653877887371bac1cd8e80832f1c3c1c982eb05b6065a1c9c60f0e7a012439d82830f5e1cd444d893d1aae) (ReplayFast.packedGroup 6 0x61e00a80e301b613d40368de11aae186c39f8919128e0c6c51582f711de094c36d873b128a206c1368a2302d725041ba87df032a27ac576868b1025038e00a806d1aae251c6f08289120a13dc1768cc312820a1c39f8b7111de220c39d89191182251413682cd06e9036e495801500da355c6f088a700361cec4a28289050e2414071860901b60bac513818900ba09540f586730501036e0368d570c123784145828d001a0a2448282871182117c06d83b7173d038e47789451256355c4a38de11282078449a8883118200440e587d081b7251c3e880cf8c020b64136831b06be1d5c51b401580da355c6f080150316060c067866902ce038a067c01500da355c6f082a7051a033c30d8e7f02d5033e0368d571bc200540c1828d055a0a9c143828900e2062c0158189127a007406786091986226c26f83d71a7224e427d87410db605040528d930a9e019c66640cf80da355c6f0801503120074156828d054e0a1c14480db118201c40c5802b02d21b6c11f89410a7e1e8444186a11232033c4a2892b0c0223bc49e806d128e229c20d82d10022072423687a882d701b46ab8de1030600340c48019114e230449e807102d61d7c11f8941050e24ec44188ef05a223bc453893903b21f3c2d4416b884a0fc4259848b1705036e0368de11aae00540c581830c8a036c2e1816785120a346e28d1481b701b44a389450cba01c46f08d57002a062c01580d10cbe008c3fa8713031223040b4893d0dd217b430d860908d2007411f89410a7e0a2414382a7051a0ab448288ef1106206c06d8919019f050407b80a50232033a06dc92b114e106c168801103921d641e2401580da355c03880b3002a059c32289050b8a172406d85ed0c1225040368de11aae289c36e8287130a23bc441868b0bae26f444a87c4816719a45c8401580da355c6f080710db625140b38905016a0ac40268287051600344778015128202cc73f805f125611a401587b70bea2f4c4c2868b12cd02ce4a088ef128a01b46ab8de10db6229c02588c111060b443488d9300a9012e30e821b16e2171c210801a802b01b46f086db1aae059c48280b505160ac4026800d050e01c430485c50b8e1edc1db83b90166017c44d804b0029059e036813185123782087c9e3125502d616d82e9128e246418d88ef05ee251449e82eb05da23043508285182e206c3f1816b128102ce6f086db0a4203cc158828705d20bac350891880db01c439a87390e6e251448c813100da1a2c34889410c2631242f285e307ae0fc405989c709d20afc337818704121ab2059c93d1272153c36f8289037a24146aa8a3b187901b60988737127a1ce448c8735128a1b740598645132e19bc068893f138e0a244828ae11126225444c8a8f15162b943ad87e9167a08fc4a088c112761fcc2f7868305d607740ca86cd179a2d4c12f8c75127209f4095810f00da229a059c1310e72246439a89450e6e02cc0b380c1120a2b8405a84bb138d059e05985ed02621cdc03886db1276077439480b5138e0afc2e183e3078e0c14104803709220efa05ac8990eb622443f58893151e04c439b893d0e6a251439c82890f761fa449f85ef128102ce0988737127a1ce448c8735128a01c436f86dd0db6059c24f84a50cb20a246ad89050a422b844498891112a22645478a8b0fd62b943ad87bb127e1fa411f89410cd624ec0ee83e90a1219dc05a80b3075e31d430581a08fd32464482835f037a229c69388c105d60a1c5a989a88cef1b7c36d86768f7701c46ad8521051204c436f86db0c360afc24e8e9d127610b433bc1dd0a0d196639b8735128a04c439c8071138e186c15f85c3078e082425d890484130f8c06089af08962db4248839f103a18f20b3c1310e72246439a89450e6e01c40b389c711b2186c15f85c3078e08241f184bb0e9a112c2dec0c1120912ee46c891906be2b8444c875b187e199c6c388c087c7190474e881d135e0e7c5b6420982621cdc49e873912321cd44a280710dba1b6c11f8941127607743948893112a225c44c8a8b15ca20bc3ad85d70da2065412f826d118209f44538c331416241429089af16d9059e49e82891ab624142908ae1112a225c572882f0da209b446082eb16a624e463584df140d04c639b893d0e72246439a894500e224ac234813107b224fc4e385fb051224140b3893b0412356c25d83e308362e6c345837d062e2302104c16712761ce448c80710e6e04c41ec89c70512241439a8945125624fc2fd84690c8a1c7c2da868b04122304585885d13d630f42a28e92841319dc144861504aa0a2c2f182090c860a343dd45b595762b8225dc289120a1cdc49e873912321cd44a28d5b0a420f8c3458ae1062e225c460882f0c2a254463589ef114e13cc49c43e3936235ec5ec8d46862f314455c8ae082cf01c439b813107b20c5c0b343d98c122e3415f866f051226bc2e187251bb60e7c61b416783ba1cd439b8469125624f439c8919128a24fc4e385fb051215e44828c3d112a225c572882f03b61484392864514e61b2c34b8166862f077403881310e6a1cdc234893d0e7224644a286df0db6106c5cd837d118209b41ec8609127e271c1448287120a364c4ca88ef1122225444c82cd152a1fac572875b03360fa45328a570da21b4c34b8659062e26221ecc4b50b7a271a1bec6150741))) (q (q (ReplayFast.packedGroup 6 0x1a7c2c285210a8a152449d85190a2e014c6ed89c481b701ac00b80410e6e24f403488990eb622545728047123200544a1868f0db6230406d88ef06ca0b3402a819513c6043e49580e38c02314206dc8a111821cdc49e8919114e349c1af80da808301ac39b801701c6271c023801512861a3c02084bb120a2e140718047123201a44498a8f1472271c020810f002a250c3478017097624143608b8310a2122c3b8838a821f24e449e854f002e1b7c24288a71aaa2b7c26388ef07ae32a2020c939127a153c00b80e3138e23640348897105e2254572889314722a3c0238919002a250c34786df0db624ac5cd82ff008230bc263858507ae04ac2f38563032a18044608ca9198a23ba071c93900d61c3c03488990eb6225c417889515ca22443b08893151e011c48c801512861a3c00b86df0dba1b6c14d8289120a1cdc49e854f0fd224ac5cd82ff008230bc2c2812b0ac617ec300893f0dde23043a9870303e61914317406b80d2224c547804712321b0400b8de11aae01ac49c8741012a229c56f8e8c812b0bb427b8cc280d7011c360806b00e313b43a0406b9bc2005c6ab8609096a00544a189470c9201a444a8ae511262a3c02389190d1e27bc51588c111de094c5428b8b0c0206540874069808e246400a89430d1e005c36d8ae115021cac4828365018223bc49d85550a9224e449e84ed0e6e37846ab86091455011e00a8943008e24e40348ccf16a101a600b804712721b041c480151286225c41780690b5e1cfc5cd8739127a251c2a7855b00d616f2034c0690e723782034c8a711221d844498a39002e01c40238939002a250c34785cd0dbe1b7436d82e919861ce439f84df128e24f427d86490a9e101c317862d098e2a1c26488ef00d20a3c58b81f5120901ce6678ab9176d011e02380718e72355a023c4c5002a250c3478389002e1734304873f127a1ce46f0894705d212d4324875f114e006c20d892b05fe011c060890500d6154c2a8807110c2217458189eb0f8a0db447787530f5e1fe4460860107d501c63478bb70d9e0254460406b85fe24ac324893d0d1e1b0436e86db1502224444a88970ec22b94417862f176e1b3c0ed84a103e608443a44047927a1b0449d855b0a9210dc4134017808e00544a081311286005c46089450e7e24f42fb823f127615246ae80e31105011e0988945002e23044a080151286246402388ef147a212c57f8070808f005c4608131128a246413689410bee005420f823f1276250c02388611126365c54081dd128d011e00b88c10262251448c826d128217dc00a8943151601ac55583d700e604c40238941002e23044a285f7002a107c11f893b1286113c0ee88250c362a044cd889508522b946ca40739282005c4608131128a17dc00a89431516164c51c891904da107c11f893b0dbe137c059893d0e8215242278a810f7e13e42788895112e1934453893915ca20bc097855d00e504c600b823f1276250400a89430e6a1cf439d8de1123224f42a48b6711262a3c1438071918223bc441877a802f005c6ab8735008d01b655c8a80808f250449f89450bde0054209841f1aae271c1448905047e24ec4a186df0db61ce439b81dd123238fc49e83990f7e0d7c2da88931122099444787eb0ec2273c02381f0802f08fc49d8941002e1a740368945016601c4071c73900d502ce26f84f509da24ac275893880e3246400a894100da107c4a280170d3a137c171823f1276250c36f807103ba2a044498a39050e02cc70d84bb01b70a3c48240b3927a187411f893b12821d7c1d084690166229a038c06b002d01b600b873500d70a1c6f04017802e378439a806d090a005c6f088d900da251439c89190e6e24f447782c7002a250420f823f1276250c36e86db114e04cc0ee84bb1a3603141b28905112222640358a7b073e1d843ad83130652192c1ca872518ea191434d406d802e378400a8943125601b40388737127a106c39c80b592322504453823f127624f423480b3826615243d54071802e1cd46f0406d802e3784477861d12820bcc5b2893907be18741798b651272005436f8b710e721cd426f84f71232107c410893c802f23bc30e82eb043606245b88017003601b405182b0802f0bac0c4861d0436005c025406d8c3a006c03685790cfa289a036c4b5127224ac11f893b128200544a1806d0e7624f41e989e702f501b625a89391256250400a89430db6251420f843b13161cfc4de8919112a292200ac6db00e201b46f08d57002a0cfc1a380b501660bac51381890c3a0a1c5b883530cd21edc2e389d5128a03ac6ed83b70a3a24ec06d8941009613dc279893d0f42151c49c40db89be24144f68b830e821a2c27684f70cf502ce05a806d1bc200546ab80b30c120a1c154828b0b8e27541db889a816723040368de100e200541a38919067e24141898d5712820a1c15488ef0166206c4a240b580e201b46f08d57002a0d1c19f89050c3e230430d8919128e39fc45380db127a02d43af8741009208fc4a48dac816b01c40368de1002a0cfc4828d570db60abc05985c50c8a02d206dc06d1bc201c400a83471232355c19f89050c3e230473f88a705b2186c4a386db09ea28ac4f088ef0e7625141368a23034205aa00ac06d1aae378400a80e301b613d442d88c100da061c0988904834323bc36d88830f39) (ReplayFast.packedGroup 6 0xa3469740e3811201ac39c873501820a1c2ee40c98516085a044c017004e14ec29b853d13621cd411f80c10c1219fc2e181810f72006406481910112214409583b714b9032607183b701922142071c261001a014c28f40898ade06446bf88510bca0edc5f981b680d7030448285d300d61ce40138537002e1cd429d85210b4a31047448089125611a4453893d0cce070c4a84089847e18541408c4307ee13c452c8569060d01ae39c80270a6e0cdc00bc739004e26c4035823f0516084c1468799002e2adc04484f31a72135c28783bc802f182400b4089804e030439a85210a6e084c044406b804e14dc10985210e6a0304035833901132e6c48c893908d2241449e854f030d01ae013853704261cd411f80c100d618543dc81d880d7278400a86a301c5009e39b8027047e084c03582e50522022400e82930c2a06bc60a800d039219541dd89b2811301ac143806b047e0a4401382e501820a4c04487390df203bc28b8191136503be39a817b04410226035823f05220a4c006802704260ce417280c1041a16cc37880ef0a9a1464088808886730b9411f84f306fa020c0d8c287003a06c214cc9d502c208c2035c02704261cd4060806b03b32514482892b082624fc2fd80ea80d7009c39a823f00d61ce417980c1008e0cf414c80530a3a05ec0ec406b8e72009c1098735047e030400a89e10bba182407186a305da01ac6618d23051a1e641dd83fb1365038e488890b1226240445d89030d1e307455c80e284271cd411f80c1002a06f42428dde80c330746fc402780c20a34030802700a61472027c2e31829009e39c87370182009c03080090e6a08fc0bd8e45089a123c2468519009e13745a286150bd206bc39a823f0182169448c8939168a18542f48195127a153c109883c82f711941a78724804f018411f80c105260a34029851d0a3207645e380270b2903ae4a2846911de11544b340618672030457c823f01d6182419c80610322145a030c735047e0ce40758061001605ec00c80270c121cdc2598343153e05844ea43438672145c19c8737067f30b42b940618c120034616851700c206441fe833e82f708fc304817b185a145c0c8833f8e6e15ca19ec6090016350c0bf85b1035227342498d0b082e1af412581e481d71cd419c833d07021c94075851c867b0ce40608af886731cd411f833d044210f419c872501821ce43cc834e867b0ce411f86090c2a1cdc39c83371ab610f43cc43398e6a08fc23282210c2a182434283810e6e1bcc69f8739066f03040f8893e844308841a18260862f0ff42f1422189221af4722803304410abe39d8944855b173446a88b717fe0d9447442a99a320acc678836508c10a9e169884d06560f9c44242a38c3a350a0efc91903be2502117c22f12510a5e6c8897684e309c44518339113909c613882d705aa22f2138c8d505b222da113c0151bbd084e138844311a1078637f82a283bb02d439a866f03ba182411f81e10de21cdc14b866f044e247c109863a852f135c26d8121111a15c4247863a83c3077439a82890de2200c14384d709b60a3464141dd816a19bc2e182bf171a376c1448c36816b187439b83a102f60774140801b016a078433782bf0b860f241dc83e28503002c0048b5309e20fbc17184d709b6048422940b58e6a05ec39c861d07421cdc05a893c83c30a1c0f041dd97e626b40ee427d84e2369446a41dd82f60774132c61d07420784175871c83bb18741d0873904a605ec11f873703ba236205ac943083602d212ac54916cd08b64a085a1128505ee0bd8297045a003434f81a913c908b60bd82890c3a1cdc1cf83a10e6a002c1fe85e303960a3c424819d07b219bc1e4846b09a611ca0cecd7f0d7a00d457b417b8e7218741d087370e6a05ec5c18ca90396006c0988b1d13aa05a4129819c82f705ec30e83ff15da0e841fb801b0e6a120c17182c507fa27540c481690e6e067600a891911b2241418a8d2b0cd905ee1fb861d07fa27540c4869f001a0ffc1d08737032a06bc2f081d10e722dc4268817b0e6a0a5c0298c97033a094c371883c842f0a1c1468d391a45084621989f0841322fc46186a91191080649f89051182250446c89ff123107d64f08907129622a446d891b11e21fdc51f41f397721d9a0f8c8d9123224f44608905114e21543ed8c3283bb246449e8905062a0fca0ecc51d0a32123c58e844c80b7005449c88ef1b06016a0e5c4f10c260fdc621849706b5072630a897e8343108c4c441678516059a0c3c505187905ee31c83d880d30f5c034413185d6062438181eb045a04c2038c0710df105ae17480c1096a006c03581890e062b8c1f0833713aa1f2c6ed8d7f04021af2098c18915b504be24484d6825713c430d8a9f07ee309c245821681b7180418b406b80163a8a034c68b1705011e0c48703108a1c8455640178cfe2b4a00ac017002a25140238de10092355a023c0151ae501064d48904802b011c48c8017002a250c3478069112a2b9402086090c2a24fc2098b3d11810106035806911321d6c44a8ae511262a3c023801512861a3c00b8737127a010449f89c708260a243f4892b05fe17ec365404180d6005c0208737127a01a444b882f008e246400a89430d1e1b6c06d837d114e04ac49584f113ca11dc4f78195067a23ba095c1330d82101c27384a70d2a)) (q (ReplayFast.packedGroup 6 0x19a405e8609051a06ac05f805d05d2330c145800d050e11243e98b4b136613ec00e88810ae6045c07980a4817f19bc334804d0e8102f63cc844916960ff46d5845b040d014606080511209024e5fb88d880a3005402686a30c8a19bc060804d0cd208fc076893d0ce618240d58da10f6e144401c80bd018e137c05f84fb0d3e15ac5a5851f0a3200345f986330a4203c40288d0b024a06541ab894711de005438b8889105e221454782b5057a229c165809311ca2f7c46b40bf8cd219bc026823f018e030432280ed127a1f4c5f984f1017e06c2063c0c7182906c66d08d711aee1cb45488414817f24e42a780be835b16bc3a040ed81da19a406082268357111c35a89b90ca903b633788d9128e013449e86450cde030402686691a662224417887f13d6023c3db80d1120a25140768485173624e43a0846912560dbc1b6854f07b60e24625419d920a25146c988ef12821c1c3ce40bf802a241446c8d9306421cca026c673083a03043db866f033a02fc28c828d009a1cfc2c6835101ed0676339841d033a003465584491afa08fc304823d040d0676339841d047e18243cb419380721ad452a418f81060b940d841878a4a1a220c0c5f3033e1e8c3e488431122071c608870b090209ca0bec7a718fd05ee382858282970d340c7414982e21dd2095ca25053d048e30983f71432179c3458602823713cc3bc89808223048c23140ed89e609e411f812b00d603b40be40ef8fda1fd43d68b190e86008c2e7854b09820fa2063c2ef0e81021630a82e30109021e13e889f11a20b54475406b847e00a41798859047e18540778087143a01aa043c1ad1a1501ae060823f0c2a00a403580870072038c06382fd002e169452882dd015e0442071c2f301c5021e01482f3047e038c11f8029025601ac30a80c1002a005c2d280c705fa021c2a281ab132904464f080150b5a0444448893f132a286c25e8d70822300541b34087806a021c58e837681df01ac014823f0182005c2d2868b01de1acc4e58111023504ae279808106b9046e00a81ab1025044630a81af05c225fc594811a81df01ac014823f0c2a005c077875d0e8103be01482f3047e031c071c4f71829031e06081d880d700a411f837d00d5030e0e58a1880d708fc01485af0e7a1cfc11f8615018207640d7895900d60a4c32a83030c2a06bc14985e70a722caa035c033006a1af450e81d8805300a439e8029047e01ac06380c31886308c2b589ca8187030411f80e300d602244f08029002a005c00d80ef04be030c162873b128e314c445875b0582309448c40ef8036031c06080e3047e01ac04480290c2a005400b81e903ca0b140b4873b128e314c17c8918818f030411f80e300d602244f08029002a005c06340c3818208fc071806b011227840148615002a005c06181e7018f065439d894718a622144458a8f0eb6203439382c0818700a411f81cf0dae342a044c61505c62d4c148801b010b267c52f822b032501ae07180290182169439d8410805300a400b8da701c603042d28947002a2464482845506be1942014c06b047e185417780890e7e030c042802903d624b400d80390ad6310a014c009000e038c0608017032600a4012825d089a2be2061c06b01c6030400b85a5052603ba042c08905de01ac00380e3047e185400b856907fe310c06380851b8e006c0f58e290325022613b873f00d6038c11f86150182005c2d2829301de030c01c8bed03220222061c56b010d02263a68148810f002401a80c280d71694060823f010e0444005806b025605ec685819501c6005c044897b116a25f447f8d7711ce1a3c1bd40898182021c005823f022201ac2d2812b002e369c07180890e7e00544f086511209022607180171b4e1a0411f8615010e0224088806b001604ac0bd8d0b0b4a03042f183f1035a35f41078181003600545fe818703d6097c0a589e117c626442218c571849052e13d814a830f2ff42d28169030a1cfc5f1418593220cac2218abc8303030400a80170b4a0bbc0e881d506a2278411a841d0a3602bc48286511bd62ff20bdc23f010e0444005806b0256030407180171b4e185400a85a50d1605ec42481ad04960fc400d81e905de2784409889311222a3c4fc8919082a36d44c886c882f708fc30a8089018235f435e80350b6606ec55b83d10a3504ae11f86150182082c50e803500661af2088c00b0c2a34e418b88490bce06bc0ce406b802e021c11f80e30c2a03042d2811107e213ec4a3804f1c2e01aa088c5e7035e03be0358e17128d021e11f80171b4e038c30a80c10b4a00342d881a9139a179435e824f0066021c07783f7052212ac177880881df08fc30a85b10352179435e824f00362692043c23f001a06a430a80ef09da2794507801b010e0b8c0f440ef847e185400681a90bca1a2c06080150e7e0a444f0872b1126224454789f9082a2f5448240e3847e185417e8c8d05d60a3407180ef03221d8c42884fb08320fc467d800c81df08fc17e86150f32022411f828d0f32002c0718c8d05fa185400b8ce107da271427d40e385d608fc646861505fa162c27a858f003633ec0068517011310f4110406b9b4e01ac00a8d710e3221fc4f589390a9e2fec659890a80d700544ef889113f236d44a3402789ea006a00bc0271362005c044806b0696038c0c282eb0562) (ReplayFast.packedGroup 6 0x46c08685ed128a023c37d813b1b4e087c11a817506ca05cc117c275116d05d637d88bd11aa2f8c492817102ea1aec139839a82770b1427689ad07fa135c2a285671a6a17ac0ca8a9512310436473892911fe26b41fe84d709b615142af80671a320312072c08309da1cfc39b86f907421d74072810d04b2392a086c4ed011e020c39f87370df21d744a283a101ca04ec10f82c50df604340f288ea821b0434117825911c109d61ce88e2845f04ec0b98259045d09ce1998837107227ac42f89f51cd61b2c267837108f1087e162886511be24844b881738df60d940b9899082770964207813b043e195c49088c7033e25aa12cc4711359039616289e9128a24144f08da11bba03945ea8657003e237a072c88513f21dbc4fa88788107020c27682790eba0394238829881cb1cdc39f80e4810713b413c801d0e6e1cfc379824f01060962133c8d511c223443fe82ac84b31824072c23f01c9087e10f832c849f293426c424b89723282124c6e90cae32c2122c599128101ee427807a836712a41248037006606cc1228535076e2eb2124cb9d095108f630a8a1c846f007c46a41e5811e0bcc17688b903ca21ba11ac92f117e245c0f288d682330cbc5e040cb95222002003c0cb0232001a065ce330232032a118c2e510b108960268bf3044a1712115c4f107ee1cfc097801905de3052039c64900e508865f98cab0892064419f409784da04cc4338869105e1d6c2c2881f1a4e0c9c04b42178aa62b52109c5fb094e31d413386d30d322c642bd418f89e6063a0cfc6910bee067a107c2e30505082e215852f148107a674e8532833f0b4c1b2819f136a01543e686e10c61079618e899083b313c450380190c260fdc12c812e83ab0da459841d188de1a1a090c1211a6901b6324868f0a9201b453a412d85b204b20e5c2c90fb905f6163817c82931bb40a4412b8dd604aa0e4c5990d05002e0058862838f00546f141c58b3225b20e1c01517f106ee00582a280bb0bf402e41b18bde196a0d5c2fd046d06762f785d880c71bac37e40538c2e2fca006c053001900ee01d800c8013002403140cd80120332065c0090195001e00380ca830b046c044c2870f5e022203dc0151282241420f807a8283246418d8904822f2ae453a4065809a19bc3348645009601c408b8141128e18740c289450e7e1d7446c8d1912821a4448c899110fe27ac3958365133a01920c2c18509ea1cfc34e88d911de115c48c4185830a1a744a28941016624ea0c2c9411272229c49584e5130505064a48d190f4200544a3871710fe27ac4a28ac11281045e3378117128d04f62368888822f01c432286690cde013408b87a10c3a0e8400a8d190e2e2224417874105de1d7c18f855a822f01c430e84ed0d3a19bc334873f074200540258117050226b44f0813d122a0a5c47388ff125232ec45a413d809601c4276869d0c3a0e8408b8281135a1cfc0268645002a278470f8733027a151444284d902732a3c4c6411780e21874276866f0e7e1a740268d190742005402586710c8a045c2e38169128e236434e81851231045e27683cd00120edc67c89a109b503c62fa87c281db1ca471f8dd680e301c4025866901cf0a3c113407180960674038873f01ce19bc0268d19009619a407688e712ee23fc4678da3022d03b63378669109e039c0268d19009603b436e86eb11c22ffc6518e5481db19bc33480e7009a346402586450f422304419871717fe221443f8a8f13d61cb443a82c9136a1fea073c0710cde013402586730f6e19c4334864506ae00540d580ed036206ec29f87a1063e089c19d829502822eb41188ddb00120edc03180e7074e03dc37a8b7309b62524078830f0c861a2c55840e7896e1e8400a8645024e039c09c882d040a18d401c84990a8a2434444882f0b0224f20ddc73f00e106c607681ab06ae01c4025804d0ce61edc338866f0cd216ec6c9873f0676005432287a1028227240738139105a26b4102863700720ef41fc8275129203c45bb8ab082831e8400a8d1904fe2dec12480370066190c2b88a61085a3014303827512920504078c0f112a905063cf8ab10d22256a076c66906ae01c402586730f6e19c40a080ed044e0bc419d83a704fe092437883110d721c8a076c07105e21edc0a081ab003a0d5c337804d009619cc33886690e7e2d9429f8d93067603b41d383a504fe092441641ab8096186c3538d92833b186c33486a7044d045e16488e881cb25144778b771a3224643fe894105520ab2038c6690cde012c0268645128a01c410f84671a32396c48c869106ca039445c40718cd219bc4a2804d1a32191403840f394ea2a1448b40f192fa25dc4af88cf12d224dc0e288b481db03dc6a680a4818f21f445188bd05a223aa05fc015128e24ec48288a71232266449e404b8512012a05ec6f50b2d01c64a086910e56225457288c10a822462025c66f009a34643db86690c8a005414380ed13c2012c30d861d00a202f43d089410286094c05f404b8e82012c06380710df2205c27b82ba80970bac0c4804b09ee2dc2076c66f128e0a1c337804d0cd2191439f87a11a32005438b887f13d61b8c71640c7858a0b6c4a080bf9106067205ec717106622144458be5151e1d6c4c38691121e23e451188c880a325dc2138a91052d0136026802f00a2013406086730f6e)))) (q (q (q (ReplayFast.packedGroup 6 0x23044a085f7010503fe30d88c4817b01844a3894501d20144030801f0c36025c2d28e6b112227e448c80ff1286230429088990eb6225457280190e8213d422a80c7002a09b432489d90a8223bc3678313028225041b2849b102e0e54214812707ea02f42ba8111023a00cc188816313a103fe00a859080a3186c030809702ba0142074c7651271025e3498a2a80a30a2400f80c700c201c430d85c301fe08fc68c8019120a025c02889e101d218f400a868b092a122c723842909ea338a07fc23f060a35d204bc905047e34640f68287018e01444f080e9012e2512074c8bd11d6248c5f288e8812f346418d88c104da0d045548992803f39fc03081370c36025c0d6801f095a06443a683f50d6a126200fc09719ba018409b89450c3603a457680ff002a048c4828ddd13c2007c11b8db7116e234413685151069048e0608295060a311c0db40e9812e186c66e806101d20fc442c82c5128a005434589ad120a377411b8db7027503a644d81650bcd025e03081370c3601c411f85c50b8620741e583c7028d018630d8061025e058439c8175012e03a4460894519ba16943af82c5123223644778365033e048c4a040e98ebe0a3c17a40978c360184097817508aa169439b8739129205cc6aa816b127a09c430389451232250c46088d91272229c49d8a8104da04cc0748527112e226404b882f0eb616145d48397064e367a0b9c12f0e6e252430d806102ea11542d2873919ba2514735889511322b943ad8173127a246447788c111b20d94164826d072d05ce39b87390c36018409781750b4a33744a48e6b11321d6c44887eb11262a3c3b78173128905d615f866f103a170c43d864082e7181c00a891911de250c46088d9127224ec1b282c918fe0d8c136850717ba066c5f4821082d7252449e8d5511a61ca20b0c01500c2241439b86a2825f018400a8737018221ca030c61b0512018424e801680c31e6439c82870e6e186c144815f1cfe00640978061120904be27883ef025d01864f08707128a2c54030415f857e19bc74e85c3060a0f2c1e3803702be051a0aec287108e1e62010c9051b420c84010409982660b6404c41478c7a1904248844a82770d7c570801f113222dc3ad8baa826f251c09b893d0e7e04ea0a1c36500c6291457d413b928a115466e85a511de250c48c864906ca2bec44889f9132239fc46c4137928a11542bb8137002a251c49d89430c92061a09bc1ad047d043632485ca81ff171c0ae8bac81eb0bc45b240eb9cd224ca074c1d513ce1572056c60104d2197c539409384da2302040c6090b8501e63248bb6805313b427984f100520034040402980f224f2006cce301822414017870f0a42185404488ef06d600a4006873d012601ac0dd8a51095e02b434587c501cb22643ad8666815b024c03586110c2a294401c8dab19ee0c5c3e58e0d039e146c36c867904c1024e30a85110d5629446d583d500710036387852119c600a40608905005e0224477836b003625140068ce3018224144a18649183a2914049400d99c6030448288ef06d600bc30a86fb0a4200542888dab0a32145c58e84470882003401c869f0f2e05840d48dff127e079c345865705de1942014c02f0c2a006c17582fd0e820f840b58dab1d2600a2040cce301822414017892b002a230435181ab128a180403e89430c9203aa03ec799019211241fe820d077901e62768ce3005e13c42798089050e23044538ce30182241401786fb1256005446c807906420b5c3048225128601f44a2846908aa180432489f680fb005439e8919186610343f186450ede155c5e740799182229c46c82d70e1e1e84060893f0d621cf40f840658d5618f2015c525079d001e00384b50bda13b439b82ed0e7e251403c85ab04f202540a1801d010208fc1448905050e01440418065049e02b40c1818b0b7e01f4015843f077a0f5c072868b0d222ef431f88c911f20c6c0f68d6881cb204c4498a8b1282220c2ed40ad928a1cfc00384ed0e6e01e413c8095047e0204144828700a212d42f6808300ca17243cc8ddb130a0edc7098cf90aca1afa041c0151c02020c4608919128209b40568d8311de220c4a183651aba192427f8256815b23cc4ae8d9710822e9a041c08311d622e447c88fb061232944a740838106396c1b28e611cae03d2041ce01028e12c44498649151e24944b988cb059a26d203cc00705121cdc1c28007096a0bb439f89190236185400e807911de0b344604079823618544828737128a13b403c8daf12e223dc58280830fc501e603c826d119e22e4124888501072a3c041407993c2368404784c50aee01e436a831901062a3c3f18893072a28141b680ff026d020e5c48067049d01e61c787e30fc21f7c54789f90faa27ac12488ff17120eb460880790f89001e39b800680f3281403c4081847e3462003c73f0106039400386150709001e0418d5f01ca020c313811b09da00742f68945021a1bec09d824f010207940b98921122e22f446a865702e20b240ba839b135a34d4189829507fa06e460985eb0abe163422d8d4f015a0c44074800682e71bec27687fd06ca087c6d38173045e237a10fc9ad1a6a0ff40dc85eb0a8a065454a41e591ee23ac45c82a711a104ee276808301ca189c08d810d0df6251409d88f711d6195c0f2413b858a13b404180e50c4e) (ReplayFast.packedGroup 6 0x181c4a4850d0fd6224451f8918829b030449d8705051e23bc185814d006604544e180f7001204740e3cc130bc5053649d870511de284c2f581c1023a053400480f68383135c26e84f314c1051e5c582b90b12246a09dc9ad077237d2069c54909721c1463888970f26141c284882f0ffe16042bf80d31682114409d4121928e1cd40a3812112d617dc46341bb803224fa059c0b318bd030e30980c281332a2c26280990745041e19482a081ab0cac0e0817c807f0c543f187e10ede1f5415082fb1b9e0904083803f01aa280a0d2c1a506c20ad20dcc65d08b106ce02b819a835b1bec02b870f12320cac375820f026308fc45388ef0dc63322073c70f137a2a2c44a81310ba102ce4f38b4880af246411f8941035a015c05988ef11060d940be40b39232015c157829b0d82039a02bc93b0c3a1cec4a2869100ae23bc059869c80af1bec375829b0e1e0d9402b872b0c0e0e841c341ad8e1e060e39d838482eb1d3420040bd8c2a342c0ba80bc80c30d9416389f4809313d4503873b00c1011e0248046809b08fc060804c82ef00fc06a80b6820308fc03e805d847e030402e879902ee0402088c2951a450116022823f00920442026c04d0306376c040406b814601aa0d4c18509f6013a0d3c3251701068e49e86e30f82294a0cfc6090365066e39b89468197032c5c44191976a26042a283d71b521ca2034c82b104e28e44f58b4900d231c2022c61b018601120c5c73d00a601420c4c5ef1086217c50f8b6903921d1c62240ef8bde1664405876d14661b9c10e884310be1b0c11c83ab0f262da40e4826b01dd058e1288162830701340f4417f805e18241bc80c108f62b8c2be87990792150c57c417784ba080a098c6490dfe214c44289d709fe1c5a023c1890c2a27bc09885c70842011a0bac4411a5900f600881a70f0600f2079c0f314ea22fa0b9c3f9088905b60b68b57047503be384868d13ae16845e686cd01de08ea0b8c1710dd20b2414f88151422198c0c0416b8dd2195c1368c5882cf1cdc68c40f18dd2354a056c0ad168e0c8a042c2910109028e174875f0e7a1ce430e81890742006c14381eb043609ec571847b00ba0742023c61d03760bac0c4885b01e2006c051804705621e6451385c704660f24025868682cb3374279869d031d044e61a817d0e5606543458cf681e3062430e82eb02620a1c089409b8c121cd450e8ca9035e0a3c24a82c3171a096a04cca8b147203c201ec13305b2026401e809a82c325dc4b188af119236b4491415d960215c208bc11704a9054601b8c9d0ca9044646a88d10222236a037c8ab129623d403782b6828f051c2fe886a828f23342f989748283294c5488b8a827f14342858bb90a4e1d9a09dc7510f2104de490820b12c100ae27382cb0dd6224c4488897151e27e44178c0900561c6c06e837116fe069402a40d989722a84405877706e6203c41488910b52036206bc7eb13f200543d08acf0e2e1c6c28485070cbe197406b83af08fa008c05c412f842a038208ec949148e224c5478a390c0e04d403380150eee386c4a2812f0032091408e413592320d940d1412f85e61012091c32906a9037e599894080af0b1c06f8a8f00ad04864b7873512e104764b58921118e067c46f41118416227207fc8ef120a1b8c48440d9848e2cd409a404785da025402480470e8102f62f18df3080221c205cc8050871023644889f91232213449f408b811a0304409408387fa17ac26b812109b501960d5874080c71124616800a80b30bbc5b8403b85962a94484402d80ca00b403189f9127a00ec7058b54807727e4375870106421c6c2908bf70c8a20ec296823f14220a6c17b893f010218242e28169053e0a9439e8945038e1b1c0808e9d044e1d446ed817f0f02014c01d8059059623ba032c73f005b00b448c4063805a27e438083210dd62464387871b0e7e1e82016c7d513f21c04375878506be2cfc32289a3080607b401680630b560cbc0328941047e166405e893a80c727e43c2802d0d821bac3ea835f183e2cfc22e840301b22844031876b10ae19943e389a30c561e6c0a88177037e008c41189f9167e1f541af840301b21e1422e87010dd6000c40585770a0614c2031c2d3118227e459f87850c8a00b416a82c7058a1c3c31188a70e7623bc5b28485127e1e840458ca90b8202041db8b86805b27e459f87d506be100c06c878508ba268c3758c1f14221c041908083007e1dac3b387450f361ecc3bf878b128a2134016829f05aa0162016c15102ee2cfc06c835f128a018c5c781f90fbe00b434c89eb0172140439740838dd60a8415282d302a225143b5884d010502f6281880a812f30b42b9851681071e6c0bb406180c2184c0ae4061870a01460308019012e169409b805105d21d7c05e80830e7e0a1c4a487a10c0e251c6aa80151cc6224c4488a3913f225145678e2511f5020e0418050817b0144041823e812f014430d808300e217142e1818b02cd020e30d815c80a3006430d801514c61a9c48240198032089c1478019003e018417a88170e81006600f801900c2186c00a8097018e014422a8083047e030407f890513c22ce4449889111322a3c4fc875b017a2464088822311fd044618d89d9071e09b446540bd9166249c47e87b112a5020e02885a50c36018404b801f003202f407f813f128a)) (q (ReplayFast.packedGroup 6 0x2448c8023128e066c39a8289127a11544a288d9058e0d943718a53018a05044498891112a22640ca876f0ec22b943ad8c4d024600ac01a893f0826166c27789cf02f610c40aa81f2806b24f405a860d0c0e24e410a83d7090a2e6c410402b928a115448c88c10812014408740238e1e002448c80011286030449d80150b4a0a3c4778023127a1e843718a5316ea22444a289f903562bac46c4023851e23bc0048919018224ec011873b051e23bc004891906ca00ac000894308aa251457d86490286225446c8ae5191a14a2015c0350056236438780091232030449d80010b4a0a3c477873b127a1e84575887f13d6294a01ac28f11de00ac46c8009123200044a1845502862512015c02b11821c3c0048919018224ec14788ef191a008c032402b801206fc01588d9032e251430085fd037624aa015c1bf0012246400089430b4a0a3c477829b0056193c7378cd90ede22146a8402b8012246414788ef0002250c2d2893f06ca30d40898c1d1289002639e800900561cfc495893d002623044a286010002250c060893b00da2d62019c0150e721cfc4a381e1127900ae309873d01ea08aa004c73d0026002414488d90182181c4608001128616944a283c100a224fa004c28912560a3c06086070026230400089430b4a23640cf893f0b3617fc1e0814902322512000c0010e7e246414788ef018224ec0008023001200ac3048259001200ac14788ef018224ec000802319860b141b2819b0b9a16ac00a893918be224c44c876f0eb6035438a402386ca137c276802280570a24000819b11b21cfc02b400980021cdc0c1828f11de00040cd8009002624641b280c102ce185414488d902fa0654685868b0f7a1cac0468944804713dc0978938801300040cd893f0182059c460873b128a1cfc48c82a70e290006060893b002a18a414788ef05ee00244a387a10dfe24f40218389002623040198883006a24fc144859911b239bc16484a30dc605c41998331030220e44fc8a1109aa202c60580f109821d1401187ad0e861fd40ad8001078607ec0158246806b00cc02180350d222d5201ac009128e010c009828f0066220c47788c1018224ec37f86e30e52224c4488a8b006a17b430c85db1532251437280d6806b0a5402180130066173403885c30b8a0a2409d818c806700244a38043002624f4060893b002a0a3c4a080330c12044401a868b030e191441f8080806b1824576863902c634343214033852a00244a38941127e0a3c0218013006a00cc0db803712721bdc0608607118223bc14488d9059239bc1c4893d12761bfc3d0862905ee04ac19883330106184c2d785e51aaa1a2c06940378012251c49e80c1127600544d68d370d161aac6738186806b010c00980c1051e00e44d683fd006a070401b8348807300244a3808b1256010c009893d018224ec37f87a1002a0a3c30386f7127200e41028c67040e1914216879e8073005401c81b70d6a19542f5860f07ae12344a28cb510d9022e06086130326081463382e7040d020e49c893d0dfe00544958b9b01b2167c2ce808306e20dcc06e8829104e27e40e6843481071bfc39680e11126224403b8a8f147227e407884ca808700244a38919018224ec37f87a1051e23bc3718a3f112227e457587148013030449d80430e0a0a3c14a80090e721cd440380930e4a0e7c0458893135a02bc6338082815f030439a8289151e24ec382828f03be099a049c009135a26bc21f8ac68117291c3948c670d1626b40db8d36810706dc1fe80830de2348a021c0090e720a2439a80c112760a3c47780af0086148439283130e0a24641b28a3f128a22643ad806f0ffa024c1c7406f92761c144778919147e22643ad8893151e1dbc1b2801501162374037811f19ae0b1c08e82f3032a05a41c78615090d022e0df893b127223bc3038705123228fc4498a39151e04d403a807711321d6c3b7801511b2085466b82c702f63314242808b02a6090c5cd803080871c5405780c10c0e24ec00a828f11de0bdc2e98705058e28fc062817b152a224c44881570ede1fac28485070086040c1da874b0f1e05dc08380b6815f03044a4408b8b9a24ec00a81470e0a13544488a46806b15c40e04009852a265c068866f0c8a0a2439a80c112760a3c47787390e0a26b400480af006e05340e4817307f215641b986c5038e291c27888930272136a004c9ad0752030449d8705051e1ce44cb80d10cde0d1432282890e6a1a2c3198635006a0574004808b192206940e0855907ae2044394408b87fa310c36283bc80130a3c060873505121ce44d683a9006a18d4319868b12761c1438f8295068a265c33a866f028e022c35b8893007228e405d8311022a03dc00480f907ae0fc45cd8b49127103e61de86c5081612146914035806a125c24a86b50382051a057c99701a219bc3228295015e081401c80f9135a072639c82890e6a0304147814d034a0ff40e341a58dc624ec38288ef002a291c4498895160e2a3c5728945127a236448c893f12820b1c0d285ef03622e5c56286ca829b0ea449d814711de071c1eb83f1173624e472780b2828f2524303893b0e0a23bc08e8a471aaa021c4498a8f1472250449c814709920f944df40af818224ec382828f11de1c7c39c8997068a0a5414487350c4a0574321842d0776053418880af1b8e) (ReplayFast.packedGroup 6 0x6a015c023001608fc49d8549090a0bb4003828309e6168a012c9470f42194a00dc0070046152400089050e0e25e40764017850e006c00089050e0e001c0058017128e1bdc4ca889113f2005411f89190f42280200bc0010016006c0038735128a08fc4a4801680370004176800b00460a1c0158945047e24ec2a480178cc22502005c03d0e6a002c00d868b08aa015c30a80170c120bb408d8041066a009402f814a8083058c69b8798802f00f4005801b00ae1a2c39a84551892077430a8043002e24ec020802280af1a2c18b87988037002c01e801b016a18240644055804600044828049806e2512023c13f0a46142a00dc03d0e6a006c4a240439ae600f200bc07d002d006e00580230002241400d81bd06fa00de48c892b01b6230200dc00b007a1cd40ec801b0086005c49d87350046001c000890512320d7c2a48731157200da021c03d0036005c49d800b0e6a0764011841b000e0004482808911de24643e28549112e20bc45889c08037002c01e873503b2006c000890500860bac30a80890a2223bc4f08d310e0e065412980548087002c01e873503b2008c03e893b008315240eb403794ae03cc35284a70da236bc32381fc804f0b3c0998a3f1126225c44c8a8f105e1d6c604858518520a74217849f034100760038001120a27b405f400b927200f426280070016355401386070046153c0008905114e24640538e8c8017001c26281bd17361cd44a282ed004e181c49d80150046153c0008905050e23bc4f089570b7202cc07088931122225c1d983d700ce01d403b8a8f0faa20bc4e08127003a179c0ca8cdb0016214423a8919071a00dc252852318d500de38683ad05f605643a580b103de1dca005c1bd004e24ec00384c51736000414389e101c2019c011854f0e6a25144828957112e20bc4e0812701660f5c1bf856d0516002a00ec6150a25002e17680010f32007464686150a22179c0058037014a04940e980cd069a0ac201bc05f01420334092401d837a0bb400e8d230de202a4055805f0556049c3c4891c804f0a1c0d580070e82008c2a78001120a001c4ab8897105e00dc00b84c5037a2e6c0d587990892010402385110086009a023c4c51736054404b80438a42076a020c0170892083441885b30bbe025c11489b0806f008c2a78001120a0a1c01b8956807b06ac01cc0070e8100de4498a8f098a0004020402b800e1cd400f84f110ed009e00080628047001c49e401f92821cd44a384c5000e00044828015123224f4460823f12561fc42fc8a01110a22244458787151e2c0c417875b164223bc0c788a7063e0b640088219021600f2004c92112c2231c45681451b59001e0cd870f0002241400a891906be0c6c003800911b2007c0cb8047191a251449f84ed09ea195c67e87330d16115405e80e8803f08fc4a0893b003e137c27684f5127224ac1ef80b2803f066c387873b10b60e12004c007123206cc00480e3114d00260cd8001120a00b43f087c90c2a0c6c1af808f05aa0e3c1c8825f001223bc02780271505002616a8b89012205ba003c19b0002241448c88c1000e236401687e1187e0aba003c19b11820004482891906360d7c00a87010e1e0a6c00480491256001c45382d900221cec4a2816b04da0e0c30080cf127e0e3c3f187e10fca1e944fc8ae5151228044ec81b9029e250c0bc804d0f3624ec295876a800f1cec00340099182246400482cd1d1900264608e8d03360004482891906360d7c38080090e7625140b5881b127e02544a04009856624e448c831b06be005438089a9114e1f2454789f90faa1f8c4498cb11402307c50281d50011004e000890511de31ec5c48bd718f1002622e812c8003007c48c873f00021cf400f89188003007c48c8739128e00042d2801300121bdc731889113f200042d280c1128600ac49d401f802a0a3c47783650012004c00080c1127624e46c18aa08027000400f80230e6a251c1978009051e004c00a80c10d5e24ec49f818716a211fa011c0230026007c00480010499008e39c801f00120e12009c01f0012004c011819b09da015c38788d9110e0e12011c0131232007c49f8009128200044a180c11276005426285a5051e23bc49e803708aa251420980230bde101c2788a0711b203bc25f84c1031220e43b08b0913b605b44db402380461c5201bc01f00020a3c4778735128e0cbc65b4023851e23bc49f8009128224ac2f880011286030449d80151636169417b8455128a11a420986cb10c2217c5838a8b0eee1d845d981b1038a2da4260822d0e9e1ecc0fb401f803e004c00f873d0046007c060893b001200042d2828f11de250c4a088c1128a28f442189f916b200ae4a2893d002a0432011c73f003f030449d80150012000414788ef0056007c011819b0e76250c4a08d8311822514357884f01ce2a62011c01f0056008a00fc01f002a002400085a5051e02d4132894711b2246402b832b026100ae00f8009051e13c401580b504ca251c0d688d880571d7c00f828f05120bd200fc01f0c0a00da00fc01f005500de00f84f304f2030414788ef1cfe00d44a387a1118223640e58918803f13cc13c873b0e7e007c00340358e6a0142015c4f304f2008e14780091282220c460892b001225042fc8001128603043718d5c8013030449d80150002169414788ef1286))) (q (q (ReplayFast.packedGroup 6 0x27e43ea802d0efa307c07888d90ece1d142d782e907261fbc6aa88a7042a25142668a871a06195c1d886e514d60f0c0a785b680171ce4001400991de000c5348007047e181c00a8001120a1cec4a480df0b71001e001873901860422002c5250fd627e400e8001120a1da43be87671772142426a80b08007246400188ef00260004482831506b2006c00c80090046001c00e80170dda00143eb87e311260bec6198d6d14362b840f688a9134e1a2c22a8b6b05e621640ba8642800b006449c80130002241401180190016000c4778013058e000448283590046002418a880111321d6c1c7825f0ede005c376829f151e00145c5854f032a05a400d8019000e0bcc0f18615047e01ba00bc017000623bc011800900260b1c0008905062a0d6400d81bf0032001c00e894d12de356409b880101962a5445688931122226403b807514721f543ad82fb04860554242892f09c200c43488098802f000c4778001120a005c484801f1125005e00c8016803f000c4778013058e00140008a8f171606543b78025120a0c541ac801b0032001c00e890903ea226400f875b18c9009600188ef0046004c1638001120a0c541ac801b003200742a788011126226454a876f0eb606541c7825f0016007e30e82f303c600540b4829e803b000438389048037005400f4019800a001c0008905002a1a8c00c801d0b9a08fc001861d016a0e8401240198002241400e85cd047e24ec386800311de005400c80050012008c003801b0d4615244a289950d22224c44883a1151e2a2c3ea84d50bda037c2eb85d51256246446c83dd137500764a08015003a007e0028007000221ca00ec019000a000400188ef0012008c003890513c20df44a2808708361c1c00a88d9123224ac33388a7062a1f9c099802701d61d5441785a7007e2b8200cc001000e001448280150d46130c00c8003000a000448288ef0e0e13c41fb84db09ae019c2a28919018a236200cc0090002001c0028003120a2784011823f1276152407287b48007000c00480050046001c00089050032007446c891912820c5408d81850186229c20d82711c42230449584690fc61f943d2876f16062b940da898e803b00244a24019800600142e68009004600044828707128a236448c823f0d2224ec07588a702ca13cc0c8893e801f00041134003801200140038001120a000c11f893b0c0e1c3400c894512722524007892b19ba1214100400f92820004482823f12761c3401184e115b9000e00980230002241400580231272153c00e892b12320024003894508d22e6c0098015000a00044828003007230f411e8893112a225c345801f16062b944178085127e30bc10b800f0bf62f3460d8212803f013c0d7861505ca026c32a809f00fe0c3200ec2310033004c0118001120a002e48c8939114e0c540054013800a2362005c70706be2e52004c0070e6a251c00089050e02001401188d9123200b41af87e11122199c6198c3d1436151437b8c0709e60182002c023000e0004482800b00120bb4002873516de251c00a823f0f4225044958919140224ec4428a3907a624e40ff801e800b002c11f893b00120bb40098485020a001422a8945004600044828919127e104c460854904dd004e0028455001225140058023000e0004482823f1276250449589431b0617d400984b5006e045c30e8412802724ac5cd86071272252457a40098016004c00d80190012002c0038001120a1cd444389470052005411f89190dc61f6200cc0090026001c00c84fb110d006600580130035005e00386f68013002c0028013002e006400f80070002169437b8e3d005e002200cc01700260014005800100f5005e002873508aa004c39a80548027002c00b801d00320b6c11f80350025007630f80168033005c14d8023000e006439a80450049006600c8017802e002c4a04017803a005c49d401d8016027200bc28709fa00142d2800b000e005c1758a0716a6229c26f86071292016a00bc8c1000224144f680c711de13f4002800b136a1f344de801d16361c3c39a845502422a62002c00b004600044828005002a08fc49d870d050e23bc01287350056005c01e89411232229c4a289ed01be092c49c84f1140e23045108dd8807b0014143825280570014011841b001608fc14380250e6a23bc49d80071232229c4a282ff0266068a012c2530039006e11f893b0046001c00089050a92106c3868919114e25141af81331382285439640178002186c0af4013802a001c0008905128e1e8448c831b1402222c3ad801316a62a743108284802700540038001120a24645008889105e008c45381331aaa1bdc2c04009928e008c49d85250016000448280070dee0584009889113f2005c26f86f90c3200243748a011b16138c48d401791321d6c44b882f112628e4292893109720f4c10488a50f2a245a009c001120a1c040058007058a0bac16d801f13c21bdc0098a91132900160118007000224140028e7f009a005449d8549004a0014005804b144e39fc0118001120a1cd44a289410d220122002c001120a1c1c00386290016008c00b823f090a24ec2a4828711de26544498891112a28e454587eb15ca00ac39a8015128a006c25a85ed01be16e425f84c1125624fc4a084690d2206745b488191c462f345d280050172011a00dc93b0c0e) (ReplayFast.packedGroup 4 0x4007855b104e27ac14380fe801f0024003840708d22514453893d063e0054001800d05d20004482823f001e224c4488895112e2c0c4fc8ae5105e1e3400986f7127213ec2c28c8d0df204a446085ed0022306c1318b1880271c3c004893d001a001c001810100d6250c03c88c0801f1c3c0048003001a0004482800f020211543e28e8c801f00240068001120a1bdc4848e8c801b00240018739003200540098007080e0004482894711b22514234893d005a20a4448800d17361bdc2ad89a715022424557894311de1484110400d800224144a388d9005a20a43e4893d0032001c20384690026003c1be81a9001a0c7c45388ef0b0e0b2c5c480910041003e00780198e7a000a00bc06919a1004e11f80130006137c00b80590e7a003a009c01300062d6446c8001120a00b44148577000e101c001873d0ab5004e004893c800f24ac0018007002623bc00c873d00a10066000890500061cfc30282ef0ebe1bdc45382150076187c46c40138006000448282df03161cf439c875f047e251c49d8939128225144768891050e00b446c4007800e004c00bc0030e7a29a2009c28700061ce40048001120a014c6e140098e7e000a003c007000623bc004800b128e24fc39f8939000224141b5801500061bdc49e8801112622445838a8f1472)) (q (ReplayFast.packedGroup 3 0x28e43ea882f0b0a03ec07e8301099207e45df4011800e0074000890510fe22244f5882f0e5a30bc2508b80801f0024003840700162e6c4a28947000a24fc32b893d003a04f40e1400b801e25144a38005127e195c00385fb080e0024234893d001a000c00e8001120a0e1408d88ef12ce115408081c3148a03fa002c00f128a002400a800d000e000c000800b128e24f400884b5014617b430488c1047e2504143893b0dc61a4407f80331126224432e8a8b03320012008c9450016251c0048007080e11a449e800d173624e42b08941002e24ec026817f128601cc460400f80061cf40018b590012001c203831f001a) (q (ReplayFast.packedGroup 1 0x24fc32b85fb08d224f400a800d0006007400089050e22115434c868f0d2e003c02e88c1015a00445ad878d01e2069c3d68b191436224c4488897160e) (ReplayFast.packedGroup 0 0x30e7a000c39c8947001624e400486f7000e101c5cd8945000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1831831 : (runProg 6 (evenMask 217) (s1831831,get4 s1831831 0) p1831831).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z541 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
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
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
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
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h42 h59 h60 h63 h89 h106 h113 h122 h123 h125 h128
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u25 := (R u89 Z1216 89)
  have u57 := Z2912
  have u121 := Z2913
  have u105 := (R u121 (R u89 Z2944 89) 121)
  have u127 := (R u63 Z3211 63)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3917 u42 42) u106 106)
  have u66 := (R (R Z3918 u42 42) u106 106)
  have u3 := (R (R Z3957 u42 42) u106 106)
  have u67 := (R (R Z3958 u42 42) u106 106)
  have u8 := (R (R Z3993 u42 42) u106 106)
  have u72 := (R (R Z3994 u42 42) u106 106)
  have u124 := (R (R (R Z4120 u42 42) u60 60) u106 106)
  have good : Claims4 f s1831831 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3661,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1039,(R Z1794 u67 67),Z2666⟩,⟨⟨Z507,Z3874,Z507,Z507⟩,(R Z1213 u72 72),(R u7 Z1976 7),Z2800⟩,⟨⟨(R u7 Z695 7),Z4077,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1454 u25 25),Z2280,(R u57 Z3112 57)⟩,⟨Z878,(R Z1583 u127 127),(R Z2458 u64 64),Z3417⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3746,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u6 Z1077 6),Z1840,(R u124 Z2690 124)⟩,⟨⟨Z566,Z4018,Z566,Z566⟩,(R Z1292 u25 25),Z2022,(R u63 Z2820 63)⟩,⟨⟨(R u71 Z730 71),Z4095,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1488,Z2329,(R u128 Z3199 128)⟩,⟨Z911,(R u128 Z1628 128),(R u57 Z2499 57),Z3505⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3784,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u7 Z1126 7),Z1886,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z616,(R (R Z4037 u42 42) u106 106),Z616,Z616⟩,(R u89 Z1360 89),(R u57 Z2083 57),Z2859⟩,⟨⟨Z777,(R (R Z4117 u42 42) u106 106),Z777,Z777⟩,Z1513,(R Z2378 u106 106),(R u128 (R Z3314 u127 127) 128)⟩,⟨Z952,Z1705,Z2586,Z3566⟩⟩,⟨⟨⟨(R (R Z469 u66 66) u106 106),Z3828,(R (R Z469 u66 66) u106 106),(R (R Z469 u66 66) u106 106)⟩,Z1168,(R u70 Z1938 70),Z2770⟩,⟨⟨(R u6 Z650 6),Z4057,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1409,Z2228,(R u57 Z2923 57)⟩,⟨⟨(R u89 (R u65 Z826 65) 89),Z4140,(R u89 (R u65 Z826 65) 89),(R u89 (R u65 Z826 65) 89)⟩,Z1539,Z2410,Z3352⟩,⟨Z998,Z1757,Z2639,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3696,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1051 u69 69),Z1800,(R u124 Z2675 124)⟩,⟨⟨(R Z522 u67 67),Z3878,(R Z522 u67 67),(R Z522 u67 67)⟩,(R u121 (R u89 Z1249 89) 121),(R u71 Z1993 71),Z2805⟩,⟨⟨(R u7 Z703 7),Z4081,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u89 Z1465 89),Z2299,(R u57 Z3122 57)⟩,⟨Z886,Z1587,(R u128 Z2464 128),Z3437⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3759,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1093 70),Z1850,Z2700⟩,⟨⟨Z577,Z4022,Z577,Z577⟩,(R u89 Z1300 89),(R Z2033 u8 8),Z2829⟩,⟨⟨Z746,Z4100,Z746,Z746⟩,Z1493,Z2337,(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨Z928,Z1640,Z2511,Z3514⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3791,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1139 71),Z1895,Z2755⟩,⟨⟨(R Z627 u69 69),Z4042,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1377,(R Z2193 u59 59),Z2878⟩,⟨⟨(R Z787 u72 72),Z4123,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1519,(R u63 Z2385 63),Z3320⟩,⟨Z975,Z1725,(R (R Z2592 u113 113) u122 122),Z3574⟩⟩,⟨⟨⟨Z478,Z3832,Z478,Z478⟩,Z1176,(R u70 Z1946 70),Z2780⟩,⟨⟨(R u70 Z664 70),Z4063,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u124 Z1414 124),(R (R Z2247 u42 42) u60 60),(R u57 Z2951 57)⟩,⟨⟨Z845,Z4145,Z845,Z845⟩,(R u63 Z1544 63),Z2419,Z3376⟩,⟨Z1002,(R Z1769 u3 3),(R Z2645 u123 123),Z3619⟩⟩⟩,⟨⟨⟨⟨Z161,Z3719,Z161,Z161⟩,(R u6 Z1060 6),Z1826,Z2680⟩,⟨⟨Z528,Z3882,Z528,Z528⟩,(R u121 (R u89 Z1257 89) 121),(R u71 Z2000 71),(R u63 Z2811 63)⟩,⟨⟨(R u71 Z714 71),Z4085,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1478 u125 125),Z2306,Z3175⟩,⟨(R Z895 u66 66),(R Z1610 u64 64),Z2474,Z3446⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3763,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u70 Z1102 70),Z1860,Z2726⟩,⟨⟨Z590,Z4027,Z590,Z590⟩,(R Z1321 u122 122),(R Z2060 u72 72),Z2838⟩,⟨⟨Z755,Z4107,Z755,Z755⟩,Z1499,(R Z2351 u42 42),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨Z935,(R u1 Z1655 1),Z2563,Z3522⟩⟩,⟨⟨⟨(R u89 (R u65 Z408 65) 89),Z3803,(R u89 (R u65 Z408 65) 89),(R u89 (R u65 Z408 65) 89)⟩,(R u71 Z1148 71),(R u6 Z1909 6),Z2760⟩,⟨⟨Z633,Z4048,Z633,Z633⟩,Z1383,Z2201,(R Z2884 u64 64)⟩,⟨⟨(R u1 Z798 1),Z4127,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1529,(R u63 Z2390 63),Z3327⟩,⟨Z979,(R (R Z1743 u66 66) u106 106),Z2607,Z3579⟩⟩,⟨⟨⟨Z486,Z3839,Z486,Z486⟩,(R Z1186 u8 8),(R u70 Z1951 70),Z2785⟩,⟨⟨(R u70 Z674 70),Z4067,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u124 Z1420 124),(R u124 Z2257 124),(R u128 (R u124 Z3095 124) 128)⟩,⟨⟨Z860,Z4151,Z860,Z860⟩,(R u63 Z1552 63),(R Z2432 u127 127),Z3384⟩,⟨Z1013,Z1775,Z2650,Z3635⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3729,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u6 Z1071 6),Z1834,(R u124 Z2684 124)⟩,⟨⟨Z552,Z3886,Z552,Z552⟩,(R u89 Z1263 89),Z2005,(R u63 Z2815 63)⟩,⟨⟨(R u71 Z723 71),(R (R Z4091 u42 42) u106 106),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1484,(R (R Z2325 u105 105) u125 125),(R Z3180 u64 64)⟩,⟨Z902,(R u128 Z1617 128),(R u57 Z2490 57),Z3488⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3776,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u7 Z1116 7),(R Z1875 u5 5),Z2742⟩,⟨⟨(R Z602 u5 5),Z4033,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1346 u25 25) u59 59),(R u57 Z2076 57),(R Z2853 u127 127)⟩,⟨⟨Z768,(R (R Z4113 u42 42) u106 106),Z768,Z768⟩,Z1509,Z2359,(R u128 (R u124 Z3303 124) 128)⟩,⟨(R Z947 u67 67),(R u65 Z1673 65),Z2567,Z3547⟩⟩,⟨⟨⟨(R (R Z443 u2 2) u42 42),Z3823,(R (R Z443 u2 2) u42 42),(R (R Z443 u2 2) u42 42)⟩,(R u71 Z1155 71),(R u6 Z1920 6),Z2765⟩,⟨⟨(R u6 Z642 6),(R (R Z4052 u42 42) u106 106),(R u6 Z642 6),(R u6 Z642 6)⟩,Z1392,(R (R Z2219 u105 105) u123 123),Z2908⟩,⟨⟨(R u1 Z811 1),Z4133,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1535,(R u63 Z2398 63),Z3337⟩,⟨Z985,Z1749,(R Z2618 u59 59),Z3596⟩⟩,⟨⟨⟨(R Z496 u3 3),Z3861,(R Z496 u3 3),(R Z496 u3 3)⟩,Z1196,(R u7 Z1967 7),Z2791⟩,⟨⟨Z686,Z4071,Z686,Z686⟩,Z1430,(R u124 Z2269 124),(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩,⟨⟨(R Z870 u2 2),Z4158,(R Z870 u2 2),(R Z870 u2 2)⟩,Z1563,Z2437,Z3390⟩,⟨(R Z1027 u5 5),Z1783,Z2657,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3663,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1043,(R Z1795 u67 67),(R Z2671 u60 60)⟩,⟨⟨Z510,Z3875,Z510,Z510⟩,(R Z1214 u72 72),(R u7 Z1977 7),Z2801⟩,⟨⟨(R u7 Z697 7),Z4078,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u89 Z1455 89),Z2283,(R u63 (R u57 Z3116 57) 63)⟩,⟨Z880,(R Z1584 u127 127),(R Z2459 u64 64),Z3425⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3749,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u70 Z1086 70),Z1846,(R u124 Z2691 124)⟩,⟨⟨Z568,Z4019,Z568,Z568⟩,(R Z1293 u25 25),Z2023,(R u63 Z2821 63)⟩,⟨⟨(R u71 Z732 71),Z4096,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1490,Z2331,(R u128 Z3200 128)⟩,⟨Z913,(R u128 Z1631 128),(R u57 Z2502 57),Z3509⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3786,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1127 7),Z1889,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z619,Z4038,Z619,Z619⟩,(R Z1373 u123 123),(R Z2086 u42 42),Z2860⟩,⟨⟨Z778,(R (R Z4118 u42 42) u106 106),Z778,Z778⟩,Z1516,(R Z2381 u106 106),Z3317⟩,⟨Z956,(R (R Z1715 u2 2) u42 42),(R (R Z2588 u113 113) u122 122),Z3568⟩⟩,⟨⟨⟨(R (R Z471 u66 66) u106 106),Z3829,(R (R Z471 u66 66) u106 106),(R (R Z471 u66 66) u106 106)⟩,Z1170,(R u70 Z1940 70),Z2771⟩,⟨⟨(R u6 Z651 6),Z4058,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u124 Z1410 124),Z2230,(R u57 Z2924 57)⟩,⟨⟨(R u65 Z830 65),Z4141,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1540,Z2412,Z3372⟩,⟨Z999,Z1760,(R (R Z2641 u113 113) u123 123),Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3706,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1053 u69 69),Z1820,Z2676⟩,⟨⟨(R Z524 u67 67),Z3879,(R Z524 u67 67),(R Z524 u67 67)⟩,(R u121 (R u89 Z1251 89) 121),(R u71 Z1994 71),Z2806⟩,⟨⟨(R u7 Z704 7),Z4082,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u89 Z1466 89),Z2300,(R u57 Z3123 57)⟩,⟨Z889,Z1589,(R u128 Z2467 128),Z3441⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3760,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u70 Z1095 70),Z1851,Z2707⟩,⟨⟨Z578,Z4024,Z578,Z578⟩,(R u89 Z1301 89),(R Z2034 u8 8),Z2833⟩,⟨⟨Z749,(R (R Z4102 u42 42) u106 106),Z749,Z749⟩,Z1494,Z2339,(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨Z929,(R u1 Z1644 1),Z2541,Z3515⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3792,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1142 71),(R Z1900 u69 69),Z2756⟩,⟨⟨(R Z628 u69 69),Z4043,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1378,(R Z2194 u59 59),(R Z2880 u64 64)⟩,⟨⟨(R Z789 u72 72),Z4124,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1525,Z2386,Z3321⟩,⟨Z976,Z1731,(R Z2593 u122 122),Z3575⟩⟩,⟨⟨⟨Z480,Z3833,Z480,Z480⟩,Z1178,(R u70 Z1947 70),Z2782⟩,⟨⟨(R u70 Z667 70),Z4064,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u124 Z1416 124),Z2254,(R u57 Z2953 57)⟩,⟨⟨Z847,Z4147,Z847,Z847⟩,(R u63 Z1547 63),Z2421,Z3378⟩,⟨Z1003,(R Z1772 u3 3),(R (R Z2646 u113 113) u123 123),Z3620⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3721,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R u6 Z1063 6),Z1827,(R u124 Z2681 124)⟩,⟨⟨Z533,Z3883,Z533,Z533⟩,(R u121 (R u89 Z1258 89) 121),(R u71 Z2002 71),Z2812⟩,⟨⟨(R u71 Z717 71),Z4086,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1481,Z2311,Z3176⟩,⟨(R Z896 u66 66),(R Z1611 u64 64),Z2476,Z3467⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3764,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1103 70),Z1866,Z2729⟩,⟨⟨Z596,Z4028,Z596,Z596⟩,Z1322,(R Z2061 u72 72),Z2839⟩,⟨⟨Z758,Z4108,Z758,Z758⟩,Z1500,(R Z2354 u42 42),(R u63 (R Z3237 u59 59) 63)⟩,⟨Z937,(R u1 Z1656 1),Z2564,Z3524⟩⟩,⟨⟨⟨(R u89 (R u65 Z411 65) 89),Z3805,(R u89 (R u65 Z411 65) 89),(R u89 (R u65 Z411 65) 89)⟩,(R u71 Z1150 71),(R u6 Z1912 6),Z2761⟩,⟨⟨(R u6 Z635 6),Z4049,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1386,Z2203,(R Z2885 u64 64)⟩,⟨⟨(R u1 Z802 1),Z4128,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1530,(R u63 Z2392 63),Z3328⟩,⟨Z980,(R (R Z1744 u66 66) u106 106),Z2613,Z3589⟩⟩,⟨⟨⟨Z487,Z3840,Z487,Z487⟩,(R Z1187 u8 8),Z1952,Z2786⟩,⟨⟨(R u70 Z677 70),Z4068,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u124 Z1421 124),(R u124 Z2259 124),(R u128 (R u124 Z3096 124) 128)⟩,⟨⟨Z863,Z4153,Z863,Z863⟩,(R u63 Z1553 63),(R Z2433 u127 127),Z3385⟩,⟨Z1019,Z1777,Z2651,Z3639⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3733,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u6 Z1073 6),Z1835,(R u124 Z2687 124)⟩,⟨⟨Z553,Z4015,Z553,Z553⟩,Z1269,Z2011,(R u63 Z2817 63)⟩,⟨⟨(R u71 Z726 71),Z4092,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1485,(R Z2326 u125 125),(R Z3181 u64 64)⟩,⟨Z903,(R u128 Z1620 128),(R u57 Z2493 57),Z3495⟩⟩,⟨⟨⟨Z368,Z3778,Z368,Z368⟩,(R u7 Z1118 7),Z1879,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z609,Z4034,Z609,Z609⟩,(R Z1347 u59 59),(R u57 Z2078 57),(R Z2854 u127 127)⟩,⟨⟨Z769,(R (R Z4114 u42 42) u106 106),Z769,Z769⟩,Z1510,Z2363,(R u128 (R u124 Z3307 124) 128)⟩,⟨(R Z948 u67 67),(R u65 Z1679 65),Z2579,Z3550⟩⟩,⟨⟨⟨Z448,Z3824,Z448,Z448⟩,(R u71 Z1156 71),(R u6 Z1923 6),Z2766⟩,⟨⟨(R u6 Z644 6),Z4053,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u124 Z1405 124),(R (R Z2220 u105 105) u123 123),(R u57 Z2915 57)⟩,⟨⟨(R Z814 u25 25),Z4134,(R Z814 u25 25),(R Z814 u25 25)⟩,Z1536,(R u63 Z2399 63),Z3339⟩,⟨Z989,Z1751,(R Z2619 u59 59),Z3598⟩⟩,⟨⟨⟨(R Z500 u3 3),Z3866,(R Z500 u3 3),(R Z500 u3 3)⟩,Z1200,(R u7 Z1968 7),Z2792⟩,⟨⟨(R u7 Z688 7),Z4072,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1450 u25 25),(R Z2271 u106 106),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z872,Z4160,Z872,Z872⟩,Z1565,Z2446,Z3405⟩,⟨(R Z1028 u5 5),Z1784,Z2659,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3670,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1045,(R Z1798 u67 67),(R Z2673 u60 60)⟩,⟨⟨Z516,Z3876,Z516,Z516⟩,(R Z1215 u72 72),(R u7 Z1978 7),Z2802⟩,⟨⟨(R u7 Z700 7),(R (R Z4079 u42 42) u106 106),(R u7 Z700 7),(R u7 Z700 7)⟩,(R u89 Z1459 89),Z2285,(R u63 (R u57 Z3117 57) 63)⟩,⟨Z882,(R Z1585 u127 127),(R Z2460 u64 64),Z3432⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3756,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1089 70),Z1848,(R u124 Z2693 124)⟩,⟨⟨Z574,Z4020,Z574,Z574⟩,(R Z1294 u25 25),Z2025,(R u63 Z2823 63)⟩,⟨⟨Z735,Z4097,Z735,Z735⟩,Z1491,Z2332,(R (R Z3209 u122 122) u125 125)⟩,⟨Z916,(R u128 Z1633 128),(R u57 Z2503 57),Z3510⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3787,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u7 Z1129 7),Z1890,Z2753⟩,⟨⟨Z622,Z4040,Z622,Z622⟩,Z1375,Z2170,Z2862⟩,⟨⟨Z784,(R (R Z4119 u42 42) u106 106),Z784,Z784⟩,Z1517,Z2382,Z3318⟩,⟨Z958,(R (R Z1718 u2 2) u42 42),(R (R Z2589 u113 113) u122 122),Z3570⟩⟩,⟨⟨⟨(R (R Z472 u66 66) u106 106),Z3830,(R (R Z472 u66 66) u106 106),(R (R Z472 u66 66) u106 106)⟩,Z1172,(R u70 Z1941 70),Z2776⟩,⟨⟨(R u6 Z653 6),Z4059,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u124 Z1411 124),Z2232,(R u57 Z2926 57)⟩,⟨⟨(R u89 (R u65 Z832 65) 89),Z4142,(R u89 (R u65 Z832 65) 89),(R u89 (R u65 Z832 65) 89)⟩,(R u63 Z1541 63),Z2413,Z3373⟩,⟨Z1000,Z1763,(R (R Z2642 u113 113) u123 123),Z3617⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3716,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R Z1055 u69 69),Z1824,Z2677⟩,⟨⟨(R Z526 u67 67),Z3880,(R Z526 u67 67),(R Z526 u67 67)⟩,(R u121 (R u89 Z1252 89) 121),(R u71 Z1997 71),Z2807⟩,⟨⟨(R u7 Z706 7),Z4083,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1468,Z2302,(R u57 Z3124 57)⟩,⟨(R Z892 u66 66),Z1599,(R u128 Z2471 128),Z3443⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3761,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1099 70),Z1852,Z2721⟩,⟨⟨Z579,Z4025,Z579,Z579⟩,(R u89 Z1303 89),Z2042,Z2835⟩,⟨⟨Z751,Z4103,Z751,Z751⟩,Z1496,Z2343,(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨Z931,(R u1 Z1647 1),Z2560,Z3517⟩⟩,⟨⟨⟨(R u89 (R u65 Z402 65) 89),Z3793,(R u89 (R u65 Z402 65) 89),(R u89 (R u65 Z402 65) 89)⟩,(R u71 Z1144 71),(R Z1901 u69 69),Z2757⟩,⟨⟨(R Z631 u69 69),Z4044,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1380,(R Z2195 u59 59),(R Z2881 u64 64)⟩,⟨⟨(R Z790 u72 72),Z4125,(R Z790 u72 72),(R Z790 u72 72)⟩,Z1526,Z2387,Z3323⟩,⟨Z977,(R (R Z1741 u66 66) u106 106),Z2594,Z3577⟩⟩,⟨⟨⟨Z481,Z3835,Z481,Z481⟩,Z1181,(R u70 Z1949 70),Z2783⟩,⟨⟨(R u70 Z668 70),Z4065,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u124 Z1417 124),(R u124 Z2255 124),(R u57 Z2955 57)⟩,⟨⟨Z854,Z4148,Z854,Z854⟩,(R u63 Z1549 63),(R Z2429 u127 127),Z3380⟩,⟨Z1004,Z1773,Z2647,Z3632⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3722,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,(R u6 Z1067 6),Z1828,(R u124 Z2682 124)⟩,⟨⟨Z541,Z3884,Z541,Z541⟩,(R u121 (R u89 Z1260 89) 121),(R u71 Z2003 71),Z2813⟩,⟨⟨(R u71 Z720 71),Z4088,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1482,Z2317,Z3178⟩,⟨Z898,(R Z1612 u64 64),(R u128 Z2477 128),Z3472⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3769,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1105,Z1869,Z2730⟩,⟨⟨Z599,Z4030,Z599,Z599⟩,(R (R Z1344 u25 25) u59 59),(R Z2062 u72 72),Z2844⟩,⟨⟨(R Z760 u8 8),Z4109,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1505,Z2357,(R u128 (R u124 Z3301 124) 128)⟩,⟨Z942,(R u1 Z1659 1),Z2565,Z3545⟩⟩,⟨⟨⟨Z424,Z3806,Z424,Z424⟩,(R u71 Z1152 71),(R u6 Z1915 6),Z2762⟩,⟨⟨(R u6 Z638 6),Z4050,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1387,Z2214,(R u128 Z2887 128)⟩,⟨⟨(R u1 Z804 1),Z4130,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1533,(R u63 Z2394 63),Z3333⟩,⟨Z982,(R (R Z1745 u66 66) u106 106),(R Z2615 u59 59),Z3591⟩⟩,⟨⟨⟨Z490,Z3849,Z490,Z490⟩,Z1191,Z1958,Z2787⟩,⟨⟨(R u70 Z679 70),Z4069,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1422,(R u124 Z2266 124),(R u128 (R u124 Z3097 124) 128)⟩,⟨⟨(R Z866 u2 2),Z4154,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1561,(R Z2434 u127 127),Z3386⟩,⟨Z1022,Z1778,Z2653,Z3641⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3735,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u6 Z1074 6),Z1837,(R u124 Z2688 124)⟩,⟨⟨Z561,Z4016,Z561,Z561⟩,(R Z1290 u25 25),Z2016,Z2818⟩,⟨⟨(R u71 Z727 71),Z4093,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1486,(R (R Z2327 u105 105) u125 125),(R Z3182 u64 64)⟩,⟨Z905,(R u128 Z1622 128),(R u57 Z2496 57),Z3498⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3780,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1120 7),Z1883,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z610,Z4035,Z610,Z610⟩,(R (R Z1348 u25 25) u59 59),(R u57 Z2080 57),(R Z2856 u127 127)⟩,⟨⟨Z771,(R (R Z4115 u42 42) u106 106),Z771,Z771⟩,Z1511,Z2365,(R u128 (R u124 Z3308 124) 128)⟩,⟨(R Z950 u67 67),(R (R Z1687 u105 105) u113 113),Z2580,Z3563⟩⟩,⟨⟨⟨Z450,Z3826,Z450,Z450⟩,Z1158,(R u6 Z1925 6),Z2767⟩,⟨⟨(R u6 Z647 6),Z4055,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1406,(R (R Z2222 u105 105) u123 123),(R u57 Z2916 57)⟩,⟨⟨(R u65 Z821 65),Z4135,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1537,(R u63 Z2401 63),Z3341⟩,⟨Z990,Z1752,(R Z2620 u59 59),Z3613⟩⟩,⟨⟨⟨Z504,Z3868,Z504,Z504⟩,Z1207,(R u7 Z1971 7),Z2796⟩,⟨⟨(R u7 Z691 7),Z4073,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1451 u25 25),Z2276,(R u57 Z3110 57)⟩,⟨⟨Z873,Z4163,Z873,Z873⟩,Z1572,Z2450,Z3413⟩,⟨Z1032,Z1786,Z2660,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3689,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1048,Z1799,Z2674⟩,⟨⟨(R Z521 u67 67),Z3877,(R Z521 u67 67),(R Z521 u67 67)⟩,(R u121 (R u89 Z1246 89) 121),(R u71 Z1988 71),Z2803⟩,⟨⟨(R u7 Z701 7),Z4080,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u89 Z1460 89),Z2297,(R u63 (R u57 Z3118 57) 63)⟩,⟨Z884,(R Z1586 u127 127),(R Z2461 u64 64),Z3434⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3758,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1091 70),Z1849,Z2696⟩,⟨⟨Z576,(R (R Z4021 u42 42) u106 106),Z576,Z576⟩,(R u89 Z1297 89),Z2028,(R u63 Z2824 63)⟩,⟨⟨Z739,Z4098,Z739,Z739⟩,Z1492,Z2333,(R u63 Z3231 63)⟩,⟨(R Z921 u3 3),Z1634,(R u57 Z2505 57),Z3512⟩⟩,⟨⟨⟨(R Z391 u25 25),Z3789,(R Z391 u25 25),(R Z391 u25 25)⟩,(R u7 Z1130 7),Z1892,Z2754⟩,⟨⟨Z625,Z4041,Z625,Z625⟩,Z1376,(R Z2191 u59 59),Z2865⟩,⟨⟨(R Z786 u72 72),(R (R Z4121 u42 42) u106 106),(R Z786 u72 72),(R Z786 u72 72)⟩,Z1518,Z2383,Z3319⟩,⟨Z973,Z1722,(R (R Z2591 u113 113) u122 122),Z3572⟩⟩,⟨⟨⟨Z474,Z3831,Z474,Z474⟩,Z1174,(R u70 Z1944 70),Z2778⟩,⟨⟨(R u70 Z661 70),Z4061,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1412,Z2241,(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩,⟨⟨(R u89 (R u65 Z835 65) 89),Z4143,(R u89 (R u65 Z835 65) 89),(R u89 (R u65 Z835 65) 89)⟩,(R u63 Z1543 63),Z2415,Z3375⟩,⟨Z1001,(R Z1768 u3 3),(R (R Z2644 u113 113) u123 123),Z3618⟩⟩⟩,⟨⟨⟨⟨Z141,Z3718,Z141,Z141⟩,(R Z1056 u69 69),Z1825,(R u124 Z2678 124)⟩,⟨⟨Z527,Z3881,Z527,Z527⟩,(R u121 (R u89 Z1255 89) 121),(R u71 Z1999 71),(R u63 Z2808 63)⟩,⟨⟨Z709,Z4084,Z709,Z709⟩,(R u89 Z1471 89),Z2304,Z3158⟩,⟨(R Z894 u66 66),(R Z1609 u64 64),(R u128 Z2473 128),Z3445⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3762,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u70 Z1100 70),Z1858,Z2722⟩,⟨⟨Z580,Z4026,Z580,Z580⟩,Z1306,(R Z2059 u72 72),Z2836⟩,⟨⟨Z752,Z4106,Z752,Z752⟩,Z1497,Z2345,(R (R u63 Z3235 63) u64 64)⟩,⟨Z933,(R u1 Z1653 1),Z2562,Z3519⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3794,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1146 71),Z1905,Z2758⟩,⟨⟨(R Z632 u69 69),Z4046,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1381,(R Z2196 u59 59),(R Z2883 u64 64)⟩,⟨⟨(R u1 Z795 1),Z4126,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1528,(R u63 Z2388 63),Z3325⟩,⟨Z978,(R Z1742 u66 66),Z2604,Z3578⟩⟩,⟨⟨⟨Z484,Z3837,Z484,Z484⟩,(R Z1184 u8 8),(R u70 Z1950 70),Z2784⟩,⟨⟨(R u70 Z670 70),(R (R Z4066 u42 42) u106 106),(R u70 Z670 70),(R u70 Z670 70)⟩,(R u124 Z1419 124),Z2256,(R (R Z2972 u42 42) u60 60)⟩,⟨⟨Z856,Z4149,Z856,Z856⟩,(R u63 Z1550 63),(R Z2431 u127 127),Z3382⟩,⟨Z1006,Z1774,Z2648,Z3633⟩⟩⟩,⟨⟨⟨⟨Z187,Z3724,Z187,Z187⟩,(R u6 Z1069 6),Z1829,Z2683⟩,⟨⟨Z550,Z3885,Z550,Z550⟩,(R u121 (R u89 Z1261 89) 121),(R u71 Z2004 71),(R u63 Z2814 63)⟩,⟨⟨(R u71 Z721 71),Z4090,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1483,(R (R Z2323 u105 105) u125 125),(R Z3179 u64 64)⟩,⟨Z900,(R Z1613 u64 64),Z2483,Z3479⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3775,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1113 7),(R Z1874 u5 5),Z2736⟩,⟨⟨(R Z601 u5 5),Z4032,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1345 u25 25) u59 59),(R Z2063 u72 72),Z2845⟩,⟨⟨(R Z761 u8 8),Z4111,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1508,Z2358,(R u128 (R u124 Z3302 124) 128)⟩,⟨(R Z945 u67 67),(R u65 Z1670 65),Z2566,Z3546⟩⟩,⟨⟨⟨Z433,Z3816,Z433,Z433⟩,(R u71 Z1153 71),(R u6 Z1918 6),Z2764⟩,⟨⟨(R u6 Z641 6),Z4051,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1389,(R (R Z2217 u105 105) u123 123),(R u128 Z2894 128)⟩,⟨⟨(R u1 Z808 1),Z4132,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1534,(R u63 Z2396 63),Z3335⟩,⟨Z983,Z1746,(R Z2616 u59 59),Z3593⟩⟩,⟨⟨⟨Z493,Z3854,Z493,Z493⟩,Z1194,(R u7 Z1965 7),Z2788⟩,⟨⟨Z682,Z4070,Z682,Z682⟩,Z1428,(R u124 Z2268 124),(R u124 Z3098 124)⟩,⟨⟨(R Z868 u2 2),Z4156,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1562,Z2435,Z3388⟩,⟨(R Z1025 u5 5),Z1780,Z2654,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3739,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u6 Z1076 6),Z1839,Z2689⟩,⟨⟨Z562,Z4017,Z562,Z562⟩,(R Z1291 u25 25),Z2019,Z2819⟩,⟨⟨(R u71 Z729 71),Z4094,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1487,(R (R Z2328 u105 105) u125 125),(R u128 Z3198 128)⟩,⟨Z907,(R u128 Z1626 128),(R u57 Z2497 57),Z3500⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3783,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1122 7),Z1884,(R Z2750 u125 125)⟩,⟨⟨Z613,Z4036,Z613,Z613⟩,(R u89 Z1351 89),(R u57 Z2081 57),(R Z2857 u127 127)⟩,⟨⟨Z772,(R (R Z4116 u42 42) u106 106),Z772,Z772⟩,Z1512,(R Z2376 u106 106),(R u128 (R u124 Z3309 124) 128)⟩,⟨Z951,Z1693,Z2583,Z3564⟩⟩,⟨⟨⟨Z459,Z3827,Z459,Z459⟩,Z1163,(R u70 Z1935 70),Z2768⟩,⟨⟨(R u6 Z648 6),Z4056,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u124 Z1408 124),Z2223,(R u57 Z2917 57)⟩,⟨⟨(R u65 Z824 65),Z4138,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u63 Z1538 63),Z2409,Z3351⟩,⟨Z994,Z1754,Z2626,Z3614⟩⟩,⟨⟨⟨Z506,Z3873,Z506,Z506⟩,(R Z1212 u72 72),(R u7 Z1974 7),Z2797⟩,⟨⟨(R u7 Z694 7),Z4075,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1453 u25 25),Z2278,(R u57 Z3111 57)⟩,⟨Z875,(R Z1582 u127 127),(R Z2456 u64 64),Z3415⟩,⟨Z1037,Z1789,Z2663,Z3658⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1831831 ok1831831)
