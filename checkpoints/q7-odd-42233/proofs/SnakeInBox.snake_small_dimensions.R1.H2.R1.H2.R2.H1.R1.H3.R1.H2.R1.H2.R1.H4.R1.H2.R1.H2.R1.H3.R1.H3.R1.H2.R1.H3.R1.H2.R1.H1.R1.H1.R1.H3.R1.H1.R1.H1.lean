import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2476951 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 1187975) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 417827) (lf 14564253847) (lf 17114718415)) (node (node (lf 12013756563) (lf 17046683672) (lf 12013756563) (lf 12013756563)) (lf 8389107757) (lf 53332555767837) (lf 69826975096895)) (node (node (lf 12819112095) (lf 123159932829786) (lf 12819112095) (lf 12819112095)) (lf 13490512067) (lf 9445746397716005191888) (lf 3227941)) (node (lf 8560081976655523119240) (lf 14027448523) (lf 130857723322538) (lf 3342701))) (node (node (node (lf 1220741) (lf 14630838362) (lf 1220741) (lf 1220741)) (lf 99517749035156) (lf 66526426865689) (lf 9445818464106941382832)) (node (node (lf 954848892909928580) (lf 109963242962996) (lf 954848892909928580) (lf 954848892909928580)) (lf 69823350956079) (lf 123709890928797) (lf 141304359002361)) (node (node (lf 123705863954589) (lf 138553766936676) (lf 123705863954589) (lf 123705863954589)) (lf 119310502125765) (lf 13134568224772871192612) (lf 3350935)) (node (lf 1417261) (lf 62128917192781) (lf 68727060930637) (lf 3408249))) (node (node (node (lf 1286277) (lf 1187864) (lf 1286277) (lf 1286277)) (lf 8120623157) (lf 52233044189211) (lf 8523800631)) (node (node (lf 6107127827) (lf 128655075131446) (lf 6107127827) (lf 6107127827)) (lf 5033730115) (lf 12913153249393756454942) (lf 3187075)) (node (lf 55528357437477) (lf 120410282221763) (lf 15570878630) (lf 3178833)) (node (lf 8707709976289488486564) (lf 6107586627) (lf 139104396091597) (lf 3383707))) (node (node (node (lf 401425) (lf 16643981329) (lf 401425) (lf 401425)) (lf 8120508441) (lf 8191345281055680184474) (lf 1007723)) (node (node (lf 12684861595) (lf 119860189937736) (lf 12684861595) (lf 12684861595)) (lf 117111478853827) (lf 17114587343) (lf 3260685)) (node (lf 1368103) (lf 13758980293) (lf 136904835899561) (lf 3375457)) (node (lf 16040583343) (lf 12544182333624451366932) (lf 69826438324271) (lf 13422362629)))) (node (node (node (node (lf 1204359) (lf 11275395112) (lf 1204359) (lf 1204359)) (lf 12148170899) (lf 14966907031) (lf 1657386792662171728)) (node (node (lf 46730922074131) (lf 109962437656616) (lf 46730922074131) (lf 46730922074131)) (lf 68723839311901) (lf 105181121531399715726917660) (lf 14093884496544902398014)) (node (node (lf 14966579355) (lf 136354072559706) (lf 14966579355) (lf 14966579355)) (lf 1646791) (lf 9445746396616225063072) (lf 3309873)) (node (lf 1400875) (lf 13893198023) (lf 62129722712165) (lf 3375473))) (node (node (node (lf 188423) (lf 15301927012) (lf 188423) (lf 188423)) (lf 93696104730988573316399126) (lf 66526426767385) (lf 974931)) (node (node (lf 12282159251) (lf 125356405981236) (lf 12282159251) (lf 12282159251)) (lf 8523341855) (lf 139103053717661) (lf 141304358969569)) (node (node (lf 2885984291) (lf 138554169589866) (lf 2885984291) (lf 2885984291)) (lf 128107668906181) (lf 130307497435301) (lf 3178821)) (node (lf 4094009381) (lf 132506252353743) (lf 132507057873125) (lf 3506553))) (node (node (node (lf 1679533) (lf 12080783412) (lf 1679533) (lf 1679533)) (lf 3691323417) (lf 50033349713947) (lf 140754200363224)) (node (node (lf 120407060603027) (lf 139650191573046) (lf 120407060603027) (lf 120407060603027)) (lf 13624729795) (lf 140202833862875) (lf 3293443)) (node (lf 99517145063587) (lf 129207314768067) (lf 16712016101) (lf 3391829)) (node (lf 7449485359) (lf 14295916739) (lf 9298240007368016167116) (lf 3506559))) (node (node (node (lf 1450129) (lf 12080021528) (lf 1450129) (lf 1450129)) (lf 11584834534455200006170) (lf 999919527894007962) (lf 1711436586065690684)) (node (node (lf 14832378013) (lf 131954818023496) (lf 14832378013) (lf 14832378013)) (lf 125908377182403) (lf 53332689952801) (lf 3211535)) (node (lf 11745435815) (lf 14832771277) (lf 9150666052578913616040) (lf 3490145)) (node (lf 62126769446957) (lf 121510599237829) (lf 140203907735787) (lf 15033475168)))) (node (node (node (node (lf 1597587) (lf 12214919222) (lf 1597587) (lf 1597587)) (lf 1482805) (lf 122060287819926) (lf 1657386792527724592)) (node (node (lf 46732801155093) (lf 125355600674856) (lf 46732801155093) (lf 46732801155093)) (lf 138551150149804) (lf 123709890977949) (lf 141304358887647)) (node (node (lf 8191210140627843104918) (lf 128657893703776) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1695943) (lf 7181459523) (lf 3424567)) (node (lf 7181000739) (lf 16040714439) (lf 68726792478821) (lf 3482023))) (node (node (node (lf 1237127) (lf 16107233392) (lf 1237127) (lf 1237127)) (lf 104465887019174) (lf 15101272265) (lf 811091)) (node (node (lf 18143619751945) (lf 138550545711156) (lf 18143619751945) (lf 18143619751945)) (lf 105015575691422) (lf 1826911) (lf 141304224686305)) (node (node (lf 11476967587) (lf 139654083887216) (lf 11476967587) (lf 11476967587)) (lf 8560262142083443769480) (lf 129757741613220) (lf 3227975)) (node (lf 12684992683) (lf 8265082710607389065360) (lf 139104127639781) (lf 3375485))) (node (node (node (lf 1433735) (lf 1187904) (lf 1433735) (lf 1433735)) (lf 4362510361) (lf 104576584816600607743361050) (lf 8523849851)) (node (node (lf 1946378261) (lf 15033172032) (lf 1946378261) (lf 1946378261)) (lf 55530236715075) (lf 15101321375) (lf 3482023)) (node (lf 125906229436579) (lf 1053962173263995074) (lf 16175145161) (lf 3539285)) (node (lf 11879702695) (lf 1728659) (lf 9298240007367613317292) (lf 1089560))) (node (node (node (lf 3422724115) (lf 14227767320) (lf 3422724115) (lf 3422724115)) (lf 11585104751532353863706) (lf 68725987057755) (lf 141304224653533)) (node (node (lf 1302559) (lf 119860995244116) (lf 1302559) (lf 1302559)) (lf 125908377247941) (lf 12986944727638820388896) (lf 3326223)) (node (lf 12282355879) (lf 15906611405) (lf 59930564976683) (lf 3424613)) (node (lf 132503030849709) (lf 8117540287063797563540) (lf 16175194287) (lf 15704563818)))) (node (node (node (node (lf 172037) (lf 13422878792) (lf 172037) (lf 172037)) (lf 99517816152213) (lf 66526963769429) (lf 9445818464107210014928)) (node (node (lf 117108525670547) (lf 138549740404776) (lf 117108525670547) (lf 117108525670547)) (lf 4362592311) (lf 139103053766861) (lf 140754603065566)) (node (node (lf 53330676293661) (lf 139653010145376) (lf 53330676293661) (lf 53330676293661)) (lf 12101460469257547055112) (lf 59930162274341) (lf 3440955)) (node (lf 129204227498147) (lf 53331750412361) (lf 68726792478765) (lf 3424627))) (node (node (node (lf 79790579942186610048679940) (lf 16912539772) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 855784546461073558) (lf 136903762026697) (lf 1728691)) (node (node (lf 1946378259) (lf 116560447045686) (lf 1946378259) (lf 1946378259)) (lf 1144019320927797406) (lf 69825498701903) (lf 1157564759124345056)) (node (lf 801734203301724323) (lf 58829979607107) (lf 15637995687) (lf 3457353)) (node (lf 15906250925) (lf 1728595) (lf 139104127639725) (lf 3473789))) (node (node (node (lf 1695919) (lf 15033573472) (lf 1695919) (lf 1695919)) (lf 8120606745) (lf 121510733439179) (lf 8523833451)) (node (node (lf 6241361941) (lf 16643981376) (lf 6241361941) (lf 6241361941)) (lf 55530505183301) (lf 17114587355) (lf 3227913)) (node (lf 125906229502117) (lf 5436448837) (lf 15638012073) (lf 3277149)) (node (lf 12819226795) (lf 51132995625029) (lf 62129856929839) (lf 12214255621))) (node (node (node (lf 12013707411) (lf 15704342552) (lf 12013707411) (lf 12013707411)) (lf 4362575901) (lf 51133398294557) (lf 140754468700348)) (node (node (lf 6375596059) (lf 131955623329876) (lf 6375596059) (lf 6375596059)) (lf 8412670172895966150788) (lf 123709890961617) (lf 3195163)) (node (lf 3288670245) (lf 5302214727) (lf 109412288167125515646877738) (lf 3391851)) (node (lf 1466419) (lf 14967054547) (lf 16040943823) (lf 16644087928))))) (node (node (node (node (node (lf 1204357) (lf 196615) (lf 1204357) (lf 1204357)) (lf 417811) (lf 14967005383) (lf 17114718383)) (node (node (lf 7748434236364146507923) (lf 98967321215016) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8389107741) (lf 68725987057741) (lf 69826438225983)) (node (node (lf 14966595743) (lf 125358956118106) (lf 14966595743) (lf 14966595743)) (lf 13490512067) (lf 8302034753247350751392) (lf 3326245)) (node (lf 1044928033423917192) (lf 14027448519) (lf 129758144315562) (lf 3285391))) (node (node (node (lf 1351813) (lf 15033171975) (lf 1351813) (lf 1351813)) (lf 846776247694688404) (lf 66526963769417) (lf 9445818463007429755056)) (node (node (lf 1237015) (lf 116560312827956) (lf 1237015) (lf 1237015)) (lf 69823350956063) (lf 139103322218701) (lf 141304359002353)) (node (node (lf 88521290514576) (lf 139653278580836) (lf 88521290514576) (lf 88521290514576)) (lf 128106595147973) (lf 1603340847750348836) (lf 3473729)) (node (lf 3020251173) (lf 62128917192777) (lf 68727060930605) (lf 3424633))) (node (node (node (lf 1417349) (lf 11274616849) (lf 1417349) (lf 1417349)) (lf 4362526761) (lf 51133398212635) (lf 2039929)) (node (node (lf 10404368998033204142098) (lf 131953610063926) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 13356277955) (lf 12913288357932668928030) (lf 3195139)) (node (lf 55528894308389) (lf 129207314784459) (lf 130857454583974) (lf 3211601)) (node (lf 1433647) (lf 6107586579) (lf 139104396091565) (lf 3408255))) (node (node (node (lf 663569) (lf 16644186232) (lf 663569) (lf 663569)) (lf 4228358171) (lf 999920078253867162) (lf 1007707)) (node (node (lf 14832345243) (lf 123158724870216) (lf 14832345243) (lf 14832345243)) (lf 125907571876035) (lf 17114587295) (lf 3293453)) (node (lf 100616656707747) (lf 14832738507) (lf 136905372803273) (lf 3408225)) (node (lf 1450033) (lf 12544200348022960848916) (lf 13503521126143666798638) (lf 13422862408)))) (node (node (node (node (lf 1335431) (lf 12080021511) (lf 1335431) (lf 1335431)) (lf 12282388643) (lf 122060287918278) (lf 1657386792662171696)) (node (node (lf 46731190509587) (lf 116559507521576) (lf 46731190509587) (lf 46731190509587)) (lf 139100905971885) (lf 123709890978005) (lf 14093884496544365527102)) (node (node (lf 12819095703) (lf 138553095848026) (lf 12819095703) (lf 12819095703)) (lf 13893165251) (lf 7181475939) (lf 3326257)) (node (lf 3154485291) (lf 14966972619) (lf 68727060930667) (lf 3408241))) (node (node (node (lf 319495) (lf 15704342535) (lf 319495) (lf 319495)) (lf 105015642841239) (lf 15101272277) (lf 974899)) (node (node (lf 12282224791) (lf 128654940913716) (lf 12282224791) (lf 12282224791)) (lf 69823216672799) (lf 8265136760400524181660) (lf 141304358904033)) (node (node (lf 3422855203) (lf 139653681234026) (lf 3422855203) (lf 3422855203)) (lf 8560262142083443769540) (lf 129757943210180) (lf 3227973)) (node (lf 7315365933) (lf 123709085556937) (lf 139104396091627) (lf 3539321))) (node (node (node (lf 918828892453732484) (lf 12214255633) (lf 918828892453732484) (lf 918828892453732484)) (lf 8120623145) (lf 104576584825608357357961290) (lf 17181909224)) (node (node (lf 120407194820755) (lf 13422362688) (lf 120407194820755) (lf 120407194820755)) (lf 945866985711370435) (lf 123710025195679) (lf 3326211)) (node (lf 125905424130211) (lf 981897982156300482) (lf 15638241481) (lf 3424597)) (node (lf 7449468971) (lf 14295916691) (lf 9298240007368016167084) (lf 3539327))) (node (node (node (lf 1712273) (lf 12214255640) (lf 1712273) (lf 1712273)) (lf 11585104751533025017898) (lf 1810525) (lf 1711436586065559612)) (node (node (lf 12684861589) (lf 136352864600136) (lf 12684861589) (lf 12684861589)) (lf 117111747322053) (lf 12986944728738600517712) (lf 3244303)) (node (lf 12282306727) (lf 15906513101) (lf 1925227) (lf 3514795)) (node (lf 62126769446953) (lf 119311307415701) (lf 132507192090831) (lf 15301640197)))) (node (node (node (node (lf 1597603) (lf 524295) (lf 1597603) (lf 1597603)) (lf 11363464594523139899412) (lf 122059885166742) (lf 141303419363565)) (node (node (lf 46732801187861) (lf 128654135607336) (lf 46732801187861) (lf 46732801187861)) (lf 138551150149788) (lf 121510733455565) (lf 141304358887615)) (node (node (lf 53328528793625) (lf 131956428636256) (lf 53328528793625) (lf 53328528793625)) (lf 1646665) (lf 7181459491) (lf 3473719)) (node (lf 10994736874783114616866) (lf 16040845519) (lf 59930565189709) (lf 3506545))) (node (node (node (lf 1368199) (lf 16643981319) (lf 1368199) (lf 1368199)) (lf 104465887019158) (lf 16711950553) (lf 811059)) (node (node (lf 2214797333) (lf 139650057355316) (lf 2214797333) (lf 2214797333)) (lf 139650796011694) (lf 53332690034767) (lf 141303956250849)) (node (node (lf 12013838499) (lf 138555109113976) (lf 12013838499) (lf 12013838499)) (lf 1663051) (lf 1062977070777794724) (lf 3375433)) (node (lf 15906218155) (lf 8855378520966094717072) (lf 130307900350669) (lf 3391869))) (node (node (node (lf 1695879) (lf 14227767313) (lf 1695879) (lf 1695879)) (lf 8120705077) (lf 104576584825607806998102042) (lf 8389615723)) (node (node (lf 4093878299) (lf 15301640256) (lf 4093878299) (lf 4093878299)) (lf 46734412128323) (lf 140202833862863) (lf 3514795)) (node (lf 99517413531813) (lf 1679437) (lf 16175145129) (lf 3359067)) (node (lf 12819243183) (lf 14698569923) (lf 1957999) (lf 11275378728))) (node (node (node (lf 82814444134824463330082835) (lf 14630469656) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1548349) (lf 53332555816989) (lf 139104127525053)) (node (node (lf 4228128799) (lf 123159530176596) (lf 4228128799) (lf 4228128799)) (lf 7822338331541218279556) (lf 123710025212113) (lf 3522835)) (node (lf 6715398561535624495238) (lf 5436465227) (lf 61030076801099) (lf 3457381)) (node (lf 132503030833321) (lf 990910679573217428) (lf 140203907735759) (lf 16107044869)))) (node (node (node (node (lf 303109) (lf 14227767303) (lf 303109) (lf 303109)) (lf 103915996881045) (lf 53332287332377) (lf 9445818464107210014896)) (node (node (lf 117110136283283) (lf 139649252048936) (lf 117110136283283) (lf 117110136283283)) (lf 4362592287) (lf 139103053766813) (lf 140754603065534)) (node (node (lf 53330676293657) (lf 128658162139236) (lf 53330676293657) (lf 53330676293657)) (lf 12101460473106039095304) (lf 1603340847750594628) (lf 3473723)) (node (lf 129204361715875) (lf 62128917192783) (lf 68727060930661) (lf 3506547))) (node (node (node (lf 756683911430455428) (lf 17046683655) (lf 756683911430455428) (lf 756683911430455428)) (lf 4362526773) (lf 1117015867454554312) (lf 1720498)) (node (node (lf 50029725442067) (lf 119858981978166) (lf 50029725442067) (lf 50029725442067)) (lf 11806208975238779502624) (lf 69825498701855) (lf 1157564758855909600)) (node (lf 1351717) (lf 12175256455500821782594) (lf 16040648871) (lf 3490121)) (node (lf 12684992677) (lf 6107603027) (lf 139104396091621) (lf 3506557))) (node (node (node (lf 927837191354318982) (lf 15301640209) (lf 927837191354318982) (lf 927837191354318982)) (lf 4362412057) (lf 121510733373595) (lf 8523833435)) (node (node (lf 85837127663781805736280084) (lf 16912449600) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 55531042054213) (lf 14967070879) (lf 3178765)) (node (lf 6641602578041397330052) (lf 6241755205) (lf 136905372803301) (lf 3277151)) (node (lf 16040452267) (lf 46734814781461) (lf 69826572574799) (lf 12214902838))) (node (node (node (lf 14161191059) (lf 16107044888) (lf 14161191059) (lf 14161191059)) (lf 8389140541) (lf 68725718605853) (lf 139104060407996)) (node (node (lf 6375596055) (lf 136353669906516) (lf 6375596055) (lf 6375596055)) (lf 8412670172896167501956) (lf 141302345474265) (lf 3277083)) (node (lf 97318121824421) (lf 6375989323) (lf 109412288176132714901618730) (lf 3441003)) (node (lf 434227) (lf 14564352199) (lf 16040943791) (lf 16912449541))))) (node (node (node (node (node (lf 1335429) (lf 1105944) (lf 1335429) (lf 1335429)) (lf 12282405043) (lf 14967005335) (lf 9372026984762365821102)) (node (node (lf 1220629) (lf 100066832859176) (lf 1220629) (lf 1220629)) (lf 68723839311925) (lf 68725987057693) (lf 14093884496544902529118)) (node (node (lf 10671579287) (lf 128657491050586) (lf 10671579287) (lf 10671579287)) (lf 13893181639) (lf 9445746397716005191840) (lf 3309867)) (node (lf 1044931881915957384) (lf 14966989007) (lf 130857655943338) (lf 3309935))) (node (node (node (lf 1613957) (lf 15033491552) (lf 1613957) (lf 1613957)) (lf 103366241058964) (lf 53332287234073) (lf 1007735)) (node (node (lf 100615985488019) (lf 119858847760436) (lf 100615985488019) (lf 100615985488019)) (lf 8523341879) (lf 139103322218653) (lf 141304359002337)) (node (node (lf 123156108116112) (lf 131957099724906) (lf 123156108116112) (lf 123156108116112)) (lf 119311039013061) (lf 130307766132933) (lf 3522881)) (node (lf 3288703013) (lf 101553310987325458780586000) (lf 68726792429645) (lf 3449251))) (node (node (node (lf 1417373) (lf 11275477032) (lf 1417373) (lf 1417373)) (lf 4362526745) (lf 52232909905947) (lf 206716307161176)) (node (node (lf 87421711769747) (lf 136351656640566) (lf 87421711769747) (lf 87421711769747)) (lf 13624713411) (lf 15101321435) (lf 3219847)) (node (lf 55528894341157) (lf 120410416439491) (lf 15973531814) (lf 3342673)) (node (lf 3288719403) (lf 1745107) (lf 139104127590605) (lf 3441023))) (node (node (node (lf 1187977) (lf 16912449553) (lf 1187977) (lf 1187977)) (lf 4093992987) (lf 999920078253801626) (lf 2072701)) (node (node (lf 10805813397) (lf 125357748158536) (lf 10805813397) (lf 10805813397)) (lf 117111747289283) (lf 9371954918371161129118) (lf 3326221)) (node (lf 11342766243) (lf 15906480331) (lf 136905372803241) (lf 3440993)) (node (lf 62125695688745) (lf 12544200349672429617172) (lf 13503584176538449985582) (lf 14228168788)))) (node (node (node (node (lf 1597575) (lf 12080701492) (lf 1597575) (lf 1597575)) (lf 12282388627) (lf 122060287918230) (lf 13577312605488510795824)) (node (node (lf 46732801122323) (lf 119858042454056) (lf 46732801122323) (lf 46732801122323)) (lf 139100905971869) (lf 123709890977997) (lf 14093884494345342271550)) (node (node (lf 14966579351) (lf 139652607492186) (lf 14966579351) (lf 14966579351)) (lf 13893165251) (lf 6778806339) (lf 3424565)) (node (lf 7181017131) (lf 16040714443) (lf 62129722712141) (lf 3441009))) (node (node (node (lf 581639) (lf 15704580202) (lf 581639) (lf 581639)) (lf 100617327796375) (lf 14564368585) (lf 1007715)) (node (node (lf 819742003734659206) (lf 131953475846196) (lf 819742003734659206) (lf 819742003734659206)) (lf 140200551833775) (lf 9298154428528259072156) (lf 141304224751857)) (node (node (lf 6644080675) (lf 136355548954736) (lf 6644080675) (lf 6644080675)) (lf 7969930299079227113608) (lf 129757943210148) (lf 3162439)) (node (lf 11879686315) (lf 132506252353741) (lf 132507057873101) (lf 3187075))) (node (node (node (lf 9961593105864873607174) (lf 12215001142) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 8120623129) (lf 104576584825608357357961242) (lf 17181909208)) (node (node (lf 86871888846994) (lf 14227767360) (lf 86871888846994) (lf 86871888846994)) (lf 1613893) (lf 15101321423) (lf 3350935)) (node (lf 99517413499043) (lf 1053955576194228418) (lf 15638241449) (lf 3473749)) (node (lf 7449600047) (lf 1794259) (lf 8855504637150434525356) (lf 1187973))) (node (node (node (lf 1204243) (lf 524312) (lf 1204243) (lf 1204243)) (lf 11585104751533025017882) (lf 53332555817045) (lf 14020088513050138345532)) (node (node (lf 14832345237) (lf 138551887888456) (lf 14832345237) (lf 14832345237)) (lf 125907840344261) (lf 12986944728738600517664) (lf 3260687)) (node (lf 11745419427) (lf 14832738501) (lf 61030211084363) (lf 3375461)) (node (lf 91880723694654925561987088) (lf 121510330671253) (lf 17114734831) (lf 15301910628)))) (node (node (node (node (lf 873787397950718084) (lf 1105984) (lf 873787397950718084) (lf 873787397950718084)) (lf 103915996995749) (lf 1777753) (lf 141303419363537)) (node (node (lf 83417800140907063963435012) (lf 131952670539816) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 138551150084252) (lf 139103053766869) (lf 141304358756543)) (node (node (lf 53330676293663) (lf 136354475212896) (lf 53330676293663) (lf 53330676293663)) (lf 12101460473106039095364) (lf 1876069) (lf 3359035)) (node (lf 96218878664867) (lf 8781650092566125297862) (lf 59930565189677) (lf 3359091))) (node (node (node (lf 1630343) (lf 16644104312) (lf 1630343) (lf 1630343)) (lf 100617260679318) (lf 16711885001) (lf 679987)) (node (node (lf 1269787) (lf 12214337590) (lf 1269787) (lf 1269787)) (lf 139650796011678) (lf 69825498701915) (lf 1157564759124410608)) (node (node (lf 11476983971) (lf 139654620758136) (lf 11476983971) (lf 11476983971)) (lf 58829979623499) (lf 16040927431) (lf 3408201)) (node (lf 11879686309) (lf 8855446076609906966672) (lf 130307900350637) (lf 3416479))) (node (node (node (lf 1433759) (lf 14630920282) (lf 1433759) (lf 1433759)) (lf 3557105689) (lf 122610379350227) (lf 8389615707)) (node (node (lf 4093911069) (lf 15704342592) (lf 4093911069) (lf 4093911069)) (lf 55531042021443) (lf 140202833862815) (lf 3547567)) (node (lf 125905692598437) (lf 5167996997) (lf 16712016073) (lf 3391835)) (node (lf 16040468655) (lf 14698569875) (lf 69826572574827) (lf 12080021509))) (node (node (node (lf 10134659219) (lf 15033171992) (lf 10134659219) (lf 10134659219)) (lf 4362575925) (lf 51133398294605) (lf 140754468831452)) (node (node (lf 6375612447) (lf 125358553464916) (lf 6375612447) (lf 6375612447)) (lf 8412634141899923931268) (lf 141302345490653) (lf 3178773)) (node (lf 1384489) (lf 6376005711) (lf 109412288176133265261609034) (lf 3506533)) (node (lf 797232803100295312) (lf 972894631594852500) (lf 140203907735727) (lf 16107217008)))) (node (node (node (node (lf 565253) (lf 14228185172) (lf 565253) (lf 565253)) (lf 103366241173668) (lf 66526426865737) (lf 8892402629997261095088)) (node (node (lf 117110136348821) (lf 100067638165556) (lf 117110136348821) (lf 117110136348821)) (lf 8523358271) (lf 123709890928845) (lf 140754602934462)) (node (node (lf 87045020344130017658339344) (lf 131956697071716) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 12101460473106039078920) (lf 1603340847750594596) (lf 3506491)) (node (lf 95669055742114) (lf 53331750395977) (lf 62129722662989) (lf 3252619))) (node (node (node (lf 900799099506311300) (lf 17046757502) (lf 900799099506311300) (lf 900799099506311300)) (lf 3691421737) (lf 1794139) (lf 8523817079)) (node (node (lf 6107144219) (lf 123157516910646) (lf 6107144219) (lf 6107144219)) (lf 1597507) (lf 69825364451407) (lf 1157563659344281824)) (node (lf 55528088969251) (lf 12175328513094859710530) (lf 15973810374) (lf 3195211)) (node (lf 15906218149) (lf 5704933443) (lf 132507057823949) (lf 3539325))) (node (node (node (lf 139273) (lf 15704342545) (lf 139273) (lf 139273)) (lf 8120705065) (lf 120410684874907) (lf 1040507)) (node (node (lf 10805813403) (lf 17046683712) (lf 10805813403) (lf 10805813403)) (lf 55531042086981) (lf 140202699612367) (lf 3195149)) (node (lf 8412490009117514285188) (lf 7315628109) (lf 132506789388457) (lf 3318163)) (node (lf 12819226791) (lf 12544200349672429731908) (lf 69826572574767) (lf 524293))) (node (node (node (lf 10403111059) (lf 16643981336) (lf 10403111059) (lf 10403111059)) (lf 4094074909) (lf 53332555767885) (lf 2089087)) (node (node (lf 10805829787) (lf 138552693194836) (lf 10805829787) (lf 10805829787)) (lf 1630279) (lf 141302345474257) (lf 3490077)) (node (lf 792726454291169416) (lf 7449731147) (lf 131407546245323) (lf 3457387)) (node (lf 3557187619) (lf 14967054535) (lf 140203773485263) (lf 16912523388))))) (node (node (node (node (node (lf 1597573) (lf 11274616839) (lf 1597573) (lf 1597573)) (lf 12148170915) (lf 14161600663) (lf 1974385)) (node (node (lf 15944596496403) (lf 11274813480) (lf 15944596496403) (lf 15944596496403)) (lf 68723839311917) (lf 68725718556749) (lf 14093884496544902529086)) (node (node (lf 12819095707) (lf 131956025983066) (lf 12819095707) (lf 12819095707)) (lf 13893181639) (lf 9445746397715736690848) (lf 3178801)) (node (lf 1044931881915941000) (lf 16040730831) (lf 1941613) (lf 3342703))) (node (node (node (lf 73735) (lf 15301640199) (lf 73735) (lf 73735)) (lf 1499191) (lf 66526963769369) (lf 974947)) (node (node (lf 10671546515) (lf 123157382692916) (lf 10671546515) (lf 10671546515)) (lf 8523341871) (lf 139103053717709) (lf 141304358969585)) (node (node (lf 1335331) (lf 136355146301546) (lf 1335331) (lf 1335331)) (lf 128107132035269) (lf 128108474179749) (lf 3547567)) (node (lf 7315267629) (lf 101553901283135817486237712) (lf 110016382146554406048989228) (lf 3473785))) (node (node (node (lf 1679517) (lf 12080021521) (lf 1679517) (lf 1679517)) (lf 8120705079) (lf 52232909840411) (lf 141303956185305)) (node (node (lf 120407194837147) (lf 138550679928886) (lf 120407194837147) (lf 120407194837147)) (lf 14161584323) (lf 123710025195727) (lf 3227907)) (node (lf 88253503491431971867082756) (lf 129207314800843) (lf 16175145189) (lf 3375445)) (node (lf 4228259887) (lf 14698586323) (lf 139104127590573) (lf 3473791))) (node (node (node (lf 1319057) (lf 11274616856) (lf 1319057) (lf 1319057)) (lf 4228276267) (lf 990912328639266970) (lf 1711436586065690716)) (node (node (lf 12684894365) (lf 128656283091016) (lf 12684894365) (lf 12684894365)) (lf 125907840311491) (lf 1843297) (lf 3162383)) (node (lf 100617059377319) (lf 14027432133) (lf 136904835670185) (lf 3473761)) (node (lf 62126769446959) (lf 121510330785941) (lf 16175194347) (lf 14630821978)))) (node (node (node (node (lf 1335443) (lf 12214255623) (lf 1335443) (lf 1335443)) (lf 819754100241744018) (lf 118761350283414) (lf 1657386792661942320)) (node (node (lf 46731190542357) (lf 123156577386536) (lf 46731190542357) (lf 46731190542357)) (lf 103915929829532) (lf 139103322218715) (lf 115457101795695841518534718)) (node (node (lf 14966841503) (lf 125359358771296) (lf 14966841503) (lf 14966841503)) (lf 1630403) (lf 6778806307) (lf 3408183)) (node (lf 7181033515) (lf 14966972615) (lf 62129722712109) (lf 3457393))) (node (node (node (lf 1122439) (lf 16107044871) (lf 1122439) (lf 1122439)) (lf 105015642742935) (lf 16711885013) (lf 1007699)) (node (node (lf 2214797335) (lf 136351522422836) (lf 2214797335) (lf 2214797335)) (lf 140200551833759) (lf 9298167940976408625308) (lf 141304224751841)) (node (node (lf 11208532131) (lf 138554572243056) (lf 11208532131) (lf 11208532131)) (lf 8560262138234951729288) (lf 127558718357668) (lf 3211591)) (node (lf 11611234469) (lf 132506252353737) (lf 132507057873069) (lf 3219847))) (node (node (node (lf 1302663) (lf 524305) (lf 1302663) (lf 1302663)) (lf 4362510377) (lf 104576584825608357357895706) (lf 16712007896)) (node (node (lf 1286173) (lf 14630469696) (lf 1286173) (lf 1286173)) (lf 46734143692867) (lf 17114603743) (lf 3449251)) (node (lf 125905692565667) (lf 1053962173398221003) (lf 16712081641) (lf 3490133)) (node (lf 11879702699) (lf 1728707) (lf 9298240007368015970476) (lf 196613))) (node (node (node (lf 1812111379) (lf 13422362648) (lf 1812111379) (lf 1812111379)) (lf 11585104751533024952346) (lf 53332555817037) (lf 14020088513050138345532)) (node (node (lf 14832607389) (lf 139651399532616) (lf 14832607389) (lf 14832607389)) (lf 125908377215173) (lf 12986944728738332016672) (lf 3293455)) (node (lf 12282290339) (lf 15906480325) (lf 61030211084331) (lf 3391845)) (node (lf 91882494582086001678942224) (lf 990910679573217476) (lf 16175194319) (lf 15704342533)))) (node (node (node (node (lf 73733) (lf 13422362631) (lf 73733) (lf 73733)) (lf 103915996995733) (lf 53332287332425) (lf 141303419347177)) (node (node (lf 99516339626131) (lf 136350717116456) (lf 99516339626131) (lf 99516339626131)) (lf 1564735) (lf 121510733455517) (lf 140203773386943)) (node (node (lf 35736342732825) (lf 138553498501216) (lf 35736342732825) (lf 35736342732825)) (lf 99135164195684672269221896) (lf 59930162520133) (lf 3391803)) (node (lf 129204361732267) (lf 1712209) (lf 68726792478797) (lf 3391859))) (node (node (node (lf 40134926082057) (lf 16912449543) (lf 40134926082057) (lf 40134926082057)) (lf 104465886920854) (lf 136904298930389) (lf 13651140118577370775602)) (node (node (lf 2080612379) (lf 109963377180726) (lf 2080612379) (lf 2080612379)) (lf 139650795946142) (lf 53332690034719) (lf 1157564759124410592)) (node (node (lf 12013854883) (lf 139654889193596) (lf 12013854883) (lf 12013854883)) (lf 58829979639883) (lf 16040927399) (lf 3424585)) (node (lf 12685025453) (lf 8855446076609772716176) (lf 139104127639757) (lf 3441021))) (node (node (node (lf 1695903) (lf 15033171985) (lf 1695903) (lf 1695903)) (lf 8120606761) (lf 122610379350219) (lf 1024123)) (node (node (lf 4093878293) (lf 16107044928) (lf 4093878293) (lf 4093878293)) (lf 46734412161093) (lf 14967070927) (lf 3383707)) (node (lf 125906229469349) (lf 7315497035) (lf 16712016041) (lf 3490139)) (node (lf 11745452199) (lf 1744981) (lf 62129856929871) (lf 12080685108))) (node (node (node (lf 10403094675) (lf 15301640216) (lf 10403094675) (lf 10403094675)) (lf 4362575917) (lf 68725718605909) (lf 140754468831420)) (node (node (lf 4228112411) (lf 128657088397396) (lf 4228112411) (lf 4228112411)) (lf 8412670170696942895236) (lf 141302345490649) (lf 3162395)) (node (lf 3288670247) (lf 7449747535) (lf 109412288176133265261609002) (lf 3359083)) (node (lf 1080961229026328720) (lf 990909030104334484) (lf 17114718443) (lf 16643981317)))) (node (node (node (node (lf 1122437) (lf 14630469639) (lf 1122437) (lf 1122437)) (lf 103366241173652) (lf 48933972287513) (lf 9445818464107209818288)) (node (node (lf 810733704834072708) (lf 12080119860) (lf 810733704834072708) (lf 810733704834072708)) (lf 69823350956087) (lf 139103322218709) (lf 140203706269886)) (node (node (lf 87046200935750735069642768) (lf 136354743648356) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 114912455614661) (lf 1603336999258325028) (lf 3522875)) (node (lf 128654538801323) (lf 62127843418185) (lf 62129722662957) (lf 3375481))) (node (node (node (lf 9887797121271134814212) (lf 196625) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 3691421721) (lf 52233044189259) (lf 8121147447)) (node (node (lf 6107160603) (lf 125356540198966) (lf 6107160603) (lf 6107160603)) (lf 4765294659) (lf 69825364451359) (lf 3162371)) (node (lf 55528894275619) (lf 120410416455883) (lf 15973810342) (lf 3342667)) (node (lf 15906349229) (lf 5704933395) (lf 132507057823917) (lf 3359103))) (node (node (node (lf 270353) (lf 16107044881) (lf 270353) (lf 270353)) (lf 8120705049) (lf 999920078253867210) (lf 8255266907)) (node (node (lf 10537361557) (lf 116561655005256) (lf 10537361557) (lf 10537361557)) (lf 97926681115943859833552900) (lf 140202699612319) (lf 3244301)) (node (lf 8412526040113556504708) (lf 14027432139) (lf 136904835899593) (lf 3342687)) (node (lf 16040452263) (lf 12544200349672429731860) (lf 69826438324303) (lf 1089600))) (node (node (node (lf 12013723795) (lf 16912449560) (lf 12013723795) (lf 12013723795)) (lf 8389107765) (lf 68725987057749) (lf 69826975227999)) (node (node (lf 10805829783) (lf 139652204838996) (lf 10805829783) (lf 10805829783)) (lf 1468216364241534982) (lf 141302345441489) (lf 3277089)) (node (lf 1044931881915957412) (lf 7449862223) (lf 130857723322570) (lf 3539307)) (node (lf 450611) (lf 14967054487) (lf 140203773485231) (lf 17046741118))))))
set_option maxRecDepth 524288 in
private def p2476951 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2a2e0a5852c93bb2b9c54586a70bda2a8c4ee854f0d36138c1fe854313c300cc4f04ae789c2259a572c417077629d22b1c4350ac52b8e0db828e95c30f1421783f2951717b45454adf80222b760098abe8dcf1eb43734adb858a0d3256cc02101d627523b9c3dd0ee6147a56bc6a10d312b5632985910ccd2b4e32886668c2307ac3084ad18b360b6c567c66713da0f723a5c7a50e952b3633389470a391dc63d287708e6f1e9439b4aa1885a2a82565c1570a612b2632c8686958f020406649498ca22522562c5d30c112b0e2fb869895471a8c5514ac18cb619144cf8684957f083c31d4abd8aae2aee0b2853e8f671ed43d989c89573152429f4ab7881a08ac31d4ab58f221e3a18ac3a306292ace20e8ab18c8a28241ee4aaf878a102a556c1570a9a14ba555c29d0d0d2aa62c48a68954f153429546eb8dd601324a4c9490c892a962a3852a954717b434c47698ed61da2550c3c512a52a7e329858b0ccd2a7632b866a949b195c52649c98cae272254dc6090f7f1efc3e087889533280c3354a9794061a1254ac2050c752a4e2a7864e850b046c14284ed0cd6218e4dc87628f471e8c4314a91841618ea547c3a3084613aa369c6d30ed12a362a7864a951701ac03486ad0a9e1882544c4190c8929ce32c8a72950f1524295498d931a0132542c3090aaa10d41984a83886a193a540c41b14ff046c2764a7d882e0e8c27547118f4a1c4253dc7c90e9e0f723d1c7a310a129e614e86888f2706742c246d394be1b4c3c947a384be2102367c6cf0f4529de0f5860a94eb0b6c1ee406580d2019451a4a738baa1a12538c3d5019929be24a845e93fb27f428e4a17942e1472536c16f0a8929ae0b7854093ff046c4ff4a698a161472533c34d08d1299635186768e4b1a8c33a46d58daa1c92337c9ed0cdd251e4a3877094c7081410e4a618746182252fc3a30c21297616c851a94b7142c2c982dd0a3529662a786ad0c95295e2e9853c94ab142c2c4851a8d871ebc36146dd8dba0132529c57b0aee0d5c19d4a518b12291a527c5590a791b6e36d803e929325243d14a4d84fe19aa525c16b0461292604883de948f0b6c28d46c184fe19a235fc6c10d7d2916142866a938f146c4a487708f0b146c3b983dc8ddf0f344e345e3809a178c377875d0f09290e0c68191089a112c05e80c106720cd44ae4a41853a1a2a149c2c506c20be2148c293008a0a4251fc12f044128f61e38462947719e433b84a913a928e628585e7124d1b5e328866b0f621b5c3df8956946f01fc0564a3582d60612519c36b06ce14aa518c3cd078a12b2517c5f102da14fa507c311141d28b61b682f294570f3c1878a2b0a7a104c2f885ef0156016a515c013061e14f42a085f102e528a6219890e944f10d421988e2944b0db417c4a238be21882510c42f11fd287e1e6846908be104c03e849b0199258e24d8962943b0c1c29e4a1b8aa214fa50cc5530c45285e4b28644942b196c5004a138f8a273c32247398f221ce2508c4cd060a1042507c5ef0a7928362c3852a941705bc11a4a0993421e82503c1bb009528163338a03933a1ec2500c641053e1a224edc37513b527de00e801913ed1bc615286888d9b013436686f093ff0e8c27749fd93e61a124ecc3cd13b127ee103863a93bf277c1f247498e921ed43b149f98d9e1cda4fbc47f07c927d62de804a93e726743b649f18aae193a4f7c4b90d1927562e089d493db251c3a549eb82d614fa4f4c4e113cf180434c49e5861214f24f1c16b131127860ee805a93bf1d2c27886cf8d9e1d924eec54f0c91276e1bb868493b3131420649d78e6a1dbe3da876e93ab170c02549d38aaa19222b1c5630c9127461848410939f1b3c3d146f78f5a1bda4e6c5670c9d272e344837f0d0d1ba602680c30dd21be63d786f88437086c29849c984f619aa4e3c4d7068e11a24e2c4c508c50b9617283ee9387171c02549c18aae192a4dfc5ed0d3526f6187841293771e844dcc7b50f6526de2a4853c936b10bc32749b3885e19324d8c5490c9d26be25a8688935b081411949ab878a10ac267840c9353136c20949a5878e26924d3c34908d1269624584628e9f1b4c3a749a38d5e19323b9c7730f221d324d0c7b50e91267e3cf899d8f821efa4cdc4d908252666238866a8e2b1b5c38a49978612262a4cac5490c911cee369873a932716c433b4991861215024c7c04d05fe263637587318f3a1cc24c5c3c5085a103a4c4c2050469261e21989858a9e1acc32449838aaa15024c0c36d009525fe1e2842f081925f6297852d06de16fc025497b8a5e14b41b782f292db0e444b649798c060e4402d49778a1616242bb497582ca155c2a049738bce16124b8c63d0d0d25be28585910ae91dde3e0877692db078402d496b8d4e1a624b4c50b0af5259e2f986a30d3125963b787b50f4125364a680008da31b443b949638932012a4b0c5810b0a06fc1b2804a8dbb1ba4362c03f0d8a1b7235fc6bf0001257e1a4858292bb000401f86bf0f5a1b6a4adc5b90b6e012a4acc34709ba117a4abc641054a1a1a4aac59b050a19a24a9c3090815254616d88e2929f0d14165494d809a1b0c3d786e892971ba402649498cce251e36787b6928b0b142bf494382ca15024a0c16b0a8124fe12988b4927b22d412e8884927724e445a8253113924e61208247113d) (q (ReplayFast.packedGroup 6 0x219a5ccc3cd172e05bc20984d717052e5e0b7831117052e5605a846285a70ef416983dc9727276c2754b5996b22e46127825510d92e3e3b18a7c971b0b6c2914b8b923a175448d4b8991aa175446b4b8785b60f92288c3bd0a221b925c2c1990b012e0e006800900652e062d48b7a96ff16d42984b7d806e0c725bdc5470a592de6187854496bf2d7c44546e981a2072c3744b7792b619da5bac38b15b52dce184855116e3179c29e4b6d96da223a5b7c6f30f952db612a887496d7226c12a888088fb120423e86c487b718c41ed851e93a710d44e94b698a92192a5b3c3bd077e1afa5b2ca7d10f52d8e2a488d296c30e8c21284ea96bf09544384a49883629225aec26110d10f0e1e186c68e63109401b86eb06360c743988b5b857e0bfa5acc88704a2219a5abc58916ab0e8c2ea860896a710bc3244b51872e13aa5a7c257114d2d361ce84ea8fdb08343f64a33946607d25a5c9250746239a5a4c0ef09552d1e0f58a5e968b0f2417482ca83cb07943074b4385520a9c36e4b418182257259fc3a306352156031805f09dd017642a800d0012002c02e4b3d8dfa1ddc520857696771974331890c96731bc439387c2966f0b741ee4b35966a09741298882966b221c12b889e96672ccc125825711392cce441824111092cc632e8828965f24542388908965b1384271800c87430e841cd86dc864b0c94194861c965724f4126824b10cd2bee4608591117d2be6447842311112bae48c847112192b3617885309583076c0ef8138948705b42a2483d80b20e2c41cc5850366067241ac0350062103a418c87b0c22219a416c29d054a22d2414c6890de22bea40cc819104b24ac2c8892290431bc44618a731181207608480cc903324ac4088922902b164428d48118a16146a3ffc7ff124a164448e46f18c821bc2010c02300420882406c3c90c752026404880d084610a443a480d91c6109c4374809922a21f421288ea900b087c112820702b920064008885048a219a400c25b048621aa3ffc58b0b36246a3fec3f501da0fba3f8c209079618ea3f6c0a904651f3600782090f991fa602380cc8fcf008c01082248fcb00d401985448fc715fc0d985d08f9b026c3e0c221043e06ec0ae47b5916e082c106875c8f5f0d2416541b38afe06cc2c240158fea00523d2c7e50f691e763ef87ae8f371f6c3d247998ffa1e723cbc7e90f351e563fc87988f071ffc3cb476b8fe21e523aec7e30f051d5e3eb876a8eab1f443ae47538fda1d5a390c7d30ea901763f3875280b71f34390402f803e00ba01ec01f007900e602e802700710036006805a8017002c02d40098012016a00ac83100291ed640e80148f5f205400a47a5902200523cec83900291e6e41280148f3320d400a4797907a00523cac82d00291e0e40c80148ed7203400a475d900a00523abc82900291d5640480148ea7208400a472190020052028c0510029013e0278014806b00d400a403380660052029c053002900c60188014807f1c8401f40018e420002385c7210e151c0e39087028d931d74364404d8f060132365c7830d951b1e3ce86c68e031e7438046d98f3a1b6239ec7af0e791b963d286e48e4f1ed43cb471f8f6a1d5238bc7b50e2d1b863e086e08dfb1f043a940738e4e01ca379c7270e3d036e3b580da8ddb1dac3ab46378f3618da372c7990c6d1b863ca863681b71bf406d40738de601ca026c6ed009900fe372803e8dbf1b7c01f46cb8dc200fa000c6cb00011b2636480008d8f1b1c0004a418cc2290a51fc59b159928ae0068a2a946f18f456042ab8c820aaa516c20b147d289632e8a4092f3082c57c41ef806a25e2030c06103dd047602f811c823f017c08f49578cba255a0f6c06103d9051e00d814685ff00b417f42df803a0b7a1d2c063074900e600b8038874f018c1d34095803202524b7c65312dd0ede2af8a8280d701ac5754025804a28b2032c55700c90ed60128a24876700c451b42f7804a0bda1d8c06b076d07d603583b0824701ac1da40a180d60eca04fc021013d01a601080a080cf01a40fa403b80ce048a017c02f007504960338124807b00bc01e496d806a25b2056c031015905ce019817285e7009417941f780d207da17cc02505f10bd601282f485f7009417d415f8046057a0aec02302b9056e011815a95b70d8456d4293804a0a4a594c5610c9d2c9e1a3845e964b0d1c2c14b2386221512590c7bf0d0d2c7e30d83870c452c761a385f90afd1e461e6840a8efb1e443be470d8f4a1c323bcc7b50ef116b62d685af00950e5618883948dcf1b9c0264b1b899e1a72155c2ab163312ec34446e3807e1d743714b178c62146a58ac58b0cd12c4e23888f08f1f1e3c3c887668d871b0c0004b1188e22a7a395c79d0e552c3e2c488f6961b0bf429e4b0b8caa11c43334b098bee1a7a560c4b515812c1e26c869e960b0f3431d4b0384e619a2580c60b0cd227d64dc878a8b9716fc4fa45c98b9201242e547ad8ca625da396c7ad0e592bfe0ff82a504d92bf64ab868715f70a7445a4af982de08e257bc047008a173215ac10b021e25fa159c2b500aa0aca54dca9b12ad2bd625484a700952bce25184a500952bc60238049051d2bbe110821d01d60282576c27b11a925ee4bd80250a5d2bae1b583b095d3159432547858776105c3c247978f2e18da573c2db11c1) (ReplayFast.packedGroup 6 0x1b3e00189d489ef000c4b14439800625f2025c00300950bae0018960842f000c4ad409f8ba615d202dc003006600d42a087df05d61b3c3eb863900b610e4323898b042e19e202dc0030fbe0bac36787d70c72016c27b867913ba0ca41fb8ad901d6256c04f49dd8d9e13dc33c82eb0fae18e44c58217842e0fda4c5c36f05e91fd65ff87a689ef000c3ca87df082a1f5c2c38033006200d430b8c67002a1e9c6328ab509ee1e5c4c5875d07462b142a242eb85d627743ca42eb8fbe000c36787d70c7200cc01a82eb07ee14942a042eb80061b3c3eb85bb002a105463387a90ed2319402d89c301d619e427b879713fe1e7204fc1bf0c72173457b82eb013e0fda367c003006200d4367898b0eb91b3e00187d700b619c43398a3b002a127c3cb846b000618e40188035082620d44ee84b1082a1e5454786cf18cd1f5e0018639006200d43eb801514ca11ac24f879713ba1e543fa8c670f521da4209898b09622a3c3ae49dd800618e44ee4a658fae19d463586a10d5e2992635c67b0f3a1f5c00a87950fbe105410b8c670f521da46354c6d86c20d2a635cbf913fe1e5a60bc1b703ed085e075809f842e027a3efc0030fbd299600186390d76277621788348faf1e743eb86750d5a305c3ca47f981c203323ebc00318d618e40278031006a014c24a8a650006014c24a8c6b0c72013c01880350ff2000c253805b18561d5c3ce89dd0fad299653287f898d7127c634c6b10ce927fe0018639006200d4209898b09621d544ff875c98cf19140018639006600c401a863f0c7a1e6c3c182370a8a1a5c20947f580061fd23f2c0030fc931960018031006a18e42094c5f835e0672504c003141131060018033006a014402986050a8930f62fb8544982f097c3aa4a098ba61f92391cc3d0e451fe627284128feb10543efc63910691f4650483e08e4317dc34d40418aa627aa011c4fb08c500860558238803f0f1431d4007899e1aac56140058d461a72001c0410ff20014001800700421d5c00f8c410e41007e3e8801f00461f4e2ab8c16808705ac11a404180821fd43e8801f00461f7c12e87d30aa6305a020c6070fa20104021801f00461f7c12e87d302d6292c62f817c98c7117c1c9857e81e703cc07a868898c308bc2094c5f83a607da62ec6570cd1316e167895c98b311dc32a866a98af0eec23b83de97cf07ac5f34c5588fe293236cc5530a7d00e636c803898a717545644c518d12272c2604b87883e2e1a627c1730a8931362ef86e68fb70f1c1fb47d18fb6001400180070fa2008411f8756804301040104b198cba0aa458c49ef8bb627ba625c309087501060028007000601043ca8c4d0f3608146258756989b0014003800300821e5412687d0989709643e84c49874613c2622c6570ccd30fe3cf899d1557197455545179372199c4d087270a2e0f723f3c5f309c21a623ebc2530f29010661f87d70fce3114624804300821ab414a4c49951a3116003800500061e7462487d30aae3112624cc3f0fae081412187da988f14f42a085f102e53116021801f0046310e0c1818703a207da620c2550fa130fe003800500061d54128879c987b2ad452f4c3b8b5615fa61cc74909d930de2cd8014986b0b7416a895c98671b843d848398bf220e2618c38b08cd30be08382b097f310ac5fc4c2d8b6a16cc0254c2b85160a3402549818cee19d4145828d1301281e33b86750a5a03bc5034c2981fa140a613c1570a59309628585d50a36308e53b8c218ede1e2a60fca250f7e29da081c1030075216642c800b00121e5a0fec1fd0dc930762708c1b8c021a7a60cc1050159305e0b58182982b002c00680309827179c29f4c1185e22a92607c4bd0d0930361dd844c832704a40d1819298171ec437e844a98131bcc3de46378e9e18da147c1bf051d2eb620f8bac980f0c8c16182f4980b10cc4d14aa982862aa2601c4330c99300652a8a7393e629ca5ffcab50c112ff632e82a717f7177434349c38b8a270a5fcc3c507e52ece0fd827d17652d6e23a83dc92a710c44a945a3884a2d6a241c5a3090a1b6c24185a10ccd121624282830cd51cae16f872b0dbd168e14085a30cd12fde101826c97eb0b145f9c36105e92fc65cd83f68db31b6436f4bef87760f725f6c3c5085a0fba5f5c54f13690e8603183a097d315544f24be78746183a5f2c6fd0ec12f465e8845e97c716a42954be1861e1e525efc3d517bb083431d4bdb87462df25ebc47317ad2f66493850b123d2f5e05e844c97ab0bf45e9c03706312f460848466823b047402686fe979f05c42a24bcd859a2df25e5c3330afd2e6e06f8077013d2d6e01b831b16b60c7259fc02d004e2cfc40b425784ae2e6a5e4c54b13c92f1e2d8867a978b16c42984bc3831216025e0c2a9054e252a1afc35f03e921264248009001a002c3ab4bbf886a254a589c47f16252ef600587209777002c3ca4bb98f761da42764b4d89062d325dbc2ef07dd2ed617483ee9767024c109408d877e02341ef4b9389722e4a169c6e705a6252a5d7cb59175e220a5d8c8ab0baa22b25d7c89f04b621a25aecb5d11052eb616d831885a71b6c16986c2975715444f2475f8a1e143436144c18d9a1d7c2604ba9922617544884ba7877a0efc3614ba5936e2e8e187897a974304d40ce4b9f91ba0a644644b9d841608343c14b9b84b2))) (q (ReplayFast.packedGroup 6 0x281e0328a06938701944e149ff80ca27fa4eec06513b9275603289d4931701944c5496380ca258a005c065001500260328008801b01940064b2d80ca2cb24b0c06512c1172e03285ca92b701944ad45ad80ca16b2515c06514551f5e03287d68d9f019436744f780ca13da0f7c06503dd10e60328438805f0194017403d80ca00f24b6c06512d9012e032804a85d70194175421780ca085a68dc3070a853466032897d0012003400580350a85345e03284970926012a05bc6df016e1baa616c50b185934563558b1a977701940068bba9a270e3c1c98a6c9a2301940ab8c270a5e0dbc5c14d0f883a1912686c0ef0529342e0df81bd0449342623f8ad49a0f019410b8580977b01940068bbc9943019411a8541194214fa682c9f50c11340e1c68d01879a11a44cd845f19ff038c6594cfd80ea02b267dc5410a7a33e60ef817299ef019424e84a1009533d6106800f131201d43e04cf38926119a678c29f0d192cee59d89370caa243259dc6510cb6242a573c9090cb624d2339c5830afe076c0ce456780ca2cf45db8b3b0ace19cc51d8363100b17dc2bf477383b206722b3c0650cc62cf45db89dd094a240425488f10cee03b44c989030b72161c235862f0c5a33c44848225100a192c326813b0ace1054573877299e318b43128419142e04ec1124cef840a087a676c663120d2ede0328499093628ec4ee4b3d80ca2cf433a47fd80ca0bbc5db852b0a5e1ff41b881bd009533ae1c482c9069533a6032834300961244063846299cf155c29f40738d8a1b0c04580b900e526462ac899099cb02a411c4ce382962b02670c6030d3d32ce0828cb299bf15345d74cd9821e336266ec5470a7d336e23b8ad299b3041c2314cd7860a102a66ac16f00a5334e0f181848be7134c2f9869892e7029c0274381974225ca1afc38106bd334615281ff0451333e3138625138d33362f6896a99972aac5018c7299931edc3b8851a998f05940c147ad8866102a274c1710a7d0e8639387c30d1d0a0e23f8ad50f721df43d6896f0f621bf455a87b70ee21eec2c8850b0ca6271c52d851d0c12182c16a812903460e6c0e283a112961cf45d386c3067603040458bd7050613a406d4cc598e6330e5018a788bc7267437e86890d0a112c0e6837d0bc533060b88230902b142c40a4cbf83fe227265ec363069930ce61986669977093c4424cb982160ac265bc46908be038c0664cb5808a12ba659c07d019932c6032869d19421a62657c89f113a32b61228868862b0b6c20b8314995701940048a0696272c4c4798477120132a620d811b18722922653c16704613296032800b001a00243cc4ca3865e0cc41b382f89943042c4b64c9f83be25f264ec0ab081925f6032897c8907195c2414c9b82ea2eba612c58918490dfe1e2837e974b15245d24acf8ca62b3a64cc65d104115e6330857898cb1074632411d80be04725d2cbc917492bf632e8afc97f7142c5fd4a798cba29e2242c657090930462de8c1097af198c5eb483d872620f2360c6570d8129462858a5095e717c457946f18cba1bc257fc65d15fd2e860eb8ba098bf04c462f4c1980fa306264bc06500160024006879c943b287464ac0650012003400587e493c301944f0497d801625f2649c15b0a61324600781510fbd323e04283e4858f0b1c1e282f2991b12d423884ea99170fec3244c8984aa2122109c09104fe084a5e6c737179a2d32643c13102b9266e1e6899a962f26843b78b16990b058c118478785b611fc4e345e58f0e1792641c2051495286e2f68a1a990300440664b17962e0f7263fca990d0d31f623f8ad298f708141184c7984e604ec10e4b218b3e1b6a50ac5d5164229da428c471109a280c569484d896a2852420c47f13911e8e21789f080cb1e8c428884100ca09144264c77890e0b5c1ee498183ce2602565c58715952116267850280cb096c0328844941b1f143e1874b13720f7433382cd141931d64f68c5698e7195c13d866886ff18e41e8806904450dd61ba837f0c1131c62ea8aaa98df0d2422f4c6b8a9a2502633c63d1555319616d851e9863088403a87de92cb044c276451f8c8a259428f4c2d8b221472600c63d180102ce05984ec938f166c4e34acf8b162b3a615c4770ccd30861d182db0c12308428d4c158b0e18725ffc20504f622d2562c54d15892fee2c4857497e718bc20e8a74928b25145f94b99802201a25c1c221043a03ac5c14b97840e088410e852d0a5e03ac1b78b83837e012a3c3c6cd0f0d071e0e38bfa969b0f145a64b7787aa136c0658462969b10bc1f743c387820f0a59ec217051a19e257ac18f0af52bce2a98a5d82d214fa1ccc5a514b903565a684eb09da0e6406a86dc95df197c59e4ad9909a002c004800d0f3515e62858595031a15e413786f30efd2b162a985d08f03007400d85228b4f00fc3c085a6951f0f1c6188a3c8eab2104005800d00121d52240c119090213b2532c329004901ee110807b0fbd26060f486dc8007000c4c04a3b800630aa503c0031829270e00189c293ff000c61649dd80062dda4eac003140d262e0018b9692fb000c5c1496380062e62028c00300a1013e001804e8063000c01840538006014a019c003006520d60018834806b000c01a496180062bd22e5c0030b95256e0018af28b5b000c2d647df80062bba3ebc0031475) (q (ReplayFast.packedGroup 6 0x117a6ccc4d91b31371e193836703e936663f483c708be2b6c1b082c50712366417a4dc58aae313a49fc009002924e649c88c50476236249cc939127d36de466824711711fa62308db70526366c6e287e91b86135c22f4dc58526368a6e1c3d307aa014a3f4c00d00121fa417c4dc189ae00326dfc92311fe24ac47789371262246428587869b7b1974330892a94ab248c4958a551261367e03b8d9e9b77195c33089289b730f4c1ea80509b6f07740f08d130a8936d63ff86689033206449b4db385ee0bec00887e89b23011c02482949a270c8c16182f692ab248c459893111ba20644a3895488c311846c88db1001607640f083c70b02344c56d845f07fa290a6d8c10f020e28f26d7c1eb11a5344e1e3800f1a2635e26d5c7ff1b5624826d6c2570c8223126d5c9290b1224ba6d4c8dd048e23226d3c92d123e225c4938da1984a23626c5c6b50a0136266c48d8a9b2311846c8854b1b4136960f081d90b0136862308d9106460a4c6cd8da09b470f342334d8b9b1624da6d0c00b03c2290a6becd7d11fd364600982f705e6149c02383611b22366e087810708c93646007800b13c203340ec84670c7204e26c6c2af055a002a230cd8d1b22366c194832300ae016423082b89a27367c1f94461878e015c00783f31b3e29b4689838d08c1367e06f80cc9b37015c02c8d91057236341e38d9b0a4e067e105805900ae003c58e816f0272344c0cf8045019a11846cec389071a29b26cdc0571b1a0f1c009800f05ea011c1b080cd09ae11826c8cd8d078e015c26e845f071236426ccc3290f2136464cd801f04160eca6c6c0131b1a364419f854b05e51f463e886449b27235c456825110f536466c6805900ae36446c982b89b2f004c00783cd08c2033402382f31b2b0ca4191840a9b27082c293805900262c742a5816f05e604e4024819e9b2313746c7c3cd08bd361e6c388f49b1b015c149800f00260be402380cd09ae11926c5c6510cb224a26c4c6510ca624aa509ca130d11361e23f890e8a3f142c28f4d85925e24dc4998929180224826c1c8f511fe23dc47c8c0111f536064578939113933463208cd09aff125c5704d7d8832131448c4c6f87a631ba6bdc4d1099a354e0058d528b870a2c2e186769af30f1c5478adb08cd15761208934839f187c30c81cf035a15740334cc78292331a6bbc63b040e082401a4d5b82ca356a6bac53d0a8a15340b94d7388ee2b3a6b8c091113935be1e880a7082535b6097852c9ad715340a5c14b12f535861048207128135461e68311061e2b645bb89fb0f3500e608c811b007134f62a6853e968302f45a04d31861234c2611c00f01592d762718d3c95532a844cb84e309c232aa53ac62914e9095e12b824c80b70834105805a8ffb152c3fe463d9552162461142579aa218f45ae863d04ad357e27184e11ac205c46af820b128215126afc1710472357c2048a429ac30834004817119c9335e13f86c1181330241364b2d8416013a3dac46d149118fe2168cd68c7b18fc31e816b165a00843da816b165a00846af82ad19aa15141568cd51ac218046b18697001a104c1e287a4965b05ac106820b12821514301820b041a05ac2a286011ac62cb43ce804f1a5f097c3aa47b59a5e306a31fc63d0c7e05ac01080431a5e358c60d8cd50a8918fe6a88d690c7e18f46b2820d04161d5c18787b49ad3094c12c886c9acf0abc05282389a37180468d4d6582d6264236cc5ed0db1250618780348f6b083431c816b0c4e31ac61e89410a8a154c2e986010c06358c59684130f6a013c3a9876b002a133c2c48c2110b1358e0558d2c9ac3353427080089abf008411c8ce51a5a2de40184d5d884210744374021855e00826adc54d0a8118f631e88810c7a354412c88b29ab305ac2a98d579942292a6aac1d30c3d352e6a588809aa7002400687829aa318f45038d4f9102097c46e4d4d81520f442094d479a8e15126a5c261113535262fd85f91955351e2f785f11955351631086190372019a503c205140e0abc05582328e031c0436f4d4389c602ac157805512f214ec596841307a2013a6a0c5cb0c3934fe1a48672960307ac5804cd5861e0c440048034983705bc00586011645039e073803a940f306c1568a071a7e1a4c34a8c9506222cb420983d119aa151269fca071836081411a89e913c1306e1028a070472306c0b88d3d89c225f260dc205140e08e40b88c1b12f92e564e4826d08d62e5269dc0ed00d134e6017833083ef06140c181b503ed329e1028ca6940f34b45038545062210246908caa9a6b011c0728d349a6f011c07380ef1a6b02842814a07815208bc0b88c1d140d1f7e3ef8069008a0572699cd33110e097c4334d3384c209744364d318ab2150a697c171055a08c2696c6010c0632aa695c6bd0d312cb659683cf082533a62658ce8989b17846264d298b0a06cc5d04d27885e2aba692c6a516350936126886d048e21aa126c25f049a22d2691c87904be2352081c509020614022e0c7d70b8219dc33a84a7147534861568ce09a3f19e433a85c18b8228ea68ec1510a61066e0cd800a959b180c34d43e787ce0a2c1468acc87cf18e41118d1d07ce270c33d4d1d8c7202741114b83866a1b72566c04b13862b3257fc7c30e2e2bfa4ccc657133101960328b82972f01945cb400380ca000a51dc0651475) (ReplayFast.packedGroup 6 0x1f360ff88c489bf325452187e4852736c46f887cd05262f445fa8329064e19d426f86bb099630a423144df9b6237c41498bd100ae2b6c1a18c070382137a191c07500610a4e68987cd052633cc2b483290646382a689cdb11be2344c33d8d7901c22b1c5824d139b6237c46894db1879a36c270cc57f03b6160a708c957117d36c66d88cf31c213856065804e965b08345964cf38ab22c741498bf505ea37d42bf8cf3008e17ec0848dee9c2336c43e6856906520c8c705829289bf2c2458e872109be1a4461e858103ae3252705cb1d0816265c26d8cab1a9216042a2819717410a4e58e83b505f20a4c024858317a2066c3394db1879a36c207ec4650a0603f40664947928e1b02689c2f905ee0a4c68980470652382a706c4d90d3e383c22f4db19c1a36c41b6855905e936c670a8db11af23844084832905ea011c563863a9c2f13145574d819272360270ac55905ed38363e682cd0ad20ca41918e0d1c2211ac5d78dbb0f2a27ec20788351c2702a45954e119b6235e46fb83f29c1f0e3456d4e0d8ad20c8c19483b505f20a4c0238e0b88ce32cc2074da1923e368444b4b31905a2cc432e8b6f04dd382649a88dd119219140ff82990f421c5c1344e078332160a702c105019608e409a804e9c07117c6fb8466997f07ec65f47cd879a1f326fbc1091b3d27ce48f8927126623142c886f113e620423e6cdf70aa22fd417a82f7008e33cc40e85530f9a2eba700c17112c537fe48a887d083623ea592cb2b1b992bee57d82a5118d2bee1528afa903323bc49a88191232095c3688423164937f6491892b126e20644a38ad495f722fc4608afb102137ee21589d89bf30a744694df78aa237d65fa82f506da117a6f9c29d11b537c624a83b49bdf00240664db188be37a402b8ada964b1e9c3224a659b8619ac56a8aec907b29f44654795923e249c28587948f2322dc21188bc8f07239c5be88788d2f13643c842ef821632aa15cc8c10b16230a0e0c2ef0382369415c801308c220f4087800c85730f3415c469587d2299215cc69703821a546d2878305721fa466f4783952a337a34bc1c105de1e0c22b86970afd11861e984608fd318ec4fd8209009d1e0e0e08da505de0f3431d84610f060fa468b840d021601fc592803088c300441a484608f0700945328db08383070416187830fd137ae248804a83831a542a38def05de37ac24a8d170fd2043c22a852709ae27846ec81e103b2074c2a281c11aee0a426f7c4d90fd137b6103820910691fa617787e900220f4c1628460949b293455bc8ad153e22aa547c0ed01de088a3f4c2ef1bd61fa415983e9078e2ada3f4c2ef1bd60f1c5478ded078e1fa4177849509161a542a486bd0562078434c4ded8a8e1a52547c2ad151d37ae34a82ef0a960092547ca8f164e18ea592c199164a002a6f3c27f04f6227a6e6c80111b1370e4e488d28d2b370c08782ef0d2a0fa41e3836d180e135c4f0840f1956078460385449a8f301c6a3840e9aab07846aa4dc385de1a541f483c706da301c2054dc18d7219326d8c3230f212c9e105820d00a52a3e3f48adb0012118623084688fd3015c0838adb08d11e5648f8933138e24b234ac2ef076a344c34a8783821e37040ee81e10a891a56177836d1a260ed417d832907a6102a230c0e3020e0332177c7e908c21e546d28a8f05d236c459386950f2a2a3c174846105de36c43f48da5164e20f4004875d052e1e6432b8dc30a9200245dd82570f05370e5478db10fd21e5423082e909b22c9e6d282b7164e00c46f54a8f8fd236942308a8f021e20f400689450652370a34ac6950ce9370e08783cd1b992a3e3f48da508c231bc4a2832906462a3c5938d9b80621042593c3d5164e0022547c107009e0f5423149459b9e379c17946958d2a0ada3cacd9b08c21fa43ca8db1078e37a46f68009151e0e4c6cf8dc3128937b66cd84610fd21e546d883c71bda0ca46e64ded97ea119c06680450ce537ae01a899a928b25142bf4de9878e117c2318bf51b3e370e19483f29b3736943f447958526366c3ca8de91b8620f422f4de98526003417c8de7809219ca3cac1e10afd1e0e3c1805309621e5434487c5139e191421184c510b12c56335847f11ee2c5447c4db99832104a599cb331b71378e1128d9f08cd377e12b8dad126937663028c9497632ec44594dcf86c20b141794cd7924e24b445781fb0b16335a64dcc9b113136e65ac88ae97bb22bc0fd826c8fd3377c6ec82b708c236e415987e91b9e0ba45ee80509b9f378c6ec84611bbe0adc6dc82b30fd2379c194832305c6373c2074de79bbe0adc0e981dd0a4e00f40be8bae9bc737646ef82b703ba1fa42938de29bcb025c0414de38566081461882349bc324ac2c589309bb313646ec4ddf80ae2b6c6cd4ddd83f609d41364dd988c237646ee83d307aa36e402782b09bbb118c22f810715b6376e02c82b09bb311846ec863907a60f5401980310469376631d846308be020456d82c500a5375e31386410a3622fa6eac941081d374e10282209ba3148c472891b121e2d5448e49d793ae2df26ccc42b1b31372e1e38dcb08c9373626b8dc999aa32ac2074d99881a2abc65580a9061600d23f4cd990fd236c415b81e103ba37346e44dcf815201426e6cdcd07fa15126e6c3c71af2372e6cf83f29b931fa41e3805915b6)))) (q (q (ReplayFast.packedGroup 6 0xd1c2f5857e864f0d14006415d809232d207ec3270832381206ec15d01ba0db42848c0701fa00441e982c50995142628482e901f914262a5815d01ba0db46e782f300220f4c16184cb88d2038c65989a9019911564168b9e865323cc1d188de85c700d46cd41c18a92155417d415d82ba15540e0815d01ba0db42a482fa8383037424a83e902ba136426281c11b810b864728d79121d08b644588f711ea233431e88a28383153c0aec15d09b2037411680fd16b20b8c24781c105860db416682e105f615641948927125a368449a43299b7a12c46c1825706521e843cf876f133a295464c86850ba62f3a194c4b10c8a2a246be890f1226300448842e18a9a2ebc35d80028497076c0eb8544845b07040ae80dd09620db423582cd098a12bc07680ef05c613646c4822d1b0636ac3ca8d851bfa095c33387b70f62273c4ce8a8917521a12116c5270a9a08945d741c182ba03f416180dd096211ac16682e905c20fa424a848b1b7608b43ca82570d2e20240e0422d81ba122c24a83e901fa0b84174815d0586004c008845509620db4166869709b608b454a88191b7627cc6ef83290c8a154c57c824b0f2108b655f840f0c7608b46a341c19b5620646c2894914e5057607e80dd08ae38645ac40dd81fa00441e982c505860374284815d08ca07042a485550ff236ca0e0c2c31a4d057626c8955096203f41628c6301ba004c0e08b59099613142a48555059a0bec02382930aae01240ae8dbb1b7e2bec6d58cc1128e08741398b0295f736ac57d892e96072c0c6da8c990f6e1dc46eb44cb858a0f4c00884ca928f36ac4a38cc296b3135c26d800c903b0e4c30244cb88ce380c6bf881c898f131c265800c964b22f423f88b895f724a447688fd1242386c48b496396b224424aac54f01bb03f406e82c507a6117a3fccdaf1351037607e82c507a6004406e850988ce2f443fc867a85c70b8c07e43298f421e7c3b7899d15f61a22193c8df084623ca171c2c30aa6135c26d800d0be215140b88b2481bb136407e82c507a6119c008881d01ba318c05a84b103820b3417189630d6a2554194832705c214246c185591b0a36ac6dd8e1f19ae095c6d34cd794e6371c20c888f04ba23424aac2cd096236146d58dbb0ad225542628cf304ae377c46c8c8319ad33ce16688091b8d25566dd895519e5371e53986450f421e7c3b789b9133a19a43448aed102237e24b1c0fd07a60b145e884670022207402282c30aa6131435b8ded00b217c46e38e0c85c7004416283d308ce2f443fc852705c60ba42a6896299af0a7466b4e218b12386e28585d51841383630f81d10a8929ce493891f125a1624539495599062552539c927123e24b453988109c13231414f88d89403234c50088be9c0b10744714ded801a019c6f1c3850726187a6ecc8d514022302631c3d317a2318c70c800c9ba324bc2ea89368d2b1a5447c4d9591a6164446a4b5988fe23da4a3cb590c82375c463894711392c0e3e287c30f8e1dc44dc8ab51ba204ec581821c9af32d5448d4b599932386c3e2877110222d644544cc3913622cc11e88c8966b0f1c7018d7915b60bde02b8d9e81fb03f42a4855517ea0bd417b804706da0f1c149863a8d2b24bc23f8912852718e42338bd1158d03f607e86950526149c2a5854d004a0f1c1f68b35112e2364661824f115d330e6f68220966b0a4c07e854b004a1a542a68b35078e37b431d4c2999862722521c6391bd9280e4e48a031555251632b855d9bce19aa0cfc66b0cce2bb42c589c911ad03f61498a43033e19d42a386bb052615342a38a4301fa36f40cf867b0a9609cc4a283c705e235e402d8a3b016a32fc2ae8b35124e24b4462882d04da17546ca49459b9e0a461e684c508bd03f6149819f0a9607042a680fd112e23644a283c700b60a424a2ce05052103f6149854d0a8e290c0cf86750a96070435d867b04e603f41788a3b1669016e02d863a8abb0f1c459855d11922e7431d40fd84ae2c746e782f3128a3814614857f0b06011c1b3800f0996174c0c480fd08ca105405a8dd90c8a095c3cf899d15f9376612b8e08833f0a4c2a3819e9b972354449825b10f1365e14e88ca846f25f46558236833f0a4c0cf854d164933ce6d48934964f162c30549639b9e378c5d74291848623120cfccf30522290c14983cd0a4e07044b180a90062082c0cf8adb1bb22b0426f84090802372c6cb49639c1a258c6ec8b270471387e6a589349c3b2d644564e1b96b222aa706c97902e20144106823893530f344d44daf821a36ba679c29119e537c60d881389bc324dc46e8de118e536c608284129b5f04142324cf380ae2b6c6d842918526149c1488daf0a962c746f8854d163a0f1c5998cf30439382e13f89571139318e1a38c629b5f382c14981c10a9a38141e38a951b5d381658e8dcf128a30a42c1820b12f2381408684649c17152c1494df19b9e30a46d8c3cd17a136565b78956852336541498d910522152c58e82f3078e18ec679c20704121fa40288cf29b5f18ec105820d0eaf2d643ab4d9585263644148854b152a0f1c1794d1390e2222c12d88cc99e72eec64b824715b1290e52181c109b22c22521ca43078e07047064a43879a290a614cdcf128a38640054a4389b2117c6ca8dce85270f3414947018e02051a06cc7d101b22ac23f2cdaf1121) (q (ReplayFast.packedGroup 6 0x37b444c430d8c020c3429e4a2f945e002a54cc65115321a1217dc36d05f50e3e1d18d0483ab0e3c1c9853c83830dbc0e041d183aa074429f4e8991fe24c44958e879246294447741db83ae076c29f4e719ce223e2742c3110f5939d66168e749d0723a42ea88e69d032e2c4914e7f87a60f540194e7d9cda27844b6853e9cf707843024a558baa19642c4850b0aea29545644033806600d42a0494f861a253a73ccb2506b939de006800b1cbd39d65c688e683bf150429e81df0c0939ce2ab81690a8139c62ea88f697532ea448c4e6f919a389e46988d50a16389a610c8b9117a22dc46088bf0a163082736c541193e14f2735c38d071214f21c8c53f07221502734cdd70a81399e6568e16982f305c0c34c7f8ca231fa732ce610a560d940254e638ca21e42730c52f037a14aa644cb9f19121d5236ec7ef1056217436e45cf86e2173a72fc0350062104a72ec8b1118e08fc43f49cd886a273211bc2b7046d1866311861903aa019a72dc86d110e396612a889e9caf16444554e55815632aa198c33111be106c4374331882e1094438432f86620cbc1b381229ca7234443a8251114d36164668d8510e1393672688d49ca3243c48988e314a22442727c97d03ed32f62348cbd08c539364888d9b169613ba725c25b112539262c48a769c8f08ec12188829c4f235c71388d29c8b22fc46085891185390e24d84f7138639060aa852c830b07540c24ae98d4e2ba271fc047008a173a71ec04502b210e271dc5611a2138e629880dd0a59079e0f3860a9c6f05746f54e358cae197449b4b398cba07fc59c4e3390c629f25dcc11b1771382670488dc9c6316c47168c5f0b0138be310806b80d6186a6dfc009001a36fa3aec009001a002c3ae4e1784a221aa6dfc00b0f4936662d48da4942b094443a405f8b12285200bc05f002d30de1568c369acf180c5e749af84ae26ba68fc20d1acd33961068ce490ab17dc643872113d21a6427188548b871ac42e1895b1a3d21564f08545192a07642c28da506ca33aa2f1c65b0bc5035642a80d480e72e9c0394a158cb228524f9c65713e5357e6c48dbe833f195c0cf4d358cae299254dc65d15352dbe32e8b6e957f095c55f451f84ae147a06cc25701b100e61e28d98802f005c01c4c378c06357a3e8c2570fa103b60768d34942f095c50b4ab384ae2aca558c257156125560068c3689bb13744aa4b3587da2cd26b5c0131ad526be32d89ae9a1f095c6874d0189b23402678c64119e1319612b8c649af710ac70b446188c231ba3dac3bb0f6918fe1e2863e931705c44c54a8984ae2a22322c2570c8932c62628cb09273084449c4c6d899e35ea162c2c518d938b62d8852c9c57018415d4e2991962284128886e9c2316c42958e110a592bee2d88afb0a592dbe14e8aab16de3772713c8d111aa232c712c58918412c7e3118b1f03e9388e1e6840d0b5218ec296807f02660b8a5cbc151172d387e1b6852a995b36446564e1b82a225ea708cdcf1c1b386462f85829c0b0d1434f4add88c611a41b1834d1c0a2b72658c3cd086610343d686a91961364611d823f10d9361612288b881bf1e1c3188ad080ef237470488b280d301a410f82211b223612034c07701be01a25decbbd04d9382612888809c0b00441ea8da108d12dae5b588b29c07234c6f7c8a904a221da685c3a30122046c4ef46378c6e0f7203cc1bd1a16087403c80689bdb096c43f4deb86e217426f4ce11124510de1e3848b086e0fba6edc0e3158d24fe005893e9923081c6484d0385b623ba538c04700920d0c2468d0314e13416682866699e700246794dd7825e00ca6e3c0110159360e1488d8319ff117c67f84689b6731bc6d7ce1508c5369e3bb8788981307fc32b827b18e60a646044da1871a0d326cdc911023621e26c3c4951a8d0d1602b8dda819b015c0088345019a11a26c2c1bb01c2012a1aec8bd11722274524886a86b70d6c1ae4d8389f62762681c50919d2117a502c3911a05257e0d7895e8fc70d246378a0517e10bae1a387e283630bac0d882949aff370c333866b0b3609ec46b4c378012002c61b87529afb37a46a343f19b3e0fc26bcc04706e229c2169c19105a5357613f8848947b17a42d48d3e905b195c41647db947a1f6c0838d9e9a8f28f46cf87da9a7f36942c08c5f0a6125561a384cb12aa2562684c6a30bd21a62265c5ad09952f0e13d865713721c5c639826b0b0e2f0a679c00b001a1d4a533cdef001a299a66bc2ad0d35330e63988d2996b36ec5328d8712c6164463988cd1a1223425ddcde718b91e5647687951775321e26c86988f5f0f4c3d74c8593922342631ce030fb5109e213842111e52ede5db8b3c94e3117c538846490b3003442c400f801e01a2031c06300be13c2603c20b19091b5e2e986d69803014c1a64bf1802634fa5dec0f909812eee4e488ca8f2f1e9423f8796973f00245de4741947619ea1d3c741074d0d761ae851a960706bc6434b01828630b2214cd5d10e210a446f4afb95f6056427b8bc695f706ec2d8815114760d0c3394af99556233255fc0fd0c8929ce4ab88c294ab1df43e34a0588d2038c4ff49f384f62c024aac0e308d125263fc8d1717e1251e0648462905b09fc0fd826a9033382449a47f99a2e28f23cac8ed11be11fc4714791940a1a1a2f5c009177514262468dea8997) (ReplayFast.packedGroup 6 0x37ac5f8493b89b203f469583cd19fe2c2465e84610fd224ea695c4d901fa0f3467f8d471a55090612088c69a8f0f340858107056a266a695c4d901fa0f3467f8b07049a346e6b18d43133625e4672894099ff002473b45258a4a247a661c8cd114609444384cbd961217dc1578c948a4b16c469f85251c612e5612b850b172932ee4768e251241313e0a88e7e83d307a42c7860a83cb17640f24c4b82d634f25cac72715bb1e84322496b95ba23524a8c11b10dd251e00481d88fa30b6c3e846979c8a30822e8c8eb05b6247a0eec8f312a2243a0eccdbf10b20034005875d19e61dac712801481fb13640d680fd19c2180c0ec896b15ae1a641e681dd0a6a36942c285490c8e38dc1b285d1081a118c0228cb283bb03f426c83cd00aa180c67081dd128e1a6402c8e9d081a191c73e4671925e302446140fd8ce2136434b82ad01fa23640d6867111f62454499847f09b21a5c4e487b10e2a09ec32b81e11a561a6414b88c503fe09b405a8b95079a07740f0805500b2251c65e46978d3a1a7c2fa86bc8ce313646908c4b0bfe2c1c33885b11b4919c607e8c4b09b22364462829903fe2a8c4968915123e06b42ff8b0703b2077434c83cd11f619c461e8d071b4a1a5c17e83090936161c4fd88eb08c622bc16d8315016a09d439a876f0e2e146c316826c887710ec20640fd89b203f42ff8c4f160e1a645cac5350c2e3692180c27b172903f60d684d90602313c2fa8b0703ba393c02c80fd19ba19143d089b9196a32de463824711b5321e48b88bd1222234448785911811313e26c830119751a5e02a8e9300a10c0626c8c4b0bfe393c670869903b211843388051079a27ec49d40fd879a06b420a80fd0d2e10341808e9c98970f3402a805909b206b4670860303ba251c74e899b170b312c2064b7f91ae091c4614add91962944469467187aa19c2563c2770d89251e0088ac70a8919c62c08d070ce2251a563c3d3059232da521c5491cd928f62ab8a5c934b156474d494991d2291c48e47db865223e2115c679045619d2329ce5111e516b6085869e8a6b015402c8e7d161113760b58d1a856b0ad4234449780ae0d1c65b42b587120b2465e41ad856a06b2249c92f04fe22b2245c9290a1624821f8caf10cf50fa60ac8b7e829f053c296428f9386012c33d81bb0a5908ae57b828e835b136429a8b0908c20fc40d686530a8e28f41f48e22835b14d442a83f1078e137435584d9161211842fb822b1bea122c24b8d17092616b40fa8581170a36940d68e5f192a18743f882af0aa62cca245c7db16110fc629a84d907e2194c2458eae8ca72c241e3895908c61f6c08385251cf90fc629a84d9161211841e38df51d62122c6fd89a50856042c1f8453589b20f1c32985350bda151c5838a0f1d5239f229ac65309b20f1c4a48a431a2e125429a8eab1cc233fc1f4840c8a6b194c4a4860109b2290c24a8dbb0456321c68b846b0ba60f1c29285351a02104c205845b1ac6105456e81590a62161c7234a679b4e1822521c3c70c76117c2318e0f1d4202046a389411b6125263298c8709b23ab458383c709b2117c2318e9f0fb6041c64a85251cd5194e26c83c70ca617b4583894900aa3aa42a98c4e9293194c2f6894909260f1c521832789b201641888d9d1a9a0c9a521cb0713c2125c26c83c70a8a0c3c65e8ac7003d252632985ed160e13641e3845f17ea1f6a329c949092a36ec1158c871b560f1c521860309b2180424b849314ce11ac2e98d7d092a11ac1e3830f197a3a74065840d006a105431d82070ca5252652184d9078e117c2318bf51a8e2ddc08289a9061e00d46d080491291194e661865292930f1c31d82071291290e6438a4309b20f1c7548d7b061a37d46c38ea29af70f1c26c8ea9190e08ac64a8cbb092a3a7a643c4d9078e37ec6bd8311061e3a72521c4d904560f1c521846b092a36ac6dd8c870ba614d46bec40b082a391a643c49504561af46434a4389b20f1c22f846317ea290c29a8db11af9290e26c8a429d632c243ed8eaf8bee3ab634c822b092a1af2755ce6b15b614ac71f8e64998736ac32287a10f4e26e455a8a4d19853aa602b8e989d4f1edc752c9cf0c89391e723864511d62454496838f1265391e3d087a713722ad47234ea3845634aa750c013026636841b285308a4b149406e4e9f878e117c02c805515b6351a627c057020e0abc65e846900260b246274e478cce330e497891714c223b265dc6031a5525be6d58dbb13721de465d8db515da25bc6614cbb925e24a45fd892094871f6c34f47f58b121fd4322494f929e0032329cdab11d6249c48a892d1266194c1c7497f924e247c2c8893282d305a469e42b589b22a82115c3c709b210bc4bf8d2706220c3c74e85f70c762c2452182b5045627846738cbb116a221c11e889e9977391c65d4e9d99fe0d3465e804719653a6e0b485429d331a7c0838cbd08d23816164853c9b8b015434f8107197a11a400982c91b8936763008e0498031a9c5464327996e0c9c6ce8c009c9f0ab434f4949878e252265dccbb113906167278c9f030934662a78d189d2f082431d4a5d8bf62972175c5f905d5355e0b58d569d2b39ac1648e6c8383070406e47df8fbe1f02749c3d3069232da748c5870a5636aa747c5fb0b0934662f68d189c4b142c7124e8d93ea1842745c8db1bdb))) (q (q (ReplayFast.packedGroup 6 0x9ec33646718d6610cc32440c58c3a186c3598a32814f0f442a78a0f041238ec71e8055014e019c33886c9018a2f245198d408d4b153c01983d10a7e15042f685f119aa029c4c486c9018a172c15986a4818b08240628de48d931344219840c8d4b153c2958309141e082471d8e3d146618643568a93014e082421783fd05e6011c0928069022119c6053853b02e619c46b746978a9e14ac2f885ef184e0b0c006854102e628ac0558671821e26b2334c10d081517fe4108dd90c82230c45a85d51449129e1e2840f0816043467e80ad07e6004425382f48bfb167459045cf8476237229acb131216245c23688fc8a4b0cc4471841f10e913664548903121e0eec2368ca88993155c6ab44619d0237a21f5c32105e60fac5fc43719cd60d321b1c63905950c761b884aa81af0eac19683b50a0501c603880d712b9005e23089190cee1ab449888ef07460d8c47f867b08d6237449181070b3a167c00b889b1102046c5be89f909e1005e2358175002e0f941ee808507760894486815309ed005e3a689a10e721d8c18e801709e1118635786770cea128c51d436391de23fc20a841d082e24d44d18918826f04dc31c83910a7e17ec2be8bd100150cfe4ff853102b205443398363009507664af8bf0835b008c26b83fd03bd064e75287c4828f267c544412d874a051c3818744820f23fc681892281fb174447d40cb98e627cc3db8893112222243b88a50804703f465880fd0992032c01185fd068e0cfc34c4023819603f42648ac301fa032c26481d9020e03f406584c9161230bc65c83cd00462762083c107118a041c07e86a511b224cc06581ad03fe0a642ff8243112e132434f805513c2070c13d865711f620cc3fb856b0a6a34f46d28559123e17442c38c090cd20f3405a87b70f62118c3b8874b0e2a11ac291851b04d604b4318850d03260f8c382806f0d91041e07e84c901962b0c0658107068e0cfe07e84c9079a360a083c0fd019613240ec810684eb003449f41d996120ab465e410781fa1aac5bf80cb01fa06b42648b0908c20a5c2fb83cd12a629c417981d9020e22d445c88b71a1e1e844dc8bc318e632fc49e859b155a22fa083c0fd03b213245848461079a29c40d6895305e617dc12388cd1196343c3d089b9020e161c2cd8d3f11a5041e32b80fd09922c242308bbb0cce11ac231810713c235dc61e41d981fa1a9465b41058a9a309a065cd7d067e076407e84c90bd6032c6a38b1a8197076419f85eb124e03f426486ab0d4a24b446c89330b1609d46a380b5020a032c4cd8941181225e446244978f722ad43db877114ee225c2a68559123e2944475433f81fa132419f8497140a1a6224bc33f03b203f426483cd1636351c67f433f83b209d41e680fd099235f467f8d47020a032c4cd894112f20932175c00d0012002c3b541d981fa13240ec86030d3107b60f6870b0e89076607e84c90d561a940ec8927126624b446c858b04ea02d46048d21118909d61e680fd0992118c15a84fb0815076607e84c91a4209320c4c5f519ad03f626c80fd031209d458485f708c207644db82eb197a0f346bb8327860e22d4186cd91113d0c1e7338cae85d70c1c18641d9831213640d682750bee1a645848ccd03b203f41758c2f19720f34231840d064e191c29f432782ba38dc5d0858085d72c2465e82af068e2c746bc82ea84eb13640c48ccd03b209d42a48eab079a18ec22f8469064e376a186c1ad0a920c341c88d9d12f62f7c6eb4327835a06240ec82750a923aac26c845f08d205742e780c71c3e012a13ac18909b20c9c1e68d47067e346c0ec81ad0312136419383cd067e17b46d585d3177e1494235846317a202d4199849704e914960d6818909b20c9c1e6833f0bda07646d58bbf0ba614946a3869d1b7610ec7138497053207fc05a82b508d2266c205833301461054323896f0a821c3c0b082290c52091443f886f10ee2b4443d44979c4e125c64345259842230a24bcdab0ce236ac34b8c09197624a221dc8fd11f21f6c682433f8d3e0abc02b8dc51d310c9e07e8327067e1a4c6be8c94867f0c9c0c481ad01fa13644f386991a32174c4a385551cf90c9e0c481ad01fa136434e869f0d4e174c3008947062b0024006800b0aaa00ca0ecc18909b21a8456b869d0bee351c0ec427591ee23e447a87db0cc2299c5fd41d984ea06b40c484d915ae17dc2e986a113ce2a8c07e800912fa290c4c181d884eb062426c8ad70bee1a8434e8d4703dd062626c818904ea03f449d83270bd60c544cd810b16110c9e1e681ad00ae17f41a386ef12b2125c06484af1af215fa18ac275035a0f3407e84d9161217dc1888309192a042c21d4275960e09d4680833f00ae0f34193427586222c1a0c4ca1f1a9a287c49d891501fa136465e88c503fe17ac684892d035a23ec1e68b090bee0a5c0858cd908c2149446c899b081a11ac24d851505fa0c2420a8d070fd217444758189115e0c5413a873513421c5c1ee862f04d5287e26c8a1f160f24ec07e84d90bd6351c5838da70156350c4cd89791a3e2f826d3c93b1b0f2364462824510f916fe2df861c9afb015c1e68311064e0cfc6804d7b8a8e14f250fc057079a0c44193833f143d35361a383111a0124ee49d8c1d062218044cd8d4d045f08bc2a24d4d89b2367449d4427884e21c420c88749a57) (ReplayFast.packedGroup 6 0x325c3208a090cb6329414f84770eaa1e4420f8955076e1d72383c85908361d52374c00d001600242f586e9078a1e9421087548dd310540058dc88cdb1554541466987ea0db45704651886227422e5c8ff08fe24da030ce2f00c235120e8c25b111101ae2e581d10be201aa204c409021a39b2290c1d51cda0434207431d95ee0c72280c46d0776274c19889c10a021fac42d88e5124621dc44883a30cb612d401b8b610eca1d8c3b3874b0e6e1c7c55a8b7d0636112c16b82cf06f20bfc397873d067a2d542c786c5011e0f7a280c46d0776274c198852105b614041ee8881134212d45c7452193a621bc29088888c2713b408d88ca8af3081463d89ad02de01d2290c25b1195140620d846d07760b6c1d183dd0e9a268439c876316fa226c25a8a7c89170b6c20d83a313ae29421d9c205040e0ecc4a08668873b23c4480890b0a6a2cec06f433b8aae08146ab4277853a27bc58c8bfd13021b9c36d82770b3e1c8c15d4321936e33e42a0422198d60c3c0b5854d0722312c6728033041625e46718e5483c7140428380e9007501860fa804900cd010e1ff8987014e153c5498c0114b210545f586510f2a010c3828435007a215c03084b510e6078c467406191ba24343b588808087153c053898707fe2a4c6008a5917d619443ca8435007a215c38780431b12184c49588dd124624dc44088ef020e19b428587b70ee21d2c2908b87048a04ec0428dd31191010e387854f07fe300452c8beb014e261c54986510f2a10d401e8857079a12c430384bb09721ba446d892110fe23b4190848b125237cc08d806106760884021839d1d15010e6f9887f11b620dc432865d082a29d45c383dd1556010c31a87c312961c5c0c7826a873b1d1c3a8899d0daa255c15d87ed118d088603488ed106e219432e841504e608844a5818f043e02141f287470eee25a419984688677296446d82050e89088646d827704f221fc08d87fb10ca1054362839d09e2277c3b287b30085018646d887f023637cc47688370ff6219425c84bb082a19fc2f08c4d12961c1c02189df07ca0e743a687510da21b54745817500c20aec0d3c279158d018603081a7034a1482021c6f911b621fc08d8df3106e1fec432865d087a10540428089011e030c19d863703f207fc034821f0442231c0dd8d0d00863a2a19dc73d0c6a0ef45d3819104e21c743b484f1073a1b1419d82770af11ba652c870f0a9e0ffc6008beb014e261c54986510f2a10d401e88571a6a1edc3b886e911a6232c46a82db10291c3e1e6854f0e1d1ba652c865d0a9e029c4c383ff152630045f586510f2a12e425d8435007a215c21e841513920a7413d87b70f621eec3a5899d0e2a1da403181e3100621dc43782db14ea0f741f28aab0c6a0efc13686e904d5078e0538a5917d6153c1ff89c90f7a1b543dd87690f6226743db874b0ee209ec14e8c01130e2a4c3288795086a00f442b84150236096c12284f105760e5c0f187c10e1622fc45b818705b629d409d83dd155618c42e98c150a411f061028a351112224453a8b87155602142e987c102de14fa42bc8cd11fe23f46c2887113920a7413d811b0f7a096c36a888b05761fb60b58cd28f2b234448c89170cae32143db87b104f61d2c4ce87150f2a10f43a5829d11e6243c42b8823082a10d4513870314ea18d455589cb04d6072c5de479591e6240421a83bb0e051c1649b84b51215194652c8beb152610541ff89870ca223cc46688fd0f2a21c2328c0a714b22a4c20a8c0107fe261c382865111a2243c48c8a27190a1edc61487b38e9629d2328c0a7130e0ffc5498c0114b21c1420a865111ba22043cac11b09da1ecc3b146518a9e029c4c383ff1526300452c8705082a19444d0874b0ec61edc2758ad3072e161c69a8b710bce0c3c18883fb0c3a14fc0e887e912f919462a780a7130e0ffc5498c0114b22fac3828651082a10d43ca83e50fda02143e189b90cd609cc10f8207041234d44a08b708f2b24ec16d88cb10de2ee43ca493b91a621dc5dc8dc28fdb0f741f28629010a1a2414b8829040a292c63d87ed145a1f7a382c415122e236c49b8921086a21fc476811b09da1d943b0874b133a29d453c43ff8a9e193c21789870e0a296429a82050a9e193c49d83ff09b624fe70082349277261c2358705040a296429a8069079a118a03ac7c100ea1f7a021c04307fe118a382c987014e153c3858ae90c9e296421784350a6a24ec01e83cd198e24fc4a38705196a1c3e5b8830f0e1d1c163d8899d0de21c1448c49478a6a0f3423584b108c601a46dc8209128124fe4c38a590a9e193c217893b127b21fc12288da92772c9446348258586311a410c73716f91dae08d83bb139223fc3db87bb0e961da41ee84f1020e0e5c5424745848a231a387c54f1aee2dc2385c80110da22d412488868e0b11fc6c2470391e6077429283dc8d2f22d413d88c68c27209449b432191da0b6c49040a7864235ec2a780a7002605445bd861316a6158c4bd43218d2e153c05381510a5e004c324832116a625ea34bc0a702a22dec2a78439040e2a3c3098ba5013a2b82053c0a70d2e1b2618789b68d2f2a3405386130d2d1a9646d84771199172e0e88a22818b016403340a78a9e00cc1048a0f07a21a940538e6d0012327c18481d1018a172c04b8a930802087c07080828cdb)) (q (ReplayFast.packedGroup 6 0x20f612d88dc90731fb431d4835820203fc11c45838b020e342c148158bf22c8a3fdc5810b0a0d941a547ed87a20f3c02747eb88da2434459846b079a181c2ab864f139a0cec01e8cc7030a118c6dc8e971281061626b84db07fa061474d800c87b7015c02c82b6802f005c33688ee802f105c1d1831311660f5c30388dd007a220411b87650ec61dc43a587370fd6248c0838a51170e2df458b83dd12560f6c44d8587147a005c09d8557182d1fae45988dd0c0e152412d889b020a055c2e38c428f8311b448647958f2a23ca01ac07900691e1e317863107762404483890b11c21e1c481439d920e0e7448144d991d22b9448e429f89b20a7c71444d990ee1364469429f853e1f0445682eb11491f0616d829f0f82233c17588d6853f21ec14f88728f83024408d8c3907c91ece52489a10ec632a441e478f93d21a7456685f389c600322d6c78f09d514de48c88dd126208de1d182368a4323fc47988f10fb63232044c3bb083e315c1ee8c77011e022462d44fd87a6269a24bc47118162c2a208c6ab0be50ed60fb805503090ece4998935140623621d5c30f05f3102c26681bd881e102420540ad80f610541e280ac82db14b4295815905e2012a073c09d09420fca056c63b0fe20eca03dc521079e0f440278c91082a1ecc21484270a4201ec1e883cf009e18e40738559015a104450884d1001a137c64f81e104722caa056c4150f6610a4213852100f60f3c1e8804f01ce1564056816f1655035e44085d510f102b62908405082a1ecc214842700f60f3c1e8804f01ce15440b685590c7215140de80ad1a9200bc06b83870fd6003206bc32d076a035c6c541bd81562caa0b6c429082a1ecc29083cf07a2013c0738559084e01ec2678651037a15146b18b2a80f70f441e7804f079a23ec484816d0ca201ec387892d1922247c07381bd187a151449385d31a5a162432f810b11b234944998497185506f60b785370b5a02b203dc3d1079e013c64883d1079e013c03d80e7994615040b2802e80f70f441e7804f01ce1514097807a81cf18e41e885510ab2225c017892d126a05b432883cf009e174c3e0893311b207ac06b832d072e0eac1c38a3b05f2183c0738789133a06f217cc67709fa19ea0dec0ab1bbe2bf2073cd49001a17340de8ac081af0be41da836f01ae19ec07f80e68f83247c49a83cd121223ec2cd8cdb0f722ad453b88d882db0f441e7804f079a18e42588405099a1344267800d1cda1f0426f8ae7126a05b42a8891f0ba617ec73d8ac1125a249c11c813b0b12142c6ef89fc8a43109c21487b3082a103c205810d099a133c290800d015a0ecc3ae8bcf0aa217ec3f5ce7b1981109e2138dfe8a4310a42908559082a1ecc20780a91b9a10a42908559082a1ecc709840e8a4310543d9852108151f062a5875d83aa39b21d9c3b30eb901ee31c807a8f670c24214c42910fa23ec20f88ea8f4b29cc498479380b217e43c9473d86ca33ac39e479b896a23ca3ccc8e3096a23ba3cbc7810fd519be497890711f233b462b84770cdd1e563ed84ea8f2317e43b9c5fb00191dae29f83910c091d9e21486448ebb18e41038dd48eaf0f541e9804e8eab22ec23688bc8ea72e142094751801a3a5441c4053840e082462040518baa24b2027c04f00a60144006473d8afa14f2399c3c507ed1cbe0b585531825132e2f885ef001906ce377834709ae0f3422f80e30bf22c740d984cb042e37aa391c4e109c60c244d2800c81ab073406a470f8bda2eaa383c12f02e513761dd8c32855f0ab415784dd00191ba65d085848daf312c110816b18d625b40858235061e2cb2211c4230c891ace01186b30b0215fc3b9804919d51ace01185b30b6a33ac3b985848d5b15846358d57041a082c4a0468d9a2e318a0e6c685039a1a22345c3a308e23412312c5b10cea14ac1b689d48bd70abc006456385b621ba2a7c74907bd13964f889b116050c5634686250d150a7e14f8a7c85d711b45b0829f8e922b9213ac59b161508de08d842509e1017625a8a78806b0a2c33b403391ca16244734015961e23d2006c0090bd634bc64b4009801600240068237002a09d401a897d053e1e9402e843508661d743aa8859074600cc56c83151486155c3a98757173e0b6c24587df16fa0bac31c8733187a33fc4ce8d5309621bc2171c7650e961ed2019ccab12fa2624005800d001200cc2ab8c8880bb002c0068009006a32ac20882e3099e216464b8835079a017414f87a508da12c431c82750c9a1a8465284e509da046c3aa44e58caa11b413a87650ec61d2c4dc8c5718b229140428273043e2122171cc97001a00240058835195618e44be82e3046a1e6a171c2e3062b0034004800b00650b8e18a875d1aa60024005800d141200d46558411096233c43e2874b106a0f3427282e30a9233ca171c00d0012002c41a83cd00ba0ee414f87a504ea0b6c1ee847713461e6211bc00d0016002414f854f00160034004823715b200d44be864b0d5a1acc3538ca51aa61e5c2a180431aba1b5a14fc42f053d08de68c823684eb0024005800d082a09d414fc3c5106909d6005800d00121e9420a86e9053e09d44c2800d082a002400586e9106a0f34171885909ca105c35385630eb90a7e303800d082a002400586e9106a0f3402e863905c632ac4be864d046a2b643838c6d0d5e) (ReplayFast.packedGroup 6 0x1f143e387c90ee22ad43b48653066238a45ab8e4c8023014c1ea801106ca0d341c5838908c601f4209436586ca0fc21a0c05307aa2f7c74b863b0102119c231878116ea011c42b422b96d22964029822b05c70f5474b42879232220447789230916226a03cc8f911fe1f6c45c8e711535014e02980790a920a1c4e18293051e19ec296863b189e2bc2143c0790a92014c14381d51b1d0a1e52c820f00a601e4143801302ea00bc02385490522048c5828a85026625ea143c549009e39fc5e8845f061e1d7203cca5900a601e457b867b01c2368a03cc05305262c12029ca5900460b8c143834100f219ec0298af085c7155c5d7807914b2008c3a0834100a7014c582407994b2083c0118365050e155c2a485cd15ee06fc03c8bae850f0a1c7028370853f0c3c29e4287871a18146d080551d29083e24a820f166a2b82107c495169906b631e80231b79052e46a865911b900860a584e300420f143f68127079a06b444f8869114a229c45188b3050e106c14f817507f106b60a584e300420f141e68393066238a410781ad0ab60b8c46688710fb623c43cd811b09de1d844ce884d09be22e2171c29f0cc106b61dc83cd078a0084271814b072638a40d68175175d083e47f890d1102083c1718536835b382429a8b3b066215740d684b50cc3257c46741ad835a198443687b311ad19866548a451c6621ea2aec535119a1e6c47e879510c629122adc33116d6344c14f887304aa223214fc46d096a0a7a1e8c25b111d0e4e27183d0850b2c4c63a8a448297138c01083c50fda049c1e683cf0772296459d8535050e052c468887511e6240448b8a450122149463a414b824e2964143853516760cc40a588cd10e223fc3cd828511f9052e0938a59050e14d40a588db10fe1c14654414b94b2049c1438535072615742ad814b175d0e4e52c85350e961edc4a242878a6a2cec423880b0faa227c43488a5114e228c45088b31162106c25a83930eca1d8c3a589b901120a1c335455d866229241ee856310ed138e219864f0aae2eba26fc63909910fe612d888287a3285446843b5925e236c43f8917046e23b211ec6550d1508b652287b70e9608ec1ae41ad925e21fc45889170f6623f2010c7ed0c7206b43c78c1d047a3384006822d02de0082116c1ad0f1e307411e83070d521a9c35083c5079a0f441e783b9045a15244d8897b07f639a211ec3d1079e100c271869109bd08b611e8c9b0caa14d434f8b090ba625746d5822d0cce396c3db87b90ee21d2c55a865314ee1362183c7ed12ea0fec4f841ad8fda0c1c349831d157a06b218ecd8d062229b20d6c3070d520f341e286a10a6a0ee464d86570aba1edc3a581ad06b90c1e3f689e91b1a19341fc83070c9a10cc42a8699199a174c33083cd060e0f143258549047a18f42738e1d1c520ed4115831d12050ed664d8dab0d1508b611688f8860f1fb42ab8c8b12e9083e3e088fe836715244da8e10835b32b4186418382ca26420bac5610f4629640ba8541136e39cc63589750fda0dec01e8e11030e0c1c0c1417582ea15841888ab9061200f452c83b482eb0c243d18561061e25ec0ab816b13822ca442d86a1060e296445a817511ba1f0c5c489568307174c52c81b308161e8c0ba87c3030606b20d9cb5d103906b646e88b50c822bf20c1c5150d422d8c3254175934210cc4688435119621b420a88cd030605d446783bb0f6a11b444f83dd07be2b94166808511a62d8c295895113860a3410f8185840a08244a08cfa82eb060c4438b0502ea081c5d74183886a29644d0843311a200f443688cb030a233c0c18b04830b155c46687b508da227c572818711a5060e2ab86390ede296446b8435007a23340c18187198e0814104896b030a25043ce8db909f9060e2ab8639119a10d452c803d10da227c04881830366390c3568e11041e06b404084628367155c466843514b2235c3b789a1007a21b446588d312d62e1c0d98a5d08d600340c28db28307155c0b28133030505d60ba88cd0ede21b472c843514b2235c1028209128233ec3238549176e25aa398c7c30e6a0e8c4f7873092fb0cdc5c1496f87ae0b6c2b188e10f6a2282481c67715e2240a3cdc79b11e125b644683bb1115129e205840f094e043467e83f4847b22ec446823d114925a65af88a292bf094443940838106013a3c0c46708c60e2c56f834c814b1a6c087869880630294018466196da229a31ec6610cc624121c9c8a714fe227a1bdc4350aaa0c245df839303790d562c48a770f1a1dc4285805f0a3a04ec32c878b0ef22fec61283550c8218ac3c4899d062a0dec4bb87810e2e18f425f8447031e09b4139896914c6211c405895e92d3212c407895f834e252a4aec89511122244433888b111a226444982db083e35ca2b1c56310e1256644a8c7111251b4e47488e71b2e314a2afc6d3046d061e0ab8105030e06e40ab8c42865f10d42af8a8506122f241c3832e92ab0c3c6bb49518026386a4a3c2e70a6124ee4a888ca858b383473582c4920719d45a4867689ab06d4033433f840e03be104804e800716c459e8993000603bc19f4097812e013a269c4d309a923d63548c0290cb2f9c3df8aaa90b7152470844d589aa003242cc9b10c9610cc35c482190421d9242bc5491cc921264248b9d1ab121262a9816b061e15022b2c5651369))))) (q (q (q (ReplayFast.packedGroup 6 0xffc5d785cd8cca014c729847f198501e65898baf008623e41b189630b1601e21b1cb05067e01dc1a4830f03820d8a2e3c433085e2c4c1e68185152a171a2e5c27319dd171e23f8968830b1ab40c245c58cb217545fd45b585461b9c6268c0e87db258414584a912c2270c0ac83ed04460cfc2d9c2e90a610fb64b081590952270c1f685308b2301242e28c928afb241c43d87b5115906060aa818082e310cc4f88baf086605c4326455d99fa371c17a83f482e310cc1e2855d0f5a103c26684d109ea00345fc8cfd040a05c466082ef0a8915761e289548ab72374464824311350bbe0f082ee8a87166c639452593721dbc639896b1199022623b80888a13155c4f5450189a2327221bc0dd086d13de27085f2898f154c0b5854289171994263848b12fd131e3ff804309ee131a245c48b04be365226bc4db09ae003227bcd9504a2122a271c9430fd9131e72b88a8891721e42c8887688c30f14266842b0622102a0a2c6db0bfa0514291436d86da0bd222ecca104610a8e25f82a30d110a160488284830b0cec0c2440d852e08820ecc0090016076429640df882e037a202c12f02b50fe619f863a87e3383471c435b8c5e18b41ad82dd15610f9e19f822287ab167c0a08b8c87a70f9c0a8820c879f05bc01842a18bba0a8434340f3897603cc27643cb897625921e4c4d30d390eae21882f8872704346a4438d81420e0c2668aae8603195c180438987ae14021bdc0130ea101c600c807086ab17541aa4371802620921b2c641167103be20e80ee869b0f3c1d542d787a6253a15ac3c9176908361e482b48137082c106404f8136013a054c0a9009d0206040804e856b0f2c027420d841a013a036c06d009d0a9e19d8241860e1b5c0c24213846602ac690800c826f18e415a80ab080a04dc696869e826f1fb41568c1a81df0eec23a82d7156103a6440886f10ea02345b240c9919e0eec46640c78662149447940af94c229dc46540998fe22034027408d90ea12d4439407f8b962462004c0090b6a0f3403f83490fc60c3c5ac824b1d1d01fe58289fb01dd00265d785b50012345c1e385b30b622b1403f81370c7501fe2da800906ca345c1e389ff054e013c06480990ff20fcc1fe8b771cd9002e5ef8a91009d00261208009115e21f412888d880132ebc2c385b10016008c2d483710b6a15241a68e35087a27fc0678a3d0012031c4f88415139a35ac1e68b0509b607e43f1846908c625ec0278b2d0afa11ac074813b00fe339c0888161052e397433387b70e1a084c0468881047e22ca046c6670f761da403187b10e2a1ee455a87b70e221d2c1bd8229005202bc434887b10de023443840af847e02bc4568c491141084e44e886b042622e21bdc6290c8239e21b8c8a710ea095411f888f0dae22f21a6c3470bf21ba41c842a7868e1e4a08eca5d0699023623f8417074629f404684f1097612e408e85dd054e18340e2882c823b252c08e86f9053a030c6ee4241804616c40058587048222cc45888a7114631f43db89cf151109062d8837119361b5c12043718b0e002c36087b70523273c32184270c89076e064804e83372e5c04b821e8017066c0ed8291068e15f41b8800b079a27ec0b48a9116650dc614885b5079a33a2148c5b50a120a421b2c3c706920ba434641db8b6a14240ed804f098a31ba0edc5b50a12076c4ff419b8b6a14244ff819b03b70f5406489c4833716d4284819b009e31bc1a484c70a92076c747419b86ca16d428489ff018e152409b863b08ba066c2fc8d2907210d961e68364833700240cd8e8e86cb16d428489c4869b00342fc8a1c868310c4508432f9ab635d2171c013061e0c8215aca0b0fd9083e43d89310c82230c12b892d1b260cec10788948457225443d820f84b6235a104c46d05b61e120afc55702bd081e1bd89e4819b03341e68327030b155c4e68a91007a057e3e98a35036a057a0a7c43313e103364f884330022008c029c043006b155c00ac6b90c950046107801109ee0334115828b002a054c10e8225041234ea00ac20f002213dc066822b0516014c24d814f152a005401a840d0816306415a40358516191c01a414f819a08ac5828077840e061200ac66d041e004427b80cd04560a2c029848f08d6296401181ad0962136c26b800d002a05c467a820515221f7a00ac0770bfe1f143e487710ed2194c1988e4d09da005446b811b10f503360088499091e126c27b8a59041e008c2a485c70a56053c7218e7f005e18ec06681d503be0cbc1618024819b39fc01182e3058603340ef42e39cfe0dc4027808108d108ae008848f08d6083c5d7822b14b2008c6c989f111fe237448c8881139a23bc4598107082a342a115c22b175e00442478a59041e380c6c989cd05c6330c2ea8e291c4a394a171c87904a222aa115ca59041e00442478b890cda39ba029c63907a60f5410e814d009d00561158053002908ae22a876d0ede26743c584610b1201f4115864118a501f646e891911362d1c477405388aa3a1c4b586530456014c2ea864114a201f200ac01500f10a1e0ff822b917e22e446188bd1c4222da03ec8651121014e46588e511ce22dc444864100bd004602982e3002101de47f892b050e24c2008c34104561abc02983d50022119c5e8845f010201f449f84b114b2083c01180770cda364c70181ad0bfe) (q (ReplayFast.packedGroup 6 0x19b474182db10f6107c492850b0cca36ac03e85d3112a00dc28d87750e762c3418c400b8cfa01f4327833b001500d62ea8035122203540a7889281af01f44da40358cfa035c5c485d51c9619f406e84e70069037603e89b501b9035633e80d501ad037600880db1ce20eec5c485d50cfa06b406b80dd0d5e2ea46cd84b508da106c2768ca90ec22ec44ce8dd90676392a06ec67d01ae39c403e86491712004406d85d50cfa10cc4e98ba91d0612d41758b8b02ea392a06dc9070baa241203ec0db00fa155c2ea887b01aa225206dc07d0aae224c43c80d584b62e2205dc46d09b101f603e80878aae1c2a03ec5d300fa021c3508ad719ae13da03ec087180a24ac49885491d02142c2c4855511de155c44d8087002224345d483a3041223fc440842511ba01f40f5855f0f1a11ac5e640878a92021c01180bb0286076205dc549010e008c74080bb1ba236ac2ab85550baa21ec474889501b62c0440888ad05b623e40cf80d481b702ec2ea8549010e008c6e885c901ba36ac3ba86d10e761ee406d8ad308d62d3434a40db810e02ec2ea83cd0aae22542aa88e910f600dc2a480231d02172421b84c50f5a39c417e8bac8177152404380231d0236ac2e485550aae2494494892b0176244421b8e7110f2239c16d8893006e107c1e684c50f5a0bf418c85250e6902ee04385491252155c2aa88e70b9203746d584e7017611ac5a6896281772494011892b0bba224c42e882b035a199c3dd89b90ed2035c2128b6107961a0c33f873080c700dc1d18471153e1edc3dd87370ed20c6c5be8b3f16c2018c15f82df05fd021e2a485570aaa071c47a82d31ba2021c5c488dc810f15240e388f51d0215542ab82d30a1636ac0d68317105e1fcc42f887b11d222544838931041e17842ef833d0f6e1ec43dd8771133a30b44088399054616d409e814105a21bac36d86c7051211ec08b80bb010e036a19ec8f51262336c0b888f8862f15240e388f50aaa155c16985d50286156a169c8f51d0236ac49289291126241446a892b0bb617742a18925035a23d449588e70f6e1ee43d88771156a267437e8611073e0b4c28d852302820c5c313847b05461b7218bc50d0c6221743f7882b199e0a8c36e86cd12961cfc3af833d01761142169c8e705b605c447b41c78a9236ac2ab855505a62494494891b11ce224c48288d5038e2442169c55705a608aa171c8cf08e2236a169c5490aaa155c2eb85d905a6234443a855707a10b4e1698899111a2224448888708e209d43dd8769046e219a169cdab1d160b4c23888cf04b621ca169c2d311a6233c465884f102609d41d187b70f761cdc3b4886d16c2168c16fc4b713190b4e12d887710e621bc0e3c27507463a320a1c2d3125624c42a48e810a1615542ab889b126e06b46af81c715d628fc0a183c5152a2ec2169c5491d021554477892b126205c447f8a510da21ee46f041c7838e00442e480dd1699076601180cd0ab5071e23580230aaa00447408dab0b9203340e381071bf9071e2358023126215544958011126e10dc56a87b9156a01f20cfc3c7152903d62a482e281d3174c36440d58492230a058c0230d5a002e03c808d085e195c00587bb0ed21ec44ce87b90efa2ad43db87370e961dc421983ff0cca10d420a822b0b8e018c3328d5f09160b843cb8b3f0162158c1e580d51ce210ea06ac2db11ce175414140b385b62042058c063016602c440b87e111de237c43783cb0baa0f741f286310c520efc047857717262ff40c682d28163018c1d184eb09e203d406a88071136219c44585d509720f741f2860d0c520ef405881c7131e0c5a06ac3a316aa2df444040b391262d2c3c1400b8cca067c1e6800a811b07643328b3b07fe01e42178433086a10541ce80e9059a02cc440808d0ac621ec4388a7d10ee1d8c4dc86670b0e2a1a059c415085e10d4219807907fe0e743328b3b05be24c447c84b501aa1d2c62b857d010a33bc1398c590f761da405940d58eca1edc3e2866b0cce06ac06a42df882a10bc21a843300f20ffc1ce80e90cca2cec16f883d11350b7e1d184b5191a1d943b187610e961cdc4dc871f133a19ac3338a9f04ea06ac2d083790c520f044b683bb0d0a0b7c2ed87290e5a168a1bcc273003a113422580d305820de4429872a86f30e8c3da8c57010a33bc4238883007e00dc39f831b06f20cf21cec66516761e6446f886f0c261d943b1874b13721ed462b866b114202142e540e981d221c43ed888b10421482074c66516760eec1ee87470e9a26843a5899d0e721d8c3db80e90cd6199c0d580d511362f6c49840d5879612d45b0882f0fe6083c06a41d9886610d420a88e10cca10bc1ce84330cca17320e0c53711dd002e219842f0c0a0704005815d03b234aa1ffc43312260ffc2cd8a290cca171e2a4885887ff10cc21788f30cae01e433284350cce1edc3a585c717520ffc48083bb0e06173635c8b6887ff223c1ff88748b8f10cc32b80790cce1ee455a8913111e29dc46843ff86c617ca03cc665085e10cc21a807f0b9a0ffc34a863d12c6162c2ea80790b8e223c4f988d080f31734592807908fe21d4124888e8c7b10cc21785cd16260d8c5d74605879a070430285fb09ae31bc00541c1879a10bc0e0800b061e1eba302c3cd0a7e0a7c29e816f07fa36bc4c545f384aa229a1ffc42f0866) (ReplayFast.packedGroup 6 0x229a092c9010776195c1eb8b1315a2243c6878ab30f420b3412c89b9114e2b2c33340e581ca04922dac87910e2294443b41fb83f619745558b6f0f8a1f0c3728779077611242e288f689bf3014264c66d0b6a137c01e84c902be326a264c5b5040a132474545bd91fa245c29a8ae48b6b24f446345ad89260caa1d3c9db07260e9a2cec9fb009d137e46d8ded10fe236c3568744895f16f470f43f180120fc2149c5491d56309c71d8aad1c7e0cfc17384af052511166398c090f6e111437240af815e298444444a989521b3a23ec79f133a095c53c43b78f161e244dc899d08fa2c641c942778bb60e6a046c08d1b81040e4678873020616d418983b7007a09dc19d815f89be2a440af42778b5a233a047c11b05b60e8c11b89df0eca1d8c3b0808f0e962c5c4ce8a750b3a09da1dbc3b7119d16d64e688e08ac300f42b043b790e6040c1db895f114a00f402185618ac2061a2d6c873048a22ea081c25b111900ee081803b108a1ad2204cbab1542265c2a885ef081115560c7818d0aa9169e2c488d289c3138431f45a38292374a2d0c04f07e516661d185ad14c1165e48a84b1096a29bc4844229861e2d12062c619163e03140fa41b9814608a20c0c1b9030110e602285bf036a10e22bec5ed19b915e615685ea8ac7283c26584e90019157e61b84f680a301f40284421884221e2028c051124d15763338485078716642cb832a86af114c22783c308e60d5a1cec39d06550a261c9832a81af035c144414581ae0512013c02701ae31422adc02701ae16d22aac0d7004e25f20d3c0d7034d14de06b85fc8113009c06b808880e3009c06b80708a4b035c01385e484ef035c01382768a43009c06b8c348a13035c38044d9804e035c4c044c181ae009c26044b3804e035c5a04493804e035c62640b781ae009c05b428381ae009c1414073804e035c0394487804e035c2f14483804e035c57743c3804e0f0a23ec0d7090511ee0138ba68877009c5b3443781ae11f21ffc0270ebd0f9e01380d717810f4606b8027168500060138000879f009c36143b5804e1b1a1cec0270d7d0e6e01380d712950e6601380d70dd50e4e06b80270dcd013601380d700990e1e06b86ca86f3035c371403f81ae00fa1abc0d70dbd0cf606b86c48657035c36d4319804e035c520411d8ab2047217fc8150ee508fe26684d10019066e19f819a845b0f1417f40279026009c419825f100500b61848bc90a9618042a08d431cd900ae267830912a619446b387ed0156306a014c3090ab2138c4a94027845a2704401822d13a6205c0148827004e00b4403802b082a10cc217882310360b6c12a831910161cd4021876f105e2944415885506c60e2440f422d845a207c1e688131006096c4038245030a203a116c22d0cda205a116c803047e1a8441d822d104612d44098a59105e00a4413825b05d6201c3d1881a847f08b44118029104e20dc0158415085e10d440d8803102e11fc11f80231802207c3c3882f0caa2b4211fc837103611fc71a80df105e010c4098251101508b6219802b902627c4403825b100500a60158029076e26c420a8433104608b440f8023107608fc40580a7105e0cac4078cd10e261ce459f423f900608fc40786ad04aa201a116c549136a206c4d88433104611b41dd8803082a0edc195880f045a1cd44d087b507ba202c1668aad0492201a116c81b104611b41dd89b1082a205c2a48027005a0c6459f82cd105e2f8c52c8043035a20dc409822d10150cae35688071006096c409431b8d361a646d284f681a7035c32a8471161619ac225844d03560d5c06985a6837b152c18489e50a820cac297812f070e1fb40de4263889a098c34443178eae076c04143058cae198c4854231947a155c2fb85090a7e05942fb853d053e1fb466a87e9064d07662438b3681af035c421823110c2213c0ec88470676212c122883e85ff10b43fe42df9ada1fb2169c3ed07ee0bc41748a3b07cd0b161828c31081605243f642bf8cb21a22118c84f04be20fa0f5c5a903d507062d8852b1c5a2bec16240d7909e096c41f407f81563522010c30f0a8a102c1c9840e802f005c0a780d6802f035c4f88231086a246446e802103821d8c4dc8017126e01fc4e4401791fe035c52c89310fd62964498801711fd070645988ff1232035c440804312621fac0e0402181ae084401085cf030a2322157c0a901050a2641987f712990a1e2f4858084630f5c510420996d2243a0f5c5e70b0107664278251107d071e011858700123624333419f873612cc27541438a1e0804370413d827a23720a0c39b0bae1fd209ec93504be220208bc2970af1043604d863a81d30f142178d27081e04342ae40dd813633041188233079e003206dc2af1905035e46e888104b6226a03ec07d0ba6035c14f80db0c76026c19340db80fa174c14f83f901af14f41fd864e81ab26843a587630f6e199c1da40cd8d72265201bc723154100d643d88c3048a235a005c0350cfa002c5d88037118608fc43d403781ae39c401a887b0cfa002c5d880910cca174c70e849313e2312c20a8dab019a19ba005c07d006e00d400588c310f603a419f8d110492225201bc035124a19f4740850b0016035c738820f10f606b43368e83083e0b6c01b80cd13e2036c219807907760a1c31b40378cfa3a0406b8e71006a))) (q (ReplayFast.packedGroup 6 0x244638175117e22f4435841b0fb2385c44e866d060e22dc047846b0eaa004451e84d71aa236e423140cb89be00243d188b8817722d400488b910d6096c3d18884811726fc4b081b709521704578808b0af2378c4b3408b89520d14045800d021e2a8a045c5f51aaa186c2a881f4810716ac2f4831a80d310c4184855114d60d343f680a9081d014e19a84750895002e3d487690f3e2674079400980d2020c336866507ae002447a8e35002e014c219808b0206276426283cd13e2102c7428363061e002c19f80bb01961edc3e28db512ae09cc34b80a919de03b400740cb8916020c33683d70ee239d409d8c308177122c46980cb1239022e004843300a603343db874b011621dc4f888d304b62242045c477077601a43368665001223d471a808b1196235c05d8ad0811719b44f8808b03a221ba045c477077601a416d808b07ba107c43d40cd88ee01a400480530cca23d471a8d7e81170b6c23b83bb00d2199400488f51c6a005c568859b199e107c66d89c70f9e1edc3dc87b113e21dc43a58ab5133a219c1f1883105420a8c1ea8a77073e0ddc1c9839b0656022c1ff40bb90da107c4654083975e19b401e832700a6057a034c9870011014e00485490ce21524332800911ea216200ac6fd181900260048023020619541dd866507ae005423f80d30aae08c407a848b01ee0cc401e80bb061e300406a805307be27c4663833f010a0c1c20080690105014e1eb833108fe199406a805307ba25bc6f740bb8012045c06985ed01ee08c407a848b019a008c0818655002a11fc1eb866501aa014c53280bb03ba1edc3b882450b6a21ba08bc0d30aae14f207bc55713a610d418484e308161a4439140f581a6155c07a830909c6081a07ac0d30012155c01e8c01030e033419340d3819a1c2a068c5570a9201f453289f50a92122c05740cd8012281c063c2a7175d02c618e83110fda08bc209405388fe235c46980df119500260048053175d0026153800880a7010c00480530cca0cec066808d00120f5c332866d018e0cec00a80171c6a11fc1b1807d01622994092848b0f721eec1078599156a1da417087e110de239c1e58282819b00241eb86650cda031c029833b002a005c71a847f096a040c1b180b114ca1edc066874b0c520342066c48b00fa002400a801708fe0f5c08b8e62816302c406640d193ee0f5c19d836300fa12ec25c84b5040a11fc1ee83df059a02146778273162a1ec44ce871501a21a1c14b89ad18f633040558a2d05ae02a2068c62b0d0209ac13680d100de030c37d86f7009a063c0c588e718ee0caa029c053175d033633280cc80a70904004c015002e19941eb8e3508fe19b402980d30206002407a8641116e03dc107807d05720e3a07bc0f5002e190431483d7002a11fc021889d18aa1edc3a5835c81eb03d4021832681eb0f5c3368053002a034c08180090a92005c23f866500fa03d45438e91038e398c3dc82a5156a22dc4618b55118103d61eb866d00a600540698103001201f4198801708fe0b3407a8a4d0f6e1ec43a5899d07ca255c6b8886a81eb005400b80f7097212c41eb866d00a6034c081800900fa15243328eab066238d4149895101ea0c84179802506220d4c2328e15001a070c09787a512ae1f6445b88c105720edc5aa412f897612e41c9847f0f8a1f0c3a589b913ee2b4c33584850aba06ac36e40f787ae19b4029801501a6040c004807d0a920cc400b866508fe326454c87c50f8609cc13f874b13722adc569829300ee3a4410f82cd191d034e029866d002a19941eb8e3508fe0eec069854906622832069c0150cda014c0698017096a0eec33283d71c6a11fc2a482090d0a174c4db853f174604bc07b8587150e0b3419883dc81ef005c25a86651c6a07343428689077611fc58584970f6e1ec43dd837d0dfa1da422680f707361bc42e98017096a0eec3ec88b7082e29f414f83dd1186121c03682cf008615cc1e781fd113908260298549002a005c25a83bb0cda11fc1eb8641116e105c1ee82cd0a56161c58587bb0ed229f4461804306b9034e00b84b5077614543328e3508fe1d1c4d0874b0dfa1d8c3db844b15a619ac13186410fb222dc53e88c301a6010c2b68e0a83bb22dc57288be824b01f454b8a6480a719b433281dd024a22fc46982430476224402988a883bb199445b88cb048608ec44480531141049600a847f002e19b409281dd0f761da43d887150f6e1d2c22a82090cca38d406f841714ea0b6c5c98afd16320f741f28635077e096413d826d04d603440e580c30df20e6a12cc8b511ae010c18641258412005c3328e3508fe12d4500825915ca1d2c3db812484b322dc42688ca824b005c3328e3508fe09d456a8259024a230a12cc4b507761904155884d090e232c3a38ae4841311fc3e189b903b90496021812483bb199471a866b1bce010c6bf4125913a291445a40a7826a1fea00ac66d0029002600483f11b9e2a1a00ace530cca07740538549122604940818023002907760ee802302060494600891283bb0f5c0ee890f11a2199400b804300a6244c4478125184a040c1b18910824b082448c83d710ea031c0928259111d0826332867d0c0e1ae447183d7018e0eec32b847715a2082212cc25b11a1049601189010776195c1eb8b1311c62b444878607024a24544688561050a) (q (ReplayFast.packedGroup 6 0x2b92103cd23029d07fe2b3807c83fb35a444f825f10d107de23480ec81bf11fc06f40098012165a01dc009007504f6004813c83eb00243e641eb80121d4a06bc00901ad079e0048bd880f7002403d41e3801210a2056c009015903f600480fc83bb00242e841d9801225fa0ebc009103107460048dac839f00246ef41cb801224e20e1c00917b906ce00488088357002451c41858012225a0bac009122905ce00487f682e3002446c415d80121aea0a7c009124d04d600488c4824b0024496410380121ada074c0091265034e00488ea81a3002447d40c9801222ba063c00910f9025e004891e811f00242b4406f8012245447d806f082e2dcc475406f801201f400386b7122a24cc47d808f018e062c25a80ed079a12ec25c84b108fe1fdc06487b70f621d2c38a83b3053a09ec06880d3016a1bbc23484fd08c6025c1a1833f02ba049c02580cf00de0e6c0e181cb001a09ac3e680d58156282a037c6f908f6030c03783de81a700241e6826d152a1f3204bc3cd08d213f42318343067e05740258097062e02a405340d180122ebc3978d808193002448a8933108223ea063c009000e062c25a80ed079a12c423f862b0d022dcc47580c70e8e1d2c38a87b70601031e004862914ea0f7448f82cd0a8e2f8a047c00911f611fc04785e716e623ac13d866b0f6e1eec3a5876914ea13ac48f83970b52073c0f5408f801223ec23f80071852062a041c20d009e02ec1b683f4804700242134007818e20142f485810046001c5d081d7026a01246758b710aa605cc038c4f70fda318434f40078012031c4028083000e01c4047802301da286c61e86d90592034448a8933123e2cbc475889713921edc3a58ae5049e23ec06488ae81a3008c07680d101a61e844dc80d51bce26645a7888e81ab008c19f801f0249034e00488090c89034601180ed122e2484476889908461e844d085bd049e22c4064c33f003d031e01185af10aa185c39e8381182501c6004808300e22362057c2db156101c6047807d04ae001c01188d111a6236c17180c7015e1e843cf80c9119a26840a18419156203541ef81d90a2e0b541408070815f001c01188d105c6236c07680c70f4226e44a280af1331031e00388d108462dcc46540af91b60a04011800711a20b8c04788d30fba01f412b85e901da1e843cf89b91616161c2d288050b020ccc057822703fe031c1dc863b13f60cfc14f830f16f2154c1258172818f1c7c0a184510e4e143425940af97fe007a053c009049a361a047c5e9014e1a7c6cc808f18be2e02053c5e9011e13dc0eb8cdc811f16a4143407d80fa0c12043c0090e42034c584407d804638d203cc65b08a500ce00487f7124e030405e818680430fb433c400980120c9c00480c6802f12cc0464011804603b2004c0090042029c2ab85d314b201f45f481b300f200cc04386a10012008405385d314b201f45f481b300f2155c01980870c8e004407681710662005c32e84b51a2611b41dd81d10eca1d8c3b0874b0e3e26741ef844b0de20214199808f1ba613942c240a78ba6296403e8a57053e14fc188833f160a029c41c4021801200840ba854900ee2a0c0818951107102361ab846f089d01e61e2842f0cda27ec54a80e9094e0c3c027402180122964010887b11ae06ac019c00914b208aa008c3630021008601080090c8619b4046801101da02bc01980790316281c385407982e219f403c4033802203b452c8171029e1a847378017053a12d418a87bf006502be004808d002203b452c866d004205c4198814f13820c1c0c286a1011e39bc00b8957096a1f243b481dd03a2046c2368870811b002452c866d007a00840b88331011a155c1838185046228f431d808f002e07dc19f895702c20c3c1bd87c50f921c443b48d8519a2028c20989a9096203b423681d0811b0024336802102e20cc41b180ed010e1a8400b84b51a2611b40e88761133a289443688cb05d6234a043c36301da05c442a80798712344a010c0090f4610bc1e2866d00f2008454a863b094e14e403b4079801226cc35080170cba1e8c52c866d078a05c400880ed096a00cc3c4899d152a17fa019c0af00660e8c30787e50b12372a021c5770aaa15d2004c087140e19b402181e30aae053c04384c90012195c0b8808d0d7219344d9807911f20d8c0684087810e078e264800903c626d46c241e38086053c3258a070d71077627784ed08da0ca2081c54907a60fb431d8103067e0864174852e80430f14217802107f105c60a788d103ba223c12d817083bb05c40a788d103570a9c122808e82e321d40a7c14f02e2137c0048d1281d310bc1e281ab07ea0bd416180e883a313ac27683a31275071e466846d11a106ae2178668811b0234264418b802e24d20c3c339066a0e720afc5d903cd040e1fb82d305e214a43a040ed820603b4484412f867e08544a341258a6a272208bc04d0eb5043e6b0840a81ef0ebc21881e281eb02ac20940f3841a0b9405d40ed919e097c43940d5883211fc7538a9c81a7134c35e40058d46062427b800512ce15e2066c1830612032e3f68412817708342d04099867e0262041c6a30105023e385808f0176231a047c08f119208c407b8c0100fa230c45b88c1019622f43d181751172389445f408f811e230c52c88c70012159445c408f916a032c2ab89b51172) (ReplayFast.packedGroup 6 0x4c68e815116f614b418b854b01d200940ae8674812700040a7801501a202e406480c30b0e025c0498205067e03840288587040a0cfc0708125026a0a9433e81cf0c7206140ba8c530f8a1f1c3e48711156a1da406284b1061e01dc209854b0146034c66883a302ee183a070c54706e214aa062c17514fa01dc2a580d2818719f404b81750b0e11ac23f80e90e8219ec33a812f02ba2dec0a888388173024c08c40b782d61daa049c1710b0e000404b81050117022c064409181da0322010c54d1c810056063801501d2000404b867d0b0e024406483ed004205746088547147614ac0b682e9033500860108a3b05e2086c39940158002025c33e85870cca0c5c0818015018d02461288170802b02441168105002902460b882510191023612d8170802b2dec6088547002900fe15683dc802f161c5bd401582b20312004c3dd059a2a92002c0150e8d000628a8009029e00140c58659061a07642ca85930a1605d40b980e1016e12c425a84bb097209940648109011a1d2c38680b901260e6c0c780010dca02440e740018a160efc1de8001007e0e1c39f86fb14a6030c00b877e80030ef41df850b04fa2ecc135813f0e3600043be873f14a5024e3868437067a024c5d9813f08f502e638686590a16178433f86e50a220efc144408d819209640a7865902e61c643bd808d04d60aac13e85ac811b032412c814f02e6063c0c8839b067a09f40e180b501720b5c0fb80d7054e0af46d0808c855709c42bd80b5066607da144c1730736035c19e813f176509960c58175096a093610080a6848b0c3c29e85531001080610280ea816f053c2c985950a2a076418680050012038405b80a50192069c0e5cc8313c6154c0b583db01560bbc5178b790151069e19d8170830f0eec236854f150104660768184812314541eb80c7004602441f0825503ba35940c24109853a05c2049c0930e961c341f18519176502de0c581cf026a19642ca85930a16161c05b8191054a05d437881710f861f2438b876904d609cc33d846b1502031a05bc135054a04242ef85e10ade0d940b983bf077a10ec1da832b016e05c413c824482130f5c32c817502e60e84347843b0f920cac3b4817100461202076c255018d03860a781f90316142c0ba817302e20384075c2590c7503863158635096a29e4236831d0f85005e3798270801314540ec80d1000a0c342c38017055619ec1268515001203ac07680e107de042416b8cb308262e6c187859c82130e2c15184cb001a0ff45e780a681db0b846fb80ec81c32dd456d82f705ad00260c58171055619ec139824d029e0fdc1f9811905c203b408480e10996320400481cf07fa031c263805b84b60612004c24d053a002402d813482332dd41b08bf51c1e0b5c3a0832501c22b8a004c2ab049a03b400480b515fe0afa00bc01701a1045608c81150511023606481cb172201040c2401782ea00140c584b502e2053c32c85950b2605cc14e80170f86017418a86290c56177c2f0856f0ada0ca403cc26b04e2069c1904017800a062c0b8829d02ea05cc0a785930b2a005c38f8717096a19642ef85e10ade15b41988473067a0e6c05f80790c6a09c200bc7790e3e00140c58171053a05d425a814f0cb216542c985890a1605cc18a87cb0daa061c2bd8017031e0644239808d06f2099438480c70236096c71541878a2a1c7c38b8005031605c414e8175096a053c32c830d0b2a05cc2b8833517ae0d0c2218271040608040c3434382ea062c25a8171053a0c543e487690812031c0d98a7e8677061412d80c6866b18d42248270802f15ec22581910782005a198c6590bbe17842b6844f017e02f4144432f849e0322194c71d0dda2f5c03c833d064302fc1cd42b1819202960b8808b84a2031a002c515061a07642c386a3000a03443eb808b0e49001628a81d9061a1a8c0ba8005082e1f9c06985ed0d3602944f08a1a800b14540a781d9061a17b4351800509621a62002c6a302ea161c002869b0d320294008846d0d461f9c27b89e11aaa286c1cb80d309d61d2453a400582ea004423683bb0d4616542c9850b02e6161c002869b014a0ac418e8d550ec62d4218ec65f0e3e0c7419c844a863b1c7c3938c0d040212ca18dc8d70b4e2352058c5790c02157c058430d829e04942c48096855b1d245404071861a0814038821313d215e2038c31b0d260ab42bc8311063a01c218dc30d040a084e2af8c1d04250c5e0a7858b024901c60388544861b07f4064430b89ee02ac054840b06160032183c551040a1172182c16f08b90b16218823f058a0032180c2571425018e212806280a7197c029422782d2089a17ac43d09590bce21e84aa85d710f41a842e5887a0d3a171c43d069503b623380ec85c3117c07642d788c603b20edc1db01d90b4e22b80ec859f126c07642c988b603b215cc45901d90aae24a80ec854f126407642a389b603b2150c4c501d90a4e24880ec850f123c0764285891a03b2140c34701d909fe1a480ec84c70d0c0764259879a03b2126c3c701d9010e32f8042849719642ad406b80b201aa122c1d1166109061c683b084770b0c1f542319b52062a117c1d1105102be20e80ae80a70eec029422b8cb60a8a113cc4b065d007600e85208433006c2844039847e00e2105c1d115f9035610580d481b7156406d420988da)))) (q (q (ReplayFast.packedGroup 6 0x3743b3879f133a00641158259026609fc026c10d014d00662ee85db009a1bfc1c9825709ce097412f825301de006407140ef89ce130453c40198776343c20e82db01de1f443d087ab01b200643b786d50a6e047c26c80a3057503e61dd82dd16b502f612f88708173085c05c406787fe02f201ac25f10f5009e01382068067094c45940278066062c0138231016e352a019c027006a06b42ea80670c4e095c0e88171002e02dc14e818514ee1e2c3c487170ef226742ba8577144a093c0c681910192081407584bf067200ca033c027006a175406e80f902e22aac14e87c50f8e1c4455a801714ee061403380b78a9a312c11081e1016d019e0fa813500ce055c1934119866604ca033c54d00ce2e8c0ef40f981ba046407c86d28233175406e8119119a343c3cf899d18a6082c097c40d1a6504662ea8119187e343a08ccaf901f31f144e78766806b06b406e8125041e24c446b88e911f2046420e803503261a1a01ac8e90ba6049406e88f9083a235c322879f133a00d462580f184ba2562013c1ad01ba009c0788171002e034c0c580d103ba025c14e805110221db43ba899d0eee1d3c6298a2517f60ccc0f18a75087e04ca078c2570ece1e843b78e890f3e26743d0876f0da617546298df914a22be2013c1ad01ba0494107893111ae1fcc47488f902322474687841d06020b6c28587a10f3e147c3b78717133a04ec0978a5b155616542b785e1004e0eec12580d90655009e55584b1035a139c1438259004e0b5c07880f91b3e37741378271176209cc0fc822282670a84143825905c104be4a488f881c303842af80b101361a7c1878d630825045e08b84c281bb037415880dd03f9048e2c182e282330a74498411594f22e24342410986ce0902079c0f30095033e1028149019d03b625a830081c721bc12f88ca81bb0f1454a80a6819f058c603823502fa042c0e982b6813b0c2421885f10aa20ebc4d28d3880870e1c3ac4033829e005c2bb818f0aea05cc0218337006609e45fb80d6809f0274082854d155a0bc4174804b009e05940c040cb88ee1372062c27f0afd02f62ee827680ab17e402a40b98afe098c02540a38a36148c28781a9043102862668311102a102c0b287ec8127180c0b4409186d60282033c3110722075427181610372104a02ac2810afd00be2168bed06122a84017832d06d20e140914031849e0612002c479017a00141ee4017802e0c3404980310622015202cc979019500c6049803100b20c3c06e40419982010202cc093002e0c3402acc6b034d010672a82328063005c0008093062e03a4018830d1cf605c4625833a806315e469240218d5610440c485790791005e01881d90a8e005c0108e3d02aa0242010c5870062076400080930a8e005c02c804100aa00840338639014614ec41a84d107f6140a051c587006207642a382df0a81019e2c38093006207642a38017154a019c6358541152a1012033c2c3021901562c38001012600c40ec8547002e01641d6804b0242010430a83af00422a9405584d1058e104c11d85048083151c02c80550082019c30d861d075e0eb427f8aa5058e140202cc4cb008213a400683a909aa187200bc031002e0762022c55302fd00c62c3802118d20002010c0010b0e00841d480310d62127c143895b094612942f7861f03e606dc0da818500b208fc1ca82eb018e2e6412a8225019100c600080210752024c2c381d900b217bc2a38c4b0c3a10e403340218002008427984f50b0e08fc268803112b607c4265861e8063024c06181d88043031404980010b0e00840ec828709460b9406882870776256c358846b00d2034c07e82fb004a026c0228031018e078c00684cb07ba07c43a6861f0c361ce41cb855316fa0612022c7ed0cee05bc0dd8df0806302ac03480d301a211ac280841303c6031c27c82fd07ba1d3439c8bd3030a07cc50c402580260c3c3f682ca8043031404980010b0e00c44ad854700d22a940108a2b004900c604980c3012602ac07880c50002161c02280b901d201f42358171029e05cc07680cf0242038c1e18111052e02c40c5827b1392124c63f87b90f62189c315877d133a1c5418a826d0062028a076c547008a02e425782f4808b01240228a31018602ac280841309f613e42188547061e188c01281b50a6503160498001093e128424e81d9146210ac28080c38a8e158a05cc2850526012a049c3270002024c0ec85c30619028e25e839280e305d454081708063197c2238af4802b112c5f284ec8003000404b80150316161c03880310a8e2dec2be85ed0a5635ec05c8383014502e621c861d02f61012018c0710002025c00a818b0022053c2c38317024a03a42c7858d017200c4061853101c2026c099859102b601140dd867b05e608a40588c1d05c9030e0188185024a05d40a780c30a96149c06983a3018a026c070c0b104250316166801102ea16cc0688023077611b41ee874d13422ad43b1801102e607940cf84f1022a05c2061c031002214b4062809b02660ba417380c302b50316008863b060a056c106804901870114179828e806315345458c4b02d631ac2958601058607bc2bc809b006208e205cc071064d0246048818481470c7c5194071802a062c10880710002025c049c1710b0e041440040158002025c2c3867d002a02e406480931072) (q (ReplayFast.packedGroup 6 0x95c0018607000a03743d0879f0f52268438f899d0ed2073402488cd11a2235446981c700a6106410484eb00160e9a021c043040207f2021c031000a234406e88cd0832003c322814b0f3e26741174031808600c45448049801e11f2021c0dd017900c60028042801f003c25a805e801f09340fe400380fe00140b8800f02ba0124001862501921534018404980fe0ac4024807f01ba03440028175001e057409e8b3d00ca11ac25a8081000a01fc0ba813d02ba003c03284b5144a05c2024c07f0562003c03f8005027a0374068817502e2057459e806508d612d402480818f921da403880c6809301942e9884d026a2a543f6816f14da012429f840713c6023a03fc00f000a057403f800319be189203fc005027a037402f807f119a10640408a37001e057403281fc810307f403f88d7000a04f42ed805f01ba23344698a890f3e26743d0871f08321f7412b800f02ba2cf40ff806508d612d41dd89af181a112c55883e70286030416083ce80ff017c00280dd00fe1f144e78abf15120974123888b1aca22e203fc05f04ae07f4007800502ba04f402e8065967a0b3c1538a3b13b9017e00288d10087097c43a401d80862342007c13d001e014400e805f0f8e2ad400b812502e229dc0c280b7014d0076002813d001e053c028801701ba04940b881e7012e017c3e287c30f8e1f243b88ab50ed239240c286590ef215d4199857701a205d471280d3102214740f4815f0c120b3416a812906e600940c1806d0046035c00e84bb0901017e007814f000a05d409e805102e2015c51284b5018e094410080c880af073c0eb8ac8804f233420c88d0801f095c00280dd001e009c46688d1028e001409e8b8911a206b41058685016e12d41008bae8087091c45e400f81ba001409e800f004e06b412b87dd11a22e2446a88d711a610640a086450f421e7c3bc899d12ee2c645fe8ac904ce06441cd847b1729009e06e80050046064c01a813d04ae31c4103400f84ae39c457c82910f89001600780a5001e00142e180c8801f07f42e18005801e001402184310a960d3404d80268087003c00280570b6210c45e4854b061206f42fc8e2d069a010c17682e31c19015e00780050862152c18482f903be1fb402b8c230681009e2a5830914d620e2007c005001e009c053404384b20a842054027804e010c2fd823e80930c242a24043804e01fc3284027861229b45e787ed047e254a00cc217017201243a0400f800a03740078171029e062c0928051012e079c00c80c9049e06140138d6503a1009e14e8a5503f6046200cc0dd000a003c0c5817103ce025c02880d1024a053c00b81ad0626139c1088027031605c414e8051024a053c00b81d10032061460f8355096209644a9401999060064019c3db1cf5009e14e8aab14aa017c3e287c30f8e1dc43bc8ab514b6009c28e400f801e353a00cc3090031003e00781fc8033269411f8028801f003c009c0e311a5003e0d6831309ce003c4668b8911aa235c18d80130f8a1f0c3e387710ef22ad452d8a690b8a25dc304860b06e6063c0c683a502f207b2009c2570416314c10282971a6608cc65380ab0589003e12b81ad0626139c05e80350032003c3cf899d0025006610885d50b1200643e287c30f8e1dc43bc8ab514b629a412e85c5004f25dc30481e906e604a409640198baa319a009c115096200a4078400f91ee10843224005804e003c06e800502e238442a68185065e38442a681850b62000c00c8dcf00662f1c27d8012806738642bf85f9001a0a2c121867301aa04d200cc5b1178a34741f480ee801f00140b8800f0115004e00c86770cf6256c25184f5003618ec3f680131c0e0664091401b8c72043a007c00501ba006c0538a950fda031c019828d001e168c046818480671fb433d895b094a05341bf401b804e16e410b85b712b6029c54a82050fda006c0b7808f102a150429f809108060fec17f81210a05006e31d87ed0292019200cc28704b204cc150801b13f60b5c13f81db042d0016013801901ba001446e825d11361534708401b850e04cc13187408033001406e8107124623fc4778d0f0f4e1ce420e88dd004e091c464804307761f44042803311de081431d87ed02de168c047889b11022f542a04005804e00644658005003604bc22a401b8b62037446688cb1a1e1e7c4ce865d021a25c2002c0dd119a235c687879f133a1e9c55a87a113421dbc20e87dd04ae139c33288d305b6006c040845517fa0aa40028685008603e41dd84bd01b20e4c05183d0800b0aa412b88d701ba2334687879f133a2ff414b866509ce006c16d87a113421dbc20e87dd0bb61a0c1c9804301f20eec00283d1028a0f5444f8c83110d028e29b860b034a2e32040c66509ce037446688d700360b6c687879f133a1e8438b89a10ede10743ee825712e2272c34485dd014e010c07c83bb097e02bc06c839308820cac29b814507aa291c5c680a30c66068c134401b9a1e1e844d0876f083a196c00d4019853a0062021c2a1050e096409982d7152218ec13f80808033095c01380dd0032010c2d8810d8ba615fc2c08dcf178a06bc09880ef92b62f1c41c8aa7042a056a00cc01904ae0374021cc3f0ecd006e1ad862f0c5a0b6c5f98a4718ca0364244859f0036010a00cc035004e037405e801901c7097c43b401984ae) (ReplayFast.packedGroup 6 0x1c01f80d102ea022c4f68208801b001c04a8551003a00e406e80690612031c0278a6b001a1fb425881eb145602a202dc00702e20194397833a8073029c00380c7002205c401c805a808f00fc13d829b017e011a047c03f199231ca040c00702e500fe003803e8037006c04040838106020203dc0bb010101d619f808080db2544040404f80f60202022c105010100d603a80808063278c040402799060202011caad010100761028080802b0894040401382ae0202003cd33014e1b5c04080150026001c06e80350b3601ec01140158062097c0134007811e001c00e8015013a01b2011c08f00223a9c0274015804600540f1401d8102023c003848b0026081c28580a7040a0074022409d8102023c05380db1a6500760538d33013a00740d9409d882a029c699808f01020f1410284e10af2301c653830b04650116040804518f2285a047cd330102029c64189e307b60bbc01e8081014e320c4f183db05de05ac69840458c8a26ec62e40398396020200ec081078a0814215850101ce023c10e801d03e601140b18167007101b604e8adc807b02040b589e316f200f406780a880bf0c2412c82a301e9013e0368c44809702040828aad00be0dbc174803d00960cfc02781bf043d027e0568080813b122c3b789b918ba2bb413d88cb11a602cc4664099810215642fb8a4f15760c0c04c409b8ab20c240c187ed07550256040816b060d00a62a88029013a08fa01ac03511ad00ee040842b13560f1405583ef01ce042401d4015899e1aac00a406d98e601b2048ca950101023e0408153029233dc079408d8212140a045cb0b188a11dc479408781fe308a040c1fd056101fe0c883b4802b0ebc07b801502023452014c3af08620c240148d38802b13442188506801b003400a4079801a032a037c00d00f10006000806e80fb00040434077801a111201dc001007501c600680de80db000435240658002076202fc0011c7d01760068d0480ab00040d84053801a271a024c00d15a1011e006826c80870004081403f800203a2018c00111b5009e000887e804b00344bb401d80020a5200cc00d0aed003e2678aa0801b000403e400b8016156418482a30eb9002e12c8183019a047460c897304fe07da001c55913c900060008003064e002609b80e0800b072429240038002281c053400181ba00140048001001605c406880c9031605d425a83bb08da0122000c0030002001406e800b02ea03440068417007d00360078205000600042d580190c76151c16f800c80330024005818b0cb60094007400b801e0004001800b0e5e352a005c2570012000c000856b0c0e001406e8031119a23440e38027151212d41dd865b00161e7a007c3270006000400785470381003e0e78009000600042d5800501ba198c007817102ea062c0688097026a12d4236805d07760d9400e87c2801f11540e7800f11fe246449183bb08da02bc5b988ee801f00640078247004d00663318db7003203b446840198776198c12388bd096a11b402e87c30bce1c7c00c401d8e3e06ac00ccbcb0895002e0058486801b179c66e40098002000c006800900320074064403f96e6034a00ecb910e5e061200cc00300020064004c009000600042d580050bce2dcc2c0857f06be2ebc2a98af3157618740f9819c803316ac2f38a950afe0ae43a08047003100360018001001a16ac2f3872f0afe2ebc1318a9505721d02007c8b9083222f2006c1fd0013000c00085ab000a179c02a8c3b018a1604131833f14761d0416782d3059202e40cc81af032e0acc111800d064603940884001800a03740118009000a03740078171000600040c580d1077605d423684b5029e19640b985bb154a0b341ee829d0e8e267438a86fd00ba0c5402983190c5617842ef8078801f000c0008043064e003c0004009800a0374011803f000600042dd800501ba007447f8009123100760d6803f000600042dd800501ba017c00e800988da19141dd8008803b1914002891111a200fc06e8001003a06b402f83bb04ae000c2dd87a10f3e26844ce8aab0456151c55285d309260b344f5853f053e1bd412983dd07c2223c0b7806d08f2098404a405f91e6233425a829d0601007600280dd004600fc00180010b76001406e801d1b5100263d089a10011007622a8db7154a0b3400e83bb135e11b453d404384b203ac061809b054602ac4de403f800207f4007c0030b76151c082807701d5000600280dd00460014007817501ba0344000846d0776062c25a814f0cb2079c0b8804300be00960028175031612d400180dd040a031c00ac17501a211b41dd81710236061c038803f002a02143b182cd01fa0ccc38f80250aa20c246068a6b016a1fb4157405f8192012665480c680870eec0c584b506ca04d2000c00f02e2022c00780dd01a2010c314809703ce053c0028001031605c4100804914f21f143e487710ed2031c03883d91021012609a818b02e2000c02487c300ae174c12181850aa60a7c19f80ea80931de4002818b09620ee406e865902e2000c0f580eb18320cfc0fb82450666027a021c00f0316010c0e882010561010e007814f03ce010c12c818b0cb205c453c87c50dca07e431d4043801e0ac4007800504c9003e00788dd0006352c12388491191003e00280dd001e00c44668a8911a1003e021865b001e))) (q (q (ReplayFast.packedGroup 5 0x20400585d3004e034404b84771a6a1edc3b88a5101a600bc09a80290c56079c02982d514b61ec438a85d90bae05c40238c0905320e64060807f00dd00be00a8309003a3594058855f14da00d402c4029802200fc0058003000e0014006802701a211dc69a87b70ee2025c61681e700f204ac02982d514a2034c3dd87690bb2175c01f8015000e0044068847703ea080c01580d702ea031c02784b712c9009e0038171004e006e0068003001600440408005007e001c00a80d303ce025c1e2802902ea10ac267801b0816150c047830f0f6e0b3416c82d101061dc41f78127185a33dc09d81a10966302409a8501183605bc0ca81388053002c008803f001a001c58884710f761da411b80c6804f174c007c003002a001c006803f0022079c04b8027001e0b340ba847100a5009e00a8001001e00dc01740118022005200fc67d002b00040018005007e001c00a81cf031601446658170802b000c0068005007e001c000818b00a2005436b818513e605c200ac03f0016003400380010006025c0c5805102e2150c3dc8ab51c9206140138d65006600f2005c003040d0016001803f0002001c18b4003800e069c000800b0bee000c2a68093044e2aec359807c800700fc00680070002025c00585f7002200a400280d1077611dc62287b70ee21d2c00180d301fa01c40248b8d07c605d420a813b010a028426780151a6e0152001c00b0bee000a002c00b000a133c00f842b00350016003803f001a002c04c80d3012e004433e80290ad605d413a83a3047a11c43dc87bb018e06cc55a876909e2297c0cf81130009002e01f800700621b5c0b881cf026a004c2a6818b0052002c01c8851199605d42e9853d01362e8a01cc03100460ba41e2804c8063001c0058097031600a40188135039e07d40b8803f001a02046658c09198a02fc060806700ed00c66b280308017029c00580318062009c08587910079002e6b2800a8053003401f80070b0e166c0228096802f001c01f800d012e034407e847700a5003600080070249000605380dd001a151c000806d0fda0242000c029000200342f680dd0a8e1c3c14f806d00ea20e2000c03f000e05c406e8001002e03440ba847f188a1ec44ce814f001a151c0c5803900da1fb402185d30122015a021c00d0a8e010c06e803900d6283c5198cdd1af61884030817b174500e601f8007001a151c06e81710002005c068817508fe31143d8899d0f761da4507818b029e0c245d58e6d0ba6015c02f80c7096a2a02006c00d014d008612480c6801b00fc00380dd012e00e402d800d01a6019407e80d108ee00840c58ad30f6e1d2c0278bee80cb) (ReplayFast.packedGroup 3 0x18c0ba84610081006e01f8011000e00540008017001e11ac23b847101a205d41e2842b099e26ac01d82b507de01ec043808c802f001c00880150016003401f800f045a034423b83bb0a9600b45e48309013e180c2a08acf059a008c383852e801f001c008800303ce003c00b801b02e1003e001803f00220034002800b003e00540408007012e003c06884771a6a1edc3b88c2d004e1ee455a8b27034a1df401281c503ce014c16a805d06b21ef43d883bb0626120c1ba8191005205d41d281170e8603ec01581f500e500a6005803f0102003400884b70505003e00a8aa90c06003a013c003001a001c002803f0022)) (q (ReplayFast.packedGroup 2 0x2ad43be800101ba0344001817103d202240634003801600142898191003100060038017001e174c0008003026a05c412181850a9a004c14f897a8007002400a4001800600040038017001e012c0c2801d004204d200ec0010006002c008800d007e001c00a8017001e012c0c285d90bae034c00e80b1018e) (ReplayFast.packedGroup 0 0x1a002c01f80110102001c00d801701a62a7c3db87b90e96))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2476951 : (runProg 6 (evenMask 217) (s2476951,get4 s2476951 0) p2476951).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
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
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h28 h29 h52 h58 h64 h76 h96 h107 h113 h115 h122 h125
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u92 := (R u28 Z1375 28)
  have u93 := (R u29 Z1428 29)
  have u43 := (R u107 Z2170 107)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u115 (R u107 Z3039 107) 115) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2476951 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3942,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u57 (R u29 Z1234 29) 57),(R u107 Z2205 107),(R u115 Z2849 115)⟩,⟨⟨(R u65 Z411 65),(R Z4031 u76 76),(R u65 Z411 65),(R u65 Z411 65)⟩,(R u29 Z1490 29),Z2342,Z3230⟩,⟨⟨(R u71 Z720 71),Z4132,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u107 Z1774 107),Z2482,Z3491⟩,⟨Z1000,(R u71 Z1988 71),(R (R Z2748 u113 113) u125 125),Z3817⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3962,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R (R Z1319 u92 92) u122 122),Z2239,Z2910⟩,⟨⟨(R Z469 u76 76),Z4051,(R Z469 u76 76),(R Z469 u76 76)⟩,Z1543,Z2368,Z3291⟩,⟨⟨Z769,Z4151,Z769,Z769⟩,Z1827,(R Z2566 u58 58),Z3613⟩,⟨Z1057,Z2025,Z2767,Z3859⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z3980 u76 76),(R u70 Z274 70),(R u70 Z274 70)⟩,(R u28 Z1379 28),Z2280,(R u57 Z3012 57)⟩,⟨⟨(R u29 Z599 29),Z4072,(R u29 Z599 29),(R u29 Z599 29)⟩,(R u1 Z1647 1),(R Z2404 u43 43),Z3318⟩,⟨Z858,Z1883,(R (R u115 (R Z2644 u113 113) 115) u123 123),Z3689⟩,⟨Z1105,(R u57 Z2081 57),Z2793,Z3881⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4009,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u28 Z1395 28),Z2324,(R u57 (R u29 Z3123 29) 57)⟩,⟨⟨(R u70 Z667 70),Z4104,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1721,(R u107 Z2425 107),Z3376⟩,⟨Z898,(R u70 Z1938 70),Z2688,Z3758⟩,⟨(R u71 Z1156 71),(R Z2141 u58 58),Z2821,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3946,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u121 Z1252 121),(R u107 Z2214 107),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z425,Z4036,Z425,Z425⟩,Z1497,Z2353,(R Z3234 u64 64)⟩,⟨⟨(R u71 Z727 71),Z4137,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u115 (R u107 Z1780 107) 115),Z2487,Z3550⟩,⟨Z1004,(R u71 Z1997 71),Z2754,Z3826⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3966,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1348,Z2243,(R u57 Z2921 57)⟩,⟨⟨(R u107 Z516 107),Z4056,(R u107 Z516 107),(R u107 Z516 107)⟩,(R u29 Z1550 29),Z2374,Z3296⟩,⟨⟨(R u1 Z798 1),Z4160,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1839,Z2586,Z3632⟩,⟨(R u6 Z1074 6),Z2045,Z2780,Z3863⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3984,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u28 Z1383 28),Z2294,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z613,Z4076,Z613,Z613⟩,(R u65 Z1679 65),Z2411,Z3325⟩,⟨Z873,Z1895,(R u115 Z2675 115),Z3708⟩,⟨(R u7 Z1120 7),(R u121 Z2098 121),Z2800,Z3885⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),(R Z4016 u76 76),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u29 Z1449 29),(R Z2328 u125 125),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u70 Z674 70),Z4109,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1727,Z2444,Z3384⟩,⟨(R u115 Z931 115),(R u70 Z1946 70),Z2699,Z3762⟩,⟨Z1178,Z2154,Z2834,Z3924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3950,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1269,(R (R u107 Z2221 107) u123 123),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z437,Z4041,Z437,Z437⟩,(R (R Z1529 u93 93) u96 96),Z2359,Z3245⟩,⟨⟨Z735,Z4142,Z735,Z735⟩,(R u115 (R u107 Z1789 107) 115),(R u57 Z2505 57),Z3575⟩,⟨(R u29 Z1022 29),(R u71 Z2003 71),Z2758,Z3830⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3972,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R Z1370 u92 92) u123 123),(R u107 Z2254 107),(R u57 Z2926 57)⟩,⟨⟨Z538,Z4061,Z538,Z538⟩,(R (R Z1581 u93 93) u96 96),Z2382,Z3304⟩,⟨⟨(R u65 Z824 65),Z4164,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1850,(R (R Z2592 u113 113) u122 122),Z3645⟩,⟨(R u70 Z1091 70),Z2059,Z2784,Z3873⟩⟩,⟨⟨⟨(R u71 Z309 71),(R Z3990 u96 96),(R u71 Z309 71),(R u71 Z309 71)⟩,(R u28 Z1387 28),Z2301,(R u57 Z3106 57)⟩,⟨⟨(R u6 Z638 6),(R Z4094 u96 96),(R u6 Z638 6),(R u6 Z638 6)⟩,Z1696,(R u107 Z2415 107),Z3335⟩,⟨Z880,(R Z1903 u69 69),(R u115 Z2679 115),Z3715⟩,⟨(R u71 Z1142 71),(R u121 (R u107 Z2106 107) 121),Z2805,(R Z3904 u76 76)⟩⟩,⟨⟨⟨(R u1 Z376 1),(R Z4021 u76 76),(R u1 Z376 1),(R u1 Z376 1)⟩,(R u29 Z1454 29),Z2332,Z3198⟩,⟨⟨Z686,Z4114,Z686,Z686⟩,Z1736,(R Z2461 u64 64),Z3390⟩,⟨(R u115 Z942 115),(R u70 Z1951 70),Z2710,Z3778⟩,⟨Z1193,Z2165,(R u115 Z2839 115),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3956,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1303,Z2235,Z2906⟩,⟨⟨Z454,Z4046,Z454,Z454⟩,(R u29 Z1535 29),Z2363,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z755,Z4146,Z755,Z755⟩,(R Z1823 u52 52),Z2560,Z3593⟩,⟨Z1037,Z2016,Z2762,Z3837⟩⟩,⟨⟨⟨Z162,Z3976,Z162,Z162⟩,(R Z1374 u123 123),Z2263,(R u121 Z2944 121)⟩,⟨⟨(R u29 Z586 29),Z4066,(R u29 Z586 29),(R u29 Z586 29)⟩,(R Z1586 u93 93),Z2390,(R Z3314 u96 96)⟩,⟨(R Z840 u113 113),Z1869,(R u115 Z2630 115),Z3656⟩,⟨(R u70 Z1099 70),Z2064,Z2788,Z3877⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4000,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u28 Z1391 28),Z2307,(R u57 Z3116 57)⟩,⟨⟨(R u6 Z651 6),(R Z4099 u96 96),(R u6 Z651 6),(R u6 Z651 6)⟩,Z1705,(R u107 Z2420 107),Z3353⟩,⟨Z889,(R u6 Z1918 6),(R u115 Z2683 115),Z3746⟩,⟨(R u71 Z1150 71),Z2122,Z2810,Z3909⟩⟩,⟨⟨⟨(R u65 Z402 65),(R Z4027 u76 76),(R u65 Z402 65),(R u65 Z402 65)⟩,(R u29 Z1484 29),Z2336,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u7 Z701 7),Z4119,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1744,Z2472,Z3443⟩,⟨(R u28 Z962 28),(R u7 Z1971 7),Z2725,Z3803⟩,⟨Z1216,(R u107 Z2197 107),(R u115 Z2844 115),Z3934⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z3943 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u57 (R u29 Z1235 29) 57),(R u107 Z2207 107),(R u115 Z2850 115)⟩,⟨⟨Z417,Z4032,Z417,Z417⟩,(R u29 Z1491 29),Z2343,Z3231⟩,⟨⟨(R u71 Z721 71),Z4133,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u115 Z1775 115),Z2483,Z3496⟩,⟨(R Z1001 u92 92),(R u71 Z1991 71),(R (R Z2751 u113 113) u125 125),Z3823⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3963,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R Z1320 u122 122),Z2240,Z2911⟩,⟨⟨Z474,Z4052,Z474,Z474⟩,Z1544,Z2369,Z3292⟩,⟨⟨(R (R Z786 u76 76) u96 96),Z4152,(R (R Z786 u76 76) u96 96),(R (R Z786 u76 76) u96 96)⟩,Z1828,(R (R Z2567 u52 52) u58 58),Z3617⟩,⟨(R u6 Z1063 6),Z2028,Z2768,Z3860⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3981,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u28 Z1380 28),Z2285,Z3052⟩,⟨⟨(R Z602 u5 5),Z4073,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u65 Z1670 65),(R Z2407 u43 43),Z3319⟩,⟨Z860,Z1886,(R (R u115 Z2645 115) u123 123),Z3690⟩,⟨Z1110,(R u57 Z2083 57),Z2794,Z3882⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z4010,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u29 Z1431 29),(R Z2325 u125 125),(R u57 (R u29 Z3124 29) 57)⟩,⟨⟨(R u70 Z668 70),Z4105,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1722,(R u107 Z2427 107),Z3378⟩,⟨Z926,(R u70 Z1940 70),Z2690,Z3759⟩,⟨Z1163,(R Z2142 u58 58),(R Z2829 u51 51),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3947,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u121 Z1257 121),(R (R u107 Z2217 107) u123 123),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z428,Z4037,Z428,Z428⟩,Z1525,Z2356,(R Z3235 u64 64)⟩,⟨⟨(R u71 Z729 71),Z4138,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u107 Z1783 107),(R u57 Z2493 57),Z3551⟩,⟨(R u29 Z1006 29),(R u71 Z1999 71),Z2755,Z3827⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3969,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1360,(R u107 Z2250 107),(R u57 Z2922 57)⟩,⟨⟨(R u107 Z519 107),Z4058,(R u107 Z519 107),(R u107 Z519 107)⟩,Z1553,Z2377,Z3298⟩,⟨⟨(R u1 Z800 1),Z4161,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1846,(R (R Z2588 u113 113) u122 122),Z3635⟩,⟨(R u6 Z1077 6),Z2048,Z2781,Z3864⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3985,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u28 Z1384 28),Z2297,(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨Z619,(R Z4090 u96 96),Z619,Z619⟩,(R Z1687 u113 113),Z2412,Z3327⟩,⟨Z875,(R Z1900 u69 69),(R u115 Z2676 115),Z3710⟩,⟨(R u7 Z1126 7),(R u121 Z2100 121),Z2801,Z3886⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),(R Z4017 u76 76),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u29 Z1450 29),Z2329,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u70 Z676 70),Z4110,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1730,(R Z2456 u64 64),Z3385⟩,⟨(R u115 Z933 115),(R u70 Z1947 70),Z2700,Z3763⟩,⟨Z1181,Z2158,Z2835,Z3925⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3953 u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1294 u58 58),(R (R u107 Z2222 107) u123 123),Z2887⟩,⟨⟨Z440,Z4043,Z440,Z440⟩,(R (R Z1530 u93 93) u96 96),Z2360,Z3246⟩,⟨⟨Z746,Z4143,Z746,Z746⟩,Z1799,(R u57 Z2506 57),Z3577⟩,⟨(R Z1027 u5 5),(R u71 Z2004 71),Z2759,Z3831⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3973,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R Z1371 u92 92) u123 123),(R u107 Z2255 107),(R u57 Z2927 57)⟩,⟨⟨(R u28 Z539 28),Z4062,(R u28 Z539 28),(R u28 Z539 28)⟩,(R (R Z1582 u93 93) u96 96),Z2384,Z3307⟩,⟨⟨(R u65 Z826 65),Z4165,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1852,(R Z2593 u122 122),Z3652⟩,⟨(R u70 Z1093 70),Z2060,Z2785,Z3874⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3993,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u28 Z1388 28),Z2302,(R u57 Z3110 57)⟩,⟨⟨(R u6 Z641 6),(R Z4095 u96 96),(R u6 Z641 6),(R u6 Z641 6)⟩,Z1698,Z2416,Z3337⟩,⟨Z882,Z1905,(R u115 Z2680 115),Z3733⟩,⟨(R u71 Z1144 71),(R u121 Z2107 121),Z2806,Z3906⟩⟩,⟨⟨⟨Z391,(R Z4023 u76 76),Z391,Z391⟩,Z1481,Z2333,Z3204⟩,⟨⟨(R u7 Z694 7),Z4115,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1741,Z2463,Z3410⟩,⟨Z945,(R u7 Z1962 7),Z2712,Z3780⟩,⟨Z1202,(R Z2166 u122 122),Z2840,Z3931⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3957,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1312,Z2236,Z2907⟩,⟨⟨Z457,Z4047,Z457,Z457⟩,(R u29 Z1537 29),Z2365,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z758,Z4148,Z758,Z758⟩,(R Z1824 u52 52),(R (R Z2562 u52 52) u58 58),Z3594⟩,⟨Z1043,Z2019,Z2764,Z3840⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3977,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u28 Z1376 28),(R Z2275 u76 76),(R (R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z587,Z4068,Z587,Z587⟩,(R Z1611 u64 64),Z2392,(R Z3315 u96 96)⟩,⟨Z845,(R Z1874 u5 5),(R u115 Z2639 115),Z3658⟩,⟨(R u70 Z1100 70),(R u57 Z2070 57),Z2790,Z3878⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4001,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u28 Z1392 28),Z2311,(R u57 Z3117 57)⟩,⟨⟨Z656,(R Z4100 u96 96),Z656,Z656⟩,Z1707,(R u107 Z2421 107),Z3372⟩,⟨Z892,(R u6 Z1923 6),Z2684,Z3754⟩,⟨(R u71 Z1152 71),Z2126,Z2814,Z3910⟩⟩,⟨⟨⟨(R u65 Z403 65),(R Z4028 u76 76),(R u65 Z403 65),(R u65 Z403 65)⟩,(R u29 Z1485 29),Z2339,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u7 Z704 7),Z4120,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1745,Z2473,Z3446⟩,⟨Z978,(R u7 Z1973 7),Z2726,Z3805⟩,⟨(R u57 (R u29 Z1223 29) 57),(R u107 Z2198 107),(R u115 Z2845 115),Z3935⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z3944 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u121 Z1246 121),(R u107 Z2209 107),Z2856⟩,⟨⟨Z421,Z4033,Z421,Z421⟩,Z1494,Z2345,(R Z3232 u64 64)⟩,⟨⟨(R u71 Z723 71),Z4135,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u107 Z1777 107),Z2484,Z3524⟩,⟨(R Z1002 u92 92),(R u71 Z1993 71),(R (R Z2752 u113 113) u125 125),Z3824⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3964,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R (R Z1321 u92 92) u122 122),Z2241,(R u57 Z2919 57)⟩,⟨⟨Z512,Z4054,Z512,Z512⟩,(R u29 Z1547 29),Z2371,Z3293⟩,⟨⟨(R (R Z791 u76 76) u96 96),Z4158,(R (R Z791 u76 76) u96 96),(R (R Z791 u76 76) u96 96)⟩,Z1836,Z2579,Z3619⟩,⟨(R u6 Z1069 6),Z2033,Z2770,Z3861⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3982,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u28 Z1381 28),Z2289,(R (R (R Z3073 u52 52) u58 58) u64 64)⟩,⟨⟨Z607,Z4074,Z607,Z607⟩,(R u65 Z1673 65),(R u107 Z2409 107),Z3320⟩,⟨Z863,Z1889,(R (R u115 (R Z2646 u113 113) 115) u123 123),Z3696⟩,⟨(R u7 Z1113 7),(R u121 (R u107 Z2093 107) 121),Z2796,Z3883⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z4011,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u29 Z1436 29),(R Z2326 u125 125),Z3158⟩,⟨⟨(R u70 Z670 70),Z4106,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1724,Z2432,Z3380⟩,⟨(R u115 Z928 115),(R u70 Z1941 70),Z2691,Z3760⟩,⟨Z1170,(R Z2143 u58 58),(R Z2832 u51 51),Z3918⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3948,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u121 Z1258 121),(R (R u107 Z2219 107) u123 123),(R Z2883 u64 64)⟩,⟨⟨Z431,Z4039,Z431,Z431⟩,Z1526,Z2357,(R Z3236 u64 64)⟩,⟨⟨(R u71 Z730 71),Z4139,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u115 Z1784 115),(R u57 Z2496 57),Z3566⟩,⟨(R u29 Z1013 29),(R u71 Z2000 71),Z2756,Z3828⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3970,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1362,(R u107 Z2251 107),(R u57 Z2923 57)⟩,⟨⟨(R Z521 u76 76),Z4059,(R Z521 u76 76),(R Z521 u76 76)⟩,Z1578,Z2380,Z3301⟩,⟨⟨(R u1 Z802 1),Z4162,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1847,(R (R Z2589 u113 113) u122 122),Z3642⟩,⟨(R u70 Z1086 70),Z2051,Z2782,Z3866⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3986,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u28 Z1385 28),Z2299,(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨⟨(R (R Z627 u69 69) u93 93),(R Z4091 u96 96),(R (R Z627 u69 69) u93 93),(R (R Z627 u69 69) u93 93)⟩,Z1693,(R u107 Z2413 107),Z3328⟩,⟨Z876,(R Z1901 u69 69),(R u115 Z2677 115),Z3712⟩,⟨(R u7 Z1130 7),(R u121 (R u107 Z2102 107) 121),Z2802,Z3902⟩⟩,⟨⟨⟨Z368,(R (R Z4019 u76 76) u96 96),Z368,Z368⟩,(R u29 Z1451 29),Z2330,(R Z3182 u64 64)⟩,⟨⟨(R u70 Z677 70),Z4111,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1731,(R Z2458 u64 64),Z3386⟩,⟨(R u115 Z937 115),(R u70 Z1949 70),Z2703,Z3775⟩,⟨Z1184,Z2161,(R u115 Z2837 115),Z3926⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3954 u96 96),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1300,Z2223,Z2893⟩,⟨⟨Z442,Z4044,Z442,Z442⟩,(R (R Z1531 u93 93) u96 96),Z2361,Z3247⟩,⟨⟨Z749,Z4144,Z749,Z749⟩,(R Z1820 u52 52),Z2541,Z3589⟩,⟨Z1031,Z2005,Z2760,Z3833⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3974,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R Z1372 u92 92) u123 123),(R u107 Z2257 107),(R u57 Z2928 57)⟩,⟨⟨Z580,(R Z4064 u96 96),Z580,Z580⟩,(R (R Z1583 u93 93) u96 96),Z2385,(R Z3312 u96 96)⟩,⟨⟨(R u65 Z830 65),Z4166,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1860,(R u115 Z2626 115),Z3653⟩,⟨(R u70 Z1095 70),Z2061,Z2786,Z3875⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3998,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u28 Z1389 28),Z2303,(R u57 Z3111 57)⟩,⟨⟨(R u6 Z647 6),(R Z4097 u96 96),(R u6 Z647 6),(R u6 Z647 6)⟩,Z1701,Z2418,Z3339⟩,⟨Z884,(R u6 Z1912 6),(R u115 Z2681 115),Z3735⟩,⟨(R u71 Z1146 71),(R u121 Z2109 121),Z2808,Z3907⟩⟩,⟨⟨⟨(R u65 Z396 65),(R Z4024 u76 76),(R u65 Z396 65),(R u65 Z396 65)⟩,(R u29 Z1482 29),Z2334,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u7 Z695 7),Z4116,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1742,Z2464,Z3412⟩,⟨Z951,(R u7 Z1967 7),Z2721,Z3782⟩,⟨(R Z1210 u96 96),(R Z2167 u122 122),Z2841,Z3932⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3958,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R (R Z1317 u92 92) u122 122),Z2237,Z2908⟩,⟨⟨Z466,Z4048,Z466,Z466⟩,(R u29 Z1538 29),Z2366,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z760,Z4149,Z760,Z760⟩,(R Z1825 u52 52),(R (R Z2563 u52 52) u58 58),Z3595⟩,⟨(R (R Z1051 u69 69) u93 93),Z2022,Z2765,Z3854⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3978,(R Z189 u76 76),(R Z189 u76 76)⟩,(R u28 Z1377 28),Z2276,(R u57 Z3000 57)⟩,⟨⟨(R u29 Z590 29),Z4069,(R u29 Z590 29),(R u29 Z590 29)⟩,Z1640,Z2396,(R Z3316 u96 96)⟩,⟨Z849,(R Z1875 u5 5),(R (R u115 (R Z2641 u113 113) 115) u123 123),Z3663⟩,⟨(R u70 Z1102 70),(R u57 Z2072 57),Z2791,Z3879⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4005,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u28 Z1393 28),Z2320,(R u57 (R u29 Z3118 29) 57)⟩,⟨⟨(R u70 Z661 70),(R Z4101 u96 96),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1710,Z2422,Z3373⟩,⟨Z894,(R u6 Z1925 6),Z2686,Z3756⟩,⟨(R u71 Z1153 71),(R Z2138 u58 58),Z2815,(R Z3913 u96 96)⟩⟩,⟨⟨⟨(R u65 Z405 65),(R Z4029 u76 76),(R u65 Z405 65),(R u65 Z405 65)⟩,(R u29 Z1487 29),Z2340,Z3211⟩,⟨⟨(R u71 Z714 71),Z4121,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1746,Z2475,Z3456⟩,⟨(R Z998 u92 92),(R u7 Z1974 7),Z2729,Z3806⟩,⟨(R u57 Z1225 57),(R u107 Z2201 107),Z2846,Z3936⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3945,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u121 Z1251 121),(R u107 Z2211 107),Z2859⟩,⟨⟨Z422,(R Z4035 u96 96),Z422,Z422⟩,Z1496,Z2346,(R Z3233 u64 64)⟩,⟨⟨(R u71 Z726 71),Z4136,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u115 Z1778 115),Z2486,Z3545⟩,⟨(R Z1003 u92 92),(R u71 Z1994 71),Z2753,Z3825⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3965,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1322,Z2242,(R u57 Z2920 57)⟩,⟨⟨(R u107 Z513 107),Z4055,(R u107 Z513 107),(R u107 Z513 107)⟩,(R u29 Z1549 29),Z2372,Z3295⟩,⟨⟨Z792,Z4159,Z792,Z792⟩,Z1837,Z2583,Z3620⟩,⟨(R u6 Z1073 6),Z2034,Z2776,Z3862⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3983,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u28 Z1382 28),Z2291,Z3095⟩,⟨⟨Z610,Z4075,Z610,Z610⟩,(R u65 Z1675 65),Z2410,Z3321⟩,⟨Z866,Z1892,(R u115 Z2674 115),Z3707⟩,⟨(R u7 Z1118 7),(R u121 Z2096 121),Z2797,Z3884⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),(R Z4015 u76 76),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u29 Z1439 29),(R Z2327 u125 125),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u70 Z673 70),Z4108,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1725,Z2435,Z3382⟩,⟨Z929,(R u70 Z1944 70),Z2693,Z3761⟩,⟨Z1172,Z2150,(R u115 Z2833 115),Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3949,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1263 u93 93),(R (R u107 Z2220 107) u123 123),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z434,Z4040,Z434,Z434⟩,(R (R Z1528 u93 93) u96 96),Z2358,Z3237⟩,⟨⟨(R u71 Z732 71),Z4140,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u115 (R u107 Z1786 107) 115),(R u57 Z2497 57),Z3574⟩,⟨(R u29 Z1019 29),(R u71 Z2002 71),Z2757,Z3829⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3971,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1365,(R u107 Z2252 107),(R u57 Z2924 57)⟩,⟨⟨(R u28 Z533 28),Z4060,(R u28 Z533 28),(R u28 Z533 28)⟩,Z1579,Z2381,Z3302⟩,⟨⟨(R u65 Z821 65),Z4163,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1849,(R (R Z2591 u113 113) u122 122),Z3644⟩,⟨(R u70 Z1089 70),Z2054,Z2783,Z3868⟩⟩,⟨⟨⟨(R u71 Z308 71),(R Z3989 u96 96),(R u71 Z308 71),(R u71 Z308 71)⟩,(R u28 Z1386 28),Z2300,(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨Z633,(R Z4093 u96 96),Z633,Z633⟩,Z1695,(R u107 Z2414 107),Z3333⟩,⟨Z878,(R Z1902 u69 69),(R u115 Z2678 115),Z3713⟩,⟨(R u71 Z1139 71),(R u121 (R u107 Z2104 107) 121),Z2803,(R Z3903 u76 76)⟩⟩,⟨⟨⟨(R u1 Z373 1),(R Z4020 u76 76),(R u1 Z373 1),(R u1 Z373 1)⟩,(R u29 Z1452 29),Z2331,(R Z3183 u58 58)⟩,⟨⟨(R u70 Z679 70),Z4112,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1733,(R Z2460 u64 64),Z3388⟩,⟨(R u115 Z939 115),(R u70 Z1950 70),Z2704,Z3776⟩,⟨Z1186,(R Z2164 u122 122),(R u115 Z2838 115),Z3929⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3955,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1301,Z2234,Z2896⟩,⟨⟨Z453,Z4045,Z453,Z453⟩,Z1534,Z2362,Z3257⟩,⟨⟨Z751,Z4145,Z751,Z751⟩,Z1821,Z2547,Z3591⟩,⟨Z1034,Z2011,Z2761,Z3835⟩⟩,⟨⟨⟨Z161,Z3975,Z161,Z161⟩,(R (R Z1373 u92 92) u123 123),Z2261,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u29 Z583 29),Z4065,(R u29 Z583 29),(R u29 Z583 29)⟩,(R (R Z1584 u93 93) u96 96),Z2386,(R Z3313 u96 96)⟩,⟨⟨(R u65 Z832 65),Z4167,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1866,(R u115 Z2627 115),Z3654⟩,⟨(R u70 Z1097 70),Z2063,Z2787,Z3876⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3999,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u28 Z1390 28),Z2304,(R u57 (R u29 Z3112 29) 57)⟩,⟨⟨(R u6 Z650 6),(R Z4098 u96 96),(R u6 Z650 6),(R u6 Z650 6)⟩,Z1704,(R u107 Z2419 107),Z3341⟩,⟨Z886,(R u6 Z1915 6),(R u115 Z2682 115),Z3739⟩,⟨(R u71 Z1148 71),Z2117,Z2809,Z3908⟩⟩,⟨⟨⟨(R u65 Z399 65),(R Z4025 u76 76),(R u65 Z399 65),(R u65 Z399 65)⟩,(R u29 Z1483 29),Z2335,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u7 Z700 7),Z4118,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1743,Z2467,Z3441⟩,⟨(R u28 Z956 28),(R u7 Z1968 7),Z2722,Z3801⟩,⟨(R Z1213 u96 96),(R Z2168 u122 122),(R u115 Z2843 115),Z3933⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3961,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R (R Z1318 u92 92) u122 122),Z2238,Z2909⟩,⟨⟨(R Z468 u76 76),(R Z4050 u96 96),(R Z468 u76 76),(R Z468 u76 76)⟩,Z1541,Z2367,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z761,Z4150,Z761,Z761⟩,Z1826,(R (R Z2565 u52 52) u58 58),Z3596⟩,⟨(R (R Z1054 u69 69) u93 93),Z2023,Z2766,Z3858⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z3979 u76 76),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u28 Z1378 28),Z2278,(R u57 Z3003 57)⟩,⟨⟨(R u29 Z596 29),Z4070,(R u29 Z596 29),(R u29 Z596 29)⟩,(R u1 Z1644 1),Z2398,Z3317⟩,⟨Z854,Z1880,(R (R u115 (R Z2642 u113 113) 115) u123 123),Z3670⟩,⟨(R u70 Z1103 70),(R u57 Z2074 57),Z2792,Z3880⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4007,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u28 Z1394 28),(R Z2323 u125 125),(R u57 Z3122 57)⟩,⟨⟨(R u70 Z664 70),Z4102,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1718,Z2424,Z3375⟩,⟨Z896,(R u70 Z1935 70),Z2687,Z3757⟩,⟨(R u71 Z1155 71),(R Z2140 u58 58),Z2820,(R Z3914 u96 96)⟩⟩,⟨⟨⟨(R u65 Z408 65),(R Z4030 u76 76),(R u65 Z408 65),(R u65 Z408 65)⟩,(R u29 Z1488 29),Z2341,Z3228⟩,⟨⟨(R u71 Z717 71),Z4122,(R u71 Z717 71),(R u71 Z717 71)⟩,(R (R Z1772 u43 43) u51 51),Z2478,Z3472⟩,⟨(R Z999 u92 92),(R u7 Z1978 7),(R (R Z2747 u113 113) u125 125),Z3809⟩,⟨(R u57 (R u29 Z1229 29) 57),(R u107 Z2203 107),Z2847,Z3938⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2476951 ok2476951)
