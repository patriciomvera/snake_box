import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2450056 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3162395) (lf 286739) (lf 286739)) (lf 7181000739) (lf 46734412161093) (lf 16175145129)) (node (node (lf 954862087250813074) (lf 3539285) (lf 954862087250813074) (lf 954862087250813074)) (lf 132503030849705) (lf 129207314784459) (lf 139104127590605)) (node (node (lf 12684861595) (lf 131951596797976) (lf 12684861595) (lf 12684861595)) (lf 855784546461073558) (lf 119311307415701) (lf 2056371)) (node (node (lf 10773132750418941878306) (lf 1785946) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 8523358271) (lf 12839492372788972978204) (lf 115457101795695841518534718))) (node (node (node (lf 1417373) (lf 3424553) (lf 1417373) (lf 1417373)) (lf 4094042157) (lf 125908377247941) (lf 61030211084331)) (node (node (lf 10671546515) (lf 3441003) (lf 10671546515) (lf 10671546515)) (lf 3691405331) (lf 14027432139) (lf 13503521126143666798638)) (node (node (lf 6375596059) (lf 139649252048936) (lf 6375596059) (lf 6375596059)) (lf 136901614280857) (lf 66526426865737) (lf 140754200363192)) (node (node (lf 1026919682631073957) (lf 131957099724906) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 140200551833775) (lf 1576312102422429726) (lf 141304359002361))) (node (node (node (lf 1812127763) (lf 3424567) (lf 1812127763) (lf 1812127763)) (lf 1433647) (lf 1630403) (lf 1941613)) (node (node (lf 101715094446217) (lf 3539315) (lf 101715094446217) (lf 101715094446217)) (lf 101716973740197) (lf 14027448519) (lf 17114718383)) (node (node (lf 1297054836638056472) (lf 125356540198966) (lf 1297054836638056472) (lf 1297054836638056472)) (lf 11585104751532353863706) (lf 52233044189267) (lf 16980599019)) (node (lf 1384489) (lf 106115691389105) (lf 59930162520133) (lf 3187075))) (node (node (node (lf 46732801155093) (lf 3227973) (lf 46732801155093) (lf 46732801155093)) (lf 12819226795) (lf 119310502109321) (lf 68726792429613)) (node (node (lf 120407194820755) (lf 3539325) (lf 120407194820755) (lf 120407194820755)) (lf 11437512784544503578646) (lf 131955422773452) (lf 9445818464107210014928)) (node (node (lf 87650737709102135901454371) (lf 116561655005256) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 106115557138605) (lf 138003676356763) (lf 139105067180221)) (node (lf 128105521160359) (lf 4765294659) (lf 1062977070777794724) (lf 3260685)))) (node (node (node (node (lf 1597587) (lf 3211553) (lf 1597587) (lf 1597587)) (lf 129204227498147) (lf 11953868503918762827842) (lf 136905372803301)) (node (node (lf 30238247673875) (lf 3277151) (lf 30238247673875) (lf 30238247673875)) (lf 132504104607913) (lf 129207314768067) (lf 8855504637150434525356)) (node (node (lf 14832378013) (lf 98967321215016) (lf 14832378013) (lf 14832378013)) (lf 136901614297269) (lf 118761551593620) (lf 8523800631)) (node (node (lf 125905424130211) (lf 139652607492186) (lf 125905424130211) (lf 125905424130211)) (lf 4228309039) (lf 139103053766861) (lf 141304358887647))) (node (node (node (lf 385055) (lf 3195179) (lf 385055) (lf 385055)) (lf 7315365933) (lf 1026937276964839618) (lf 109412288176133265261609034)) (node (node (lf 1253401) (lf 3285391) (lf 1253401) (lf 1253401)) (lf 12148170915) (lf 14027432133) (lf 132507192090799)) (node (node (lf 10805829783) (lf 1474612) (lf 10805829783) (lf 10805829783)) (lf 136901614182553) (lf 14564368585) (lf 2056315)) (node (node (lf 1324083581899038754) (lf 136355548954736) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 1144019871287656606) (lf 14967070879) (lf 141304358969537))) (node (node (node (lf 10403094675) (lf 3391803) (lf 10403094675) (lf 10403094675)) (lf 3154468903) (lf 12101460473106039095364) (lf 62129722712109)) (node (node (lf 7969822190145161576596) (lf 3424633) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 99517816152213) (lf 14966972619) (lf 62129856946225)) (node (node (lf 106113677893785) (lf 138550679928886) (lf 106113677893785) (lf 106113677893785)) (lf 4362575901) (lf 51133398278171) (lf 16846250203)) (node (lf 1333091880732508196) (lf 141300197744801) (lf 1603340847750594628) (lf 3293443))) (node (node (node (lf 10182981059645553156114) (lf 3408201) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 16040583343) (lf 8560262138234951729288) (lf 132507057873101)) (node (node (lf 1286173) (lf 3441023) (lf 1286173) (lf 1286173)) (lf 105015777091763) (lf 6107586627) (lf 9445818464106941382832)) (node (node (lf 11476983971) (lf 131954818023496) (lf 11476983971) (lf 11476983971)) (lf 139101174472861) (lf 9224371956933029609626) (lf 1153060609606910172)) (node (lf 128104984289445) (lf 97322144410151951708749891) (lf 16040648871) (lf 3211535)))) (node (node (node (node (lf 145138219417609) (lf 3227941) (lf 145138219417609) (lf 145138219417609)) (lf 128654404575394) (lf 117111478853827) (lf 136904835899561)) (node (node (lf 1252030385236402194) (lf 3375461) (lf 1252030385236402194) (lf 1252030385236402194)) (lf 1080969475564880040) (lf 1679437) (lf 1957999)) (node (node (lf 8117414157133615939732) (lf 116559507521576) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 101717107875993) (lf 14564253847) (lf 206716307161176)) (node (node (lf 99517413531813) (lf 2031736) (lf 99517413531813) (lf 99517413531813)) (lf 8523341855) (lf 1135028616763703500) (lf 140204578824383))) (node (node (node (lf 1695903) (lf 3375413) (lf 1695903) (lf 1695903)) (lf 15906218155) (lf 179225630400578) (lf 131407546245323)) (node (node (lf 10330573011789929414664) (lf 3441009) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 819754100241744018) (lf 15906480325) (lf 140203907735759)) (node (node (lf 12819095707) (lf 136351522422836) (lf 12819095707) (lf 12819095707)) (lf 9150449853405299277976) (lf 14564270233) (lf 1024123)) (node (node (lf 100617059377319) (lf 139654620758136) (lf 100617059377319) (lf 100617059377319)) (lf 35738221944865) (lf 17114587295) (lf 141304224686273))) (node (node (node (lf 12013756563) (lf 3375425) (lf 12013756563) (lf 12013756563)) (lf 7449468967) (lf 114912455614661) (lf 68726792478797)) (node (node (lf 1269787) (lf 3539321) (lf 1269787) (lf 1269787)) (lf 846777897163571364) (lf 16040845519) (lf 1657386792661942320)) (node (node (lf 105563922071704) (lf 119859653066816) (lf 105563922071704) (lf 105563922071704)) (lf 8389107765) (lf 104576584825608357357961242) (lf 1711436586065690716)) (node (lf 97318121824421) (lf 141300197630113) (lf 130307766132933) (lf 3482023))) (node (node (node (lf 99516339626131) (lf 3162443) (lf 99516339626131) (lf 99516339626131)) (lf 62125695688745) (lf 58829979623499) (lf 130307900350637)) (node (node (lf 6241361947) (lf 100065759117336) (lf 6241361947) (lf 6241361947)) (lf 101717107859607) (lf 51132995510293) (lf 974931)) (node (node (lf 1351717) (lf 119860995244116) (lf 1351717) (lf 1351717)) (lf 1135012671898681516) (lf 51133398294605) (lf 1153060608667254972)) (node (lf 8560118009301034123428) (lf 111063963566275) (lf 130857454583974) (lf 3326223)))) (node (node (node (node (lf 13423149193) (lf 3227943) (lf 13423149193) (lf 13423149193)) (lf 3020251173) (lf 125908377182403) (lf 132506789159081)) (node (node (lf 100615985504407) (lf 3506533) (lf 100615985504407) (lf 100615985504407)) (lf 3557187619) (lf 7315529805) (lf 69826572574799)) (node (node (lf 4228128799) (lf 128654135607336) (lf 4228128799) (lf 4228128799)) (lf 106115288703129) (lf 14497136790) (lf 141303956185273)) (node (node (lf 810742502202319010) (lf 131956697071716) (lf 810742502202319010) (lf 810742502202319010)) (lf 106115691372703) (lf 1135028616360984732) (lf 1153061709118554302))) (node (node (node (lf 1543675923) (lf 3506485) (lf 1543675923) (lf 1543675923)) (lf 12684992677) (lf 13893181639) (lf 1071986469458493610)) (node (node (lf 84122774184073) (lf 3391859) (lf 84122774184073) (lf 84122774184073)) (lf 1387141674136125460) (lf 6375989323) (lf 16040943791)) (node (node (lf 14966841503) (lf 109963377180726) (lf 14966841503) (lf 14966841503)) (lf 11585104751533025017898) (lf 136903762026649) (lf 8255266907)) (node (lf 11745419427) (lf 1441187618913386528) (lf 6778806307) (lf 1157564759124345024))) (node (node (node (lf 46730922074131) (lf 3522881) (lf 46730922074131) (lf 46730922074131)) (lf 11879702695) (lf 128106595147913) (lf 62129722662957)) (node (node (lf 10404368998033204142098) (lf 3391869) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 846777897163456660) (lf 1513271052884099148) (lf 141303419363537)) (node (node (lf 2886000675) (lf 131954281152576) (lf 2886000675) (lf 2886000675)) (lf 68723839311925) (lf 138003676373211) (lf 14020088513050138345532)) (node (lf 101716705222823) (lf 9445602264933595480224) (lf 129757943210180) (lf 3211529))) (node (node (node (lf 117110136316053) (lf 3391829) (lf 117110136316053) (lf 117110136316053)) (lf 62126769446957) (lf 113813212455107) (lf 132507057823949)) (node (node (lf 6241361941) (lf 119856968712216) (lf 6241361941) (lf 6241361941)) (lf 855785096552530086) (lf 12544200348022960848916) (lf 811091)) (node (node (lf 29140078370853) (lf 131955623329876) (lf 29140078370853) (lf 29140078370853)) (lf 1564735) (lf 68725718605853) (lf 14093884496544902529086)) (node (lf 8560118009301034107016) (lf 55530236715075) (lf 15638241481) (lf 3227927))))) (node (node (node (node (node (lf 548883) (lf 3195163) (lf 548883) (lf 548883)) (lf 10994736874783114616866) (lf 55530505183301) (lf 16712016073)) (node (node (lf 954862087519248530) (lf 3391835) (lf 954862087519248530) (lf 954862087519248530)) (lf 106114751766697) (lf 120410416439491) (lf 139104127590573)) (node (node (lf 14832345243) (lf 136349643374616) (lf 14832345243) (lf 14832345243)) (lf 106115288719541) (lf 121510330671253) (lf 2048178)) (node (node (lf 10773348923201055662114) (lf 128657491050586) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 35738356211743) (lf 121510733455565) (lf 141304358985967))) (node (node (node (lf 1679517) (lf 3457321) (lf 1679517) (lf 1679517)) (lf 7315267629) (lf 954875284611965122) (lf 59930565173323)) (node (node (lf 12282159251) (lf 3457387) (lf 12282159251) (lf 12282159251)) (lf 417827) (lf 13758980293) (lf 16175194347)) (node (node (lf 6375596055) (lf 100067638165556) (lf 6375596055) (lf 6375596055)) (lf 106115288604825) (lf 48933972287513) (lf 140754200232120)) (node (node (lf 1368103) (lf 136355146301546) (lf 1368103) (lf 1368103)) (lf 140200551833759) (lf 1576329145188204574) (lf 141304359002353))) (node (node (node (lf 5570224147) (lf 3473719) (lf 5570224147) (lf 5570224147)) (lf 3288719399) (lf 1695943) (lf 62129722712165)) (node (node (lf 119307280490633) (lf 3252619) (lf 119307280490633) (lf 119307280490633)) (lf 101716973740181) (lf 14966989007) (lf 9372026984762365821102)) (node (node (lf 1297071879269629980) (lf 128655075131446) (lf 1297071879269629980) (lf 1297071879269629980)) (lf 1548349) (lf 52233044189259) (lf 16980599003)) (node (lf 26940786663461) (lf 106115691389089) (lf 59930162520101) (lf 3195139))) (node (node (node (lf 46732801187861) (lf 3342661) (lf 46732801187861) (lf 46732801187861)) (lf 16040452267) (lf 8560262142083443769540) (lf 110016382146554406048989228)) (node (node (lf 86871888846994) (lf 3359103) (lf 86871888846994) (lf 86871888846994)) (lf 11437512780695877238806) (lf 6107603027) (lf 9445818464107210014896)) (node (node (lf 11208532131) (lf 1638472) (lf 11208532131) (lf 11208532131)) (lf 106115557138589) (lf 1126021967399051466) (lf 141304224653533)) (node (lf 128104447402121) (lf 5570601027) (lf 16040927431) (lf 3293453)))) (node (node (node (node (lf 1597603) (lf 3277089) (lf 1597603) (lf 1597603)) (lf 129204361715875) (lf 11953940561512800755778) (lf 132506789388489)) (node (node (lf 30238650343447) (lf 3318163) (lf 30238650343447) (lf 30238650343447)) (lf 864788446912544936) (lf 981897982156300482) (lf 9298240007368015970476)) (node (node (lf 12684861589) (lf 100066832859176) (lf 12684861589) (lf 12684861589)) (lf 106115288719529) (lf 120960574849172) (lf 2039929)) (node (node (lf 99517413499043) (lf 1867876) (lf 99517413499043) (lf 99517413499043)) (lf 4228309023) (lf 139103053766813) (lf 141304358887615))) (node (node (node (lf 647199) (lf 3244331) (lf 647199) (lf 647199)) (lf 11879686315) (lf 1026937276964864197) (lf 109412288176133265261609002)) (node (node (lf 18143619768341) (lf 3309935) (lf 18143619768341) (lf 18143619768341)) (lf 12148170899) (lf 14832771277) (lf 17114734831)) (node (node (lf 12819112095) (lf 125356405981236) (lf 12819112095) (lf 12819112095)) (lf 7084382990303170461848) (lf 16711885013) (lf 8523849851)) (node (node (lf 1324087980348203042) (lf 138554572243056) (lf 1324087980348203042) (lf 1324087980348203042)) (lf 1144019871287591070) (lf 140202699612367) (lf 141304358904001))) (node (node (node (lf 12013707411) (lf 3440955) (lf 12013707411) (lf 12013707411)) (lf 4228243499) (lf 12101460469257547055112) (lf 68726792478821)) (node (node (lf 7969822186296669536392) (lf 3449251) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 103916265447573) (lf 16040714443) (lf 62129856716849)) (node (node (lf 88521290514584) (lf 139650191573046) (lf 88521290514584) (lf 88521290514584)) (lf 8389140541) (lf 52232909905947) (lf 1144052860663447770)) (node (lf 1333088032240467976) (lf 106115557171377) (lf 1603340847750594596) (lf 3350935))) (node (node (node (lf 86321931657363) (lf 3424585) (lf 86321931657363) (lf 86321931657363)) (lf 8781505959783715651750) (lf 8560262142083443769480) (lf 132507057873069)) (node (node (lf 2214830107) (lf 3473791) (lf 2214830107) (lf 2214830107)) (lf 101717107957927) (lf 6107586579) (lf 9445818463007429755056)) (node (node (lf 12013854883) (lf 136352864600136) (lf 12013854883) (lf 12013854883)) (lf 139100905971885) (lf 1126020867820175514) (lf 1153060609606910140)) (node (lf 128105521160357) (lf 13356277955) (lf 15973810374) (lf 3244303)))) (node (node (node (node (lf 110512261243017) (lf 3309861) (lf 110512261243017) (lf 110512261243017)) (lf 128654538793122) (lf 125907571876035) (lf 128108474212521)) (node (node (lf 87421443301523) (lf 3391845) (lf 87421443301523) (lf 87421443301523)) (lf 1466419) (lf 5167996997) (lf 69826572574827)) (node (node (lf 1302559) (lf 119858042454056) (lf 1302559) (lf 1302559)) (lf 136901614297257) (lf 14966907031) (lf 206716307161176)) (node (node (lf 125905692598437) (lf 2064508) (lf 125905692598437) (lf 125905692598437)) (lf 69823216672815) (lf 995415378645057692) (lf 140204578693311))) (node (node (node (lf 1695919) (lf 3391797) (lf 1695919) (lf 1695919)) (lf 11879686309) (lf 13490512067) (lf 138004616011947)) (node (node (lf 10330573015638421454856) (lf 3457393) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 1482805) (lf 15906611405) (lf 140203907735727)) (node (node (lf 14966579355) (lf 138550545711156) (lf 14966579355) (lf 14966579355)) (lf 4228358187) (lf 16711884953) (lf 8523833451)) (node (node (lf 11745435815) (lf 139654889193596) (lf 11745435815) (lf 11745435815)) (lf 1441187619047702576) (lf 1144036915530023070) (lf 141303956250817))) (node (node (node (lf 801725406134829203) (lf 3408193) (lf 801725406134829203) (lf 801725406134829203)) (lf 7449600047) (lf 119310502125765) (lf 68726792478765)) (node (node (lf 6107144219) (lf 3187075) (lf 6107144219) (lf 6107144219)) (lf 846777897163571348) (lf 8781650092566125297862) (lf 1657386792527724592)) (node (node (lf 2617548835) (lf 1572928) (lf 2617548835) (lf 2617548835)) (lf 8389107757) (lf 104576584816600607743361050) (lf 1711436586065690684)) (node (lf 101716168335525) (lf 7121298999747529801888) (lf 130307766132901) (lf 3514795))) (node (node (node (lf 117108525670547) (lf 3178833) (lf 117108525670547) (lf 117108525670547)) (lf 62126769446959) (lf 58829979639883) (lf 139104127639757)) (node (node (lf 4093911069) (lf 105563317338136) (lf 4093911069) (lf 4093911069)) (lf 105015642841239) (lf 12544200349672429731908) (lf 974899)) (node (node (lf 29139809902627) (lf 1736788) (lf 29139809902627) (lf 29139809902627)) (lf 1135012671898681500) (lf 68725718605909) (lf 2089087)) (node (lf 8560081976655523119240) (lf 1613893) (lf 15973531814) (lf 3178773)))) (node (node (node (node (lf 368669) (lf 3309863) (lf 368669) (lf 368669)) (lf 4094009387) (lf 117111747322053) (lf 136904835670185)) (node (node (lf 10671562903) (lf 3539301) (lf 10671562903) (lf 10671562903)) (lf 3557187603) (lf 6241755205) (lf 69826572574767)) (node (node (lf 6375612447) (lf 131952670539816) (lf 6375612447) (lf 6375612447)) (lf 136902151184565) (lf 122060287819926) (lf 141303956054201)) (node (node (lf 1026915284316102818) (lf 136354743648356) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 140200686117047) (lf 1826911) (lf 1153061709118423230))) (node (node (node (lf 1812111379) (lf 3522869) (lf 1812111379) (lf 1812111379)) (lf 15906218149) (lf 1646791) (lf 9224444023324234301610)) (node (node (lf 88520954929289) (lf 3424627) (lf 88520954929289) (lf 88520954929289)) (lf 1387137825643986964) (lf 7449731147) (lf 140203773485263)) (node (node (lf 8191210140627843104918) (lf 116560447045686) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 11585104751533025017882) (lf 136903761928345) (lf 1007723)) (node (lf 12282290339) (lf 106115691421881) (lf 7181459523) (lf 1157564758855909568))) (node (node (node (lf 46732801122323) (lf 3547567) (lf 46732801122323) (lf 46732801122323)) (lf 12819243183) (lf 119311039013061) (lf 68727060930637)) (node (node (lf 87421711769747) (lf 3416479) (lf 87421711769747) (lf 87421711769747)) (lf 1499191) (lf 132505178595529) (lf 141303419347177)) (node (node (lf 3422871587) (lf 136352327729216) (lf 3422871587) (lf 3422871587)) (lf 68723839311917) (lf 138003542139083) (lf 1711436585126035516)) (node (lf 97318121824393) (lf 9445602264933327044768) (lf 129757943210148) (lf 3178765))) (node (node (node (lf 117110136348821) (lf 3424597) (lf 117110136348821) (lf 117110136348821)) (lf 62126769446953) (lf 120410416455883) (lf 132507057823917)) (node (node (lf 6241624093) (lf 1245208) (lf 6241624093) (lf 6241624093)) (lf 855785096552530070) (lf 12544200349672429617172) (lf 811059)) (node (node (lf 55528357437477) (lf 136353669906516) (lf 55528357437477) (lf 55528357437477)) (lf 4362592311) (lf 68725718556749) (lf 14093884496544902398014)) (node (lf 1400875) (lf 46734412128323) (lf 15638241449) (lf 3408153))))) (node (node (node (node (node (lf 141841429446674) (lf 3277083) (lf 141841429446674) (lf 141841429446674)) (lf 96218878664867) (lf 55531042054213) (lf 16712016041)) (node (node (lf 954862087519273109) (lf 3277149) (lf 954862087519273109) (lf 954862087519273109)) (lf 132503030833321) (lf 129206509461699) (lf 9298240007368016167116)) (node (node (lf 10805813397) (lf 138548666662936) (lf 10805813397) (lf 10805813397)) (lf 101717107974313) (lf 120960776315076) (lf 8523817079)) (node (node (lf 95119098552483) (lf 136354072559706) (lf 95119098552483) (lf 95119098552483)) (lf 69823350956087) (lf 139103053766869) (lf 141304358985951))) (node (node (node (lf 1679533) (lf 3522857) (lf 1679533) (lf 1679533)) (lf 4094009381) (lf 1026932878649893058) (lf 59930565173291)) (node (node (lf 12282224791) (lf 3309933) (lf 12282224791) (lf 12282224791)) (lf 417811) (lf 14832738507) (lf 140203907735787)) (node (node (lf 86441664369572614550798358) (lf 105565196386356) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 136902151184553) (lf 66526426865689) (lf 136904768684216)) (node (node (lf 30239321546787) (lf 138554169589866) (lf 30239321546787) (lf 30239321546787)) (lf 864796144030826654) (lf 14967070927) (lf 141304359002305))) (node (node (node (lf 5570256915) (lf 3522871) (lf 5570256915) (lf 5570256915)) (lf 4228259887) (lf 1646665) (lf 68727060930667)) (node (node (lf 6789122479188201341064) (lf 3375481) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 103915996995749) (lf 16040730831) (lf 1974385)) (node (node (lf 106113677910173) (lf 131953610063926) (lf 106113677910173) (lf 106113677910173)) (lf 4362575925) (lf 52233044189211) (lf 17114816747)) (node (lf 22542605918217) (lf 141300197744825) (lf 55531981545509) (lf 3219847))) (node (node (node (lf 10182836931263069331474) (lf 3227975) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 12819226791) (lf 7969930299079227113608) (lf 132507057873125)) (node (node (lf 119857371906203) (lf 3383707) (lf 119857371906203) (lf 119857371906203)) (lf 11437512784544503480342) (lf 5704933443) (lf 8892402629997261095088)) (node (node (lf 11476967587) (lf 125357748158536) (lf 11476967587) (lf 11476967587)) (lf 139101174472885) (lf 999920078253801626) (lf 141304224653501)) (node (lf 101716705222821) (lf 6644342851) (lf 16040927399) (lf 3326221)))) (node (node (node (node (lf 13020446866) (lf 3391779) (lf 13020446866) (lf 13020446866)) (lf 95669055742114) (lf 11953940565911115702338) (lf 132506789388457)) (node (node (lf 30238650327059) (lf 3342687) (lf 30238650327059) (lf 30238650327059)) (lf 1080961229026328744) (lf 1053955576194228418) (lf 9298226494919463764140)) (node (node (lf 14832345237) (lf 105564391079976) (lf 14832345237) (lf 14832345237)) (lf 106115288719513) (lf 14967054535) (lf 206716307161176)) (node (node (lf 125905692565667) (lf 1917034) (lf 125905692565667) (lf 125905692565667)) (lf 8523341879) (lf 139103053717709) (lf 141304358756543))) (node (node (node (lf 148439304618014) (lf 3309867) (lf 148439304618014) (lf 148439304618014)) (lf 11611234469) (lf 1630279) (lf 109412288167125515646877738)) (node (node (lf 48930482233367) (lf 3375473) (lf 48930482233367) (lf 48930482233367)) (lf 12282388643) (lf 15906513101) (lf 16175194319)) (node (node (lf 14966595743) (lf 128654940913716) (lf 14966595743) (lf 14966595743)) (lf 9150449853405433594024) (lf 14564368537) (lf 8389615723)) (node (node (lf 96218610196643) (lf 139654083887216) (lf 96218610196643) (lf 96218610196643)) (lf 1144019320927797406) (lf 140202699612319) (lf 141304224751857))) (node (node (node (lf 10403111059) (lf 3522875) (lf 10403111059) (lf 10403111059)) (lf 7449468971) (lf 12101460473106039095304) (lf 59930565189709)) (node (node (lf 7969822190145161576584) (lf 3473785) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 101716973625493) (lf 14966972615) (lf 1657386792662171728)) (node (node (lf 105563922088092) (lf 109964048269376) (lf 105563922088092) (lf 105563922088092)) (lf 4094074925) (lf 52232909840411) (lf 2072701)) (node (lf 1333091880732508168) (lf 141300197728433) (lf 1603336999258325028) (lf 3416479))) (node (node (node (lf 99516071190675) (lf 3457353) (lf 99516071190675) (lf 99516071190675)) (lf 1450033) (lf 8560262142083443753096) (lf 139104127639781)) (node (node (lf 1946378261) (lf 3539327) (lf 1946378261) (lf 1946378261)) (lf 101717107957911) (lf 1744981) (lf 1007735)) (node (node (lf 12013887651) (lf 138551887888456) (lf 12013887651) (lf 12013887651)) (lf 139100905971869) (lf 1126021967331803290) (lf 1153060609606779068)) (node (lf 128105521225897) (lf 13624713411) (lf 15973810342) (lf 3260687)))) (node (node (node (node (lf 11275534473) (lf 3162407) (lf 11275534473) (lf 11275534473)) (lf 1417261) (lf 117111747289283) (lf 136905372803273)) (node (node (lf 100615582834835) (lf 3424613) (lf 100615582834835) (lf 100615582834835)) (lf 3691421747) (lf 5436448837) (lf 62129856929871)) (node (node (lf 2214846491) (lf 1376296) (lf 2214846491) (lf 2214846491)) (lf 136901614297241) (lf 14899937478) (lf 25233924184)) (node (node (lf 125906229469349) (lf 2080894) (lf 125906229469349) (lf 125906229469349)) (lf 69823216672799) (lf 1135028616763703452) (lf 140203773386943))) (node (node (node (lf 13825851550) (lf 3424565) (lf 13825851550) (lf 13825851550)) (lf 12685025453) (lf 13490512067) (lf 1126030764565946570)) (node (node (lf 10330573015638421438472) (lf 3482023) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 33538661834773) (lf 5436465223) (lf 17114718443)) (node (node (lf 12819095703) (lf 139650057355316) (lf 12819095703) (lf 12819095703)) (lf 4228358171) (lf 136903762026697) (lf 8523833435)) (node (lf 12282306727) (lf 1441187619047702560) (lf 7181475939) (lf 1157564759124410608))) (node (node (node (lf 1220629) (lf 3440961) (lf 1220629) (lf 1220629)) (lf 91277957943850287122169894) (lf 128106595147973) (lf 68727060930661)) (node (node (lf 6107160603) (lf 3219847) (lf 6107160603) (lf 6107160603)) (lf 828761849185206420) (lf 62127843434569) (lf 141303419363565)) (node (node (lf 2885984291) (lf 125357211287616) (lf 2885984291) (lf 2885984291)) (lf 8389107741) (lf 104576584825607806998102042) (lf 1711436586065559612)) (node (lf 92919941079177) (lf 9445602264933595545776) (lf 128108474179749) (lf 3547567))) (node (node (node (lf 117110136283283) (lf 3342673) (lf 117110136283283) (lf 117110136283283)) (lf 35737416605737) (lf 58829979607107) (lf 139104127639725)) (node (node (lf 6241394717) (lf 109961363914776) (lf 6241394717) (lf 6241394717)) (lf 100617327796375) (lf 12544200349672429731860) (lf 1007715)) (node (node (lf 55528088969251) (lf 125358553464916) (lf 55528088969251) (lf 55528088969251)) (lf 1135012671898615964) (lf 51133398294557) (lf 69826438225983)) (node (lf 8560118005452542083208) (lf 42336097181763) (lf 16175145189) (lf 3227925)))) (node (node (node (node (lf 630829) (lf 3375401) (lf 630829) (lf 630829)) (lf 7315234859) (lf 125907840344261) (lf 9150666052578913616040)) (node (node (lf 12282175639) (lf 3359083) (lf 12282175639) (lf 12282175639)) (lf 450611) (lf 7315497029) (lf 69826438324303)) (node (node (lf 2080595991) (lf 136350717116456) (lf 2080595991) (lf 2080595991)) (lf 101716973658265) (lf 14899789974) (lf 136904835801273)) (node (node (lf 1026919682362613922) (lf 138553766936676) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 140200686117039) (lf 69825364451407) (lf 1153061708313116862))) (node (node (node (lf 3422724115) (lf 3359031) (lf 3422724115) (lf 3422724115)) (lf 15906349229) (lf 13893165251) (lf 1126029664986939562)) (node (node (lf 88520954912905) (lf 3473779) (lf 88520954912905) (lf 88520954912905)) (lf 11363464594523139899412) (lf 7449862223) (lf 140203773485231)) (node (node (lf 35736342749209) (lf 119858981978166) (lf 35736342749209) (lf 35736342749209)) (lf 11585104751533024952346) (lf 1117012018828214424) (lf 1007707)) (node (lf 12282355879) (lf 106115691421857) (lf 7181459491) (lf 1157563659344281792))) (node (node (node (lf 29139004497941) (lf 3490115) (lf 29139004497941) (lf 29139004497941)) (lf 16040468655) (lf 128107132035269) (lf 68727060930605)) (node (node (lf 120407194837147) (lf 3441021) (lf 120407194837147) (lf 120407194837147)) (lf 11437260579116744491030) (lf 132505178579145) (lf 132507057856689)) (node (node (lf 6644097059) (lf 138551351017536) (lf 6644097059) (lf 6644097059)) (lf 68723839311901) (lf 121510733373595) (lf 141304224768237)) (node (lf 128104984289447) (lf 9445602263833815416992) (lf 127558718357668) (lf 3195149))) (node (node (node (lf 810733705035423890) (lf 3473749) (lf 810733705035423890) (lf 810733705035423890)) (lf 106114751783085) (lf 120410282221763) (lf 139104396091597)) (node (node (lf 10805813403) (lf 125354526933016) (lf 10805813403) (lf 10805813403)) (lf 828762948696850582) (lf 121510599237829) (lf 679987)) (node (node (lf 55528894308389) (lf 138552693194836) (lf 55528894308389) (lf 55528894308389)) (lf 4362592303) (lf 68725718556701) (lf 14093884496544365527102)) (node (lf 7181017131) (lf 55530505150531) (lf 16712081641) (lf 3424537))))) (node (node (node (node (node (lf 1335443) (lf 3522847) (lf 1335443) (lf 1335443)) (lf 129204361732267) (lf 55531042086981) (lf 15638012073)) (node (node (lf 1237015) (lf 3342685) (lf 1237015) (lf 1237015)) (lf 132504104607917) (lf 129207314800843) (lf 9298240007368016167084)) (node (node (lf 12684894365) (lf 139648178307096) (lf 12684894365) (lf 12684894365)) (lf 101717107974297) (lf 120960776315028) (lf 8121147447)) (node (node (lf 99517145063587) (lf 138553095848026) (lf 99517145063587) (lf 99517145063587)) (lf 69823350956063) (lf 121510733455517) (lf 141304358985919))) (node (node (node (lf 13691617436) (lf 3162411) (lf 13691617436) (lf 13691617436)) (lf 7315234853) (lf 1026937276696404162) (lf 61030076801067)) (node (node (lf 819742003801809042) (lf 3342701) (lf 819742003801809042) (lf 819742003801809042)) (lf 12282405043) (lf 15906480331) (lf 132507192090831)) (node (node (lf 10805829787) (lf 109963242962996) (lf 10805829787) (lf 10805829787)) (lf 136902151184537) (lf 66526426767385) (lf 1153058409375531192)) (node (node (lf 30239724216359) (lf 139653681234026) (lf 30239724216359) (lf 30239724216359)) (lf 1144019871287656622) (lf 17114587355) (lf 141304358969585))) (node (node (node (lf 10134659219) (lf 3359035) (lf 10134659219) (lf 10134659219)) (lf 7449485359) (lf 48933703852101) (lf 62129722712141)) (node (node (lf 7969714099905612644488) (lf 3408249) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 103915996995733) (lf 13893198023) (lf 62129856946257)) (node (node (lf 106113677910169) (lf 136351656640566) (lf 106113677910169) (lf 106113677910169)) (lf 4362575917) (lf 51133398278219) (lf 17114816731)) (node (lf 26940786647049) (lf 141300197744817) (lf 59930162274341) (lf 3227907))) (node (node (node (lf 10182981046451145187346) (lf 3342663) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 16040452263) (lf 8560226109437932765320) (lf 139104396091627)) (node (node (lf 119857371898002) (lf 3408255) (lf 119857371898002) (lf 119857371898002)) (lf 93696104730988573316399126) (lf 5704933395) (lf 9445818464107209818288)) (node (node (lf 12013838499) (lf 128656283091016) (lf 12013838499) (lf 12013838499)) (lf 139101174472877) (lf 1126021967399051418) (lf 141304224522429)) (node (lf 97318121808009) (lf 6644359235) (lf 15637995687) (lf 3162383)))) (node (node (node (node (lf 40134926082057) (lf 3178789) (lf 40134926082057) (lf 40134926082057)) (lf 128654538801323) (lf 112713432342723) (lf 136904835899593)) (node (node (lf 1252017190694215698) (lf 3514795) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 1080969475564880044) (lf 1053962173398221003) (lf 9298240007367613317292)) (node (node (lf 14832607389) (lf 109962437656616) (lf 14832607389) (lf 14832607389)) (lf 136902151184567) (lf 14967054487) (lf 25233924214)) (node (node (lf 125906229436579) (lf 1966192) (lf 125906229436579) (lf 125906229436579)) (lf 8523341871) (lf 139103053717661) (lf 140204578824415))) (node (node (node (lf 1433759) (lf 3440943) (lf 1433759) (lf 1433759)) (lf 12684992683) (lf 179225630408775) (lf 138004750246123)) (node (node (lf 48930482233365) (lf 3408241) (lf 48930482233365) (lf 48930482233365)) (lf 12282388627) (lf 14832738501) (lf 16175194287)) (node (node (lf 10671579287) (lf 131953475846196) (lf 10671579287) (lf 10671579287)) (lf 9150449853405433495704) (lf 16711885001) (lf 8389615707)) (node (node (lf 11342766243) (lf 138555109113976) (lf 11342766243) (lf 11342766243)) (lf 1581121) (lf 17114587343) (lf 141304224751809))) (node (node (node (lf 12013723795) (lf 3350935) (lf 12013723795) (lf 12013723795)) (lf 4228243495) (lf 12101460473106039078920) (lf 59930565189677)) (node (node (lf 7969822190145161560200) (lf 3506553) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 103915996881045) (lf 16040714439) (lf 1657386792662171696)) (node (node (lf 105563922088088) (lf 116561118134336) (lf 105563922088088) (lf 105563922088088)) (lf 4094074909) (lf 104576584825608357357961290) (lf 68726792364093)) (node (lf 1333091880732491784) (lf 141300197728417) (lf 1603340847750348836) (lf 3449251))) (node (node (node (lf 117108257235091) (lf 3490121) (lf 117108257235091) (lf 117108257235091)) (lf 35737416622121) (lf 1663051) (lf 130307900350669)) (node (node (lf 4093878299) (lf 92369177608216) (lf 4093878299) (lf 4093878299)) (lf 105015777091735) (lf 51132995624981) (lf 974947)) (node (node (lf 801734203301724323) (lf 139651399532616) (lf 801734203301724323) (lf 801734203301724323)) (lf 864795044384964764) (lf 1810525) (lf 1139548160517701820)) (node (lf 6789194545579406164104) (lf 13624729795) (lf 15570878630) (lf 3293455)))) (node (node (node (node (lf 13423018121) (lf 3211559) (lf 13423018121) (lf 13423018121)) (lf 3288703019) (lf 125907840311491) (lf 136905372803241)) (node (node (lf 10268893331) (lf 3457381) (lf 10268893331) (lf 10268893331)) (lf 434227) (lf 6241787981) (lf 62129856929839)) (node (node (lf 2214846487) (lf 125355600674856) (lf 2214846487) (lf 2214846487)) (lf 106115288703145) (lf 14899937430) (lf 141303956185305)) (node (node (lf 125906229502117) (lf 128658162139236) (lf 125906229502117) (lf 125906229502117)) (lf 106115691372719) (lf 1135028616763637916) (lf 1153061709118554334))) (node (node (node (lf 1204243) (lf 3473717) (lf 1204243) (lf 1204243)) (lf 15906250925) (lf 13893181639) (lf 1126030764565946538)) (node (node (lf 88520954929301) (lf 3359091) (lf 88520954929301) (lf 88520954929301)) (lf 1387141674136125476) (lf 6376005711) (lf 16040943823)) (node (node (lf 14966579351) (lf 105565330604086) (lf 14966579351) (lf 14966579351)) (lf 11584834534455200006170) (lf 119311307448473) (lf 1040507)) (node (lf 100617059360931) (lf 1441187619047604256) (lf 6778806339) (lf 1157564759124410560))) (node (node (node (lf 29138736029715) (lf 3473729) (lf 29138736029715) (lf 29138736029715)) (lf 11879702699) (lf 128107668906183) (lf 62129722662989)) (node (node (lf 6107127827) (lf 3375485) (lf 6107127827) (lf 6107127827)) (lf 846776247694688404) (lf 62127843418185) (lf 141303419363561)) (node (node (lf 6644080675) (lf 128655746220096) (lf 6644080675) (lf 6644080675)) (lf 35738221977645) (lf 122610379350219) (lf 14020088513050138345532)) (node (lf 128104447402149) (lf 9445602264933595545760) (lf 130307497435301) (lf 3383707))) (node (node (node (lf 99516339658901) (lf 3375445) (lf 99516339658901) (lf 99516339658901)) (lf 62125695672361) (lf 12175328513094859710530) (lf 139104396091621)) (node (node (lf 4093878293) (lf 116558433779736) (lf 4093878293) (lf 4093878293)) (lf 105015642742935) (lf 12544182333624451366932) (lf 1007699)) (node (node (lf 55528894275619) (lf 128657088397396) (lf 55528894275619) (lf 55528894275619)) (lf 1135011022027194524) (lf 68725718605901) (lf 14093884496544902529118)) (node (lf 8560118009301034123400) (lf 46734143692867) (lf 16712016101) (lf 3277077)))) (node (node (node (node (lf 147339658756124) (lf 3408169) (lf 147339658756124) (lf 147339658756124)) (lf 3288703013) (lf 125908377215173) (lf 1925227)) (node (node (lf 100615985488019) (lf 3391851) (lf 100615985488019) (lf 100615985488019)) (lf 3691405347) (lf 7315628109) (lf 69826438324271)) (node (node (lf 4228112411) (lf 138549740404776) (lf 4228112411) (lf 4228112411)) (lf 136901614280873) (lf 1777753) (lf 140754200363224)) (node (node (lf 1026919682631049378) (lf 139653278580836) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 140200686117023) (lf 69825364451359) (lf 1148555359906676926))) (node (node (node (lf 5570207763) (lf 3408183) (lf 5570207763) (lf 5570207763)) (lf 8707709976289488486564) (lf 13893165251) (lf 1126030764498567338)) (node (node (lf 119307817394325) (lf 3506547) (lf 119307817394325) (lf 119307817394325)) (lf 1387141674136010772) (lf 14027448523) (lf 17114718415)) (node (node (lf 35736342732825) (lf 1490998) (lf 35736342732825) (lf 35736342732825)) (lf 11585104750432842235930) (lf 1794139) (lf 17114833147)) (node (lf 819750800968704162) (lf 141300197744829) (lf 1876069) (lf 3162371))) (node (node (node (lf 46731190542357) (lf 3178821) (lf 46731190542357) (lf 46731190542357)) (lf 11745452199) (lf 128107668906181) (lf 68726792429645)) (node (node (lf 120407060603027) (lf 3473789) (lf 120407060603027) (lf 120407060603027)) (lf 11437512784544503578662) (lf 114912791199944) (lf 141303419314353)) (node (node (lf 6644129827) (lf 139650862661696) (lf 6644129827) (lf 6644129827)) (lf 68723570810925) (lf 138003542139035) (lf 141304224768221)) (node (lf 101716168335497) (lf 1597507) (lf 129757741613220) (lf 3244301))) (node (node (node (lf 954848893111279762) (lf 3490133) (lf 954848893111279762) (lf 954848893111279762)) (lf 106114751783081) (lf 129206375243971) (lf 139104396091565)) (node (node (lf 10537361557) (lf 128653061865496) (lf 10537361557) (lf 10537361557)) (lf 855785096552431766) (lf 121510599237781) (lf 13651140118577370775602)) (node (node (lf 55528894341157) (lf 139652204838996) (lf 55528894341157) (lf 55528894341157)) (lf 4362592287) (lf 12839352759550854397980) (lf 14093884494345342271550)) (node (lf 7181033515) (lf 55531042021443) (lf 16175145161) (lf 3490073))))))
set_option maxRecDepth 524288 in
private def p2450056 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x172a5d5c5b50b952ea639f87a30ed52e9e39f87a30ed12c0e2e58b0311252e965c0840514b921661da87d58faa21624e0c9c111292e8e20185c897430dec1704b9f8c821dba5cec72d0c961d4a5cdc44107e12e6627284e713bd2e5e2fe87ad0e412e5616f88410f9e23a43bc4b938b6a190c2e447c391aa1f0a5c8c29d05c51f763ee802c971f0a54170405d80ba0ae25c6c34507692e2e14b8345056d2e263218b80970f0dec16f4b858c0e17aa3edc7db003d270e4e188c897070d443aa4b5d836a2d725c0c4050b912dfe1a887528f8329742e447bf8f821efa5bec70d00c22dee46787d309e92de61ac875496ef018415c4a9d8b92270c44a48ab8e922a72350c02d0d421fbc44588aa96eb11d423889de96e7294c2e54b7187021df25b7c6f300c205f415d487191a621c21b9c3ed094610a21b8c37300420dc2545c7b116da298433e8a8a96db1db43b58b6b8b1e2b825b4c72b0eaa235c3eb88e313a12d9e02780a696cb0c2c5b1c1b503ed29861b48a6096c312b425485d896bf1abc0dc85ec96bb0c2c17c4b5b93fe122a596c44316592d6606e856496af12bc2114b5588822d442f5851d0d5e1ab45a9c0a500692d460058441169f17ac2f786af037d2d362978962969712bc2144b498d5e1ba25a2cb410d021a0c5a24b47968219fc33e8b4593ce009c5a1c3690ed92d063b4876b06ce279a59fc00f01692cf6094813507b1279e2c589e696770e74359879c96730d941694b37887217aa59ac52d0a312cce58e84f6958304242598ac096630a0c0fc4b2f956a1c32436c8b510d92c5621b851a90672c544194b2d8d5a17aa595c6410bb12ca63488b278eee2c9647187d7164723143874b21834617ca58fc1bb05f92c7638a8b1b90f2231a58cc239004d2c5e0d185ec962b1f34463870e96270c843914b1186421c82587c1a305f92c363a88b0b949e235a584c5330e49207e46d881e960f1c241c2877a93d327a43bb4b0590662c0e3e68b01918e1c52534c31714d11fc61c6877a8f9700b43e587f095ff0d4419d4afd85521c0a57dc6fd09ed2be63a4870295ef09ec0e74af586121c92579c679004d2bc61b2876c904b23440e587d510492086465882095df293c4484aed827209941d54aeb91c61f5c41882ba95d3181452a4ae794ba288a572c41f0bb12b8e33e86ea95c319f45604adf873629ba56ec9c110692b6e4e0887a95b306d42f64ad78b5e2b5635f879695a710ec2f5487f836a21fa568c265006927a64f488e2959f17f438f4acd8b3a1a743c04acb86121c8a564cac510a52b1e18d8722958b236c4194aa9955220c2434c8691587236c4494ac18cfe009a40ec83d10392afe46787ff911e1ffa55ec43b0a312aee301871e9573185438f4ab78876146a55ac7cf11912006469880095671f3c464870e9563186c52a4aaf8e0e1c42556c77b097a1de23f4c02d01b21fa4401c8d510052aae23c83f095531f5c471877a954f0d9418183d690470a241ed47d190460ecc3e88856954b10840134aa3854e0c2417d4aa186961d5254fc7d110452a762d284870ad92a6e20a850495331a0c0134a978f522a563028a93864a1c82548c30b05fd2a3e3558798951b110428e4a8b8b1a1da2544c755150f231c542c8db11b12a0e2fb85ea950314ac3924a7f8a561c8a500ca0111c529f62958a7b8bee1c9253cc31b0e4129de297871e94eb20f44184a738e86159a538c59b0a2d29be153830305f529b614e82de94d716a428e4a6985120f72533c8c70e2129961a2833890771f5441d4a63864a0a240fb4a6186ce009a43fc2a7060a0bf23e9c7d310fd297e3d7872294bb13dc44bc897116a21f252dc2bb14b321fc447883894af21a443cc8db10f1295618f872494a727bc41b4a51918a293e47288e2949b17344fd87129497232446588b09493169c28e481991862062523c30f0e41291619c88478fae211a521c7af14830c3c3914a3f887628ca51ec52b147717dc38f486f8fa621ba51cc66d0e821daa51bc31b0f661c8251ac43b0bdd21964618864946714a428c4a318e2627e64fc8832945f0a9c18482fc945b17fc2f84a2b86ca1daa514c43b0c0617ba513c29706a20ada512c4af004d288e20285cc944310842808a1f85ae28761b1836186c2009a50dc73909c61bfa4ffc4a513fd28662958516942f0a5447188e90fae1f3c418885110820ae41da80ab05c128562ee85db096219ec0134a138bba176c25884229423133c5024a0f8b6a190c3154a0d835e18142f74a0b8d4618fa504c7050ef1281e2da864b0c512276472889c940b09a401a4a038f4e1e5a500c8e5103927fe253876893fb1ac43d1879693f7224c4fcc8db118d27de47d80611251271e4e3800493eb0adc4f9c1710bbd27c646685c913df1f4444b49ed8a3e14524f5c7cd10f213d24f4c7d710ed2776002817f13b9279e2c4802693cb129c01347dd8fd21f1600f87c50fb9278e0d9826a8f7f1efc00249e1891218f24efc00513bb007c3df88d30fb5276e462883d91ca20f24ecc7e711a621ca4ebc6750ce6009a4eac48713a716ac2b149d18e120e343bc49cf8caa27361ac8752939710ec28a49c9880a258a4e3c02d0f8623543f449c58fd200b24e1c75113831f3c46e49bf87da18d24dec09d0a3126ee0da85ee9373061c16a49b780f214224dac0ff004d) (ReplayFast.packedGroup 6 0x1b92679c07b06c60b4a678c9430c962502677c70d0e0a1c1c4a54ced801e073a675c12d029533a633d80270842177a673c26304ce05ba672c1b90be5338e64d863499c300cc2648cdf8c7e08c41064cdd899a13241f84cdb87020e3449b4c6b8ef61fc46354cd399a633664d3864b133d335e3f889451766250a66ac13301c5334e4d38cc9133d334632585c8999316d42e449b5999226843258998917f1d2445f89b48fe31c243f84ccf9322258c29388fa999b10442324ccb85a60b64154819a9993191432a8996936b1064244850b0c6a08c42b5866f136933063988cc090b718d4264885a998f14240868504998b0aac38148bf8b0622fa661c0a305f533063a9835112512d1e146823711cb08ac31b48db87da105446548bd800e0aac45e44578bda17cc22b861c91ab0d44398865511862b743a948d38046038a465c63504621a3a42dc85b0c6e177c42ec16510b9230e0be8a269183142428384af117f155c2c38231004d22f603a88bb85aa0b4c11c819a9173180c39248b7852e05f415b48a986f60eca447c2ad055e0032445c48907e1220e3078724846318d4118863e90bb08b40cc485b937e10842458634909f1d0c5a3401f909e007a016c88b0059001644580048fc322a43f047c991521f223e3c8c30f8d204646188108ff3230c3fc47f591861fd2414c8d51051209e4698826902b234c40a47ef91961fba426c8db1171058646d81609093236c441482f91b621223f6c8e50fd9049642d8124901b216c42643e9911e0fa237fc8c10dfd201e45f86fe8fdf22ec37f47ed916e1bfa3f2c8bd0dfd0fa642e83e884ab20bc12a4161901a0582092c807024900b63f7802c8fc31fb4016401f8fca007a3efc7df003d1f263f0801e800b1f2400247c78f8e001250dc5b514352d1e3d88b4696e31cdc5b84cbf8c222a4a634c2ad18d10266186809896771eac59d49d18e6e27424fec73f13f927563a489d4997b1d143814cbb8e562732503c72d140d2f1e3078bc693c31d244f04c37894630da65cc6110e4932de00980cc996b121c2b14cb3890e18f2658c4430be532be4718778995b199c3b54cab82920f72654c6e3098a1baa653c4870d6e18d245ac3eb0bdd228e45a88a291b323643884ca58026033a651c1a3085a17ba650c8c5149e2eca64fc2b7106b232c41a489f91b6227a64ec66f0c6a128c2ec48d991b2231a560c76b15821db264dc6690cd6009a3f3c7e700593266226844f07c21032128c25304a20b7a64bc0f905711f8e00f888b0fc5325637c85c899271cb4648c6450ea5323e60b82e2991b1cac3a947c38f860012430c8c310c10916122824305bd322e02a82b89913012407f8082990f004c0624c8591c61b3a46cc8db11b21d4a4ecc9d90059320e219851899030d0c0b882b698ff10cc28a4c7d8b4e1e7a63dc6110e4131e61a1875298ef1b3c3a98a85115d2bce20e85d88d0f190431b467b8cf62bca342c685004a1a1a63ac72d141d31ce3a4863698e306d417c4c6f853a0e3419d4c6d93a21de4635c381126d31a60dd830098cf008c010868898cb16143b68c638ace158c11e810113fe009a1d4c135027228621d3c3a9005e0e9a5e9cbd313a1318648a898f132a09ec1c083b298bf02c448a800f12c531764fc82b698b7163c2c6802698b3008c012836e98af04e41d54c558f4e1c7a629c2d505a2042c03f40998732026417d4c518696255a627c4ad09bd313614e8b869897185c5d848b991721bfa624c1890bb5295e52b844a90d321a42254c45988a1cfc3d386ab180e2b3c2fe87990b62311e2868ad10be1311639f85af13f92ae62978ab8988708d41b74c418a56141a50dc405143617244f788bc987f04d428e4c3d801230ee0058c04987304042b547e791a61f9a61bc3ed091930d60858ae098670a5c15b4c318f422fda617c72d0c961d42616c72b0ea130ae3208c2984f61b4a613c655080a30963a88adb09e521ee465887a912b232c44a47fd91961ff2611c7a90e4530861c682e0983f1ecc5674c1b852a306c5bc486b919621aa60ec5291395306e46e884105c1211642d8844983310b460bc0870a3930560ca85de98271ccc3bc4c1180a2038a4e1c72b1385303e0048441014e1472606c2a70e05302e19183d298130a745d04c078f461aac5fb4c0585621c0a601c087143130060d785ec97ff2a1c38a4bfd8bee17b25fdc5270e292fe6026851697ef1cfc3cb48b3916a22ca5fac52117e71c3458d84f297e306542fd85dc97df2c7427a4bed87021de25f5c64317552fa62fd85d88fd71fac01649c393861c325f3cbe1150e1c325f2c5f50bb12f8e33b8ba897c31cb45efc6450ea1207e40f88d897bb19042ed4bdb8e621d525c1c73117052f66043805297af1cc45504bd58e1e19544e14bd38d9a238e47188e511592f46220851891930c5406647cf8f9e232438a4bcb80aa2f2a5e7c07505ad2f361968079065d2f2e1f98508962714cc5894bb38e662eca5e4c43b0c0614bc2354bc78a5e1c925e2c06105752f0e4748841919621025e0c17d056e294c5114b7d8e0a1c3a5bdc52516f92c8e5bd87128faf2c8c3eb88e317792efe2928710977b0e043bd4bbb841a18fa5dcc27b03992ede13d86ce976b10142794bb38d261dda5d8c31f0e412ebe0dd85f2975b06ec2f748938e221f3646387cd1126)) (q (ReplayFast.packedGroup 6 0x345c48c4d0d906a2ad415c871100aa340628f8506990309343f44c638e861db4631876898cb275c3b549e98e8616143b68769047a31944f4866d0d02009c080810b0ad6142c52dc4c9186d27a63a185850eda1da411e8c6513d2042c01389ff0ad6012466a49e9847a16143a185070a1614d42588425004e0fb461c4161925205844c98a5b132220cc6868973122a260469b898b09c6265414b8d0113d2320415d8171164614844b1870f118e21e427c83f30bf21772640c9810b3e16744b989151a6e262c271829700b632042908963156623a438788c7109a32844c685f91a6532862cf859d1aaa3282640c2970e22231c4628879109a293c27983f307ca32844c6866d147232042ef4ca18b7a1f0c6a889c493d334344b98981122a34dc4c58d011a76138c4ca82971ab60aec15c817106860d3c51c84bb131a14844b18ca10bba2b4c1f9869113d213e26adcd0d12e6260448a8d011a762654031806111f612ec28f8b250ef61fc41bc8381127e254c1868d39813a0bec15682af1a472f4400644bb89c61c4446388c510f2212452784f30aa2153c3bd877701aa124c25d8d229a03245469d89950ade15c42ba87c50e1e23144688d39149e1f542ce859f1a0227144c68d51871e1a7c5044d39932a23144688a4f0faa1dec3bb8d0107220e3c4c6869d138934de271829702fa1c3c4638ac310f22b144268d3b057616dc2dc85b500c6016c4c687bf0fb615c420384f30b9e148432b8963131e342e21d85ff15771a8c2f54a5b82c225cc4c084e3122a264c4ca8d0d14b62aec4c58d2711f6018469b8d0b106220e45628a4f0fa61ffc42984f709ea0fcc2b78d01131a17dc38f85dd0bb22d3433b823b001e263c0cc80b10d26058c0b380870ef227441bc8301127d342e271829705760ae40b88343068a28e44a9898d1a1613d443b8a4f0bee176c5238677127e263c34989d09a170a5c15c834f0b3e16742b88545052e0aec15c817906861f1451c89c5131a0e3c0ff869f06821de440688ec9577245414b8aeb106220e456287ed0fa6214c2da898d1a0215bc55d88fb0a661c8c56783271a712aee03084f50a3e148c55d89629a031d04685876d0ed2254c1a1866718c12bae0be8297057622dc0308953081a23ea52dc993052e296c4c58d2711f6018468088e910f620d469b84f50ade2baa69bc51f0a461c7c30789629a0317dc69b4aeb857605c415c834314721dc44c68677131e2ecc2fb88e90bba21ec554c3f309ed296e48a829702fa2aa44a98a5b0a3e1c8c193830f11f624fc0308aeb0fe1296e4c989151552254c14b8d51131a342c2b7817d1a02239c3f8893f061e1c8c2998b4d11f610140308a5b09e535462da87ef11d234dc5d98d4f8bfa263a69dc2971a75349e2998a3a973305cc0bc8b989a1f14bc55d4bcb89ca139c3df440d8a66343a1a6c5f712a90586686840d132a264c48a8981131624a40be82971a9e264438788c7119a2b0c5628a9f116e30cc4a9834f069a344c4c685b51a4e2f2c2e5859d0b3e14b4294864d11f6258c3ef87db19da058412187e69a9f0a5c48a89950a561c8c64c8d4f131a1d046898953070222dc1a28831158a211c527885306721de463081fb0d22199c31b4d4f8a560a5c48a817d132a16d45e5883f10a6239c6a78953061e24fc3f8838d05c2300e2cd8c029a9f0d142fe8c609a8f13ac3e343e187c210c20b0c5b5052e21346aa84eb0f8e05dc10081609a4f05f42da870f118e23145618ac5149e172c6938c32993314ac38f4bcb95862b142e68bcb057510366868a3d1a9e166c4ca8993122a26044948b5b0b3a167c4c68c1d052e26442df870f118e23344628ac51aaa22cc4368a4f081a263c33b85f51a8e217e2ed8d5112a510364b184ed0d261de44e8838f127e1f9c3e5885f10ce10c46ac88fb199e003c64c844b09ae10326acc52d1aaf027428b4d558b7613a44264c99852e1b44366827704e2191c3f3885f0fb632641a781c7056d353e6a789949aa714b42824d5182e22e2a6a7ca3d1a1a264c4c88b5b131a3284592877b0eee2ecc1c08691131e254c5698d46994317d43878ca1131d353604e807c9a9730cc0b885da9a93307451f8ad309a204dc2d94d478cee2cb42ec8d4108421bac5308d45850e316c3b84d438bba176411d81989a832d8426f4d3f861a34f604e82fa9a770d340bc82b696b71d043368b5b18b61da269cc953068a31825adc6830e821dac11c822f0bbe18dc31e841909962d6a69bc77b0fe20e0449f8a4712a534d61f981710bb934ce3a0866d0ed21dac2ec84af021e164a698c7d511d934be13d83b29a5b10641f84d2b8982137a694c5cb138a19343e24d278ef61ddc34e864d0c9e0d3c692c3911a470e3c3ee4d219a26268a68fc5fd0e41347629c8d1b862a1c8a68cc0d713bd345e5d9891a9a2b14e46874d138e82342c2c7858d13ae29843b54d11852e2132687c3270e4534064c9891502fa3402686c7370e7a2622685c7410ed21db4684c36913ad341e3fc87ea9a0b1fc442688e69a030a5c43c8ac5109a16dc2dc85b5131a1d0414b82bb1866018c02d8343069a1f1c3b687df0ade3402681c7c91015340620384f295530e0455488b7868a22da31dc2070c7533fe28483eb0a3133f62d78cfb8b6200d267cc4c3099a11aa67bc37b06960eca67ac45b08be) (ReplayFast.packedGroup 6 0xa5c1c0834517161de45568339067605cc126812107f5325e336876e869f0d3c64b4b2f965e212a6e4c7751b621b346e3c49f0f89371641482029b87027428b85310032027418680c5079236f26e0c66d0bbd017614b834f00b936fe1868dbd813a0bec17f8c69055e06f40068d81088229aa6ddc1fb18e536e638889f91acd05860b089289b6f0d4c3a9821d067136c61c8838f1389308614e8c209b5b0ce419e82a501b1369625084de956717f45594d1b8a5e272a660c749156718d43708b2d15a636920b0c161132905e668d88fa82c324540bc829702c20d44398898119822acc418883b108e293c470833b0ef615145c14ab39982367c5598973118628f44c54ab3956626026cfc9810e6226446d88351052e2e0c5be88c7118a20bc527833b0a8a1dea660c9810e620e341c0893f12a600fc1878ab314fe25ca559c29706a215cc5c18ab311b900fe4c88dad132236c41a88c3302e60a5c15c8d3b1322356c4c0838f072233045c1849f0af21f143f189c5105a22942ce8db7007e367c6aa86630d322c9a6dbc8c716f900fe417803e82f305e44ca4db5823a010406c4da986a20a5c522c2b900aa2e0c2b78c408fd3047c6b4403f807600fc19f884d0496369a0bcc1790a7e058439889151b5203b614b83511b5e264452288dd11ae20d44238a4f05720cec3bc877b155a03b401d8bdd02421fa2522c29706a22e0c3a9849f148a15fc07880f9067636ce15c8835109536a61c08953071a24fc4b98daf1b522642442c4d7089915fe2bf87c9110936be6d78db191ba2ad45be4daf86a20a5c5c187531b5e03e46d682b89b5f127c2bf8887003e34ec6d6c83b11a22df2522c297148936ae3048a469b530c3c53f4da78c4a080a6d2c48109bd368e20f85e09b43107c2824d9f986634ec0b989de9b3710642824d69852e34ec15c87c90076201406c4a319916141a393ca311a7505e64ca81610e621c9c48a8d9702f20a5c1a88d690ef62acc4744d69852e0d44090833b10962ace41a82b911862aca0bccd97122a14fc0bc829706a22f746b4877897bb0a5c1a8869b049a263c19c85fd1096203441a88e11866230c3a9817117ba262a0bcc9150a7e366a00dc29711ba235c41a87ef108e0cec19c815f0c4e080c00d817901b2367602d82bc9b370a5c1a88d99155a35a647488e7106a2a144178d671a762e0c19d857b1ad220043ed4d99852e0d443f087e7100a36645c187530af615f43ed8a459a76087452288309b330a5c46e88d7106a211c6b4833a9b2f0a5c1a88d95118e2314542882f149e1d4c19c87790c8218840fd869118e626326cacb7d1321364631382029ae3018c15e4d69852e359c15c805b01b1340e273805b09e91c9e0b0873107220e341c08d71127e254c1878d6912a6245414b8351081a23ec03082b9107623845c187530af615f41a88297057220e43ff8953061e340c4c588d50cc2263c3e2880902862cfc4b18b4d0c2a1c9a681c953061e2f1c52389630c122cfc4c781430cba340a6bbc5330e4d35c648a838f072214fc4c88b7d1a4f0a5c1a888c7118a2a14562882f17061d4c69d8c331ace0ae424f817300b613bc3ed87df0f8e1fb440088270b760364101833e87f71f9c1fd89c482c305844944d178b6a24b2686c92d0d2624ba631c05f01692bae3a1876d0ed61a0c4f343fb8fb60fec3e149e98bfe2b4a42cc5b90b6e1f0a0b0c161052e26544c987370e8621644b9858513d21db463189910686166c6868d1690b3265448a82970a7e2bac4a9834510b2223445b82b91567262c0308d2711f522361a283810e6e0a5c4188847149e0cec19c87790ef6048412684bd0b431f2c44685a090b3264459289950e6e2454575895307021dec2cd87790d220d144c88d5b13161d0c6b88c630ed6279c11a88590a42258c559885518c2182c3714859897a0d143888d7711a2046c42c4aeb8e862d144c5817d1b222d046b68641131a16d42e5889b10762baa6c8c743168a262c0be8737052e26446ad83430e1e231c46688c5158a2a7c52782bb00c223ec6c88779109e35b46c9c98f0d2626326c8c379071a24fc18683d504da07240d1809d05fd139627284e70f85363e5418d8d8882284a6c5c1690419362641f88e71b0f0b843bd8a71810e29c26b6cd6d13ae2d026c2c95f06f6252a68dc5331a35360e04e8abc9b0335f428e8d7f8b4a00d255ec531157935f622180349af703442b34d778e8614fc6bb43e587ca21326bcc24d068135de38888c7158a359c41782970ed61da41a1856f06760ce46408d0789ce016c59143fb89ca0fec279408f85c20944683808e9aeb13cc1f985de96831d0c5a04d73880a173a6b8cd710d06279c6314d7198c6162c57089d71adf266434989969adb1d0c2c58b429ad708246394d698a3e1c8a6b3c297069e018c15c4d65861a24126b1c12d07b135863328d509abf19c42ef4d5d801e113a6a8c5f50bb534a622085f29a4316d434f8d289a2f345c3a185850eda0d0c3bd83811aa234846ad8b451a26213c4cb8bb31331356e0be883318653486690884f176626a26a8c7430b0a1db43b4823d0c82256c1b78c630202042c2b585070a16132428f83f3186e1c4433688c712aa2b0c699c17d0b9d345e3a185850eda0d0c14b891d1a2e343668688e89a2f1614631859b0ef60e044868d13109e))) (q (q (ReplayFast.packedGroup 6 0x262c63985f70e4d31861a8829716ee20c441d884711c20cec5c181210ae636623fcc97306a20a5c47488e7106a2a144178b830ea60cec19c8db70ae615ec2be86410c8a19540fd89810f921f8c4c6898b100a20b43a489e10c7a12046ad8171057a016c27780d90fde00a40afc15f1b4d13c627884ed06a21cdc14b88d501da262c29587e917062a146c4893f0bee0c3c39247e9852e15bc2a28c41067601546d944f186a21cdc3bd88e911ce20d454287530c8219544c585f70bb605c4513409182c200fc27287b9075e263c4c98915071a24fc1878c6112e61fa42cd809111f614cc2784091871a0e441a88737052e2ddc46a88391076262c3ff88e117061d4c2bd857d0cba1f7c3e487f91016050c5e389630a4602423f4c973007e0e3449f837902c213944c983510e6e0a5c69d8b7711f61fa446b8a4f0eee1a44464809d0a66006417d8c690196012c691488382fa367442c47e986a224544b98d3b071e1cdc5c187530ae615ec2be865d0c8a349434c877711ce20bc3f4453b8a76220a3f4c7e3105a0d4414b87e89a770d4439b88311076293c470877717061d4c34c857b0afa19746924c61807e058427287b9071a24fc187898f1326245446a8a7d1315139648a8737052e1ebc3d68953131e0e041a28c6110aa214c4288835105e293c69d8c3306760ce43bd8aad0ef205cc090824d138a1a4c6e2401b852e235c4238339049a0cec46e8835005a1f844e2882d100a006c27384e501b205cc6b84d5b8bb6177c307842295bb2b745c14b9f95ba0ae23f4ca270fd22e7a69bc5fd0e49349e2fe8a80982f20d415c4b9f867e05cc1014a4591d2239c41a8a851489276e06580cd020a0532464c60315a5230604e8533119122e629d88b8917f0e04442c3451a5d216e42d8562807f00fc4c842eb8cca176201fc2eb0e6e245401f853f110a25cc6ca8d9707220e3c693403f8e6e00fc6cf488589da1cdc29f8dae85d70bac42fc8e9156a1c3c4c8472790ba176a1fdc44100190fd6157870287c3209c10143358bea19dc2ed42eb852e058419a8993122a2644175859b07c223ec6ac852d127e13c428b808705c2276c38743e18b360f844c0859d0b3e0fec49f838d13a202a44c88297183a258c667800f0e261c9c46388cd118a2b14436883d00ba094417082df138a021c04481a50f8a14743e1842d07ea112a1fdc59b07c226042cf859d07f502460078b3f0166015c04843fb8152264439b8297183a258c667800f0e261c9c46388cd15862b14436805d117e26346aa88850ef20fec349898b131e1ec433b85f510bd22161c783811b621fac4a987c510ca1ec42188885131d22fe3a08703055e0ab400684410a3a029417a85f309af1adc35c803487c302a44c882970e8616142b185671646141c285851f07e60fb438988c7119a2314561886d107a0f844c5841f12c6003c225842d09ae24fc1c68c1705c1135e28e80a3001a115e156870287c3356c6998343173d0bae4c8873702c21fc43bd8777127e0de41c8838f07021a444a987b1131e2ecc34c870f131a36c43f588c7119a219443682eb1a6e23ea175c915158a34ec3d8898f0152017417587c5183a258c667800f09ae11341f08d5c85d71d043d884570e060abc15682eb0019115e3a085850e060abc156800d091222fc31f82310ad6083459181bd08ae23026dcc42d1af3003c2254d398266014a1fdc69d07f52d1e591856a90b704cc2b542eb99c211042d985eb0be600bc09b812d05d62d1c51983d30c3a1d9442d4d37861a14b469c4bd18fc2202a5ccc1bd0be52c8e07f804900f912ee4178852869f0a5c1a743fb82fa348219ac737052e05844c98915132225cc19a87f10ef61ddc1bc838112a61ec44c78bb316fa1a644c688c71b621d045628d3b1ace1f142488a610976018429282bb02fa0fec4c5856f192d12ee48a8ac51a76359c3e2893f0e6e23ec186809d1b7a0bec6348981055e00342b884bb0a3e2f4219ac91512e60a5c0b0833500c214946dc87270e22231c4668879158a22cc15c82bb06860d140b8817d12a6262c3d8898f07f62c8c3a1875d1302177c2718aa8964715bc39b8c970ede263432086930ef21b3425b8dc887f705f44c58711119a22cc4638879164613ec5cc849d092a10043668dbf12c50cd62cd8973122a1cdc14b816107f626042ce859f1a6e262c6e18db90e4e1c4419a88c70ae2151441787c51b6227146bc87789b871cdc48a8d37131623ec28f852112c613c43bc8dbf8d2232862fc8ad289e30e346ab893e866b138c39b82970e22341c4638879158a212442684f319420fcc4c687410cda177c0b8885d186618f431b846f0d22154c19a877887f723ec2cd891512e61cdc14b853f0e8636fc6dc87270e220fec463856f15862b144178dc30ef22ab46408343068a254c3d8898f0d26263464b898b02fa0aec02d84ef09e221342e785b90b6e127c4ef4c81852e0ae419d833900b604846404dc38ade1d0c2cd838d070224fc4a985671912370a6e4cdb11b92125c3e24dbf8a3e14844e5896287f71d0c29f88fb0b3624544b98737052e1c4446388c5105e20f41fd89530f62263c6df8779155a1a44349869b131a1684090812306820b840fd893f18e6370c3b18c890acd36fe47d8379071a36fc49f43fb8e22231c4178ac510f2341c3938db90e6e) (ReplayFast.packedGroup 6 0x1e42834ecb85121b8a746c5fb1d192dce0be8b73116d3b2630b83130e41399e3a28e669d8f190c3144ec58dee14845da4ec38faa0eca760c10d16ae3afe004807e897712ec19c4eb985aa0b440858eb89d7b0aa475dc2d505a2176c2ee810b09623ae611e80269d6f1d443aa865b06aa1f6a75ac269075a00c43614eb38b5203842b34eb18a561412757c4b3021e009a6a3c4e91a8d3ab62b2812701fa038a755c4e30a42299a754c74113ae0db43b64ea78eda1dc4380850b0bae0b5a752c6011d4706cc2f64ea18e7e1e9456b8e9b1d3f00d42d88e9d873e1e6a74dc7a50e7e3a663608e97873a1e6274acc1d147e04dc0534e938f620a243754e918ef22ab408c824713892e1e4ae8b8712913a3e15582a9001a0a9c66f84a707da0fbc2f585f3037e2fc4746c6010d1d392e2908e4a9bab170c6ea4e8b8e1e27ec5c94e89871a274416f8691164137be6f785669d0f0a5416f4e8588be2d5a741c6b515a53a0625884249cff128c2454e7d845e083273dc10101c539e6116820c87870d941e18109020a1db473bc70105a539d608283d897532ea41d64e738212052a62ec707052a31743874e718d6a17ca737c2d305ae0c7c0cd4e6d82b206a23adc3590eb5277620383ff13b939ae0bd817513bd39a60bb829905752c6e58d84f694bb018452e4add95ba289a733c6b50f3135760078d5d1c9e112a732c60115b135c63d8876a94bb101452e8d7086ff16a428b412581aa0dfc0924e63814a0c02730c3d707a61b7c3da4d7182fa35c437d8a229cbf0fe42db85cc961f021c5874e5d8e7e1e8c3cd4e5b8f5e1c826e2c6051b8939660da82fc8237158c26886348233046408d877a9caf0bdc28e4e5587661d4c729ca8510a539463988752849f1eac1cd87988487093c121415b82b6054c15b424384860eca273c2a109ce2132727c4b509b139361fb89de9c9710145c086f909ed39262b9872f0ea92b3e3d68ace9c8f1cfc3814e4589c615cc27a4e4386ae0adc6f5c21f0765031e0638deb0a2d390630085ec9c7f20440c14e3d90a62a145bc47118a421c4271dc359070a0a5447488ed106a21043ea82b705be070e0e18e369c731d043814e3786b20eca5c6c37b171938d63498c129c671dec55685a09c632e7c3a94c758d2631d2717c1bf0be5223634e87e6872b1c241ca82e102461dea1afc35f111938b638483951c57022c1704a67909a299a714c6050e490eee16a83bb05ad389e271806114b1389638787ed1189388e12e828c9c43147428b843b0a7903ce1db80f30765387e29885169c3b1cdc3bd4e1b84e609443674e19836609fc1354e1786a2236270ac7310ea1384e0bf8357056d38461c982511411383e1c282de9c1b23145278bed8e6e2fb22e0ca850ea221e442685c109e5382e3958b788f9b1f343874e09826a0312703cbcb101e0602702c09b0299380e2db85b90f7d38060fa81f904b20a3a6b8c17d080a288c15d86f91ae137fe2998dfd86521c8a6fdc27b039122a613d88a89bf3033c0658129029937de33386349beb186c3924df3880e0ffc4ef4df18d6e337a6f7c4c90ad537b609883a49bd704b40a64de982fe2eaa6f3c6710cde009a6f2c07905a51a3601180210d19378e1b5836d004d28963b5876906d60db45124de18ed61da42ed810f1631211642286fe94971b34525870e9bbf06542ed4ddd8b6a1a4c2e48ddb976e2b0c45743b986ba04fc1dc4dd9912a20d46ebc5cb1bab1bec15b4d3b880a138c69d85c89ba70654338866f05a20b54085802693bb05dc4ee4dd186be19843a94dcf8b720a644264dcd86120be252cc3510ae60ae452c84f49b9716bc35f879e9b9304bc0534dc5836a0c4c0fa4dc380ae0a6c15c4dab8f6636aa6dfc5070a12043c552436199e60d8266fc70119bd36f620d81149b671a8c2f64db188422f922a8c4e30aa120ce41982b893f3149403087138e2627e415c4daf82aa08641014da782ae060a6cfc5770af23492406c80d11c136763e988069b3309cc1d94d9788aa0fac2124d958b6a2f025f5c17d17d535c652c84f69ad32e4c6adcaef176534ee4f787e4871f1cdc1c78c978d361de254cc6811531045e08b814298cb1d046324c6187e62e4a60dc57109e513c6278892897bb0c9c5e8c53314f529161a9888d8cba1d4a441c5050ff30fb425184248fd3166c60e47279646142a278c01b1329139629889ca838f107c08a416180aa142a08ac5290a0902be296850681231614283403f8e82325a00dc29702c21cdc01f891509ca264c1a8801b0f66254c1c0809112e602bc3bd8aad0ef22f74630811511ba235c4708835108e1f546b3833b076a04840a0cbd10281045639b835117061d4c2b98641111a22dc513898b02e203b630485da815f0d4414b88e911ce23b441a8a85105e1f546b38b8306760ed42b9857b022a35a2048c38106a21cdc14b84ed0122166c076852b0a2a28643f4842d010e2e0c60d88dd11c224fc41a886b0faa356445b82b9144e0ed41d988fb131601540e380af0a120fcc20f844b12c502461c083510e6e0a5c522877a8037058401f84e513260d4448a8737052e1ee44c7809109e225cc3fc877b155a1de434d8c6111f60c9c39388dd11ae20d4423833b0242271400d84e30fde14cc4418a7b13151c9e349898d0d220d4439b8b830ea615cc32086551302)) (q (ReplayFast.packedGroup 6 0x6ec01a8d7d001a372c2d7873f0f3a145428f90011176015455f8c1d18a7314c03f802103352afe48a88fb12c602c60078715157e02c2800c5af0a2a17ac3858ca10bea1ef429e8cf31a5a106423c8eb9004d209600788250e293ffe119828c9ffb181c2f84095813a02527fdc1bd07420be27fcc6bf0d8200d204ac095101e0c1c15382fd05f606f40dd83a3001a2b447fbc43f1fe53fd63de87969d73065c75c85de9fe733f428e4095860e0a9c04a82fd05f6203c7f8c3a315a20e846be85af0a39203e38289948493054c1248219101d3fbe0b5816703e53fb61558feb855200327f4c2590519223634f888c9fcf18047494e3780ee0b4a6e3c5730aa5203e0d4880f030503d61ac872b10aa23744748e37076a32ec5bc82231d2203d46e34ac987662b2415b4fe58a561452777cb6d1dde3f827f1c5350c2a31527f0c76b0ed216346f14fdf97d6294e52988c29fbb0e840de8f930e020be27edc18705a13ce63b687691ddf19f46f14d9f8e0a1cf446388c5150a293c1c78eef1b3e1a642ce8f389b3f0e44522873d1b3e1f9c75b4eef918a293c1c788c7150a291439e877b155a167c3f389c51dde3ada1f0c37b07c1082e10580349fb31b043cc4b378bf22cda238c4710fb92f361688bcd05ad1a863828a09155a1a826f5c2251bd53f5e14f81a51c1d3f5615b82bb0b9a03dc24e87de9fa7161c2c180269fa314b42844fcf80f23f36084850686c301e41b04ed78b6a3b5a7e5c4cd09a22eba7e4c7490c693f1e2d780349f8b12c4259850a9f8706546ef85dd09623ae27e0c9ad070a25620e6c27b039a208442a8f2487c31c1c1f0870e86c3379416a83610472043c1ba4fbf847a08ec16c4fbd80ee0c646654f7f8f321e5c56b81391efd3eee4eb86369f73145428e8531014d3d0e17e85ef1e8617b27dbc4cb1f6b15b452485631f67040c7aa4fb18a2e3ebe02380a69f5b17bc2f58fab84ce06fa7d4c5830ad53e9e7d389b30e5e26227d3c72b0e6a261a7d2c63d0c6a098c1064fa384c208327d0c5890b16378c6324f9f9d521da27cec41f1b4217642ee8cc7096608ec0134f9b898e0fbc2454f998c0a17b251ac60714693e5e05183009f2b06246734f938d821e7a7aac12f1ea93e462fd84f09f0f04e47c34f8f8bea17b27c6c57318593e2e290840508913e262fc85ec9f0f04c45394f858c0e33e27c1c1bb001920562da8e24901f20544074f8187463dfe1d0803487c323443ea88c5107a231c4178a850e620d2c14e8bd71dca2914536833b0672127c07886450fb6090c0ac83e09efb07ec11f4f7b8b6a299a6d2c0a10019282e6c58a0a897f12fc6d24f79871a0a741734f7784560a2a52bc00f14ad3dd637786ed15393dce3558a029ee32fb45858ee49edf22542e44f6d835e07d27b5c0a101c2014a7b4c1bd0bd93d9e2668ad09ecb3b947b1cb0b1d493d860de830f05f133462da8cd09ebf0a744914f5d894a12327adc13507493d662b685630206038a7abc0210b313d5602680e29ea71e6c7a187969ea325cc2b989809e9f3d342b68563020612ac2cc4f4d897e12842704f4b86e615b42b18103095e16627a4c09b0a2d3d1e2d786bb0f2d3d1635e87989e8704d45084f41802607e279fc26700693a2614e8e889c77070479d4ddd8c86377252cc4e314b1006e159801a9bd31c2471d4d8f8bee363a661c64f1bd116561578cc28b23164401185949d131c247444f3d838213c24fcc52513f13cee3b984f0984b1cb46124e178e62385a52cc29714b136de3988db680371dcc00d4cd78e6e335a76dc5211db5389e14b8e269b1f32846c74c6d8e6e31b279cc7050eed3b1e2da8ec69d4b1cdc5de4e0f8e12383a6d8c6791b6129163988a449aab1ce46aa4ce189a233825bfc73116fd2e262da8b88994f1abc75247f18e6e1fc2637c73718dd08763a48ca682bf08740af4d8b84be362a73ec16d1cf939e60b28e789b9301346e44b37966e00d2037c06f00a52c1658282b69e6f0c0c1cd82f89e6b0e345364f338e861c0a798c007031e314a797c60d1bbd3cb6153809d060e0bf2795c53108d93ca63048a369e4f1cc45ff8b7e9c631cc41a88e309e4b0d2c4544f2386422c22790cc41008e286278fc2250442072278ec16b037d3c6e38484f09e330c9c53d4d158f52345278bc3291c513c561a58ee51ca622a2789c17d1a66294c6194f1182ca066a787c05505b13c3603c82d6992b21e45618c949baf2b0c5628dd69e1718143904f098e7e1e945784f07801610a2782c5b902a6172a781c3eb0be5224e2da864311253c06520840d014d325664a84f29dff1bbc5e041ab902e06aa77ec5391a6d3bee1538dcc9c1b38343874ef982c6066a77bc6590fb532be3498caf176d3bd637385fd0f6d3bce33387689de303d41da4eef8af215dc3e248db8832236a776c57b080213ca60ac64118293bae2fb87209dd3063c16b4af7801e2bda595c8e911ce21ec54284f30ea20fcc5954adb95b63912773cbff0ea53b96398834b0ea53b8e1ad83b2896f12dc25e86cc9dc312242b147cf8f9e23a276fc5fb13753b762f985eb03c21872528c705070a2df45288c129db710145264afb85aa011c62949f993f2018457d4ed98602078417d4ed78c96172a76ac7051ad12a7632a8a9c984b19146124ed3885a2aea768c3591c613b3e0bb89de9d9b) (q (ReplayFast.packedGroup 6 0x2314527877b0dea1cac526899ca0d327ec6695065a0ca24d2833c9b1012a26c4526899ea0cb26c4490899f012a05f45265063863e3f6a830c31f05a1417e395872d134d417616882d7063a01fa82dc5b5149941664d589b3135e269476a899c984b30944d150578bce05ba82ad055135d414e8298930a0ab02544d589a51d162672829c09520a324bc4968e8b1255413e110857ea09b125c2bf504b89663f227bcc7091ef140fe2c38c409dc3008c01283768c17182c572438b8e923b821c4c3890716271281ec195062e0b6281ac2890c0207da803c36b0cfe1daa7fecdef186e15aa7fbcfed05ad1c4e04a850b0a0a015428f871295d7161457587690cda2a64080810b1bde15ac61b850a9c6f009c50e8e369edb061c7b64fd5895e28725dac6b517693f1e7f687029f3b17ac2f985fb037d3c7e050851c9ddf17ec6edc189142535960c882d89ab314b47664d198f3a40fc3cf4bb58e8a1e7a5ccc5fb0bd92dbe0698d18960b01e47e84a3188763ff2430c265037d203e67e8c1c8f271bc45da47078e7e1e8c77740958e0e025449f47878bf23e722e6cbeb0397190c6ed4095901e3dfc380809503960f7c1d083a32006402417b903c87bf1e7481b8301203240120e5c5b10b5e1e4c3c790330069025640780951efe1cfc380870b0f0e1e0c1ef81cb037a2e64180843b0a2202746678715118e2a1456289930e8e1bcc4948b8306a215bc5188f5087bf203c04a90071efe1e143c3873f0e0202946668c690a2e0bec28e81a30bce147c2168441087624a41ef891f12da1c5446388cd158a21b42e68b8b104a35944ae45cd92da247c0b8817d133a350c50983f31ab21026225800f12090f7e4078f7f0f0a029428b851f17fe025440790071efe1d1c3a287870f0a029428b851f0e020bec28e8929199a179c38586f306a22e0c5bf864107be26d42ed817116090f7e80883311ab23d420e5c095101e3dfc3c187850f0e1c048048d7d206a3f1c28e85150bd6068c006809d1252401c48a880f1efe147c38a88c7158a233454f8a8515860f7c407873f0e16072c2fc853d0832264c379835117060ae42b781608397262c37986ef02fa0adc0e585cd0b963c7c24e8fd510c21024461890488132dbc00784089eff3fdc2d78f7f0f1a1e2467d90338b6216bc82381bd20960ab4819504b837a0c0481a851319c9411e1578035037a3e5a7bfcf7f1fee16bc3608cfa9fef412c7fb9046a097408482583a1074635f2825d021055e1e7c2f48f969fef3fdc3cf8f93206e31a41fd8ff29fef0e841d1878b201235f40068ff720930bdc2f9504795ae3e043cd504586a22dfc406c80d0675410e1a88c90a0830e8c01a50398a12331c03e5007a00e203a4ddc607086a26ea803c1b50e1640e46669007201239041d086c118d22d742f985131f261e7481fc73f0f79401e0da9039200d40f6666903507421e446be85f2a0730abc1569038a07709fc0f74ff79fee00d2768c6f30dda19147684e418d56390281cc3fb036a17cc3608ff3206f02947fc5007999a40d41d090069f8f3f1c8105035999a3e5c7fc90339a520032818c5250a4223d2666c3a31cc531861a28b76966b0e641cb8d7c8ab702940438b35120e26b42f785f309ae318400a855b0a5210446668f4d07e1156e490870b12de187429380b1083234b402a87030a1612942ad84cb091d318605285f309ae269c2f78b5d146a17ec1cb896f133e00d46308bfa966b027459a830d0882223c58f800ca05f0c2c72c502d836a0c2c3009028a057028c00650299e862d72813cc1d0a52130c666502584b61b9a811cd2d0baa2bea502c4d102722812631c13f18c5318626588c707e22b0c63050218146147280ec399072e00d280dc2f7202b17cc382c6ad0d5e00d204ac705012a26520b2c6e90dc208dc1454095812a0a9c0b283a3014a16c456f830105f6068c182901511e6243463490190f3e1cfc3a285170a3a25744ab851f085a110421d85e7001a253401b800f104a2fec0b888c7119a2a14436844d08960fcc24a85dd12aa2e741fc83551cd540561538165074602941808adf202a406c80e501f90221f7a80ec3a30b621c2c80c87bd0f39406e15383a3014a0c042d8873f0f3e40662d880a50bd2147280ac16507460a9c05282fb060a405448a50178cf61b9280ac165014a16c404a870b202a147c55b8ccea02b05941d185b11cba0a9c05283010346025438588fb132631a4355834b0f3e1d1428b89e90a3a263429e89630882179c5fd8825001a231c0b88075150a014c16b8b9d020228544c550138d5631f2808c6ab0f561e72807c4891f494036153830518e1402e13d8c76a01306ec803c0350d7e32c20b2d00707420594804878d20053e0e7c185f2a013059480383a12006401c3ca87931efd401e15381650602401c0de8fc6a00f0a9c0b28301200b06f4801cd7d0a39400623c84d309520fc263ec74718f935ee2b78d7a9c9f043403f4abf8896393c22746bb83ee07d4119828e840b1d1435d879e82cb028c0438095054e1c2c7fc90010bda17cc2888441088610ec289800d006a3f741d08f93060a0c0c3ce873f02ca17d43de41658e8e1cfc385861d0dbe09ac667820502ca1c5455f88c700aa2a1416b834306ea043c28389930dda3d443aa50019ff2028c0438095054e0bc417b81bd036a) (ReplayFast.packedGroup 6 0x26421e0c095132101be85b905108f643244da806f0ab60eb41e090510ab6432c1bc83f30a56166c85090bb0c0a42e44ca90a909e2436e37787090b922502865c59b0ab60fcc1bc8995214a41ba85ccecd0a0e3ebc03a8d2293f727ec677455b8ab6414482a50a3860613c277ad0a30ac9156e1cb90bb20a20de477a8c1d1afa147c295861d0ff21474810830b036a15941798f55001a17cc0688cf30d2242e42ad877911d2239c55a8a850e1a266c4d189af135224c43218b7e8ab7156c4d850b9a1761bcc04a89af219624c2565c303117501be4da90c9216e414423d8acb075a00cc134826504b60f0422e86e70f6642e482883ad04ca09a403750d9808e0032037c3f30bfe1804283908d1ffa1c042f983eb001a144c0378075199e4192565c9b520a20e5c6bf8acaa0ab0e5c6bf501b812a192c46c4acba0a20e5c5654ef58a2e145401a80a3087a0032565cd7d203614724dad0c9216e414423d837907560e9c134826507823bd43dc859b21760fcc82a8c410a562b2c3028055136a26744d2895d1366247c6ee89aa936b15a427889b50dde1bcc86b90d90b9238c449550d9912227bc52788df0efa42d43498c50a1af38c44975055a0aa42e628685f2a0ab0fcc2cd9059136a4152851d08d0a0d41562cd83f30be6141c1f5800d00aa01d483786f3012a38c44984ef5a0a243241d5825b04d200cc22e8ef4a0a300c485143c1a19242dc23d8379006600bc1348265186e158c2b2908d0a0e0f0482a8397186e159484685630a0e310422f851f01a21c0485d83f30c3a264c4da90d521a2385c85c89309c2f26d470b9050a1ab0c5c16982d5068605c4869c9b5216a237444a8ab50b9e33bc4cd505588be147c8468379074e310406883f30c3a17cc1f5800d009a21fc82a90bb136a434486989ef1316172466486fb208a24b2869c8cd11be1c34772895aa1a31bcc04a904512610f0685b802f211a141c380825b04d200cc86490d1072e147c1f9845d0dce0f0438b83bf05a61804832d065214a13c2868d0b7005e4234283825b04d200cc86490cf88ba1b9c38b87b6a193169c86450b3936a26844cc895921663b5a866d0bb20a60a5c82a90cb936a411222ec45d0952137a864c747218b158c61b84a307da131c8428424a187067411f5065933e269c2da9064a1331814717506fa0be4264857877b11d22ad4387906ea16f42dc86190c4a18f0a9c59c50c586e6424c01a85a50ac5430e84890c30262234c22f85610a29430e85b83730aca430609c8d7ea17f1cdc39d89a6a17b427c4d8508d8092423285dc7310e76269285cc297208942de1328269212217ca85ac9b50ea533663a187471366257c66c90af2167270477250b192ce14844bb50af99a626ca469c427085600244695095804600941ba509188aa0fac2134569933e24d44d6895f19a627044e7447b88f64254851803504c209a456885690baa31cc7e59091186e158c2868ce498ef191463b50a3827204c42b385650e9230da2b4c5690e924272848c0071f9642447fe4a4d8c8a2dfa2b4c2690ad21154672456988f630dc851826504d200bc84a800b000e0de41f9842500460094254856901c605c47fe85650e521d0c2cd8ce50a2629342fe8605034228bc4ca90ad214326d4850899ca15b42a4855c5cf131542a64488a4f0ef6419e384893e949b1d0c394816702e209941bc8a4d0c3a061c0f582fd20ce42943bd88e911ce225454290a9135e26744d28ed5135542a64da85cf214f1d4c1a8892aa0cf1d0c4d8894b136624d41a88c5c949b05c412d826906f2180437381a10f6e0efc8358397199e419c852877b149a23a44cd89a3135e225476b50a5812a1c244a35067933e269c2da9066a1471d1c84e847b0e8e30dc2d38562a143269432189aaa13f02544cf89a71d1626b2834c095136641a4387509b9352266c48e89a320db37744ad505fa0be41b284ac47b212a17e484d509d84d2098431b509b88f6425422a83732126426a836d06d1365426e01a826919c93d963228f64a13322444f78a4f119a1dec84bc70f1361425600584270846175401184a30ad315a4849c139026215922b4c03515a215a4843c2611f971c040b74569800e038c2b5447b88f615a4843845f08aa00c40198fcb0759424684685069f9700c40038507211a3f2a847c2ad20fa01ec0c580269f972ebc7e584cb0ac9423607f80e2a10f00c40198569075a421c2ea908b855a00cc0188007043a06ec0b78fcb041e008407185652113131c2658baea10f00c40058007084a008c25180e31bdf16942b2456988f600c400387470b56158c6f784c701c603fc2b4508588be14525c9c99d172626aa841c29715fd2e4e5c989a4a10326844cc89ab1236192c789c3511e2515a62b4850693a717cc0b587028ad31d1c52487030a5a0ab45b3447b801615a44e9847b0bf2108a58dcb1b0e1941ce06580cd020a020a7fac39b1fe9274e2b480330062274c83983aca0ff29843b7507d943a41ee18182d0a0f3002c003856501c6008c211907788be41d622a8514a0e70ab42ea8033001608742fc81bb084605bc012820e93a71d1c4e94569806600c41b98007001610a401180e30ad20eb47e585648ad31d1c2d58568a0e317fc213506f9346266c66889aea0db1cac39989a487830f141e086e6a0d70c646f24a4d8e2a))))) (q (q (q (ReplayFast.packedGroup 6 0x10942138023095e42542b28f550a2e140487e851f0a5a18043809065065e0b4a87ed0770e021fe42128023095e15947aa851d0bce0c0287cc585169543c62b182ef006230da875c45f08aa11ea597c99b12aa24ac59790e0a02701bc80950c986f6255285bc31b05a535fe6bf8fe4a123098412d823ea0eb255c32289589d0b266c4d185b5212133864d389ad13622f9c4d94795a0be43aa23dc5a70a290cf64a18645128901be037847b067a1d2484e8ce10bee1e52670c749001632d4670813900692d1627e8e848f2b1e5419e874908f601bc87b8503168a3f1c7c850559a1a13c25a2c749213a087487880348f2b0cf40378b450aae1e547e44cb385a20b64155807e968b0cf43a4909d00de1c0c65a8b4509fa3f4c28b8135009e32cc0064cb58e92002424490b6968b2d5c742907487771ebc5a2433d87760fac65a833c877711ec2fb847b077601bc87c85851fa60cf409c85590baa169401a826104b608fc7e3837120aa3e421ddc5a7067b11ec03783bb0012002c1f683eb0826106487e85f7067a15b43a390c8a1f72e0c4978be11259432628e813521923ad47f58ad10be5432671d851ca12f1664843c10d021e0b5a1ddc47b00de43e484b85f707753fae01890c88777140c2ea84af0bf6421c1d38d0d09e22f3c7f583baa10f13f42ea85150a2e110c2f3813505e6028c0068035210e1c0a84bd0f921f643f484b50c1943a40f284bc747212e01bc7e9858508f617542fb870321fe0e748608ad5078e0efc11f816d042543fe3de83a504d21e5a87ec5f508f543ee3a390f4a1f311ec03790f78bf22d5a83ec2a720f943d64478702a1e31d2422b90f099671d241048cb3006943ce1538acaa1e304d4098800d055e014a876c35106962492842d085095e10ac27e851488f711ec09c806f095e1694568803504d243b2877ca1d05a543b66cb85f2a1d7428482c875111ba235c44a8a4f215e1dec3778095212143a66cb9014a04b09a4812447b80de11ec27e84af21bb365c28a50d186060b4a864c0330759430684b8034a16f0cf42b65097806204c461b856ca123266c4d78a9d135141163d7840c88f7424423d8cb5827235fc13282690be511ee03784af21224214215433d820604c4071406f80de1d2484e90c100de1d2484e833d0e9232d401a433d8262159a177c5630ace1fe4846845f0a0d0ba6134863480df0ba403787430ed20efc3b7406f80de17dc03782ef0842106485b90bb05d2175423d8379208a4324686800d179e0cf42cd8bf9212e1dec4738a850e1e29364d189af1352293449850979a1a425a19ec06f0baa0ba4177842108f6106485b90dd208a43241d6800d179e00cc61b8d0d06f23bd42b2851f01a217ec19e50c9a1ba41541cb841921ba00346be9020a08b17d40374bcf943a0aac5e742ef80de17dc17750438a3a14542998dc897f342ec46388c5150a293c3bd89b3126a43945bf42efa16e0bbc0378bf91f2334347c84bf988f601bc17490b705de2fe486e83ad04ca09a42cd90bb0baa0de42fc85f307f60aac1dd806d199e34344ca877b11d22ad4677899097f3343486e83ad006630dc13282690baa0de482885650e0242341dd80d10bea17ec2f9833d07f6147c5fc4d0d812a42944d842ef80de17dc17490dd20aa0bba19ed0bb067a26cc00d8932867b3b4419e870d118e20bc8418d0d12690bbe03782e908f60e5c85b82ee9e07128c1f684229da3268c4d48931052e19148224e3b813a028c006853d07d6145238ecf550ac90bbe85d90dd0baa0de42fa85fb1afa408428e85150f1a0bdc177809d0a3e15942f990c901a21a4419e83ab936626bc48f80951c750cf619e83ab0e1a15864d8801b12610eae46388c5150a293c3bc89a7135a410c49a433d812a43444d1864513510ba686e90b7074e0eac0198c3705d21d0c3b7856b0202038c1578f3285d30cf486e90b7075611ec12d8261074e01bc2ea82e90832108400683310a0e0abc38185610a1e014a198c07500e60dc411f802685d301bc2fb871d216e0cf423d90dd0756096c1348033074e01bc22e87b70dce0cc417489928663117c22a841320561462174d0dd0756096c1328269074e17541748331013a0bf41578f028663005c0f790de85d30e9c17482ef0e06158419883110be60fec029805521ce268c4ad893113523b4427850e7812a13c2198c5fb06611c7685b833d21ba0eac132806f0baa1c72867c07100a51c762cd83a71e5a1c74864c2a715f60bf238ec3a706f20bbc38e845f08aa146238ed0bf199e4322364c77b13290cf686e90b7075600cc61b847b04b60984134806f0baa0de42b185650e860344846871d0a0e10642108c41001a037c013823f0686147c86783c11322264c85f871511b2231c46288d1105e293c3ea833d21ca1de431089570ef20ecc364898ea1cb269c32289aca1c7014400650b78b4e42da86ec031186e424a38ec701216e0e9c037847b075600cc1328c370aca423486e8009009a1c7417e50e1852e0d1419d471d8e02175428e851708aa1c7421190950bf60b5c86fc3c109e143761d5826504d23c0e781800ca19700cc1d250b78e8e11ec828c7030ace158c028878d87da0032037d0b720a20de403787431ffa1da484680910a3e117c38b87f90ac6166c3c690bf219326541e0877b11d226d655a855b8e2a) (ReplayFast.packedGroup 6 0x4bc013800d0a3a145c2f385011bde13c27c1c9b312be439477243318e020cc42f38e6286631c040178baf1f06084c070809f0662014a893c12f0a39415e0978564841f00c461b85d50bf2108c0178025041e216c38085a90aca0384097800d20ae1472892c85b0e0215945ac80e1024e009c00683d9045605ba891c1a103d6446c2fd8d0d0e923f1c278512181fa30420f6ce6103da0f6208dc749090e046a88fc207223b09f411f511b8e9243d288bc2a7060a0b421f0c95f07c2252a878c339023e036237ac6f521c143ae19f833b0496080a869c731222d07ae0f5806f0b4e2ed20f5c06f0e8e07aa196c32d018939d60858e749f97037c0064b1ba15e00d20c0d01f030111564ac837b1289102658d80f917e50dce01a8ce5001906860d090f90e8610241b9803110b630dc240876f14c21da43dd81a10e8643e41b9885b006230dc2408d9700de3f2a1b9d0d308120dcc22a50d5865e22ea869c1a121f21d0c3b78ffd0202304479950cd9282250c4a38ed5128942ce18b82d4a15f18d4131863c9dc327444a041a183420dcc770463b8d7a18ea853c18502dd2cbe4cf9107165d4056070800c9f5319545bf43738e92181c10e83730ff210948818fc91f521ae409980349dc3068420484558c3a117c22a8ee09f972ed410e8e670b5a1e247388c7304be00d2770c21d0a2a16a401a84d718e617cc1038d8a86e708743a48b4b08520dcc012863d10b6082c7d24ed98b9235364e08b7e83d7169c0f54b93a14242ec38688c715862a145c985c9214d2b2e36081b30be507ae3cf91190ac50686204806f034207ac2578607084907ae56581eb21e23ff4857813308be109401189fb98221c0a269c19105a107ae3038701159643ac1f98425132a07ac2cd84d30a3e140480a90591a1a2bbc86a89fb0e19134e4ca85070b36008c2d485a509a62fe668690b293f7231c4fd8bf889a7403476c90471a9907ae212802307e643ac4ca87f90f6a2b2c26985651eaa145c28f850100463d5406880250e0242ec28e85e70bc6110c4c990d51dc207ac7e5800701c200d4108826b04fe336c8664fcb81c60fec017820f1f9507ae0b881e903d6434c1ea90eca1ab42ec86a909505a607ac16b50eba1d612bc5a28d9708f543ae56587470b4e43c2565c607084d068685d840900de0fcc30e845f08aa43ac56581a1215e15bc742809509e242ec742886915fa025428a8519001a166c0519012a15f43c47fe90c50a0d068685787011596187422a845f20ee14642d485a50ab200d42838047222a339467381a1004201f46c19054a233132c61b50af8e022b2c30e845508be42bc2ac85071d9a01d474a8f830bca134417c86c3001a0b346734def8e02062c0b7822f05ad2b2e30e845508be2d2c214837300462b2c2b58f550a312b2e21480250e0237bc56581a10bca18741f990770b5216942cd803519ce00347cb8d0d217b42f4859d01315dd2b2e6f785e50d2210a430e845508be42bc26886c3005e098c28c90b3000e011c56550b387e6166c82c90bb001a3f2c0b890b31a1a26545938aeea1671c040db830319b22634859906d20df0254593506d933641b448e4def9bde41ba857d0770c3941be30e84550be6117c1f9906f20ee14642cd80a31a1a42f48098560a0df00340dd90549bdf187422a845f215e37bc00391149bdf11541b98b4b001a3394837908d1bdd42be30e84550852008c1b98b4b1596001c88c906f8b5241da565c701004a187485090bb07e6066c16b8343212a2b2c68690770b364164837875311ba225483290aea23300340718ce51bdf37bc01a50eb881243ac30e511786a20cfa88ad0d90a3144361058c72881310242ff910ca2170374070910b004d444e013911180e60032887c563218a15aa886c7f90d463f22885cd6b0019442684682d69ebf0a5c7af41b785f200340db8034881317fc2045105871a24ea862c1332119102620490f9218a1d0c3fc84250ad6008c66a90dd80a21c0a862c74321892bbe4cd89a3135e251c32587f115de3322809d06f0e1e41c446389fb95864192204c409202601bc4fd85ff0b360fcc3fc8425084e008c7d48cd51eaa04cc02480510c02001c012819b220a343486e84f1117a0b5c18c9094a20b0c0487ec1bd1b0127ee809840900de17fc30089fa9db31c0476c49fb87e6109c2ac859b13f6343486e8d5909e143766868995199e43744a3838d20dd4376686870d118e41bc561906520e30e344a45065871a33c280ac5a50b52143c8238c69001927ee2d285a9208e00340dd8c690a264052204c409220921a64cf89a7136642bc4e08c2e881310242578b4521b91026832901300de17fc87e90710ff210942b2802309223d5430087f90aca034468683f30032145c28f850109e227ec884851d085a10244cd89a312d624744d789030c96003c4348cc88813147c85f8cef118e23344628ac3150a20bc4368a4f107a1022884c319117a3ab406244098a3e1474296842d221225b4204891ea2134424678ccf11281442614e838d18de27441ca8db7155a0d5412887dc93f726c44fd90ae99e3250c6788cc8a20f0e044aa44d38e021fe42128565004612a47aa830118d2179c2f281bd001a134c0708034a0cb4194882c5ff22071fe421284af0ac544061c0895ca1ff0e044ab506587e6404c03790770ff2)) (q (ReplayFast.packedGroup 6 0x236626886c290bf15ac887903f19a91f5e85088e911ce22545428569133a1f5c4cc45698ad2332449647d7932e24ac64889548ad33324699891882371d2408d42918bfa03f20f6c749215d03f60d0806f01fa217c83b83ed0ac61d1c3a187b50aca0344394838b00123ab41f583f30ad2265430e87d70a3a1454148851f1cf6234c0f6852d014e403459788d91726385c2da89a48ad30fb42b187470e02002c2b2800907d6175420c851d1c760a442b48f9091b343e44d7485f834203f41f685630e861d1c380800b0716159400483eb0bea180422e83f301c600840cd856909e21bbc04a89af1346266c498864b1db115a673d910888bb0a445354427a20e334488040fd83420fb400480fd06e71d0c2b5885b1cf61dba07ec1a100de0fcc07e87290e021d1c3a4837308ba15a42d285a9006a181c1e0859b084e42f4851908a8ad30fcc2cd83eb0c3a26542d285a9006a06cc2f986910ad21f5e85086ef012a34344cd900d0b922704526445d8e921d1c38087290b360fac2ea84130832105c2fd83c1132a11742d285a9006a1f5c4d789a313523d944ad47d7932a1f5c0de8b290be51f5e4ca8b2519b111761e0899507d616a422e907d09e111763da905510be287c01090811ce90dce0d080fd0bea0fcc3a48747132a166c1f585a50b5200d435785f3037a2fe207ec5a703420fb42b5811b01a2216c2cd806f07e6236422e80fd06e6181c213d0bb084e1f5c04a909a8faf356c3eb895286e70fcc2cd905921760fac30e83730b4a00d40d985f30d2215a404a8d0d12b64034872456987e62c9c6ad4373a17615a41b940fd8012335407e80211cf60fac85287b503d911761f9806f03420fb442d811b0ad6002473d8cd501fa2364529802107d618043db8f1300661abc22e905094a7166c7308601132a36044d789a313362474577864b0606332452989309b03265404a90a32025236600483ed0ad6335485d885b1cf603441f585d5082610642fa85fb215223646c08c0d21ce0eac87cc95b21cb0e0476850a98ad603f401090a58f6a0f64840ce2320d33fa42f950518dce09642f94d5b9346266c4d486431ab515a680685689ab7268c4cd89a91ab6332266cc77b16362ecc66c504792aa2c1c4a04fc18a42258a789c0350516130c26886e69637255c58389428237216c08d8b1a9deb133468ec4d10be533667e0894499230d646484427a0d226c20d0c1a120a233643a190f90ed21dbc3d7842718b2180c2124427834233643a1905121f21da438b876f1bc6128c213910f012133668288ef5034201bc1f984270c0617f430287f9084a008c25790a90a5607ac283910f0e92428466c8d1d179e3c4c2cd8d4da14a1c2486d89491a9a248a68ec30f05f60be40dd90d899b3141c88787490f72336427887091a3a420448589491282248c7ef89429a3b347403e8b230aca16a42d29046a153180c3fc8425004612bc2fe83f30a5607ac2838075221e1ca43a490a11e2616a42d2800d0b3600d40dc8dcd21520c6c4ca90ab18f2264a855d06719ad31e647488e7112a2a14855817118f20b42854c74921421ca466c90e521b6336c85450f7922a254c6ee898ca1cb428466b898b11d22254664898c83d71c040f55081a10224ba852ccd7224a23a444a8cc9003624aa845c1bd05f133663a48cd8979f267c4d989ad12422f3c49a4427a0a206843018426a0f33be484a82d0a0a317dc0d04ffda21e3ff461b8fb180624232789c71d0a2d3bd60d087470bee180c3fc8425004612bc6f7c1eb0e052f3e32a8f12968b05f456e422f85ae0b44190807e83d715ac42d8c10834306840f5822f0b0a43da117c9911f6206840f585f916ae140c2fd8b45095e17540378095045e3bd4278422f812a17ec2b78bcf1fa63fb416b8703046a08bc2ac85170a2a179c2f1844304d637bc00680a100693ec60f58b4500de11ec2f18c7c9ec73d8c5eb4ef59fda287a698cbd716162fb25e7c70f118e2a141d583e18e620cc68768754841f1d543a88c510c8a2f5c4ac41eb834207ac10787430ed21dbc2fa85fb0f760d9487389b109e242944478f32841f06842fa820f224607ac0d083310bf23bd47c883e11a1a17544ca899108422f3c6ac8ccf014e1c544628a4f19ae166c6988a210a2d0f862ea85fb07c10dce1b989b087c3343485d83e106e613c46ac832f199e1c544628a4f18d6166c69882d50a023ec277ac5f90baa108c77a85fb0846008c686899509e2217e828859b10be335a828cf030aca34c48468f550a2e0b5418c853c9deb175484a85fb1b033c0c68690bb07c22364278870f118a293c635859b0aca4424698c701055241421f0cd0d134624744d789b11352256c4a3869317da34c47924373935a0f844d94331841e448c0d085d500de0cc4051800d055a422c61b803519ce0dcc28985111dea41e2198c3311b01236685d89b1136625fc4af896f21ca02541a5852111b144a600d892ea09f19146488be10d261b3c36680fb092e413a892c01b1259415e026800c866331a40de800d055e0c02107c1a10bea06842fd820e852304dc82b420fa24600c461b806f034207ac107885b0e0210842ea82910b5215945ac80e1025e009c006851d0bce1ed4892822f02dd0a460d0806f03d6448c1078031186e216c210802f0d86175414883311a1a16a42b28b5901c2) (ReplayFast.packedGroup 6 0x12cc347422f96520aac03a822f1fa5419618d8c229dc33b844cf505f82063042798c2a91e61416686c88ba99ab10144b74877880a2b9c14987ed112221dc5118cd509ed2b9e20282d305a201540b88ae6a0ab058c00650518012029a7d9c5631f6615b23e6c0630f99203614e873106963b941bd880ca09f065c2ef504b89961232823c5851dc540ee01890caa0631cec76340e38062002424180e30ad9404e11c8101004d2f7e24d8bde9efb0a5c5c5834519c205c419c826d1ef935ee0c8911695ff0a5c542882f21f635ec57f500f899e132c1f8800c9f6f1d1c2678fb6a01708b44f049f389120e2c4f98c789fab121c1184fc99bce3b627e0cff50f3d232e24388ca9f4304ac09a80cc9f230c5c0c382d89eeb0c5c8774f658902412a7b0c39f00693d5e14183d285df0bbc7714f139dca2562788c4b30ac53c3e09380349e031a943328ed88faf1cc43eb4ef18ace142c098908c9dc7159c846850a9db3427431b8e790bbd22763a3848707b222744ea4ed58f461a945fb43d999360f626ddc34b0e622a144178ee5067219046dd4eb987421e62756cee512a93a164c5898d0c9639ee77289529ceb0c8c1ed4e61a1da394271dc7470b4e1e5a5ebc09700192f2e5eb895293bb195c3ed8e6905762f2c2e384f68f9b016c4ee4581a21e142a0bfc70f118e21e456187cd0b9205fc20389dd003e16046814e378a4a25ca688c7371a2132ce18b83650b0a279c2c581911965385e3a18fa11f3d35fe7df8fd2910f2c1444384111fd9221e5828d7f1faa41aa0d6c1ad2075160644385809b9b041408382d29b0b31fc7f64d818f621dc41ee814915c135fe29b8ecc9ac7095c3734d5b8272358a1b3c67f06ce1dc26a6cf550a391f66003807e83df0c5c0c881ee80231f640084ce1868a0eca66dc2971251335e3308353191933560b88f0e98f31d24005900e984b2e0c49440118022113a602c1210b412fe66f1876e97cf19841ad8c8c836f0c0c1538437086640742ca81b697bf127c2e4435d91a21f544638a8506ba3bc43aa427584ea3b8a5e7c22d1e212e4e219800c92c340c447b852712c12d0680e82fa965f009475c4b2980ea142a593c19713ce1dba592cbed129d2c3607e870c94a715f42bd87da93e715b40818de693870d2c80548d380ee0b6244ec1030ad921a65628a8516fe289c32089f28e4f15847e9872690bf037c2b344d98f9621d426c47d786a20a5c19c44d98896113424a84d88f2b04fc3ee45619fa6159a2accb0d0ef1117621983f0884f0c6471b43d9890e1a9c7e443ab890600d20cec0251ead03f67e0897280df03f4257819d00de17dc0f68d971fc9068618d88ba80df01bc0ce81a1176a1d1c3cf91190bc63ed20d0c0fd075606841f5858b0e8606741f6856d1eaa00241ec43ab833a03f421387010e9206841f590850bea10641f5856f07e6145428f83ab0de202544bd89a9184a26ba1d5c51f0bea10642fd85d5095e15bc67090970ac20eac8948be72249109e0ce80fd095e11746cb81a100120fb4213445d88ba10640d0445d8bf2067407e84af1e06108c00483eb084f15b40818f5507b329ac071432d99b63612176c019065908be0c882d483db17dc301842a833b067430181ed033a03f425785f7085507b60f68411034107b607e85851fa6161c27e819d0b52169c11785570ab2166c257856f00de0fcc1ec8d97084a294c28c80090e0607b430282ed0e321ee413e826320be21a42138a1d08ba13c4377898b153a264a22ec91b135626645a2892e884f42842cd83d3047e33ac0b8809d215a41c461689c120c90bb682f87231e020bb4053832110d21f5c66c90470e1225147ba894887b317dc0ce43738f5e2d0217ac3d90e320f4a117c5fd033b08bc2d380fd0ab2109c4f381a115de0dcc2c582f507d6002c004859b095e0fcc22e842b0c0e098c3ca89a3135226c48368d5b14c209f4686823f1b06067403f90f28f2b166c4ca898b131e3b544c6445d87d617542fd826321be28946f1911d0f75098e131825f0be5109e11780fd0ab2166c2b783f306e6169c82f842721423a1482c8869012a1d4446b8a4f1b261dda213d05f078226542fd84f1181a335c47488e7156a2a1438789af13462f7c4d4437381fa12bc17a85f50bfe10aa17ac22f03420fac07e859b0ade0fcc20c841109fa161485d82f51d0a025423d8519132a1e541b98ccf071a027486642f581fa161427e81a1083208bc1f5800b001215642cd84af07e611ec2d482f5181a2fe44ca42f5980a146438182f521d10dce850899520b2270c6ad422f81fa155c0f68aee81fb068400483ed07d603f41b9822f0aca109c2fb860308ba234a213c3eb1fc90a46071908d1cf60084737422f8b4e0a442cd81a107da046c07e83eb001600240378aef10be17dc30183f30856008c0f58605217626544c98025004642840cd8b27212a08bc59287d709e206f437785f30d221df487f8427112227bc44e88df0c560ccc85a4b27a17626544c990a11ec22c94117831b068631e485a8cd711ba225486d485f95de166c1f583ed001600241f9853f0832217c38086051882015429590a109da00bc85d8b27037a422c4ca85f31b9a0c3c34887d70eee1df4379910121fe435c21389ef1586237c457904e964f42e4592d0a11a9a2f3a577c5a50b5200d2529c5a91afd))) (q (q (ReplayFast.packedGroup 6 0x412c25385de80df174403751b78ac600cc0178c371dc538be3a3803102620e8c7ae856d00160fbc717510d8ea2264a86bc9ab134a224c4ce4f538d823e4c3cb839d0f793ab685090bb150a227c76890b518a2281c7564ed193562694763899c9d3b1d1c778879e921f253449c88a9121d302e49f8c4d12a524ce76889ae8eb743844ae434d828e302a0a6c14d05e7169c60e414d9d3a1d1c2d3852b14323f9422184411ea61e843d391b50d6a32f45da82931fda013c006837907520bcc568918f221a05340538f990bee1c6417786410032033c2b78055069a24cc4d5434da1ae1d6c1a6890d11aa24928dacfb3091a3d740118f548be306cc2f8475b927e1d6c49451b38e8e1e7c0988f5d0ada451e1f785eaa18700bc3a3879f02623d742b6800b07de4262840c6bf2101347e3d38d1e8eb70a541ac875a9f9b084c86143ab87563d625b9c5b516e50eae1d59089001924ce4ae891f133a24cc13d817d068a0a5c5644b9f87421e7a3adcb9f0eb505360a681051f9935fe01a8f3f228d26de29c8ecd00f20c846bf8539064226dc0378724a363138423151ad9ebe237441a91ad125146be3fc863ea35b0d6415b51ab8a6a186c38f4e9d8f523a742d5c7470b562b5274ec7470f523a6401a85ad8f521d1c2d68e9c9d471ae475148cb8e921adc4654d439426350c0cc8025084546a60da83131e8631c28d3d17707de45e20f6c1ed00dd314e62988baa34b1ae431f51a38ada158c08180e2a25f44bc49548b9864222e28d0cdcd0299467e35f843f0bd546763d98a46a33721045c7519996be00d28cbc4af0855465626684d10bd507b625881eca30b097412c85ec93332664480891b14ba25a28bed17d12f144be4ba9185225d35be6b7899ea32717a43725191927e3a1c494518fa2f22b4450885eca31b09a4361518b864a06cc13f81f0a3131ebc54a5187a2d623ea8c2c92b052a25028c1c97f12de24d4490890714ba267a8c0c5ef0bd6099c361517f8c0a06cc2f75101886a44028bec69312ed45ee6c98994a2f317bc79f85eaa2ef132c26385eaa2eb17b426785eea2e708ec0cf5171820a0f728b7c01703f127968b389e50bb145b63958558a2d70a545bb516982320ed28b3c5dd047617628b2c3291971458e01180210d1d4586259868aa2bf0c943d986170e4137d62978df4a287027418a91431a79457637586e104ba0a2a641c00d014e320a8adcc8d22b32634325898aa2af2a146c444ef852a0d641c28d89150a2b1442684ef0ea94556235846909521382630c97312a623ec6308928a2a70ca458451519316263c4b18b8913193d762b68f5d0acd4216842892ea29f064c2f0514d898e15b28a5c58b13ce2a648a4c1930bb5451e12e81f6a28b12c4215514395a20bf28a0cb9f0ea914ee193853aa27f1e9c62542a185421f1a89ec02300421a2a89dc021032e285289cc611063e3f0a89bc5df00de176a89ac19d20d944ce3088ddea2631cc439b89b29a0b1cdc14e8d04a25f2ddc47e512d8dd2313e62786e29e8b0e747a244ef89de0ae263dc32918f544ae332909ca14b1eb430b90a4a253002400582b0a24b12b4270512396ee23ea890c28303263d0288ec41d004d44263ed87bf00b60ae2571c4dd15c540ce03184f49d6f291475b502387da408a657c643195d3ef61d090328163149c0584fb586c63ef26e3c4e31b8d3e7e3a38fb48237122408d4f978e823e7a5adc2af1f2d2bae5758b5a9ccf1ad471d87451cce2b5c3cb85b115a217cc01a82610c7e42742538f9a93bb19644ee4c81897a3202690c69d1a4136263848d889d6f1cc475b4a67812a299a66cc77319b13b463988ed0a0470fac8114eab812a3aaa657c733195d270e39889c2841f1cc41074bd38e6e2f4a648c72d19212c3604a8b0c90670254419505b812a416a204c095081140ce36090329497025452548258a4e2092883c09500353ef60108fbc93f302544fc4d07812a341a5fac09517e92fce04a8bf2913b16ac44e4ffd8a063ff252ec52314b93bbe0058eeea04f10dc8134dc78e5e371a880c00b1f591c4604a87109f6b169c7da4e31852e38c2449c09511253a2e04a8e8a9db7025476d4bd5812a2f525bdc09516f53f563a48fd4a1a702545c741ef850607ba841c29721a532d665a838a8c771d1431d50638e62420a7ddc2a920c53bce3a08ef29e8f1d147a34c218e823eea1e4c70918410f0e1e483c2a1ff06f46be4bbf812a2efa386c0950e191c3e04a870e86cf1ec41b343bb8e860eea863c303218d2bae3a18aea9d83140c7604127824e448273fc3ed1cfd3abe11e8eae9e830c8c7a050f98cda176a877c03b21d542b633685d9215a176a874c4a70d1143963758ca909bd265e4cb89671782246286fc5170e92199438185db009e059c00650db879a07e2866c195222d3af60c78ebca19717742098feca17b12bc2ec50b98f521c82809c381202542be0c78a12a15b3c0c854d0af1cf218f2852c3290e41420681d879e9877159c2b684a5091a420461d509586121c82809c34b052e018460bcc1701e903fe02482d305aa42548094049809203fc03f50a3980a0cea84dc4b309561baa84bc17d15914216495864312594206004904b0ad935b63d78d6c9b3b3674279507784763efc83b82d0a00f1d0c3d6900713ce3ce283bc04b00fd41c60378504a0db) (ReplayFast.packedGroup 6 0x4c46b58a48845f03a401a8c7d045e0cde81b9019149231a45ad83fa845f03a42d38e5d0e8e1e6c3d2847b006a05344e48455236a3d74524851701a23c3c07080dd08760fec29e86bd01061c3417688c7105e08bc4a98337131a1cec870837b127d1af61548f3288ab03a463e85a71cba1d1c3cd87a50d2211ec01a8095029a11047cf8a6b0a2a11bc88c8087013604bc2b3853d0e1a279c71788c7118a3ccc44f883d05263d4c1708ba10d7a115481889569ea7250c4a0873b1d8e2512771c93f1faa0b82529ca4514a63ada703c0950e1a231441e91909a2705a40df4c07a0822ed25cfcf650b312e1e04a8f7a94072634494898f06a2344a4e4c14d12e5269635587ab0f2d249e3cf879b0d561ef242fc21f0c9e2c0a406c2790c921b3a25dc345052e1cec1be81ff097622123adc1b517311cb632482770d9d08be2fd914b0ace037454c8c3b045d1bd6442824906711af68648940866f249c8298405125509860d79174838b1014599415392e627244c540e98b4e05343a380e91f261b041308a0318621e5c0a98ee3213a18fc2fb8717226a129c34785170ace00847aa415381d2169c3a3802f0d823e4c1328f590f2e00cc8da85170e2e463a074c0e91321049e0048fb881d3169c3a380e90d7a049c63e87971dc61b6c84e40e98e8e05342d380e9024e1acc63e826506f22e7c59d803308f600bc7ac91b51eba2924068842d08763e3c39690bb012a1c3446388cd118a2344542882f10da20f43ea8e8512c625244ce895d0eb62694202829d066e3b6c426844b170e054c0e28e0682ff264c49f898d12a6262c325880c824f169c3a38f5301d31d1c2d38c07024e1af47b0874d029a14fc7c98bf706f209941308cb50be63084639885f001a03a42c586410cda10ec57e856701a22c34463882f01fa25cc4a98095131624a437a817e9fab24fc1bd895288f705343a3851f01fa11ec28b84332369049e01780330b4e05343a38f930d823a6c1d082651eb246d47ae8a490a2e423421d851f0a7a049c7e6c70d118e2b0c780412797321c0c7e3812705d93ee62198fb8955f28540c980268e5b25f44a7893b06962abc14e872d1b76231a19bc3470766085c19b4fc1868e1f127acc0091eb217ca42fc63718421d8c42f4f5987de3d627d9c6051d453d863a387a51e8901be33690f900de177a1bbc3d507b6287411e810706ed1cb64bd897712ea25f4396901a8be3181c2f84beb931a262c4948beb12293c068a889729de33d7c46388c5150a20f417089491706248a771c02f0066463c5da4d6b9ad615b2516c6ab14593b5648f865512353b463a383f49d3b00c42438f589c77012c00641d583aa06fa717c5f922cd35ae26383ef1eb90bce8508a85113e1d44768414d85e6053265bc323196d357e0c785de9a27191477349a5934a16d44ce4c3b98b21dba5a2c01508cd27ee1c585630ace120406e8c9b221524ce0cb8d5e913b1d1c63e8797073e1ef2393c7a51a250bbe6a086e4847f0a140c881f8831b06342ed422f9532009c3b782390bb5084e18e8fc2829b1d1c2d38213176a32d4117814d047e17d478084fd21bd05361098e67045e1eac44e85a71daa2ed465a86b5029a1d1c88182ef0ade161c7e985831936137c6398d6b213a08ac00680350dca331409a86010a2e147c393899b135e24745a289308e4f1c344638a850ab70f844c942ef976a1d1c778422f8426169c1178933047f2ed43a389d50ace3bc4098806f231d08be10985a7176a32d43a391031ec1084e2d38213047e1aac2fa8c7d165a08bc8c7423f8426169c3a3823f05de3f4c2c2855b117a459c7d984fd0a2d156e109823f0d7e1d1c2d382ef0b0a42ec0a68fd30ade01bc2f18f9f0a3a14542ae90370a3e30ec0cb85df0c82156a177c7030ac6159c88c91b900a23b8c1fd9126847f1d1c10987030b4e053463e8e3b047e161c2c28ff51ea61ef42fd839f1afa17aa11fcc7d0e8e169c2b18567236e3bc4098803500de45da109c5a704261aac63e823f005e08bc3008e2e847f084c355823f1c761eac17783ab8b4e1d1c0198443210240841d542ef98fa2b442c385a70e8e17cc22089fb1eb908fe10986ab18fa169c3a385630ff23bc2109c2ef0b0a42ec0a690a104261b042d387470d7e00d42b78fc10b0a15bc2208f5d236a038428b800d0a3e1c0c154823e85df084c2d387470ac6159c3fc8ee31d6604bc535851708820034296904b004a0bba11fc23f13210bbe38182a90e4d084e17785a70e8e31f41178e9d0886467c28a91030a3e3bc4823856f04263f4a74ec5a7045e05343a380351ea616148db42ef8b4e0534177856f0b0a428485d8e9d0bc63f0628a851f0ab53a762c2814d0e8e169c7a98c7d1c763f043de839f006a110c28e85150a5a2d9c38142ef8b4e1d1c2b185670ff23a742f1912705dd3a762d38e9c9ec32ed43a38ef112671d1c35a8797176a05347e985851faa3d4c7b087bc917b45dc61b85d9227a279211fc70d118e2a1487d8992845f00c48d942138e8e1e7c1bc8797029a1a147a987bd073e0efc1e283c7006a084c11791771eb108be00388bd1f99084e8bb86850ada3d640688007045e084c11f81711266435c5ff90faa29b0a0c1e981d3047d156e2ad88c7150a44327fac747029a3d4c3cf8ff51c5e3c7401a8c11229a17ca8dcc00b02ce)) (q (ReplayFast.packedGroup 6 0x110c2128023004a01f4790804b0b3616cc017828f03e6068c38187290e8226547af8cd911d2210449f8709071a0b7a71ec841171f419c5c74cd999b22c6c3848945126e1a4c5b84b998a32145409b8e3c916b074c5cc88b508492e66011802500fa001c0cf41898c0a454c73a87a10a561c9418981df002e29543d78a311d3a108420c8eab18822e6450c8519099a3b140c9818922253b1620c90f90bb6296c54c86830eba2d1c03987030b6600347f7802f051d3aae62d876322912e6686c8faf031209840d7802f21f21b0c5cc4e9d8c0a39d47588c5b0ec6453a5c7c92912a624fc1c28b8e89a7134c0134b47812216143a18b469ceb181464c4e3d9f5e029c28380091c6f16342124a318c2e1eb464c41df9d2a28fc60e8047014202442d98cf909a2077c5184e2f8cae3bda70fc197004d28d60da8a348c1719dc3054dd982fa19546ec4e079ea2264a66ac9630a4623ea65bc459003132d614a8eaa982f380c2dd86628533373c14c8663173f16f44264b9386b2305a5acceaf1fc1238e5db88e318d92c566b78ee0837315945ac80df006a06e40064795a2ee1232137c3b3076a09bc3ca4af3a242447236ccad91dbe0e645084467804e2a6457941ad80260c8c6038289206a3d0401a8147035a08ec1168239229a14c47d041ad8026024c1448323206a3d040d781ad028e2d946038027033e2c5482a84350826119c36c814d07ba04d408580c48db31b647ce4b15864601ac5cf41ad8046009426e819f083a19ec8c98466812714c404983230026032c65b806d028e32d458a81ad1726146a58accb501262c5265ac0131f0a024c65b814700260c8c065806d035a2e4c0498518835b061c0d68034994b01b40064c878966164a63ec149194931e61918077016e31c2235c18705520d9482e40938a620c8c0098607180e024c01a843908d6131456940938c0e0c8c0098f6d0a62024c09a8147001a329421a807708d611a42548c71943a3d5c0134c07836609fc0fb4ba1943a35940134b9f8126051c6434b178e0231c40da8f4280af0a6c02b82ba960317e42ec4aff863633ca370c07b064214e47e780ce88b72b742ec803304ba116c3704add8bb232a4375845b88b6350256ac4e3131129ae1b287af0ed529266358b0b07c10ade1ac827b1c7a0eca0e1c359070a382c07a88e1106a21043ea82b70386383a501c84101e905ae0b5870122ea17b435c863110b600d24eacde70bbe065c0c78fa5094a009a4e4c7431ff9249e8058c78924b03742d2850d230116b606e85ac91cb1cdc83748cb91d21d1e55a870e8b5b169421d91808907263c4c6899101ba42fc2cd84830b5703744ca45a792fe33544cf44838d2641ba23dc66b11ca1b8a22ac1970bb50eae463870e866f17ec6ef41d5962e0b7a0a6c1471ce903a63598eb881bb05343a385a701d2075423d80dd176a1ad465a87970f520cdc2fb8a83193a0eac6038ded1a36363c7e38567084605c42b785d90c8211544ae8add124911564c991ad1dc90eae21c83aa866f07543a385a7029a037435a87970f522ed47b9847b01d20cdc6f68f5b0ace145c22a87170bd911560ce91351b1631ca19bc747180e121c10e8f11119503763a385a703aa3dcc23d83370bee22f438185630ada037482f43ab829a17dc8cf91750756284c768905481bb05340ea847b066e17dc45e85a70e8e158c2b6819d22c2037485e802687571d1c2d587a921010cde0ea85a707561154241833703aa169c1d584830d5611ec348893f0e8e11543cd85ad12a605fc1bd829d01a235ac2b68a490a2a11bc04387171d5a17bc41f81a305b922763028bb08ecf06ec5d6871905f117861bd82dc89071d1c3cf83a30062430c8d943ab83aa03a424187a9075600d2241c0e90b4e1d1c56a803488f707542d387470f4230c43cd86b508aa07542d387470f422b54074803483ab07544c843c5a03233320eac5a703aa3edc63e83c507360eaa1e2c5a703aa3edc2f0814d0e8e0f1445589d51d3a037c5cf43c58b4e1d9c28a851f1492021c2f090bb078a1d1c0ea8fb70f2e11ec3d58c7d06f203a47ce8afd12521c5446388c515fe20f48698948878b07542d387471f6e1e5c23d87ab0ece3e7c24185150a3e29240438c7d077e0f141bc85e1006222742988dc91f5e2d9c2b3856f05a60254778870c913b1454524814d0a7a025c2f9800d0bd606bc30e47678886075235ec5f50bd50eae01883aa8bc307543a38dcb08861afc52490490b4e07542d587a508f71d1c84042ed9c6e23ea117c19d20da31e20eac1d50b4e03a401a822f029a1d1c5da86b5180e0de465a839f026a04ac098889d13d2145c2b6856701fa14f42408599021a3f1c70382ed03463902179c09b1c3d08be2d380e903aa00d40a68747176a1ad47338379196a0e7c09a8f871492145c2b789e70b121d9c3b1843b0a3e108c7e38ed90e1a231c4688879158a20bc3ea897312a624a44c589631d8a3df20eac7471efe169c0a6874701d200d422a822f124e40447a78c7d05e611ec7cf8a6b0a2a446404d812f236a14f42b3800b0bf206748b085ef08ce07542f0447b8b4e11ec074803508aa08bc3a38927202211047e390bb1406264a179c5a708f603a401a8455045e05343a38927202242ec63e86911f9a10ec7cf8a6b08de04bc2b3856f05e62c0222ac747026a) (q (ReplayFast.packedGroup 6 0x34f409591a0940f181415391a893b32a0c7d585ee93832af44f4809b0e09229e76f8441036a17ec8ba875b16b600341568c691f2a2d4a311c3650cee35c22e0c4af05ae421c28185928aa30c4c65c440d95121c3a15ac4190a163abc2ef42998f66103207bca8510f21cbc2718e490ea213cc11480f7093a1f6c3e4801f0fee218c45385510b82019415a8299182e21322e0c003007a1704205455190f2138c279849d0e5e212420283f70cc60a64032803d007621343118dc6853321e4279849d1a060a643df44778e5e000c01d8dc70aa212e423b49b78a721b844db8b051d9a12bc2cb48a3985a270469948759506110465085f71b1e058c0e98d42824303fc05085fd146e04844c5899517961e9c62a88dd112a14bc7338c99131a054c668479389be0094145424d8e8a18d2090c77302fe0c242fe8a37065a1d3439580ff02422f2c49f8a85053a3622090c17f063e0c243b9852b024105fe07f80a10bfa28dc69b8d1f172e349c126817e8c970d247e0424d92a626544c987311796237446b834b10f6293c423864b0a7e21ec1c089731316147c791852f169a114c3c986fd17da2ab419c824d2145192e4b989811e4614bc287c4e308a505fe693897301422e5c2fe8d370a3e347c07f8a371326254c4c58995169a2f2c46e8f6310f61e4a07fc5fd02fe2bd429580fe8597317c47d40ff82fe17f457a853302fe0c245cb8e07054e17f457a80ff0a1e16a487e82fc81ff17f42b7817f15ea0c241538b971c0e28dc07f82cb0142159c2b2874922ee192c17e81bb18a600243ca802520f1192e1538309014217f42279199037604d477d444f9176011c62942cb962e3964287856682ff02842fe8a3705960c7c89f8a55172e454c295852f1c0e24fc00b8f6d2262113c0bf864b1d0a2aec22082508c97235c52787f1132905fe4c58e070a7e15bc2cd88750ace15943a4846f131a3a142da864b11be228c503862d097a07fc602817e90eb03fc82182ab07f5113e165831f172e264a165c5fd089e0b2c3d38c98859715bc22788751a6e0c842fe8a37059602844a9893f131626544c98731070a1c245a88c411d6201d41f9800d1d2a2d7c7408425004a12a414586e50d221a8c3bc898d11d216d43258f6e90eb14ac227480791d221041e447618696257a25ac3eb169d0b2e05085fd146e2e5c56787ad0a6a3ce425a836b05961d846f1915d0952142a25ac7ad1e721c043b8867f15c219f403d850b1cde002c212444f889e03746228e06889f02844c58973127e24542b785fd0d8a04844ca8f23200e2b3c3d68ef30e6e1c2447d89810a3e14bc5a6898d09c615c42ba8153001e0a742da8a1b100e193c437801f10ea2afa13ac121159e14bc28f80a1200e17f47918995122a23ec49f897313161cdc4c08b4d02a61c24271800f053a114c6ce887d0b6a21b44c68ed3089509463a48fc6824317f451b80a11e461b144a98995122a23ec49f89730e6e264c384838514ea14fc14e834b04a215ec227884b10aa23a419d827518d62ab4090826e889f24fc14e870911f625cc420886b181638b40d181a71452258c0a98cd5001e112c2278abf096a2762128c93f053a1c244a98bcb1ec634c446e84bd108238b412885a094eb17f451b8953127e0e1438489930e6e02844b98f231c0e26042718bcb11ba235c43d8a4f0ef21a444f4845392e6054c66a84f2884725b4202899c8143108c35e85fd0142002c0c78d510daa326455c8a128847108c2fe80a1031e1774005871f08a6326450944238142063c6a885fd142a0aa484386d51b1e01ec62040a18142108c2208a828847108c05086d5160d108e05085fd212a2ec45a842ef92ba15cc4a742e5865a29b2166d185169106e6019828a814317f400682ab165a331416680a122f200d479f843b230a0bbc32086770cf6199433c80710f2a44b43d381b90e361444169810100a506e62fe807121fe068c39482ab146e108c04385130e9606e42b7893f132a254c384838505ca20fc54289930eaf0d2c3ab442380a6145c06f85b2814317f459682ab227244ec51b802f01420a2c53a84231942350480b42cd8bfa003451b85ed0bde1aac3578d7d014228bc211867b074e0b32211c2ab01b6433a166c5fd0bb210ec5968f23055644e489d8a371a8245743d68423059a34da211c0a1055614ac38d850d0846008c0a880ff027529d605085e9037e29d478f4b078bfa176435786ad1bbe0fac01a85ef037e2d540528a7582722a8a166cfed1aa22cb40c782cd001a29d48bc803508761abc8c282ee94eb028469c85169493185c52a43e1960e0e148cd88e8851f29242cd8a19010e2d1c1f0856f188201545c78a75051d2d1e71e88dc94931cac2958b4700aa141c2b79067149101f6295807d0a0e1424257842500120fac67f80a7180704dc28a407d8a56300c2cd8fe51432011c81c807d07d6008c2124c03831214ac392832500aa26545a3c737127e1c2463588e9106a264c147cf5f1252077e1a882b8831314ac73a87a10c0a1c948a98a550626077c0c4828f0b1a16143af852b0e062d1c8ca85b3026e146422084250a12012c81c4b478a563f9450c8441009e109481c48b590a2293c42a88410e1231ac60183c8851f062430291531cea1e8429587250626077c00b8a550f5e28c47588c410ff22d1c45a8b9907d6) (ReplayFast.packedGroup 6 0x17b48ba86c2847f04ac7f5918e83b70f741eb81d11d6a17b20a2c1f1062e051415381b510fe40348638b3506ee028c668807f0be61adc8168c66828b08fc0f887e5028a181c29e81da828b05141b281f1062e22c42598e4f05b23e445d083fb021217bc0e883dc91630d9418b8ea915e21c0473b8fc300fe319c6e68a688fcb051411f836503e20c5c32082ab16720b4403880470476275c570802709663c2457887e5116200cc017827f231e0f52458ce21232a236401a85ed03a2356a3f2c743047e34340ca817106ca0c5c0e0860703d20f541bc87e512c222c446388c51586293c58a8b030b9e16d44b3840512ed1f96159899b1206251c4d1898512f625ac29185b5053a1f92458c9610e19051611f81f10eba0514303853d181a33140edc365062e076c3be82d1030e348a3bec2a91a45076e1b28317014e04d409483d303d226dc16841458eba1ec43d2814515fa076c15382ab1fda0fec8c08031232a303a0edc75d0e0505163ae870313ae1d8c0a2810500e23a8c33686730f621e9411f836503e20c5c32082a9054e00341fd8d0d0d1a17ac2f780310d2218c41f8842b0e4e0f4c13681db22aa147c4da88b111d21df439b8779071a24fa3bec6cf13591c9e09c8c3e828b3a8c4eb8365062e0b641698f91055600341fd868d0bde05140e88cde8d1b00d48d38df0847f181431941f1862e08fc16484b1094e12cc59481f106ca0b440c38e3c8c671ebc53c41f1847e0b2425884b316522fc418b868d035e061c0b781f10d0a18cc38141f18c020a240f8468d847e0b2425884a71c7917a618b860521b629e21bbd01d20190b2618b8cf3143a134a11fc31705520aac393800d0bd21df411f841909621a345d0807905922cc211fc77d0e4e17a415582a9001a0c5c5f88685051208fc25384b308ba142c03c82c922dd08fe3be87270bd22fc434282890d1a0aac154800d062e28745d0802700f208fc00b843508ba17ac8d386d506ed1df639385e905560aa40068701062e2a2c3be8bf118ce39d43448ba1047601e4344828303f207c400b81b3086a11742f591770d860374247477d862e10642588c670d122e8411d807916611c9e1538701062e180430385fb196612c46cb88db0e4e319c5d080790a022e62393c77d0e4d236e30385fb0962109430086851d1a236c39385e500f2005c0f74cb3996639d625382ab055238f60068d4d87f60fc2659c5fb0c0a181c30082ab054e0aa43808317143a38f43428c670d1200345d0828300f2005c0f785e70bca0fc473a8e8f091e120c6598d4d0acd3a3e0188feb02960f4a73ac0dd0f4a123c66e8bf69c7b287430286070c020aac15483170e4e01ec03c89d7004e005c14181ef0366179c00683f1090a00d41bb87b5073e2ed467583d286ef0f7409583768bd31c9c16482a900f6275c03c8075062e003459885e9004e0a0c0fc8017086a1174684c6310bd52cc62588411004e005c59845e99d4600942538e8f07e211742f4801703e91c9e3938ea31a123f14715c3171f7e43047ba868f0d463a3a684c727062e3efc3a0866d13ae342462d8b3905b23e44155800d1cf2142c20883eb235e17bc35b81d11e7e051466fc11102620f4a393c3171f7e38ac66f8e750e4e275c6848c5b218e0b6408881e907a604c41d64e2b8bf6180418b8fbf0d7206cc7158fbf0ce6316c2f98d970a15337e30085fb1c7a0c5c01a86b71cea342459c8f91055600342428cde9ceb17ec30083171f7e38ae8368e2b0d1d38f618b8fbf028a275c5d0906d1c5712c42854e058d46009433486e5094238124fdc74913f5381631c8d8b1b65277607d89dc9aef06d43008db293130c9c6bb48ab92fe15cc4c443d992f615cc4c2421d9156121c3a485a50ac6040c35b821d04620f644eb906c9b8f1ea45234d758b5e16c421d85f1006908ae115828c9ae3002c01284b11f4934e63e787f087130c1c69e4245853a1b3436784d5048a0e2471589c49a6f1a442f781a3172934c63a388dc9a4f2cb428a8517012e026c8cc83fa9a0746545444ae78d5627a2538ca710791288e33b8f2e8fdf058c0df47e58e021ca42718a1b15ce10143f287ef0c9a193c1a18d9d13de212c19c8575144605540c043618e023b3458284af06c133fe39b873d12be03744a84cd99b1618fa668c75b114e06d476f8a11026a32dc17e4cb98c223b7c8d48cb7855e0ab41fd45819fa61602656c31906ca0f5a411c3231045328e30890b898bf2a7c4368bb91946112a629c66d0e821da42ec84af1bc1297e18d8a5e989f12c428248f5880a23d23bfc30905a51df603d89d68ddb1dfc376877c982f14ac21d8603183a301667c915498071ea47a28f471d3d078e791853311823cb404e81e3196e146a5d3c36b0ed52e5e4b2864312cd136600784d8972721e46ba4b8f82ee351c42641f3845607ca5afc9d70edd2d6e39f8a8a96a30c6c0bf4a638c2e298a5a7c385052a2e4a5a4c51f0a092d1e33b8ba6960f1ec46564acf959e1c8a57ac31f02fd2b3e39286170f712afe28484af18811e4e1538fc282cb44b43c98164859b0b348c286af189d2a26289813722f129d68ca9179026e1462227c2a706363bec53781bb089d09d60bf80ff061209d251bcfff07a526de15382a916ce0fec60140cb8a560c843708079136e032c06787af1c09230619082a71182)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ccc457889f1d8e377424986f3115a293c37684b9141e20bc2cf854d03fe0cec32589c48bcb250c4038b1a8ab3029404e80a3054e0bdc0de81bb21fe00d400685590bd61af48118b2f07e23fa423c8a1d004e37341e94559966e003401a87051ff2179435b84d10ab214f428a4b37801a00d459b8413201d2a9e15382fb154e04a44be48f591ea23da5afc74116bd1706153907a80df1d043368dc100de17023c6c2a90f19234e18e88d29a1311047e34c878eda321c3b54a7986da29e267dc7a11ccd339e18f8195066e07e411b8ce683bb0c6c85c8f23002e332c0ca833717e244e460381dd1426363c781870111b2468c3614ce7832a380266fcc050a293366297860f179210ec65084c522a9332e00590ae9967105c2ef4765832a0cdc54c876511a528065008af699631e845894c798bee3c8a638c741215930fe1b28ae10cfe1b748b88cca88b7116c119828a9447288c33b8f290f5a182438f913b15ba116c1454c2d85161b92512c077060e0b4a2e0c5c10edd27563a0866d1f2e28e4512810f13a901c6038800c978b1a0c22a4bbb96c24572598cc4b188a09d2576c7af197d27e670f82d08fa309ec1a583810fa22bda3c6c70105561e347d249dd820a0a361eb83dd04b60a32353c7410bee42b232cc7b90e4102d62668137006902ce2ec85db2152217473f84cb0c6d01a605980b5007201a22e3c00b000e41542f285da857f1a9c354803483c70a9c18a8d3d1e5a2bb40f140578a4a1c344638ac510f2018432c8057166627e437e89dc80af018473485c700ae0afc07d8df2860304ac09483008f8716e40d443fd8f860ff43e24845853a21145364b0b8ef22c2c7304b298c6e132c31e4af18d6e32c2552c4e3130129e6633876a8f372b5c3cd8fd919f527c627a84f300c2054c63d88fa938f0e143848a4f107a1de4743869103463e6230dc61b14ed26de14a8bc4936b2b6c7c6499d854e3aea1edcfe907b525f66e6814a92c3138c2918e4509e63bb402f80591c991df63f8893e8e5f31cc7cd863883e71aec0178d7e830b06140f990a68da704a4088468f8a322a2428a468d85da147c3c38cce8c63176c2ec81971549133e67388d90d86133c28a45598016106411f42538e063314129446b871a1562176c2ed1321108e2fc834c87b308ec0cd434da32a45e2129c9b70ef9087e35a8cd91ce1079e4b0890312f6148c4b541db80661adc5dd40d581aa18140ed8fbb03ba079c10cc4a71f3634220f3c0d503b63eec0ee83170c0a1c9428f8a790f5204bc0f881e7096211ac33780251f761904737805512e63e9c703898109c613d443d88dd043230b44c941e781aa076c7dd81dd0c0a29e43d48fb3025e07c418b8e2b03ce0b446e9823b0d1d079e02a8fa71c0e1814392851f0c820aac03f80210d1e2fc41f9897309f621ec46e821903ce260210cc7511365079e7c6899283bb18147d9812f03e21d246628703001a1a34244885b0966393c71541db81aa04bc0f8864106c628747578de7094e076c3a48dee83b7181418b87250a3e381c29780170bd205c44c5896312e6260420284e309e621f44f78d7281ab03540a2c60522a503560368a1d094e3abc1a181f1012604bc0a28de70c8203543a481eb03b603f44c841db8c82076c0ee8219221e079a10cc9af133a108c318870d0df227c20eec64103b601540f389af12da267438688c7158607720f3c64103b61cc43a988dd112a2ad4386899b12d607766b981712165076e4be873103b5035650e84910686024c15981c103ba03544b8897d0e5e076a06ac1e70e1a231c4668ac3150a20bc4598e51135625b44ce898708462e046b984e30e7a102437d85b70b72060410c821f06720cfc36786d301aa035c12984d5138d079e4d789850e62138c0f341dd9322024c07e41db92f63b9c4be406d862e076c03681dd001a0aa47ed41dd8882076c03681f1012604bc0a28de7228a077435b85f3035e003424283f083bb04bc18b83d90bd617cc30281b303ba0d3401a8147073e1ed41ee4631935e25f42118b3287b307c4049812f028a379c8a2862f0c620fc47e341db862e04bc0a28ba1094e379c0f88093228a0c5c0ed82ab05a5079e4d4899b07b2309c4b541db9f2238f20a2c02300420d8c03b903d0d1d04be18b8365028a26d40ed867313ae19d43a0814900ee109c16c8f91218e0aac0068af10f4a1d8c088812f07a63e8c09883ad01ce12248d2412f84fe07a40f3868d025e0312578c3dd07ae09fc0f481e71c121a324dac365062e0a243d88ae114d204246c041db862e0514049836503e2076c7df903d05a63e44874914508d70aac6a68fec847f0fec2f5900f2301076e0f88145012601dc54c914500da11ac00681db0f4a0c5c11f83fb07e2129c6388c79017e14621a6c1b303ba0d3401a423f80da08fc75a8feb11b70fec2f9872715a108fe04e887e83b70c5c0a2836503e208fc0ed82a7036a21fc80690c7222e02dc7a188b183d20f7211fc36501ba3c242598593021a40f463341db828a0d9418b81db0bf6319c11f870115e212cc5d0802705060f741ea80bd028e3fac56881ee847f076c2fd8317028a0d9459c82d100da08ec0c3800d0d1243a42588d4c83b705140ed8365062e0b6416880770e022bc42598027050607e405e83dc83b70d9418b81db047e0f5413f81d10fcb) (ReplayFast.packedGroup 6 0x20c8cb853307f614542ab83f0810717dc5e2404b847a27240f1804b047a041c4e480dd028a13c42998a7b20ce269c2d689ac8097013411e80dd1392041c1938329062a0c841968f5f09e214cc02587630e32419c4d3895f135a248449a85ad04f60d1453b85da80970c8418a8329064e013411e858b020e27241e58a3b00321d0c7998083012e012c063408381ba006404180c71eaa0f846b5851487c3021c2cd895307c216b42f289a687c326b44a283e1125d01364cb89c9009a08f40f1c31501ba1d0c8228533028a02740f1801907ea41ca4cbc04d047a27243a18145132e17dc3818f232252284c0b38d42932f03744e4804d208a041c11e898d131e16b6780832d1122293c4ca893f0e1238d211ec1070c0616b468d404d809a1d0c662823c90b7263c4ca832d20ce262c48a898d195e254a026c23d0e86013486e856a8ddf263c4ca897312c6101487b404d8dde08f4004874310b6123426484c714e6013428e485b894e30ea377c1070e860eec1b987af18ce1db453089ff1bdd06664ca84f10de21c240cc8940847b08f43a18def0dde17dc11e874310b646542b1485b820e272411e86ef10b6002c0f98015004617dc2708f331792059c509485b8bee1d0c006885b0ac611041a646ef820e08f43a186ef18ce30e43b746f38046319c5fc46ef847a07ac7994569863e26e211ec10701ba15a41b7847d0e8608f43b7837317ee31622b4c743047a1dbc1a180dd020e272430186050bee15a461a898b09e2421437786f10de625cc4cb8643133130d63a1823d186915a63a1823d0bee181430183730ad230d65fc847d17ef3fb4799423d820e27243a180dd0c82129c1b786030c0a17dc3448c67047a1db438c90770f5e15a64e480dd131613c4379897312c610142b48b1b9636226a1b7c36f228e1e525ccc4410bd50dbe26586c3209600bc8d34239821608e4167836e939316145cc89c918812e662c28eb087c31c241f043cb8796037485f4b798136146a451c4051145070e14a870903852dde51d87a116e73c6c4ca4add939e0d646ec88dc914719544514ad58c22376a55ccf5115b62de2549c91514ba262a53bc171159127ae631857513d61fea2adc8dd0ab523d666a84f509e601841f988f51f9223f2518c8dd13e32254780493994460b064c5898d0c86263a059c5f7012319b43a081f321f224e4638852b0e4a38e416081671c76024405949398cda17643a08419215924ae00580091bea14bc21983130a2a146409b8c829247186c3d08994921721143618031181d07ce576861122a6062408381f30bde2a0c8bf8edf141a068c25c801718e2339c4a988451ebe248c0068f1f1ff2242a491d129181e1c0c018873f230107ce491861108862ff48a9843b002e041c0f983130d2206242208a13032a31c47af897319aa23ec4a98c61127e3f54494898d00c220c441c83450e76293c42387d306720cec0fe8201125627444ca492b92c603743d0898109c627c427b857107ee2dba491c43b031218442208a13032a454c0d181b503a63c2c72d87a11ebe254c485c90b158a3182485c83f127e383c4ca484599fa23623d6c2a705560fec7d6447188e611c2083c5fd020d15361bd884486cf0094010859306cd150628a8519173204dc7d7850883cb44144bf41999246242c49d88f114ba24e2083c7ad0e3e14ac3d6871f0a661eb4083873f0332312c13a41998f5a041c0f287410e861cfc0cc85410a9a1bfa457c4e312e51bfe4c58973122a258c47d8a5d125115063948a931d92265449f85410a9b2a944b9454193161c247af86ff046b16d44c641e58f5a29da083c7ad020e0794570854d0eda0da479c8ad4820f1eb476481e50a9a1db461a8f390332041c8d5892a820f041c0f28ae10f5a15343b68ec9188a199c85f871f0a3e3ce47af81010cfa22bc11a8ab914622b742a0898094631eb42a68f3903ca2b843b683691d924294622832d020e199c33e8101115e08d449f86f1217e3d7c51882df03462dcc3c086910bd92dce7af88e9166320d46304a31865a2104474877a80a7014c00648af8ad6159c2648c3d0919041e0f28ae10f5a15343b683691d92311419683a70cce42fc38f90a51e723d7c0838101068606645188995127e1c245988b2d194e00d44578831107a0b8416f8087034604ec28685ee915f22bc89785b511fe2ddc4bb4b319ebe1bfe37f8b1b90763182495c50b187a3a02457cd17125515360f2867f18b6279c333856f0f5a1c8438f851f0a9a22bc1898f5f07963114297899515bb06644c5893f0e1226044c6897302a616d42718d9c948f1e6409c8bf6943726344c08963143625ca457c1e50f5a22bc523854d15a9027e04f800c95ab0664333864114472634494891513162dcc4a948af8a9a1eb438f81e50cfe316c4f381990cce1904457852f188a3d7c1e5893f144626344c08963131625cc2da8d3a94471bc43849182915f14cc38f454d8f5a079433f8c5b16610f2e39d873d130508d656a897e83cb1eb43b4876b021e1c7c0f28027046a14bc87241e58f5a1c840878025213612ac1e5915d18960dba0ccc6090f5a1c7c2a686090cee176c11985d90f5a288c39081e50332116c00583cb0ee213f42978b568a9b19dc3d6860915ba1c7a22dcadd08b6176a25cc52f0c0610ec68d84d10d1d124e3218bb7195e)) (q (ReplayFast.packedGroup 6 0x1d2a2b4c4b10d15158609b84d6813f027c040c08100a5157e1858b168ab31e8439f879889732bdc48a44b59ace3202249c737138d123616d88b483c71c240f1446b80be27aa22bc709169d10f63848b9488031a4c24942e585b60b921fdc00b09690fd6156876687c3336c63043d18e1234121e6cfed20b10dd6290837484631ad411843c780162b5206acaf501a90efe398875687470a5c2f04389854e289213acaf504e90936153838881cf1ad412640db9376223a03acd6d0095003603a800c8103036c006406b80d60032027c04f001900de01b800c801300240734007800e0202053c007014d08160c68a07061e334402840a3854e028c7fd8cfc81470a9c051820505f602947ee803485ef247c412896c85df19144e1420587462b42051c3bf1e6200c401980a3086e408459b40a38062068c1df8f31054e03741e6808701462bec17b800d02e20654102843d181a145439f8ff90a3e2a0c35e8559078e0154169834305de26144bd891d12b6240c4d4896b135e392440f8af685df1c3446388cd150a2a7c1e882ef1356247c4ae8af712d90bbe10782ef07f6072441283e087a323dc47c8e4912090f1e1e3870d118e23345428a9f07a2083c17783fb03920fd413d890087f7244c2b9891087eb072405883e184f625a21e8c905123e02c44b642ef85de25421e3c95b135e0d2c1e343cd806240121e3c98512f626bc56d8e48877f0a9c1c4809d1fe23cb21ddc4370a62146a1bfc52500c22cca1bac4e30ae210045f942b199aa25ca148ccfd0a2909fe3a28c0284b71ea452041db87ba096c1eb40df86f20f5a039c0730ce21d24128848913e611045778263234901ce06f82910ce209fc88d8fd30e92379c2fb870302d60ac4039903e81bf0374148867104fe446c68684f10ce20a447e987490cde19b474680df02d61c0a06fc671052209fc7e987491bce076c00680df00e61584283850d1d6645e2148c6410cda0a441554373a0ce13c2155c929132623ec4b980611c610a4614880dd055626544c8836f89e21c24157c18d127d0aae14882aa83b71d2424381da855702144c84291925219b44c9864116fe237455a870b05220bb438642918cde19c4336809501ba13c474686650522147c07e8013194210ec35b9154852319047934271871e09c464240719d7a01c4169427f8e92122420c8580846308c410f425b84b63ffa130c5fb025e377a12ec1f1066d08fe00c80cb81962c4a11eca031d0d07de3b6858f18c907ae3d0871e81eb03d41ac8c9e8123024402541e38c0610ec69b8ad2831b0c542998d57137a078c2ca818c83c714cc4de84431aae04e48a18a11055a0abc46d419da31e45d48ca819c833f2cd41cc85ef069a067617b900483330d8c1e9418d87f6144c63440858a664594042807d043a3ecc01a410b831201fa070c0791bf101fe2958c990e4a0c943dc407d80fe14ac03e40d1a2e6067c01290e480fb1814026807f1c520c4c57480970c0a037403e40978a723c5a042c53301360dfa03fc145008d013625c8ad2808f01348af804700a23d7c02589931d0a2cc446e40518c0a0c4c58b8df508ae005c6e28b630466067a026c04d009603743dc89931a1e28c4742404d809a1814192805100fe02140fc918b002e00d42d48d1a810b0c940048007008e1814025819f004a00840ce848d010a07ac6fa8017180e3dac01a407f809a18142d28443204201fa028c32504fe2a541e883c7009a181406e80511c52249403f9181006a1444070813a80ff03740258995127e1c244c990a10796110c8bb85eb20861a442b2856f08d5014630282af2351013606e804d001618141fd8b9922fe17bc0da890a809b0034506843b01ba181413081af0bda1b0c12e8047002e3fbc0fb91a9064a3d7c4b9898f131608f44c640478c0a2bd45748925008e013402580dd15ea18145d887b900a215947278097001615b43808f75095e08fa026caf50c0a03741b7804d004601fc04b4051808e2bd43028049012e013406e80470092025c0058af50c0a012c028855f1e9608fa04bcfed0ad20032028c0470c0a2bd406e800b0ac61c04148803107f64602026c0dd08fa0dba023c0dd132a013400382ab00a239bc023887f127e2bd418f8df513e223a46c989d080a3012c06e8af50c0a2ec43dc82ab00a2428418f83cb06860b3c1e683bf201a37d44ca8017132607dc3a981a311ba235c4208847127e31bc7bc80d117b10146026804b063e418416a810b06ea17a46fa8016809b0c7c3028bb115ea03740258025032201341559061143a1ee2026c021004a037403f8ba10f71012e4e4804d13ce012c028819906d6025c0c8831f20c20b641558e4e81c70aa43d64097820e038c02880dd012e216a071c05103321d0c6064051809601342c4858b13ce041c4e480dd0e8617dc34185d9031a452c00a870300a246548c08cd907d62d5a028c0dd00a20fac071918080a31e5400680510ad906660cc860503c60a4c8d48f5e83c7066404b804d0096041c4e4898b131e16240f1898d12e608f64b18b1b1711078e302892b1a3610ec2978b4b0b4a46c20ccc09701ba041c4e4898b047a1bba04bc04b009a16244f389c901ba0eec1b987af14c208dc54a8083061e0c6c687819881070f741ea812b1ce5012e822804d13ce012c4e4874315fa08f43818cc51fda) (ReplayFast.packedGroup 6 0x7b640e8bb882f705ec348917b0ab230c467e8e9b0f421cfc0f68a4704a23424488425182f61a448bd8c3119fa3a6c30285f7127107b6348917b02f61e8439f8c311d7233f20d0c2a7154e271c1cc897c82f705ec6c985aa82f726344c98605122a17dc0bd85b5131505ee0bd81ed0bee428430181a111f634541938e0712e6054c7808aa511321f4c279851f18450686348898f0bee068428f9065048b262c7ef892883431ea42fb8605131609147ef892920ca14ac67e850d12e6054c74c8ce5154a1f0438080550341091605487a90f3a0e6c1ce839f006a1e5c380879d2006110c053879083db2654349898e82f726342fb86050796263c0bd8993122a262c4a98add125105ee2fb90a10c06181400c83cb0d2a1a5c4c989631316254c2da817b11f603847038153153905ee30289150bee262c4c082b303da15cc2bc857712c2003c2da88dd11be22543fe88b31dae17240bd8c2883db003c13d85b5153a30bc201840511ba237c47088950ffa22cc3ea8ed718520ee40bdc17b088e1f243e287f7138a04f403440e1864214e437080e083bf0d448b541dd949e066649f899522f627420b5c405199103fe2fb85d880e7263c07f86550c8a262c4c68199130205ac03941998a6614ac4b9851f033224a44fb8a58833314ac4c780ff0c8a263432a898b0c821d342978309054e17dc75d85d90cb2065c781819f1df62a8c6c580a50e3103fe4ca852b12e61cc4003874d0a6614bc28f875111ba21ec41a80ff22f607744c084e3136a066422989f70f7217dc84a41dd83ba25ca07fc7310a56001c3a888df1166237441a898f122a14cc4ca89730a5e147c5db895301fe06644c081dd93d6336c49489f703bd0666398875111ba21ec4b984e3136a13cc229805513ee0fcc3bf85f70bb20d8c6f340ff931e1cc429580070ea2237c45989150d9e09b45db895311ba2254299899512e61d34297851f1e0203fc4c089b513ee0a9c3a5870281ff0c3c299852b0bee0aac0718ebd033e26740f68aa3032e4584052902b0bb225f420b81990b31001e3a6852b0a6614bc2b789951ea2011c003898f01fe2634322869303ba24544e18953055607b618781ed0062029440f41ed854e0c3c4be81ed203a422c01a41ed854e0c3c01985a50886147457d8fff03da4124265856500923d541b1877e83db0c3c22781990bee22f438e41dd932a258c49f89730e1227442be857b11d2239c47588fb10822a144598245148a1f1207fc52b0a5e14cc0238f51132a15bc07f81d1927e1c244f584f081ff05ac07f86b915de0e2c88d416b8a5607b488d8441111503fe3a485ed173217ac0dd850d21fe40542b340078a563d442b785330a5e17f40038db30d462aec0b5850d0a2227ec80240078a5626342fe80ff0a5e14cc0238963000e17b45cc816b037625cc48a8cdb1252350c1a88d95131505ae07f804702d5001e29580ff0a5e14cc023800702d614bc29591590bfa03fc2998047233a288a003c0471ea217f43578aef16aa1c1407f856f0e9a350c509800702c6059c381816b0602247c8ce813121260dc4781811113c905ae1b98994808f3d443a689950ade1814028893f008e05ac8af81dd00fa0f1c5968d4103a21a444e888e9106a0f820e8c1dd00fa329c3028b2d006a2bbc7c78b991b1e40540e885650dca19e43ca41dd8c0a3ecc3518b2d15de27ec01a416b8e9a15bc7a88047132a014400b898f02d61d344c68645055505ae7a8893f071a1c24302872b0ade3ecc3a48af915de159c2b19129090e120487180351dde05ac0b381af2216262c0fa86910caa0c9458540478c0a005c18f8af5113a1ee460381dd15de011c1c5825093d72be47f680e3091211040f683f093930d0c3bf4051997201424e3c36503b60b4216ac2b5032e36fc28482d308323fb215ac2d5056a0b62033c067000243ba4ddc60715b126e639a86990b3a41ba4d5cac5144d1dfe153877e856b0ad47f6499798b60dac4cb499981622c3c41249978b1e316c54c8197132e0b5c7f684190bbd265e62d81970b1e2a6428185de88472af4298809b084614520c2c1af0309260e7d79051084a14224b8c2950e560e148ab89cc92db15e43ef49618caa3b92488d03b074a2b4436085f28f2342643c887029213242448989111c4e23ba4afc98312ee23fc713892c92bb15cc4b04951913a332c7d648f991f201844b8492fa03a34f2495c60515b103de2b980f6870f0e1c8b44927860e3792492cfbd19f9247e3808e629217231441e83c891ef110c05291992055236e14f8b9e916b146428a809b0699216e25584de903f0a9c5a0481ba03a093224bc29d170d05de3a08a8a803b3d0c17c4011803a127c24b81771a66004208cc11902851eb604a8e108ecf167c1c3877a8eaf0d64724475380c22ae2028ca0700a117a636c88de80e701cc88d89270bb514d6297843b19be00541928e2888d317dc29a841f08d211b421c85e88e33135c31c46ef95fa0032026c60300991b660078a9f18be34d457b466f82e226da2f4d12515c907de0fb8b591f2d0a3e29581071492457c1474247897a091c3f345e58a5e2ac400a86030876337a2f0c05f17dd16b62fd86d916b903de43c80f71c890a6e14d805b05750ff640d81a882ef21642e585c902ee0ff22cacde70c6116062ed8631032e01ec283858f1fa6))) (q (q (ReplayFast.packedGroup 6 0x11042f985150ac2146206cc2a721a103467f682c880cf09d43dc889c808b0c943d982890c2e298c62581f902c6034201dc067132a0114883803a808b2a1439883510eaa2b140e0834f007602545428b7f0e620d443aa849f1356089c41782970f9214ec402884d02360114000815506720cfc1c880d8808b26ac5428b7f044e1cc41a88755093e1f8c41687df10221f24402882f052e060c5ce90eb008a0364014811f064d00ee01d8990823726ac5428b7f044e1cc41a88755093e09644b640f1958a0d44619803b078203c44178a8506a2019c649873106be1d545bf849f0af21f8c416824b0a92204c14b82b3109a3cf41f240f1950a1cc41a8803b00ce1d3436287550ade2dfc32082b302363cf44d582b30e9a2a1401d80670d8a2dfc32086550e620d443aa856f02360d7c649882f01e1046e04a8d0d130a293408d911a81e30f9c07890830496055471f882a87cf2a145bf86550e620d443aa849f06be324c41782970f921f8c29d8805102620b44268183049601140aa90f084b32a1439883510eaa15e45bf849f105e0a5c1f38258864f36bc3eb424b8e620d4414b833b2106092c6d742598a762132127c7450d4a18da0abc60d1d95019e06e898101ba00ec542873106a21d544c8824f13161d347038351150a1cc43aa8579012a13b45bf849f105e2b1414b8a270572089c3f187df105a1fd41f3884d0a76055c43483f3083e258c38788cd10da096403390eb0a4e003c1938b6e84b320bc6aa862504b10f9e2a48d4702aa420a193c3e70895093e06e824f130109665b7833e849f09642df803b150a1cc41a8829716fe1d546e89159093e26442bc87450d4a1f7c193824f12a50c9e04a8ac50e620d4414b83271715093e04a8ac5049e24fc62e83279baa2e3a12cca8516fe19544c7403b807609645428b7f22b220bc076873106a21d542b783270cc7263c32a898a8a77089c80f83e4864f1d143d38fe30d4a1e641bc87d703f646bc758403b80762652076c0ed0b5600ee01d8ac5150a36a215ec8070fe109661a88a8516fe1904562825880772b145428351052e0acc076803b0cc61abc4c58327131e324c5bf898d0c821d2407f913702e242a415e8f030a7627da193c7b3131636ac775893f064e461a357c03b150a3ea44c787b3150a3ea44c780ed150a3ea46a785bf06a22dfc8ad86410d463302331c03b01da2a141a88b7f0c82198c2df8fa922b625e435187490f662aca331ca8506a22dfc3208ac512ea09662fb8d4a807700ec4a940ed950a1d347038b82807720bc542829719760e0470586410fae07ec01d80ed0b7e45641c083af0e9a17f43518db3157636ec39780251c0a09641458d77051e381a076c03b0d8a2a14705882f0702418c0788cbb093e190414b8db7158a289c3f18171114a198c30f80ed22b100ee5428e0b105e0e0483180f11976127c3eb82971b6e2b143988351057200ec3f187db102620b4400898f139e30cc0aa81831c1603c41c0898f192222146d7885100521a6c52780d90a8a2dc234bc6011d950f962e18da687c70f8c1f246599a621d42307c34b0819166630891528af706d406d90288ab31d046064535983a28fc09b80a689971dc475384b980f62a62227c74103ed0a8e2dc82a30fd9095646887d5156a09cc121837d0d2e07fc12a4447852627d2201ca0117d90f1e0058244877f29e464343b986ca271c168897d005e3ffa1cfcbe1131902066d2808086030a9c8808fec85ab01e416a42dd80e629ea155c52b1fca146409b8982848b18dc31e84cb09150306307841f150203047e8423f8f5e0c6c1b283d507ba04ac1e1814a836722e411f417b931e364c0bd81b305560b7418d8325048a32643d487af1ade26cc49a88d5124109160d982dd064e05ec29a82ab064a0c6c4c78d930d2216ac15889950732264c484824512bd0b760bd82dd03650aae0bd81b3055632643d4917a85571a440bd81b30bda0aac16ed0b922f50aae18d8874836705ec348839f132605ec3488b9903660b7477587b91502037470385ed1b1e058c0b88b091942005c4c7820f131a254c1808d431fda028c15543018eb6339c8d642aba35a3f0c15542dd82f606cc54083cb0e4245ec06e87a11c0e42841e3817b03662a04392852f1e0104d62f584430a2e1e7c09a918e836706cc0bd869105ba0c0443a85ec860345ec1dc80dd03661a441e590a106020efc7808d751a350efe1e583b922f603740d982dd21420c045f5898e8603381c1e342dda2f60ee406e81b31c0e0c044c7898d0d220f2c1df90a105ba0f1e4f788df22190efe06e8e071b1e05c4650831f06120aaa16ec1b30602179478041d39c6224a20d9c17b193245ec1808691173217ac2f681d314321e142d88cfd0e0643fc0d98fed0655074e0bd8691173217b40d183b9131e021c17881d321b206bc4a98915127e09ec1bd829d05ba210442a8cf71325074e295917b02f61a445cc88c90bda0ee406e8301131a263c62085090ade12bc2cb8425227a176c0b881d305570efc48288f311e223bc32282aa877f254c4c9864506960efc46e88e110421f5425c890e877305ec348839fa2f60e660f5873f0f4230c42ac8a4715ae311a180c17b0a660c040f5917a8603254c4c98329031a26344c78645127e3c5448a42ab9e4a394c1df426d99222632128c31b2171) (ReplayFast.packedGroup 6 0xcc3588c2c86cf0a9c493431d863a3592129c00d0a0d032e065852b04a50bce35b863e85d3038c38141ed931e258c60588fb12a6245400781ec85cf2dbc19d40c1818211a2143cae10ee2316c1438082857b110469641b9a2ba43940dc84de856b021c173427d832a2ba418f8bf10a020ad2135c6ab1f1d08ee70f907c847301ec827802683bb07744624237932e356210dc2390bbd078659687051ed200d20ebc13716cd058e20c85d71fda2882093c4b10bae41f2072c7ab07361e72040c7010101027e380809f21fd037e8ac8750817b3fb415385f317323c740f081d705b102e606e83650e7e1e941df40b792161c3a020c887046e086c02083431c0e1c3c4638a8517b6261c39e83431c0e10344c9404188760c6405b82d9008214c428c80b9017a03267f682d0817b103c23284a107e102de0208025012602dc211819a81773fb437040b784360aa40b184e50a6210ec28c8ef50be61c0c04d878f0b65010610d8531016e010421d84e50176051c2d982e919f102ee21d85310a32139421d821b016e010411b88870b2214c40498319013616cc67c84c30172118c16c80bb004e049c0888ebd0826415a05dc31905b208cc7f583d2808314c4443831901be16bc67e85b1073a01040a4802704fa0f543d584e1017610cc28980e5019202f4652846d1d7a10a2064cfed05b2062c02940bb8a62146405d8c04808333f41ce85af0a62221c049831907ae0f4c3d5827d09c2009c03b80c905b2144c23181271d7a104c02041279e0e066a06fc531110e024c18c851505e6049c28b843717ae00d475e8b3b073a10a4270846d017602e41e98e7704fa388c3cf40b7927e0c6406f8149004e0af411d8149004e0c6467e827d073a0f543c4870f118a20f421d827d063214c404a80b70a3208b4043826b03462e4215ec147043608dc2988319012a1c2c7d3870f118a293c2ff89950f6a08ec2cd85b30ef610dc1bc80b704660f5211dc43b057902de05b82d881bf08dc29883190e16037c219843708b2010406680cf013601dc01a802704fa062c1e983dd21220e7436d87b481bf086c11b853101261c3c4628a4f0a2a0c642cd80df19fa0e741eb83d304761e2413e906881bf02547d380df04760de4364423b87ae1b7c1e940df812a1c2c4ca87b501be1dea10dc5310476272a020cca517ae0322016c82f012a0a744e887f1071a0f243d68395097a023c0168043008220b44268c6f0682086c6c842e98176146205bc0b70a310af62988d850a3602dc169423b8b3624fc21d80dd132a14c428c8087057908de298809306321c2c11b823b02920ba405b8abc85d3213c3a1836505b22ce43478afd1fda36145e783d913c2120a11dc84f0a62024c18c870b04762ce46c2848305d2162c35c423b909e1d0c1b2853101260c64385807705d23614168868f06ce1dbc35c8563047643a21b3c365063214c46c282d113ce062c63f8ca485d3213c3a183650632120c57786b913ae279c2ab827d05d20f4a11bc3650a62221c04983190e3208dc3d883670d5e1c0473b84270cfa13743b884af095a32b48128ba902723d22256c531028e02f405b84650a2e10dc2d942378126221c38c893f0e5608dc1b2809306322ce416880b7095a00cc21b83bb0fde3472256c23706322ce405b81470126221c38c85310b662ada11bc093110e1c641b28531063208dc262870105a212b4397802f1e923ffc09c83d28e5f14c42d989ca895b00cc7f58a36846f0c64049871d110e1c641b285310ec61ae42568fed1b0a10cc28c809b0b6633747f584b108260f4c11b8688895b024c18c871d0ec61ae4443871906ca2ce4168807704762a642138ef9096212b4397843b0eca17ca262c093110e1c641b2893f06321dbc3958b3905a201dc2c98025095612bc252872f06ca14c40498319098a10ec77c8bcf0be618f43b2ce23231a0f4a397c531006610dc3f78465017234741dd472b8a6202541498fed1b0a10cc3878519118a021c04d883d05c616cc0d18ef48e3b0d944e3828d0d161c045d3471986ca0c6439f87a50d5e321c3b581490d151b8665282d28457095c11546b986ca2d7c01f8fb48d5f1ec43118fb5190d03be19c834101de36d2347c74315322c9a08fcfed0a6e047a345c3dd046e0a3208fc079023d01c67f680708c4b1ec46d885f514c23514872421f887632842fc86bf0bde40648bc42138c0e10ec29888b481870c8453d85f7162202841098ce717e2377c0ca87650e02030c78184b11f7e36343dc821f0d1518663a287990f2e427467e45ad8c1a06541b18a148327368c0c98c5a898b17e421d8ad308c6131434742a1853e0a82182c2a7036a40341828f428ab71cc439e89868753186476541afa25a130437441359f66181435a8a97125617b40d7813486e30de45da41358d6a17ac3a280dd07322e644648cfd1afa2ed409a8ded02560ea429987031f8e164470389930e620a4c71d90ed1252156c1b88111228225cc43d88f509c623e22b0c6051501108e21d84228a770e3421e449f812a3132225c5290f0d107e294841f198d0f9e4cb850b084210646f18ff687cb190c525435f8c26065486582d0869f065419f40db81b616b219fc2a706ca41ea193c2a71e6d0bae208850484b3456432c424b8cca0bac0aac6a318e618e42518f9b1575047e20885088237)) (q (ReplayFast.packedGroup 6 0xd4407687fb107e03ac49f8dab040a262c02289150df22f02075c2b319b601841d7870922d638b41e4838d14da20c40d1884714c631bc48a8b3f01d636d40a18803101104d603380c30f6623ec03084ed0562138c7228045110218246d58cbf107624fc4db81710bba0fec50940f580ce030c47d806109da0ac406e898109c6391402288811b5620ec0ef893e81870acc4c7839f0186263c15988fb00ce258c39884ed132a01cc66d80ed107e239c07a893f040a245452e82dd131503d61c68e2d0e1203c61c78e32818723ec030873109da1bc437e84e3130203744ca801b06a2011c8a04045802e23ec4b180451525019e276895300ce24a406188fb056227dc07a899507c2404c41c86f10fa603c407fc15309ed03d606e8e271301030e03380c3131e05944ca8533055e019c49489530e621c241c2829509de03d44b885c3131603c603380c3131e24a44a9873101e205944ca818d028a24fc48a8385047903c603380c3131e13b41588165132a24a44a988fb13ee13b41f08e31202620e432086f10fa6028655480fe80cf254c4b184ed0e9a019c050827d0bee263c48a81c3130203744ca87b9162204f447d8d8d02e21f42033c06701ba26040e18165131d019e27681531316254c3a6899504ea019c4c78915038637744c089eb1319030e4a986c50e6213b43a6892906b2030c4c5815315ba273c32a891511ba225441a81350b921ee437d8dff2245030e49489530d8a1d34061898101ba26543dc8eeb01e2214c45f891506520c4c4fb8457127d030e039899512a6070c494875711ba225409a80c30ae61cc42cc8915056e06347ea41358d8a1cc4276898b1e022b7409a89148387030c4a9857309c6258c39883210386262c61386550a3e1d4439288e10c0a1f540c689151e4a24fa0e1cc79018701cc4ca857309c6258c39884ed11f60ac40f48c27122a262c4a985f70bd22f2a039c53f0e6213b40398953018624a40e188fb05621d4a0e1c0c312521d343b986c500e61ee44a9857309c6258c39881c313162b7461389150a3e37f20e1c74d0ee61b143dc895318f624540e182ae81871d343b986c500e61ee4589874d0ee61b1403987b912a615cc27189630e6213b447d82b1184e262c061891509c61cc42b98c2713163bac2fb86d9061221f442188df127e3f5c3aa835b12b901ce2b984e312c613b4198831b00e6237443d882110d60f3c47d82b108a63bac2fb8e4509e63cc402a83f305ba09b42ee893f13b224540718171085a003c85b81cf089a0d0c3658b68879f2f74198807311ba21ec44a831b0ae6138c4b1873109da262c0a98c270caa13e428f85cf00aa2ba4563817100320b641e780ce866315cc4b1892906620fd44c588a3028a24521facbdd066315cc27184ed056227dc27a887b11ba3092039c5730e621d4432a898b17c22634320875506861dcc27186c512c613b4899831b122a0cc447d8f310bee29ec07f845500e60fcc3c689d9216e10b402a846086630c6c2b987310ea219545e8898a85bb0b7465c891485bb258c27682b111f61cc436281c10bee0b744a986d911be0cc406e8f5115410cc63a687b90e3e4254003833085bb17dc1878dc705b90e7e27682b1073d07a606e898109c61cc42768f5112c6309c4c586c507ea26440f4895301861d4c49443f59302138c39884ed1ea2309c4c5871117ea231c1f98b7b150a24a460a8750873f23ec06e898109c613b47a88731125227dc3a984f512a621ec13f88dd073d0f461aa8d2482a33afc01089dc820b04140a842f58bee1b6209ed09512a1049629184e3001e11ac384829d072e0f4417a859f0ece04f4045812511d90f46384859d0d3213541e884030b862f4a1cbc69b034e10f217ac4e3138a1f9c3f58e2f10ca34ec2db885908620164230407f8c0a01fa16ac30f0a560a9c16a80a512fa128428a82f5072e412480e86b711b10bd629580a5094214541538aff061e2a04520908b07ea00d48158cdd082a41f450e802704660bd2250cb3521fe3bea053c5150a3204dc0534483899a0bf409c8ad088c3148c52b84f6879b097c68941d988761e9c7f2880f182e1e242f88014814f029c82883cc82cb1e9c2fe86ab1a3e2cb42f682cd225a07640b242a985523ba21fec67921790e2e0138a1d021a39da117c22f071509f60ca860514aa339c2ee827d08c2030a031c05b00c6277a002c00507f906be1448601035e17aa238cc1d087616a41a6412f86ca04bc3b7446d861615ea1e3c58d18b616143a08209078d11a61918c7c88c7025475244598ed6319c64344298f5229fa138c69b04e1107e32a827b1ca9103634c89c482131d0408387af06360d9438e8f970212321a1c9c393192d09b618d8bc70f661ebc308819522a6005c0fc828317e2377c06a8568818710340618016848b14ac1ac875504da27342b787450c8214146208d9b0e061084122816d1c7508f63848de9047a1de4207c1a30d223e3a11ec709047910363088ce6880304341b682d2864b182c192424b8bea092a1eec9e9183a28fc2ff86ad15110c9633b862483fb07fc0fe847083d30c9465141a1820e0c2419f87af047e07a40d043bf863629f21cec9810802263200fc01f10c50b5628b8a2f1546146409c8f66838f14e419082d4818306240838469018200520c9c613038e107c54c81928737) (q (ReplayFast.packedGroup 6 0x30342784085931e1bc40668953008e245405482db06f63134420885511d23c94442899312521c843d081990e821c0c18081ec808f033405489530156021407089950e6e0e040798973000e264c0838df5131e005c3028047127e0a74384812d01fe138c4c0804b1f66087435d80350346044c7078bc301e104b64a980cd015202ac0708995010a03cc4b98007132637d4023893f053a181400b810707021cdc4c585b5131a1d047d986bb0346383c21e883f0d222b145cc8fc707c103fe070899512a60334054808501e625cc00389931bea011c49f8709053a181400b81070e6e153442681a311ce1aec7d9819881e706242958ace81c3021407080851326001c2b0897281c31e84785408581560334054831f010a264c0c4897307c227dc41c87d301c21dcc06e89811246138c15880fe81c30334054831f010a264c0c483e11062254c4948313127e124c4ca40858626001c4b9852b010a185c62a828f1329021600389730a560c7c494803b0e620c4c49f80ab131603340548953131e19540428e31132a01540a581d90c3502ae0e080cd12a616fc0f9861113261cc4003834b12e614ac2a88a55127e3f5466d8929007620fc4298d89171a265406e8c55131e091446e88d7235a20d442382b9067202ac12483a2819b03340a288fa819b033447d80e1127e3f5429981c681c3038407987a102f103ce06688fb06de2652066c18d01c2041c4c78953122a09ec47d83211172006418a89950e6e0e0429988c114f624fc4c5829d072e1c24657898d13d6260407988411dc6021c06689db025a145a079c85511d203cc1db8aad0ece050218ac0e1196223ea0c6c8fb036623ec29c818d127e3f540e3c91501c2041c4c781c716ee262a0e3c95312520d1466d827b212d038647d89531326001c4b98539038e24540708853036624a41cf893f062a3bf453d898f11aa262a1cfc915000e25cc29c8f25131e17f462a8b72838f23ec4c98007012e25ca070c8fb000e25cc29c8953150a00ec494832101c2071c3928019131618544b0898e87333b5c0ba8d4683b722c40ed435f817e25f2155c00712e502068888080829714ac0a58509084a0fac155435b8966313a1acc4b3094a18e20a5c52b157d04a6094814a86a31ad41cc4331931e254c4c58929131a173448a4329870a254a01ec50b07ce10842eb8bf8807300f401c4323854e378c1c484d2842f0e0474883b110061f1410b8dac85f30c1c1538de3071227e2047c1bb11762a346524001812a2ab414e802d0002023a162cfed058a32ca175c24d1f0202742d783ba85bb1be42e28b3284570f5c1e987b104550ade73680ee855f06d4578901d16ba2a4444780a509ae34a214fc7e111110a663d589a519fa1acc74b427d86ca1d04583427586060a9c17c426d8a4e2cfa129c2eb04a5094604a823d91963a92117c289062e0f52113c65f0f8902de09180b6808b0c5c022420586060a9c80e83d312fa04a440f41f59536094a06ac38f01a902ee05d8417013a206c1268b3519ba14720f4cf05053e0b7a0f3cf050351077e36886cf044e12643e240e98f461cfc0748cfd1cba27f47c041d189ee102403240c5864601ac06241cf8bf210ec052902b0826469c1f84049862e01220e1c6a30dc9054614483d514d23b2c0958704827b1e8c09e414383fe1f7209ec6670d4a186209ac43b1459007e48980dd1241000e001801e822f045c05840d58fce294a024c1951bbe1e4c7e185dd0c8212c414987011fda430420984191d7e0fb41f580550092005c76081f503f215ac09785eb03460a242ad913d0d221ad406a813d026a079449d843d12fd04f64a4853b136504d60f38135115619644d84135936a14ec49e40f5864632aa076c8c5107a293c4638f35034a00b2030c92d00c223fa075c2d905a205447f6403980720b82061c6371eee1b9a042c295070a362200fc01f081501f63018d0f0a5e10ec3d38cde80e71afc3609037006a40646668cb70a39019e7c080518886412428e4047831a0142022c35f17e2107450e4007809a019c02287b3008e001a022c04500ce263c03e898100e609fc4ca407d808a001c27680dd132a02140c681d0808b001c03382990089011e2fe8988808b01148ac80070a66019c39884ed1e0227bc46f8047132a03748328f5112520d443ac404789da01147808891149e001c3b9818d0331011600385331e32019a003c06709da1d3400b804512520c6c061898f01d6260406e8995008e1bc4076817b131a191403e8a7b05ba001c49f838d22d901f60618067008a24a4075898109da011c3a6801701da01f448a898d0de21be406e8995131e0ac447d89630e62262c0a98f01153a35a444c80070b3621bc6dc851480fb2274136807c81db0c6c4f58af9113a09b43028c071fda2bbc117404789da03ac4c080c3131e011449482b112c61cc4076898b184e03d406e804713d503d6061898f01da262c32a896309da03ac4c080dd132a011449482b1131a3c042da889113de2e9452788df00aa06644e48c8c81db13b40758981018603744c78067008a24a418d82b10e6217dc7758a7b000e0b741368b2b13d60662075c0c3131e0114494806709da138c2b98073132a094413f85f71e02225c22940c380ce01145a88928808b005c27682b111f6019c4b182b3018603d44ca813519b6) (ReplayFast.packedGroup 6 0x14a025c0dd2261011e29284f309ea017c6f94007808e01fc003852b20ca265418d8a5f150202e4033804d088a02840258a7d15d20b5449f814b014e0e343f8807b1a12178c22085e711ce1c04006882f010a05bc0c5802706b603043a58359110618e2060c00700fe14ac0268445008e0c6c53e804b20ca019c57482d5029601ec0538441001a2a0468487010bce178c4ca893f071a028405c87f111ce20bc042816f0316009c1ad8fd320e102e6023807f000e0c6c05c8429132902e6003859b0ee62864043807f008e012c05c80670a562ba416a893f122a0f2442088e9108622cc026844502963ebc0898709071a0a744c7898b14be264c32a80a104e236245428cd70ea212dc07885770af21f7205cc04700fe0efc00340b386ca01d64cb84ca80cf011c5a8807e800f001c023904500cd001e023807f063625cc0038993020e1ebc3198365047e01d457680eb0772174c3808a6a80eb011c03f8973000e264c083807504fe02e203ac98b00fe011c4b98007132618cc0d0893f132a1c2403a898109c60134222836505620c6c05088770b6a011c03a807f131a4624084407f80fe013422280470182265405987af2312411427886f10e1224fc1878eeb0dfd02ce05989928183011c0598ea1132502ce03f82aa8107020c3b8407f808e14ac03f89930312290c49f8ea116e501fe059804d088a011c295807f1a2a09fc12d814b22b201540e9407f81661d34023852b183e01fc4c789291316235448a407f808e14ac60f807e8167011c2fb8a3d0f661ea44ca8a7d02160c3c1b940ad95862b146eb8cc31b860174767404d809a258a050c73d0e6e16ac4c0409f972e25a204bc0dd130102467f68d850866075c5194085927e0a740fd83cd179e0ce46948343019101f628a81d70a3101ce31581fd0c51019e15589928097025c0d940478096011c06680a900fa0cac16d8929122a254c04f898f04f6019c4ca8737070222fc42a885310ae208441a882f007622cc45b83e121c2264c4c580c10bee02444b180b31302003c57b898d02f6034c5dc817303be12ec0d540678096011c06680a900fa0cac04f892500e6019c3ce8bb50e36145c0bd833105e22ff203ec0a1132a012c184893f013e263c06680a9008e005448a895300fa258c00780ad0a56021406585f7034607ac0e68992815b02844ca809f12e602b4003817b19f6264a065c07d0a5602142fb80cb14761e0c2f640858612052c1618cbd1c8e02144c940ad819a02a402380150142265403e809f131e24544a98973000e264c39f87a11cce2634056898b03963c02056c5f705d102860258309127e0a747ea8047122a254c04f898f04f6033438480a101e6068c07f8bed11d223ac47688410faa0b841db80ad1452258c17a80e081ff1cdc14e898f0d22078c5fe80e081e7011c066809f127e0a7439b87091faa02a40f181ec814314ac0258309127e02844c987090ee63f5404f898f019a02a40238015122a254c60b81ed034603cc4c6817b195e238c4c586410bee160406540f38a56046c3a08fc681431cdc023891512a6027c4c7827b000e33dc2468972813f254c02381071326001c4b980a1132a0e0402580cd122a02a42fe80f319b624a4195803b11ce027c376859b16aa3f9447b8a18813f17f4083899306961a445cc888f01fe20d445b82b9144e262c02a81711f1e1af43818a150376027a07fc5fd0702041c4c9800712e60d2c398884b11ba0ce465d8e0b03f61884320856f131a055475840f3820e04844c940a19fc60592025c95301e626541c0804b019a011c48a80a901fe2f1c4b18a7d0bee3bac4b982b1000e264c08386a7131e09ec36c887d106e215c47583e10766066407183430e061dfc3ae8055014103fe4c5895301e626541c08047122a03fc66d8929068a05f4564827b131e041c2fe899315020aaa07fc98b12a603cc4ca8381008e245406680a902fe17944c780ff127e1c240f68caf03462634070852b14fe052c08d87b90e821bba070c91513160e043848caf131a258c39b897302a627ac07040ff82fe263c06680a90bca262c0798995008e24544a980ff12e6054c0038ddd132615644c640ff82fe263c4c5895301e626541c08047122a29fc60687b90e861d041ce40f392a6011c48a80dd13021cf40798a7f0f4e1e844c78993069603fc4c58add083e02144948fd5024b1d1460640ff94fa03ce023891512a625cc0038993020e263c13d8973000e264c3d087230a5e1cfc08380dd1dd6399c3cd8f0108b20de444d83431d8502164c7898d02f60bba025c6f1008e012c0bf8d1f09e1012e4a98047122a1bdc4c780850c0617dc4c5804b01e6264c1a58add083e24a47ea8381181a1d144ca40f38bee180c023898f0de2033405487410e0603cc38b87a109e230347f681ed0346046a079c7411316258c4a98047122a1bdc37880cd1cce2654278838103ee303470b897302a624fc070c1251301012e4c786fd0de226340bd864313862edc4c988ad0096293c50d8bed132a1e8453f408592a6011c48a86f7131e09ec06687210e4a02144c6817b01c2264c1a58c7681c3263428f86f10f4226541c08bed195e23ac4c586d91699021602387210de2038449f8085034617b42f786b509e21ee43a08d0881c3011c39280e11326001c295897281c31bc43a083510157))))) (q (q (q (ReplayFast.packedGroup 6 0x18c404081e085232c1429687f9084a0fac31d829087f7024438143f59b921b4c5b341658a1612c474083eb004e05947df43f18e7e14a457e825287db265c39f803d00f62a645fc876f0842086a167c677132e2fe401e876f004600941678ce883eb07d400685010a222aaa1f0cae1027901461538050863b0dac18e43df97d20e742108c5b20fd0f5e4c6898b1d16263a0cec41108b904c618482cd06f21dcc04a87370ef6166c19583230262423428584a30ff2298401f876f186e17440ce8fea85df0bbc19543d58bf210ec7d643d394ea145216cc2cb2152042c16c43d18e020cbc195813318210f3e36e86db07a90f160a382890dd6439441184ab027204c40d543bd85960b6c31a41c38512180455d8e051a56070a1d6c7b1077a3fac1d6877110b64092105c3bf05aa3e94197832b0266082a1e0c69b08190efe35b83be875318d416a8026835b06b41d440f585122b843d880f4841700d410591a486d3004c3098f2a856b110c8ba919503460ad428e40f586d203d21dfc2ef0c690eee1b48466835b1ab40d643b98f620a24749867d15c2298407a43b78a520454582843b183a005423284ab098613821b7d08b16a60bea0f0c5f503c10b4e08785f51aa20ff458c41038b7616f4031404d960a10647f6852d160a3b34257836f210e040c0c7804c82970b4c16b8195029504b639f805180a204b21cdc3370bea354413586ab0bb2063c43081bf0d7a0e6c8c286e508a235021d8c5f507f617620f5cfad22f202940f540c58826119c0a480c4874706d43f24071883a104c50e807104750e8620c85d8873b17ec8a441bd862206f21c5c2cd0e050c3627983f317c90be632486470fb502ee1868365067e0be40c780ba85e30b3408542ed8fb20aa2132c51f02f636840aa424f8bea18c2041c33f032e06540c790c706060d943af899708020e2c0418ebf095e43642ec82fd0bea3fa20dec2f7004d027617a82ed0069023e1538307049a0994796809d18ae023a0b4c2cd0ed61da417b8a6082a31ec434b410d8f620d9406c833f14561dc40a882cd021a0d640128ef903363cb43ec410b86564314197410194b630dc7d8832281ff0b3452d84a30ff244641918bf919ea040462140c18a52141a019c929054e0e74060873f00a2093c3c1803322b2264a019c051201a24943208ca1006609ac2fa839b202206f489d8d41185900ce6508051124a00cc07f827502d103fe028824d02fe40344928641034606f401a80a515be14742f385db02e20e8408580fe806701441268925054e00c40198443201217cc2f5851d05e240ac051902320022cbc0138cf302d10e6e35f839b0d790e8638a80ff119a2a7c1d0891b12d2209448043a18c8a255c6fd8918873f25e46498976873713342609011073501467c086bf124a0142060c929054e03040968ad71f0103061cf878b01810e6e19b85f522760e6a060c3a11f02110c060439f92520a9c096c9251b961e7c7c983c5006903fe07f8904821704b4322810a873b049449440c1818217ca171c08701360b8c7fc8b20872f2dd42aa42998e7e0a621b9c701013a26f42418d56803b06ec00e42659e5a099412641518c020542048c52901210dbe29f859686c314fc3a5435b8a7e16ca1acc53f0b25002629f800886a314fc24743318a7e122a197c56b13010cae2b189808647159c4c04321a02a260218fcfcb13010c6e2ab8980862b160c4c043138b0e2602188c58b13010c3e2ae8980861316144c042ff88fa260217bc58913010bd62d4898085df121c4c042ed8b4a260216dc48913010b562408980859b1d0c4c042cb8e922602025c74d00962f52161c00b08823eb2008c49b002101ce39c807285631b6c61f4151862e0542156c57308ed0aae01982cc851f05541654091823e024213fc35307a109c62388d4884cf1cec24b40ff85ee03fa12fc52d06c1096e2968d26849f24941ef4249a0ce31aa053c521014d0916398860e847f1834557403d932e00f2118c7350ecd08763098af2835b181c0d64219a0ce31b205cc2ad017107f6183832283ef1d046fb41f38c0e11b20f6c7091e6907ae181881e83c71d1411841df84ce21120ecc4a31ae1075e39f8a4683a7184c89041cd862e2e820d0c3110341072e2c68dbc838f19c422a41b3a16204b20d5c5651301068604e81b51cb20bfc44784411a52281428e418d8ada2602026cbd70099001e00390d48313001c710417f800e1a320bdc00705d905e60038d0c82e7001c1e0416f800e2f320b4c0071a3105960038edc82ab001c667414b800e0cba0a2c00712390506003895a827b001c3dd412d800e268a090c007128d042e00389a88213001c3da4107800e1eda07fc007135d03ce00387bc81e3001c4b540eb800e14f2070c00712f50376003893081a7001c48140cd800e266a065c0070c39032600389908173029458f40678172039c35287450c6e03740338d8b04be05a40128f9b157618040df80c199fa395c3cf4067800e02e4073813d00ce1d147388e4107de26444c9870f118e2b147e3898b122a230c49440b98e8a03743358e670db608645058db2814f10145f940858e8a0a6203fc8490546154c42685b716dd01ae41387bf1b5e397a033c7450d4a01ac3cf912b00ce39e46b0406b8d4a019c67e825f1f1d019e332824e8097012c2ad404d80d6) (ReplayFast.packedGroup 6 0xb6c0ce40d3932a0324069800701fe025439a8cdb12a6262c49480c1068a1c3c46388c511a220bc52787d5067633841da80d70a963a4442c8d1081a70324003810102aa1c344628a4f059a0c2400480d30b36025404e846319fe13c483781b10d2234a487a410186120b340578d530ff2042a07fc095047a254a069c007059a0c24004859b02f23d7c19680ff0282037409083451d4a285c47480d3106a322c05740ff800e0b3418480090b36232c3be400980120c8c195852d16461fe428540c18182254a05ec0d700090026441832a800f00246f1858d1ab2001a044c3cb131624fc24b898c800f001c153812d0012378c0e589530012001c044855902aa03246f1858d04361c542488343017a03061c08994817b0f2c46288d1149e1f541d983b5131a26540aa809504621dec50488fb1316091c09f85b510be1f6a044c00700630a9c1c540078012378c0188673000e1cfc073847f1f8d01ae0aa871511a21f54462883d118e20bc561861f012e0ecc1da827304f202544b1873d11f6262c605813f18120a743ed8089067205640354031800e1c1c0048de30b1a086c06481cb012e12441a18fd512a6055438a88d10faa231441e88c7105e2b0c1e580950766263c13c8963131624fc1eb82c107f207a414e82e6800f00246f181cb000e113c09e86c50c3e00241a180c9006226540aa832d0e1a1cd404a88c511a2293c41e87d50492302c4a9859f04861a82018c007089e04f40048de30e8216341b682d506560cbc09982bf19c5001e0048de3039600246f1858d0436032408880c90012378c2c6821b006219f41d3836d06d60b340178afd0422030428580ff017a10541e8832b0642001c04e87050502278a060c2c70e0500be01785068063072c0aa814e801300c43a08c0d00110206198863e801300c43a083fb001101d684482f280630024018873f00ea047c381407580621cfc028807500620fb4383873f0012030462d858d01023fb4208845d018f052c04b40c18ede142c20d84110d123fb404040758062002403a858d01820a9c72340c18e7e025c57e800d0296067203ac03107e20022018c009006201e429b811f1e1a01d462d818b0a1210445eb8a3e80eb3564018c00900ea00c4060830918b614a428484111fda0b5c040818b205628cc28b8053086e04cc1ad40c180ea030400440bd865e296c191407580ea140c00483dd0012026e294843b076e181c1e94075801201ec0e580270a520454129841103163fb403a83dd099e10ec5d74075801214a429a8252806301d4305813c805f0b3408581010a0900260048c5b0b1a265c0188675005e0a440178031024a026c0048997005e163c0188c5b01023fb435a84411842081c05e409b8012265c0188c5b0cea0f1c3a084ff001a30342208540805f002462d8031089e265c2c6858f027a00bc03c831d00322c14296842502de026c063402f80621d046068009006205942c7844f027a265c62d80811fda05bc0178fed0d46110405e416580621d0460680090062316c27f844f027a265c0b2416f8e820afc6718c21090a081c01a40318012265c2c68c5b02de1c1c018807906ce0c740658b0505861092018c16f0e7e30340c28009132e316c0408fed0b1a0c24018844109fa15020c2c16f0e7e01440b780091d821cfc2c6830900623f1a0b7c00918b603240b780a900f20d9c18e83cb012a265449f891501da1c3a0b7c00902aa03244cb8c5b02de35ec38a82a7042a0c240c282d702e223443ea88c5149e231c5618155079602544c6899512a623ec4c58915081a16d41188b0307022fb424e8aad04de0d24690418580aa05bc004815501921c541848185079626541478952830b102c4ca416f8012265c2c6816f09fa093c212416f8012265c2c68c5b061205bc04080311fd9020616b818b010100c65cd835100621324607416f819200244cb8155029e316c27f8165802e15042208fed001a062c0b786010309053e04a89950e2a2314527898d22f624fc1948c128103020416b4111879626541f0895281030644003400981021d040b28d59181a025c5af807b0e8200fc1f3850b07d61c0c1fa8ff3005e053c004811082cb02043a0876f0cce04f4227408181021cfc02880810e7e1dbc320870707da1bcc3b680c9012a35640aa8715118e2314561883d07fa0fcc74083eb0a8224fc28081650f12263428e8087181233244aa43fd8a16025c57e800d1736129c0a5c3512076372a040c99502960d9c0aa80c90e2a0ff416680c90296102c20b89530cee1ca41b3828f00aa020220bc36702aa1c544a9836702aa1ca4153828f00aa142c16b83f302e210364c6905b13150a3e4628a4f012a2ef44628a4f0462233c3ff88cd10da1b140aa859b12c616744c688fb17da1a4434f8e65122a0a3c60c84d888170d9c0aa80c90e2a23145278953012a100e8bd8bec87fb30340a5403d897200f2127c3eb0a81052e0648d5912a6052c1278729059a26541f0c32d02aa262c4c6893f0b6a0a743878d3914a2299c463859f0b3a152c34f882f06821fac1008d46859f351c3f5424f9ab2052c3b6876f027a0f8433e86db0daa2e64212414b80ea04f416786770e02093c0a543e18a1601ec1f043e78e821dbc5af8e8100f6142a10dcde30d02108410d850a849f01ec127408187ce142c15485d50832)) (q (ReplayFast.packedGroup 6 0xc340558735118a293c463882f01c203043bd40e1816e24a44a980ab0e6a151406090e081bb1c344638ac510f2254c4b989291316138c06e84f509e61f345c540dd9252254c39a870d118a293c463882f012a0e0487085451d4902de01b85590156004401b8007019205e44ca861f0d8a04fc3868953127e0a741c2873502962312055c037002202ac05b8e390cce1d0444783bd05b61aa431e90a91cfa43e436b8a38819b1a8c7c740ab806e004400381010282038406680b7028a03741a280ab1a1603c2055c2971aee047c0554145806e156405bc0b702f2004401b86670e821a8c68586370c6a12fc2788601194e3004372828504190406008803702020254055c7411aee02aa080c0370022001c080813f9a1603f2080c995016e1c34463882f002200dc33387410d4618dc0fd832d0e6e254c7af8a65125102de00880370cce1d0435183bf03ee0ef431b82d51fda378c5fc831106360c3c0808209045a081c1d382d7006a329486c8105027500de06480b7000e053c4ca870d131a254c09f8007016e05144b984e3012a004433b88c7118a21e45628a4f17da08c419a85f517ca1a44446817107e62b642f68ca117321fcc5c584f309ee24540d181bb12c600dc2ba8065904a01920a2c0b7000e053c00880b7132a0cb404a893f053a1c340a288c4827f02dc003813f029f05ec21180fc827f263409f8011016e0e2c0f0888f05ea0294546413f932a1ccc00880b70cee17d45f2870d118a293c1c58b2d186e04fc2cd8248827f0cd40b382cd0cee0cac0c6831105ee438c11f83b081a7001c4b940b7819226544a98251016e001c4c68953012a0044706897309c6262c2da89530b3e167439a80950d8a1dd434f888d0f961fac3f9887310ce04fc49f80d3052a389209fc98b12e6254c09f817b1b0603f209fc735029d034e4b9870f09c616d404a88c7119a233c4688ac310f2213446d84e710da1f5415083ff08ea0fa4217852106ea3b6c0e8840901a635740c0413d8f9e0862085c1a109e103e646388c5149e20f41e48001010e02a40c440d38c9e37ac2e540b78e6e001c4b98953012a02dc494870f118e2314562882f149e030409f8bec816f26341668c0d127e294434e869f016e1682008c0110191006e33687410c6e18d442e8f031b81004604a816d027a265400889d518a624a42fd801a8023265439b870f118a293c00880c114110046348898f1316001c4b9895302da04f406980f902a62c3407e8963119a004443686c7089210b42f9810b0bd503e63a081211376068c48a827b0e1e233454f81c902fa303449440118e22148420288c7119a32545618879158a21b42b78b811c963e5c37c86fb0b7216dc07c89291c260dfc031805b0021034e4c789950d361a444c58737000e25cc4a98095127e0e1438788c7119a2314436883d1816068c2f98121085a258c7c586c710f22b0c04a84451c962e0401c86f90df6216440b80d282db03244a98995000e05b44b98bbf0e2226348bd88fb12c6360c528893e82db02544ca88c5149e100a0b2d17d1649056e126830706e5056627185752065053e271870d118a293c04a8231118e21e408880950e1a23141518a4f155a282446887d5118e2b0c2da869f111a299c3f589c5054a1f1c32583ff0766102466482230fb5052e527883d04621eb43504145949e20f410c840f05bd04fe1a284b4826b138c1334133976e06a2035c52500d5048621d85f2800b0a6c002411f9dfe051208ac5fb18e1044627184071835042e0da80ca82031d044eb83a881a70b7c42681d50f86070406540af8bf61d6c45382690745027e2fd82b51b1a4602035c4e30b3a34942ba85e0809f172c76d809e8047169c84f40078192254c011806b0cda013c00389290e7e336c1a28f7f0e0630f41d58ac5105e111c21080970e7a1ad40738637066207ec2648371067101ae011804f0e7e02bc035898f0f4636c42fa8de080d7001c66d80230796013c494873f012a16fc03540af800e013c4948cdb00460f2c39f80950b7e19dc4c7806b8e1e231c46288d1158a20bc41e87d517163dfc1a28fd50dea302a027c953000e0254011806b0cee36c419a85f5074205c40278b8b09e22b141ce8c49047e231c62d91111a021c32035c023132a04f457580951196100a027c007125100be1be8d98804703244c5802f0e7e3dfc0808007005e1cfc61e810b197a008c0278e3b0df2019c4948953127e3f544c78345147e1c3c0578963118e01ac56180d282170404003802f0e7e30f47af80951252025c01180370e1e231c46288d1107a1f5408540af9fa238dc057410b958a1cf44a98c0b1b9e21341a288b7048616dc0024023997a1ad439f809702da274c610863f0046131c1984101800e00bc39f8f7f021604044c5410b800e00bc39f8f7f1ebe24a43d18a8f0d562db456b81d7074a0d0c62c8ad1026a34a421284df0e262dac81241019252025c08584eb09d20254080870e82173d7c1e58095102a2632080c8c7158a231441e8953131a302c4c788b7068a09540ad800481ff03fc1c1812321a503fe14f85a281a7195c5d1402f932a0324069802f0fd2232c39a80950eee09243488015947e307421d8d83014a2ebc5c2835b20560054813402f8e6e040406988cb0b360c24294802f01fe0922080cc1d01a503fe71c888f01af) (q (ReplayFast.packedGroup 6 0xc00483650002026c1b38075067e05c486380551b0603f43868893118e013c4bb409b9316000403a8009054e000c04f83cb0606026c0dd801d017209d417e80cb036e0de480e90491dea1a4460e8a0902f61f3a04dc001013e000c004833f218e0d940cd8233040a110c056851f02f6055488a8411013502b6000800900060cfc03a81711126263204fc0750002000c004833f218e061c806887f06ee06d418283cb06f2436421f85f30c0e1a440aa87cf141101d6000800300120cfc1b2874100ea1d040008003067e431c153836507120d9c4eb8b5f013e2f3c056818b0c7a129421340ad979e32940cd80250c7a0d6416d406380c624ba04fc00306ca00041c48b5f13ae1d0419f8d7b03fa061c2528fa480eb027c18182a700c64074102908b1ffd018e5e78b2900ea0f62004c00900020254085400993161cdc0318095131a23ec8bd82c11252002466d870f07ae0f9446388c507c6125452780ad01570ccc71a409f80020236157800280c7000404a8003055e13c2004c98d0e6e45ec50787471141000600480a9127e0a7438788c7118a293c41e893f0e6e0e541c6800113a1013e5618967009e1be40e24009807224fc004870f118a439c3a08062810f1c0c7f680e305b611040658b9b08be01f2031c83d149e07b44e881a30d22048402dc0cb05d100ae0bd8036801300ac004817b19de2314527805a80c31cdc0f683c9053a0e3415b405b927e2744348860715a500ae004817b0e1a231c5618f0100b600ac0048741000604bc8cb870300a23fb202dc00300561d04004817b0e1a016c2b7812e80b7231c43c850f12e5014616d8b9a805700247af817b0e1a231441e8a4f01d6025439b80510055015e39b88c5149e34e44e8838d0b3603e2028c17b0e1a231c43c8ac31316263c47d896302a624a44fb84fb00ae392a01cc1dd0e1d0026004803902a9002600480398c0e09c2004c1c1000600dc3a080390e2a231452787030526263c02d81310612000c3a0800900a20bd4286809d09ae098c70c405b8e6e1c54462883d149e231c5628ac3127e26e404a8393072a1fac3f38819131623ec494805d03da38bc0f340518a0a141c3fc82f08073000c01b8741002e0c5c0978c5b0b1e163414181ef032207340fc84ff0bce150201bc1dd19dd00be4bc852112d100ae0f28d87127500161c684e3118e23145628d5511b620f40f681d5056a027c361817104820012014c2610005006e03081c512cd004600e83d8800f02cc001c02f0022000c5f18b47021e00e404b80070051000e0648003005e0044003801b01fa05ec28f843b0bf232842f786bf1e7e077c5bc402998b20d62001c0c9005e0044001803717c5000e008873f1efe254c49f800300362632001c011007224a414a80970e7a1c34463887901a6056427188d10faa231441e8849158a02543b988db000600a4015838301fe0b84721811d011a0e5a001c98f0022025c39e80d3012a004404b84e3007224a438688c711b60a546aa884d10f2056446688b310922b1402884730d2a20340018d070a9e1efc17c84b68007004404b803912520564271802f0b7e1cfc2b78571020644243ef84f705760d0c40887c700061dbc0c184d518550146008803912520a5404b870d118e02546aa887902b2231441e88cd11661cfc028805b1a0e20cc2b7857106860d5c3b787db0c82386c3f3401b805e00e400880070cda1ad40738ca11e062fa400d40518f8e1efc3f582f91c3500de5a3867705a500be06480110e7e3dfc01c8011000e00dc017893f12520a5407e817b0a3e025438788c5107a10ec1718518805f025c4578929012e00bc39e895313161c34463809500a2213414a893e80a31bec38688c7158a21e404a81111c26373c2db806305ba0aea017c097129e24ec4ba873d12520a5403389790e1a23443ea88c5107a231c4178095012e21346e785b7005d00de01b893f000e0142017c34506f600bc6264039819200440038039010e05ec17580fc814f0c043814087927e001c01c805192a603f40bd80950e1e231441e8c09010e2af201cc039054e04b40084039802200e439f80510cda01fe35a80e7066e18dc1e68e7107de3f1a028c0d300a200e458e8011012e138c39f84f307e61c0c7f68b9b018e1a0425282c50edd01460088039012e15bc4a980d309c615c44c6870d118e233446288d1116620f43ea8011127e2d1c4c780951faa302c0088097012a0a746aa882f0e721cfc46d884d005e0d0c1a3864b0ede2dbc40b8641068207fc3138132807300440288125131600440288067012a025c00380ab12e6138c053803912b224dc4a6873d053a1c345f98a67118e233446284070b8a2a7c35a8e830876048430381e30346243423781c904ee01fa01cc01100ce025c2718095131e1cf449f8fd5053a1c345f98bef14ce231c46288d1080e0ffc2dc882f107a1f5424f8039005e380c1a483470fb502ae008805100ce187c04a873f012e001c2b7895312e6138c2ba8571131e1cf449f8fd5053a1c3453388c7119a231446885b90b6e20bc459883d0faa127c0178343068e1dbc5b787db0c820d044138e1b04050146008873f00a200de008809701a6138c044402f853a00bc45480bd067500460648011006e001c09f8995006e001c0088667015602dc06e870d118e21e404a897309c6) (ReplayFast.packedGroup 6 0xb2c38140f98566004207bc98d0c8a263a02ec39100b903d665080ef0d22166c47240f39c2a03c62b9897281df10ec2fc8bad039e1472076c65d0d9e088472840e98626009a073c313062a009a02ec59f1c39013602e8e6680230044064400180020132070c00106c10286050821681bf028446d40dd814203b206dc00122c5034e05080de819f028415140c781421962016c0a10059031605080ee8187028412c40bd81421eb205dc00104bd02e60008ed4816f000475640b3800244f2057c0a106b902b60008f82813f028485a409981421a82049c0a1072902360508ee681070284556407781421fb2039c0a1109901be050862c80d7028419d40698002042202fc001020d017600080f2809f028419c403f80021a1201ec0a10eb100ee3308226807339c456581a319fa323a01bc6ab0f561a5a01ac83d149e0e345388e1c805719048ac82cb0d4618dc31a802b0bfe12fc6b180c2805718dc23d86e304ae0a2a008c0110e1d003e04a8527001e00aa018c0fb0b962f7c112857e8057233c3ff88c5149e1f143ef88090fea004c034402981420e1a009c0a1023100464638929007600260008992800f025438680f7118d000e144860116c900060b98003005600040bb80288003002401580030002001c3d880288003000401c802880030324015800300120d94008801300022a2c5ad87290e0241ac4ca898b122a24fc4c688fb053a0e341ee896302aa2fec13388c5149e20f456681ed1c5a069c0d282ce8057032401580110012000c00087b106ca19dc3b88013066a0ec45f2818f07aa2d5a015c0030022002400d800104fa00e449f898b12e604d44c6401b82f6010407e40098012006a008c02900560a9c001830300620d943d880110cee188c3b8808301320782018c00306ca1ec48358cf3050d0046014802b00060c0c19f82a7002604341588010805700a4074801b89e2004e0b9800300521ec4144801b002619dc3068e93006206b4015403180061ec433b8ca91a8100ae014801b0026183433b80031d261ec41448ca902ae0c94382839d1a820eec018401b8036000c3d88365062e08bc53483c302562b0457087011cee25f41af809302b60eb200dc2990005004e001802905121ec4750860100360f746538b2d035e00d434881130026096c09c814c802718040018a8b0abe3d7c166872900560a243d88155019200dc49a899f134e241c2da870d118e2b1444f805d00e619047f390e5213612a43b88343002500de7af898b131a08d4494893f02aa23ec1c6870d118e23145618ac5105e227c4268a4f19860174566878100e6152c32681430681006e014860100060a243d8801b042610ec5718a6100621c1437485f109b600d2018cb3d1ab6062200dc9730192000c01482890c0200c401587b1003603d41dc8151097e3d7c38283c50796262c271898d0b6a2134463871112c5006e07e800305121804018802b1d4200e42718037126a267c4b789a71296006c39c8cb48073000c3d88038806f262c271801b12521cd449f84e3006d00e616681690cfe2b840de8b42806f0a54533401b8b6a006a018c30b0342005c5b1402b80061ec435186670d2d00a600080c880272b140b082b880030004004cea1000500060008994800b0c640a48077019d000600180010012001405d80010012001411b80030082004c07e803680270024001800500820c641b280a900021d04336803f007a00a400981bd12663c0c5ab83eb137e18f426b81470e4e08aa009c0fd0e1a1cd404a893f01da2452002c09509e200c404a84f1002600ac00282cd00120004001803903a606f446590ab0b3614c4191832b19123d34234821d06d100e6009802b000a0b3400080fd0e1a231452790ab0b3600e40de8683073900e62fd8eef06460cac78189e5187a0c7a009c001000a00ac004809509e2000c08a81d30c26013a002c09509e200240d08013038200ac39a80090002025449f898d125225cc14a82130bf600143874013800219b400480030072074c309801318921764062841317ad00e60158115000100ae8738009034200040158038801300244c74031800202340574009801201bc01880090006017c03790c700020cfc0cb818f00aa0c0c1a782a7013e1cd40bd8095131a23ec8bd8973122a138c5df8bef20de233446285711166293c396806b1c69027e00183650e8219b401f8fa5080212941ac406f812a13c40008009013e000c06d806e809f06f4027409f812a13c400182af0011017e00480010006017c15390c7067e0c0c679818f0476026e00682bd08f201d680e836e80bf01d402f80090002000c225806f802e0c2c2fd8c070745017e0008741007a00ac03a4009931e027c0bd870d118a293c0cc800301360d9404f8009000219b401f805f037a24cc0cb806f223e3fb478e841301d6046a02fc0010006026c1b2803f0ade19b404f817b00121c344668a9f127e23ec48a897309c62fcc5f783f300b2017c6e081711602258c1ba8ced104a0fdc13b81a513bd027e000800301360d944cb8265007e00da01ec99700060d9401e876e813700248734075812a3cea004c00100520022027c3bb007d00ae336874107be000a004c00900560004004819302aa00da004c929127e23ec000870f118e2b143368741000617ec1ef90f90cde25ca000c98f1316)))) (q (q (ReplayFast.packedGroup 6 0x367c01f400780261b14015801501fa1c3c07288c7118a21e454280f117b608a44b98007008e262a009c011010a1b1430f80130cd2326c50e807b01b200ea009cd310056021400a81c30d4600b4009808500831b1430f803b932a1c3c4628a4f107a0132009c01101761c0400a84ed075e0c0c387898b001e2f6c70a834306aa00ec73b82d1101201540b8801312de24844cc89068027233c3ff88c5149e0254009891511f609b44b1400f81f215e42bb891511f626544b18cd7001d00b60088c0d0c6e3f1c1e68d28805700ac38788c7150a00b408d403f808a2512016c0110056005404a80970e1e23144638a85007e190470a856f00b645140288fed0082032c5278995005a0c0c06782fb003a40aa020c011012e190470a856f00b639441a182af00da010202dc011059607c407f8d59010d00fe008802b002a0b2c01f805a805b005438788c5107a293c4638ac3012a265402080a9127e262c06e838d005a02e40f4403f802a00fc0318070808301044ca407180220b2c7e34063859601440ec842a807f004418b8075059604040128703143a03442208051022a13f403e402b807e018c38788c7150a025c02f802b1cf5018e01f80971aee0e9c00886010d4617ac5cc8ca7180235f47f6809d1b4a0c8428b813b00a602fc082403f8e1e2314527883d007e1b1404b861f132a013649f8045853a0e3405e80930131010649f80eb006900fe008870f118a293c04b8095054e0c0c03a86410cd2031c50e856f132a033c1e78b2d06dd005601f8041008a025c2fc844b0256005421d821f084617bc0bf81a30e1a231c4628a85107a083c2b98953093e24ea022c011012e17e435a8745038e32747c485eb1b1610e421a8080808300fc00a812b008217e421d9181194213440778691132a27b409e4041807e17e400a8095087632842f78691008201141ea85c70c8226547b88952808b0044650833717e218bc2098fc6808300fc07a8994807f005408c803f002a04ac026401b80361c3a01fc12b002a26545be801b918e2a1408d40158036005422580a3002201040bf80450bf2112c04b843b19420f542f785c70c82039200dc015003600fc008804102f6025c21d8063025e025c35a87451ce203941e6868680c7025c3038e83025d00fe00880150036010438788c7150a004429480910a6a094c65e8124803703e404b803301be006c0bd80e48037004415383031ff6203a00ac011025601c4320801b002a112c01f804102fe018a01fc0150896006c03886411b0605fc07240158022006c038864102560054020803f02f6018e09c870c807f0054079801a802b04ac038803f0036190438780c70ae6005409b401b802201c4320812b0116006c01f80b3008a018c020817b011a0d0c1ea82ed0021018e008803f008a17e4059812704762d8421d8d831689006e00882cb003617e402280a680370044045801b025601c406d8641012a07cc38780c7118e23142b78a85149e39441a18063002207cc181899500d2033c345812914dd018e0088303054e0b2c03182d081170044038812b089607c401f82cb181a01040434071814a04fc038817b011501c604a812b00e2029409f817b0e1a231c542889f118a293c4ca8069013e17e40cf810c813f027c4c5898f131a02ac63a40a580e20294070810b07f60042052c0710896456409f80a5002214a429a813104a5029609f812b00220a9c1818cf3183a040c138806919d628740ed907c80e304fc03880d7026a05ec38680a5002204ac21d810f0bf2176c0c783d4821f043c4cf89ad0097012c4bf410f918a20f45278e89021d05064ca8d9f131d0296008812b0e1a231c5428045014904d606b807101e704ac38788c5012a26542948035021d035e09f80d700e205ec38688c5107a293c4ca843b1d1224fa06bc0110596035c7e340258596009418a820a80e3004409f8303002a05ec03a80f30bf201c458040f382561c344638a85014b198c079407580220c0c153813500e9005607f8a3f014a135c00a413f8022360c0204139818e15cc09bc97f1b3e25e209ac2cb077d04ce89d8010826315bc063412fa2b20392095cae7025503963868a8701e502d600882a70d560c0c56f80e51ff604dc05a834c82570f74095812f0bfe025421d85ef034627040bd893f0e1a231441e82e4825f0f74095805f0bfe10ec6c18d0b02f61c344638a851d0a39ec76f864108b60f4a095c01107ba04ac00dc01b0082022e38688c5107a265449f83c911f6022c02b412d860a0042095c0110bfe0a9c181801d087628d40088b2d03d5028e008830301460c9a025c573009504962b780d282431c3c543809e823f09144ac411d800e25e208dc98f12a625844c540df85d6004201eca8510f215cc27180df12ba194c01e41198e1e231c5428e848177004418c80ba80df0804037411580220b6c16c411386860232088c011084210642ea8108821f367c4a2410d80220a9c18180210476009413a8d3f14de029457d897d032a0f6a010c01106060a9c01083631b9a4334146410b981a0042084cfed001a287a01ec3530079041e2be835517b5033e1658379203a38742cd82ee80b30e3414e8095149e20f43f880bd0106024c2d040478a4a025427185731c8a033c02c804682070c546de4101802201e46ac8313062a073207fc011054e) (ReplayFast.packedGroup 6 0x344c68de7004224fc3f889d103da0f241c6829d096e048c3f583c11032200c414806100560312006cbb31c6a25cc25b839101a9002e0078015000a03f4386800b0282265400a80fd0e1a231402c893e8017004400a800f0006001407e870d028201a44ca88c5149e233445988c7150a02540108075047612440058e51131a263c5d98e35096e09fa005c07501ed00160088015000609741d7870f118e233c54287ff0016001432080c71ca215bc2bc8577122a258c1a987c9101600b428581630a0d0016008800b002a000c12e870f119e1ffc4638a85075e001400680c71ca215bc2bc8577122a258c1a183530f92202c01682a90222142a016c01100aa01e447d811704d90036008800d001e000c12e801901ed006e32d86511341006635a874500590036005870f001e0502002c011002a000c12e870f119a21b400c85db0bb20e84318818f07e63fb41b1807b000a41ac06c8fad085a24544b18d7911f5002e008800f00061c3c4628a4f118e2a1404a80970016031c728856f0686006c00685d10ba6142c2e0807b1bce0662006c0110036003c00180950e1e231400580c7118e2a1472883430ade025c527800d031e0aa42e0807b0b2a0662006c011001a12c420c85d702110036008825d006e142c161800c803700440078003012a1c3c462800b018e231c5428e51068615bc04b8a4f003600c401a818f0b82066201ac1110072142a005c011012e2654320801b006200ec005818f1abe3fb42108a1f1442423c01a833c8077004432081110bbe065c01c80e70a1500e6008800d04720bfc15e40378022025c03482a70606008411d83150136142a018c011012e01a412e85db074218c40c78fed001a0c7c010831300a6141c2888fac8037004416580250036008c57e811080470044499823901d2142a00dc011059617640e3878d0e05003e0088003002a17d40078ccb0062008c2fa87ab04d602d400d40318e1e003c0018015118a20f452780fd132a00c449f83c90fe2048c02b40318bea004418182a7165a067c1b74023802217d419b8049032a16b4469867a801f00440018db1143a17d4099802700f60aa406c825d002a003c3d5826b00370aac0df400f8022000c0078db10bea04cc013807b000e038400d8641018e15bc285801f88323f1a00dc011001e001c07085f500270e847e340058022147c002817e801f00446d88a1d0bea04cc013807b05520974189850b0a0e10647f6831f00a62cb428881ea800f17d4099824b1b160332001c01f001e000c04b8007002a456400b400f803600540078003012e001c8ac81210e1e031c1a180fb118e15bc2bb8ac3150a263c1eb8915131a262c0098a4507e62eac3ef8b4902ea351c044401b802203e40e08015001e000c04b800722b2048438780c7068603ec463856f0aee2a1444f8d590072263c4c6898b02aa291444985b5011206042a3806e801f0054001800f012e001c8ac870f018e231c2b785790aee2b0c5428e5106a60d0c3ef80130022025c6ac893f1316055448a898d0732099a007c01103e200da001c00722b2005404a800302421c3c06380fb118e23344628a851166293c00780ad18a200c47898693176613b405b80ed0d9a150c826400f812a000c003800f002a1c3c4638a85118a293c44f809f0045003e00d800700061c3c1d788c5149e4564063856f02420d0c00780390331006e0038003002a1c3c4638ac3118a293c09083430036004c0cc401b8006001c8ac80c70ade13b438788c5149e04841a1898d0072006c58a403980220a9c81783770b820364164818703e900c68ac8ac3150a3944628834b129a25540b5894e8007000c00fc0070231007638788c7150a39ea001c007002a000c0619159002e456438788c7150a3944561898b12c626342da8b810061005e07e80e48007000c00b83af000e456438780c7001f00442b784ed1ab2231c5428015001e262a009c01106ce004a001c0110c02001c8ac870f018e231c462856f15862a14527883d1ca20d0c096800300f241ac2858fed07e60fac6788e8919a5005e698801109da1b140039159002a02540698e510ade0d0c07d8d5900061c3c4638ac30026005c4cf896f003e269c483894b19a63b5c2da829d07e6126c1fc80730a1639ac02a80430161005e00391590e1e231441e8a4f002e006c02c894080371c3c4638ac30b6a00c200bc0451285004e00882a70606170406c817100aa004c76b8965122e266447e401380220a9c4b388ff13322462001c011002a005c00383170c020a24001903503f2068c0b881550e1a231c4628ac3107a004c4cf8ed7134d004e00381ed12863b5c4a04007800e006c009801c80570694101401d80ce0102009c011000e019c6bb808f132a001c033870f118a293c4638a850056025473d88fb00ba24545e588d10faa231452788c7150a15dc3a780c112a6262c0418be704dd001e0088015000e00e406580e3197a004400380150072032c071801d002600ea00ec011060600740cf8a6f06de00fc81540138072001c00a80cb002600440718303003a067c879836f001a00fe35b8b9880771c3c462883d149e00ac30f803b1b3e012c4cf403980220abc04a870f118a20f401f87450e063f1c1498441007224fa01fc007055e004a01dc03f1359004e38788c5107a293c015861f132a)) (q (ReplayFast.packedGroup 4 0xb2c320870f118a293c002899501fe086434883bd1f8d003e003800f0027001400a8e7b01fa2ffa007c011000600542fa8133000a190419b805f177606e2003c005003a004400380030c820cdc38788c7150a001448a800f0e9e2f2a007c8d10faa263c0608d2f12a5001e002801d0022000c2fa800f000e03843208012801f34c4011801f001e13b40028003041e02b47898c8d0ade03ec62880210d261c3446688b3149603b48264023803e003c07b40218022147c766817e803f0044001801f0c82379c03d83130a16141c20c85d70a3e3fb408982d6803f00441658003004a007c011400f8022000c2fa8133000e36c4013807b0626142c28384190a3e1c344638a85001e063c1548d5106861904728400f80223fb418f80530f2a340c0d5400b802203e404b8849150a21e404a86410066006c19e800b066e0a740158bdb04520d54010864512ce24644bb8eb70fbe138c7228b9310e21fd40398bf3055a05c41fb800e80430254010402b8ae61d3c1cf402180420472007c7c702ba0192005c02f0c8a06ca002c0f9000a003c00180150016025c00b86410066003407b402192d2268401e8978801b00443a2807e8017003c00a800501fa1c34462883d149e233445988c7105e2a140018095132a01a40a0800b0c8239444c78353071e) (q (ReplayFast.packedGroup 3 0x3c000870f118e2a1473d8641006600340054001800203e4008800f000e025c0028003012a1904019833700320cf400d907506f60a74387834b048a02bc46388c511a22a14417883d0faa36dc027806b14da152412180770fb6209c0af400f800e025c0018015001e005c0018007001e00060088007012e00140018e7b11ba2ad4386800102fd003e07c80110c8200cc1cd4007800a001c007870f118e2a1400981371c921d84003800f0e1e004c09b8573000a367c08f4013800e004c003800f0e1e23443ea88c5149e231c4178a85000a025400e820f015a006c3a78165020e41d41c083b3005202841da401d8022) (ReplayFast.packedGroup 0 0x64800901f200140018015000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2450056 : (runProg 6 (evenMask 217) (s2450056,get4 s2450056 0) p2450056).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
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
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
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
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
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
  intro h28 h29 h48 h52 h58 h64 h105 h107 h112 h113 h115 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u93 := (R u29 Z1428 29)
  have u43 := (R u107 Z2170 107)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u115 (R u107 Z3039 107) 115) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3923 u48 48) u112 112)
  have u66 := (R (R Z3924 u48 48) u112 112)
  have u3 := (R (R Z3963 u48 48) u112 112)
  have u67 := (R (R Z3964 u48 48) u112 112)
  have u8 := (R (R Z3999 u48 48) u112 112)
  have u72 := (R (R Z4000 u48 48) u112 112)
  have good : Claims4 f s2450056 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3441,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u29 Z1022 29),Z1704,(R u115 Z2680 115)⟩,⟨⟨(R Z471 u66 66),Z3715,(R Z471 u66 66),(R Z471 u66 66)⟩,Z1196,Z1886,Z2796⟩,⟨⟨(R u70 Z667 70),Z4028,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1374 u123 123),Z2158,(R u121 Z2941 121)⟩,⟨⟨(R Z866 u2 2),(R (R Z4132 u48 48) u112 112),(R Z866 u2 2),(R Z866 u2 2)⟩,(R u29 Z1538 29),(R Z2353 u48 48),Z3237⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3510,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1071 6),Z1736,Z2704⟩,⟨⟨(R u107 Z513 107),Z3805,(R u107 Z513 107),(R u107 Z513 107)⟩,(R u57 Z1232 57),(R u70 Z1935 70),(R Z2829 u51 51)⟩,⟨⟨(R u7 Z701 7),Z4047,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1417,Z2237,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R Z897 u66 66),Z4158,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1578,(R (R Z2404 u43 43) u48 48),Z3291⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3575,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1110,(R u115 (R u107 Z1786 107) 115),Z2753⟩,⟨⟨Z567,Z3841,Z567,Z567⟩,Z1297,(R u71 Z1991 71),(R u115 Z2850 115)⟩,⟨⟨(R (R Z761 u8 8) u48 48),Z4070,(R (R Z761 u8 8) u48 48),(R (R Z761 u8 8) u48 48)⟩,(R u29 Z1454 29),Z2277,(R u121 Z3136 121)⟩,⟨Z951,Z1618,Z2547,Z3318⟩⟩,⟨⟨⟨Z437,Z3635,Z437,Z437⟩,(R u71 Z1150 71),Z1840,Z2771⟩,⟨⟨Z619,Z3879,Z619,Z619⟩,(R Z1345 u28 28),(R (R Z2061 u72 72) u112 112),Z2906⟩,⟨⟨Z814,Z4102,Z814,Z814⟩,Z1518,Z2318,Z3193⟩,⟨Z986,(R u1 Z1644 1),(R Z2593 u122 122),Z3376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3470,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1037,(R Z1715 u2 2),Z2684⟩,⟨⟨Z477,Z3754,Z477,Z477⟩,Z1207,Z1895,Z2802⟩,⟨⟨(R u70 Z674 70),Z4032,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1405,(R (R Z2167 u105 105) u122 122),(R u57 Z3012 57)⟩,⟨⟨Z875,Z4139,Z875,Z875⟩,(R u29 Z1545 29),Z2363,Z3245⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3519,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u6 Z1077 6),(R Z1744 u66 66),Z2721⟩,⟨⟨Z527,Z3823,Z527,Z527⟩,(R u121 Z1251 121),(R u70 Z1944 70),Z2836⟩,⟨⟨(R u71 Z717 71),(R (R Z4055 u48 48) u112 112),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1421,(R u107 Z2251 107),Z3105⟩,⟨⟨(R (R Z921 u3 3) u51 51),Z4162,(R (R Z921 u3 3) u51 51),(R (R Z921 u3 3) u51 51)⟩,(R Z1583 u93 93),(R u107 Z2421 107),Z3297⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3591,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1122 7),(R Z1820 u52 52),Z2757⟩,⟨⟨Z576,Z3860,Z576,Z576⟩,Z1303,(R u71 Z1999 71),Z2863⟩,⟨⟨Z777,Z4075,Z777,Z777⟩,(R u29 Z1484 29),Z2283,(R u121 Z3148 121)⟩,⟨(R (R Z973 u28 28) u52 52),Z1623,(R (R Z2562 u52 52) u58 58),Z3325⟩⟩,⟨⟨⟨(R Z446 u2 2),Z3653,(R Z446 u2 2),(R Z446 u2 2)⟩,(R u71 Z1156 71),Z1849,Z2782⟩,⟨⟨Z633,Z3883,Z633,Z633⟩,Z1349,(R u57 Z2081 57),Z2910⟩,⟨⟨(R u65 Z830 65),Z4109,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1523,Z2326,(R Z3205 u122 122)⟩,⟨Z990,Z1661,(R u115 Z2639 115),Z3384⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3491,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R (R Z1055 u69 69) u93 93),Z1721,Z2688⟩,⟨⟨(R (R Z500 u3 3) u43 43),Z3775,(R (R Z500 u3 3) u43 43),(R (R Z500 u3 3) u43 43)⟩,(R Z1214 u72 72),Z1905,Z2806⟩,⟨⟨Z682,Z4037,Z682,Z682⟩,Z1409,(R u107 Z2205 107),(R (R (R Z3075 u28 28) u58 58) u64 64)⟩,⟨⟨Z882,(R (R Z4144 u48 48) u112 112),Z882,Z882⟩,(R u29 Z1550 29),(R Z2376 u112 112),Z3252⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3563,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1093 70),(R (R (R Z1772 u3 3) u43 43) u51 51),Z2729⟩,⟨⟨(R Z551 u28 28),Z3828,(R Z551 u28 28),(R Z551 u28 28)⟩,(R Z1263 u93 93),(R u70 Z1950 70),Z2840⟩,⟨⟨(R u71 Z726 71),Z4060,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1427,(R u107 Z2258 107),(R u57 (R u29 Z3112 29) 57)⟩,⟨⟨Z929,Z4166,Z929,Z929⟩,Z1601,(R u107 Z2427 107),Z3305⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3614,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u7 Z1129 7),Z1826,Z2761⟩,⟨⟨Z580,Z3864,Z580,Z580⟩,(R Z1317 u122 122),(R u71 Z2004 71),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R (R Z791 u72 72) u112 112),Z4093,(R (R Z791 u72 72) u112 112),(R (R Z791 u72 72) u112 112)⟩,(R u29 Z1488 29),Z2299,(R (R Z3179 u58 58) u64 64)⟩,⟨Z978,Z1633,Z2579,Z3335⟩⟩,⟨⟨⟨Z453,Z3661,Z453,Z453⟩,Z1170,Z1860,Z2786⟩,⟨⟨(R u6 Z642 6),Z4017,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1356,Z2135,(R u57 Z2921 57)⟩,⟨⟨Z845,Z4114,Z845,Z845⟩,(R Z1529 u93 93),Z2334,(R Z3210 u122 122)⟩,⟨Z999,(R (R Z1687 u105 105) u113 113),(R (R u115 Z2645 115) u123 123),Z3390⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3501,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u6 Z1063 6),Z1727,Z2692⟩,⟨⟨Z506,Z3782,Z506,Z506⟩,(R u57 Z1225 57),(R u6 Z1921 6),Z2814⟩,⟨⟨(R u7 Z694 7),Z4043,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1413,(R (R u107 (R Z2220 u105 105) 107) u123 123),Z3096⟩,⟨⟨(R Z892 u66 66),Z4149,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1566,(R Z2381 u112 112),(R Z3259 u123 123)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3569,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u70 Z1100 70),(R u115 Z1778 115),(R Z2749 u113 113)⟩,⟨⟨Z555,Z3835,Z555,Z555⟩,(R (R Z1292 u28 28) u58 58),(R u7 Z1973 7),(R u115 Z2845 115)⟩,⟨⟨(R u71 Z732 71),Z4065,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u29 Z1450 29),Z2265,(R u57 Z3122 57)⟩,⟨(R u115 Z937 115),(R (R Z1613 u28 28) u64 64),(R u57 Z2497 57),(R Z3314 u112 112)⟩⟩,⟨⟨⟨Z425,Z3619,Z425,Z425⟩,(R u71 Z1142 71),Z1835,Z2766⟩,⟨⟨(R Z602 u5 5),Z3874,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1321 u122 122),(R (R Z2035 u8 8) u48 48),Z2893⟩,⟨⟨(R u1 Z804 1),Z4098,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1494,Z2305,(R Z3183 u58 58)⟩,⟨Z982,Z1637,(R (R Z2588 u113 113) u122 122),Z3352⟩⟩,⟨⟨⟨Z463,Z3708,Z463,Z463⟩,Z1178,Z1879,Z2791⟩,⟨⟨(R u6 Z651 6),Z4023,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1370 u123 123),(R Z2142 u58 58),(R u57 Z2926 57)⟩,⟨⟨Z856,Z4119,Z856,Z856⟩,Z1534,Z2339,(R Z3233 u64 64)⟩,⟨Z1003,Z1696,(R u115 Z2676 115),Z3425⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3443,(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z1027 u5 5),Z1705,(R u115 Z2681 115)⟩,⟨⟨(R Z472 u66 66),Z3735,(R Z472 u66 66),(R Z472 u66 66)⟩,Z1200,Z1889,Z2797⟩,⟨⟨(R u70 Z668 70),Z4029,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1402,Z2161,(R (R (R u121 (R (R Z2945 u105 105) u113 113) 121) u122 122) u123 123)⟩,⟨⟨(R Z868 u2 2),Z4135,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1540,Z2360,Z3239⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3512,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1073 6),(R Z1741 u66 66),Z2706⟩,⟨⟨(R u107 Z516 107),Z3806,(R u107 Z516 107),(R u107 Z516 107)⟩,(R u57 (R u29 Z1234 29) 57),(R u70 Z1938 70),(R u115 Z2833 115)⟩,⟨⟨(R u7 Z704 7),Z4048,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1418,Z2238,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z898,Z4159,Z898,Z898⟩,Z1579,(R (R Z2407 u43 43) u48 48),Z3292⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3577,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u7 Z1116 7),(R u115 (R u107 Z1789 107) 115),Z2754⟩,⟨⟨Z568,Z3854,Z568,Z568⟩,Z1298,(R u71 Z1993 71),Z2856⟩,⟨⟨(R (R Z763 u8 8) u48 48),Z4072,(R (R Z763 u8 8) u48 48),(R (R Z763 u8 8) u48 48)⟩,Z1481,Z2278,(R u121 Z3137 121)⟩,⟨Z952,Z1619,Z2548,Z3319⟩⟩,⟨⟨⟨Z440,Z3641,Z440,Z440⟩,(R u71 Z1152 71),Z1846,Z2776⟩,⟨⟨(R (R Z627 u69 69) u93 93),Z3880,(R (R Z627 u69 69) u93 93),(R (R Z627 u69 69) u93 93)⟩,(R Z1346 u28 28),(R u57 Z2070 57),Z2907⟩,⟨⟨(R u65 Z821 65),(R (R Z4105 u48 48) u112 112),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1519,(R Z2323 u105 105),Z3198⟩,⟨Z987,(R u1 Z1649 1),(R u115 Z2626 115),Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3472,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1043,(R Z1716 u2 2),Z2685⟩,⟨⟨Z480,Z3756,Z480,Z480⟩,(R Z1210 u72 72),(R Z1900 u69 69),Z2803⟩,⟨⟨(R u70 Z676 70),Z4033,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1406,(R (R Z2168 u105 105) u122 122),Z3052⟩,⟨⟨Z876,(R (R Z4140 u48 48) u112 112),Z876,Z876⟩,(R u29 Z1546 29),Z2365,Z3246⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3521,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u70 Z1086 70),(R Z1745 u66 66),Z2722⟩,⟨⟨Z528,Z3824,Z528,Z528⟩,(R u121 Z1252 121),(R u70 Z1946 70),(R u115 Z2837 115)⟩,⟨⟨(R u71 Z720 71),Z4056,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1422,(R u107 Z2252 107),(R u57 Z3106 57)⟩,⟨⟨(R (R Z924 u3 3) u51 51),Z4163,(R (R Z924 u3 3) u51 51),(R (R Z924 u3 3) u51 51)⟩,(R Z1584 u93 93),Z2422,Z3299⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3593,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u7 Z1124 7),(R Z1823 u52 52),Z2758⟩,⟨⟨Z577,Z3861,Z577,Z577⟩,Z1307,(R u71 Z2000 71),Z2869⟩,⟨⟨(R (R Z787 u72 72) u112 112),Z4076,(R (R Z787 u72 72) u112 112),(R (R Z787 u72 72) u112 112)⟩,(R u29 Z1485 29),Z2289,(R Z3155 u93 93)⟩,⟨(R (R Z975 u28 28) u52 52),Z1624,(R (R Z2563 u52 52) u58 58),Z3328⟩⟩,⟨⟨⟨Z448,Z3654,Z448,Z448⟩,Z1158,Z1850,Z2783⟩,⟨⟨(R u6 Z635 6),Z3884,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1350,(R u57 Z2083 57),Z2911⟩,⟨⟨(R u65 Z832 65),Z4110,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1525,(R Z2327 u105 105),(R Z3206 u122 122)⟩,⟨Z992,(R u65 Z1670 65),(R (R u115 (R Z2641 u113 113) 115) u123 123),Z3385⟩⟩⟩,⟨⟨⟨⟨Z187,Z3495,Z187,Z187⟩,(R (R Z1056 u69 69) u93 93),Z1722,Z2689⟩,⟨⟨Z501,Z3776,Z501,Z501⟩,Z1216,(R u6 Z1912 6),Z2808⟩,⟨⟨Z686,Z4039,Z686,Z686⟩,Z1410,(R u107 Z2214 107),(R (R (R Z3076 u28 28) u52 52) u58 58)⟩,⟨⟨Z884,(R (R Z4145 u48 48) u112 112),Z884,Z884⟩,Z1552,(R Z2377 u112 112),Z3253⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3564,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1095 70),(R u107 Z1774 107),Z2735⟩,⟨⟨(R Z552 u28 28),Z3829,(R Z552 u28 28),(R Z552 u28 28)⟩,Z1269,(R u70 Z1951 70),Z2841⟩,⟨⟨(R u71 Z727 71),Z4061,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u29 Z1430 29),(R u107 Z2259 107),(R u57 Z3116 57)⟩,⟨⟨(R u115 Z931 115),Z4167,(R u115 Z931 115),(R u115 Z931 115)⟩,(R (R Z1609 u28 28) u64 64),(R Z2432 u112 112),Z3308⟩⟩,⟨⟨⟨(R Z417 u105 105),Z3615,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u7 Z1130 7),Z1827,Z2762⟩,⟨⟨(R u29 Z590 29),Z3866,(R u29 Z590 29),(R u29 Z590 29)⟩,(R Z1318 u122 122),Z2005,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u1 Z795 1),(R (R Z4094 u48 48) u112 112),(R u1 Z795 1),(R u1 Z795 1)⟩,(R u29 Z1490 29),Z2301,(R (R Z3180 u58 58) u64 64)⟩,⟨Z979,Z1634,Z2580,Z3337⟩⟩,⟨⟨⟨Z454,Z3689,Z454,Z454⟩,Z1172,Z1866,Z2787⟩,⟨⟨(R u6 Z647 6),Z4019,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1360,(R Z2138 u58 58),(R u57 Z2922 57)⟩,⟨⟨Z847,(R (R Z4115 u48 48) u112 112),Z847,Z847⟩,(R Z1530 u93 93),Z2335,Z3211⟩,⟨Z1000,Z1693,(R (R u115 (R Z2646 u113 113) 115) u123 123),Z3412⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3505,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u6 Z1065 6),Z1730,Z2693⟩,⟨⟨(R u107 Z507 107),Z3783,(R u107 Z507 107),(R u107 Z507 107)⟩,(R u57 Z1226 57),(R u6 Z1923 6),Z2815⟩,⟨⟨(R u7 Z695 7),Z4044,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1414,(R (R u107 Z2221 107) u123 123),Z3097⟩,⟨⟨(R Z894 u66 66),Z4150,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1567,Z2382,(R Z3260 u123 123)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3570,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u70 Z1102 70),(R u115 (R u107 Z1780 107) 115),Z2750⟩,⟨⟨Z558,Z3837,Z558,Z558⟩,(R (R Z1293 u28 28) u58 58),(R u7 Z1974 7),Z2846⟩,⟨⟨Z735,Z4066,Z735,Z735⟩,(R u29 Z1451 29),Z2269,(R u57 (R u29 Z3123 29) 57)⟩,⟨(R u115 Z939 115),Z1614,(R u57 Z2505 57),(R Z3315 u112 112)⟩⟩,⟨⟨⟨Z431,Z3620,Z431,Z431⟩,(R u71 Z1144 71),Z1836,Z2767⟩,⟨⟨Z607,Z3875,Z607,Z607⟩,Z1322,Z2043,Z2896⟩,⟨⟨(R u1 Z806 1),Z4099,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1496,Z2310,(R (R Z3184 u58 58) u64 64)⟩,⟨Z983,Z1638,(R (R Z2589 u113 113) u122 122),Z3372⟩⟩,⟨⟨⟨Z466,Z3710,Z466,Z466⟩,Z1181,Z1880,Z2792⟩,⟨⟨(R u6 Z653 6),(R (R Z4024 u48 48) u112 112),(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1371 u123 123),(R Z2143 u58 58),(R u57 Z2927 57)⟩,⟨⟨Z858,Z4120,Z858,Z858⟩,(R u29 Z1535 29),Z2346,(R Z3234 u64 64)⟩,⟨Z1004,Z1698,(R u115 Z2677 115),Z3433⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3446,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1031,Z1707,(R u115 Z2682 115)⟩,⟨⟨(R Z473 u66 66),Z3746,(R Z473 u66 66),(R Z473 u66 66)⟩,Z1202,Z1890,Z2800⟩,⟨⟨(R u70 Z670 70),Z4030,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1403,(R (R Z2164 u105 105) u122 122),(R u57 Z3000 57)⟩,⟨⟨Z872,Z4137,Z872,Z872⟩,Z1541,Z2361,Z3240⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3515,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u6 Z1074 6),(R Z1742 u66 66),Z2707⟩,⟨⟨(R u107 Z519 107),Z3816,(R u107 Z519 107),(R u107 Z519 107)⟩,(R u57 (R u29 Z1235 29) 57),(R u70 Z1940 70),Z2834⟩,⟨⟨Z709,Z4050,Z709,Z709⟩,Z1419,Z2239,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z900,Z4160,Z900,Z900⟩,(R Z1581 u93 93),(R u107 Z2419 107),Z3294⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3579,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u7 Z1118 7),Z1799,Z2755⟩,⟨⟨Z574,Z3858,Z574,Z574⟩,Z1300,(R u71 Z1994 71),Z2859⟩,⟨⟨Z768,Z4073,Z768,Z768⟩,(R u29 Z1482 29),Z2280,(R u121 Z3142 121)⟩,⟨Z954,Z1620,Z2551,Z3320⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3645,(R Z442 u2 2),(R Z442 u2 2)⟩,(R u71 Z1153 71),Z1847,Z2780⟩,⟨⟨(R (R Z630 u69 69) u93 93),Z3881,(R (R Z630 u69 69) u93 93),(R (R Z630 u69 69) u93 93)⟩,(R Z1347 u28 28),(R u57 Z2072 57),Z2908⟩,⟨⟨(R u65 Z824 65),Z4106,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1520,(R Z2324 u105 105),Z3199⟩,⟨Z988,(R u1 Z1650 1),(R u115 Z2627 115),Z3380⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3479,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R (R Z1051 u69 69) u93 93),(R Z1718 u2 2),Z2686⟩,⟨⟨Z486,Z3757,Z486,Z486⟩,(R Z1212 u72 72),(R Z1901 u69 69),Z2804⟩,⟨⟨(R u70 Z677 70),Z4035,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1407,(R u107 Z2201 107),(R (R (R Z3073 u52 52) u58 58) u64 64)⟩,⟨⟨Z878,(R (R Z4142 u48 48) u112 112),Z878,Z878⟩,(R u29 Z1547 29),Z2372,Z3247⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3524,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u70 Z1089 70),Z1746,Z2725⟩,⟨⟨Z534,Z3826,Z534,Z534⟩,(R u121 Z1257 121),(R u70 Z1947 70),(R u115 Z2838 115)⟩,⟨⟨(R u71 Z721 71),Z4058,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1423,(R u107 Z2253 107),(R u57 Z3110 57)⟩,⟨⟨Z925,Z4164,Z925,Z925⟩,(R Z1586 u93 93),Z2424,Z3301⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3596,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u7 Z1126 7),(R Z1824 u52 52),Z2759⟩,⟨⟨Z578,Z3862,Z578,Z578⟩,Z1309,(R u71 Z2002 71),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R (R Z789 u72 72) u112 112),Z4090,(R (R Z789 u72 72) u112 112),(R (R Z789 u72 72) u112 112)⟩,(R u29 Z1486 29),Z2291,Z3158⟩,⟨(R (R Z976 u28 28) u52 52),Z1628,(R (R Z2565 u52 52) u58 58),Z3331⟩⟩,⟨⟨⟨Z450,Z3656,Z450,Z450⟩,Z1163,Z1851,Z2784⟩,⟨⟨(R u6 Z638 6),Z3886,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1351,Z2117,(R u57 Z2919 57)⟩,⟨⟨(R u65 Z835 65),Z4111,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1526,(R Z2328 u105 105),(R Z3207 u122 122)⟩,⟨Z995,(R u65 Z1673 65),(R (R u115 (R Z2642 u113 113) 115) u123 123),Z3386⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3498,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,Z1057,Z1724,Z2690⟩,⟨⟨Z503,Z3778,Z503,Z503⟩,(R u57 Z1220 57),(R u6 Z1918 6),Z2809⟩,⟨⟨(R u7 Z688 7),(R (R Z4040 u48 48) u112 112),(R u7 Z688 7),(R u7 Z688 7)⟩,Z1411,(R (R u107 (R Z2217 u105 105) 107) u123 123),(R (R (R (R Z3078 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨Z886,(R (R Z4146 u48 48) u112 112),Z886,Z886⟩,Z1553,(R Z2378 u112 112),Z3257⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3566,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u70 Z1097 70),(R u115 Z1775 115),(R Z2747 u113 113)⟩,⟨⟨(R Z553 u28 28),Z3830,(R Z553 u28 28),(R Z553 u28 28)⟩,Z1275,(R u7 Z1965 7),(R u115 Z2843 115)⟩,⟨⟨(R u71 Z729 71),Z4062,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u29 Z1431 29),Z2263,(R u57 Z3117 57)⟩,⟨(R u115 Z933 115),(R (R Z1610 u28 28) u64 64),(R u57 Z2493 57),(R Z3311 u112 112)⟩⟩,⟨⟨⟨Z421,Z3616,Z421,Z421⟩,Z1132,Z1828,Z2764⟩,⟨⟨(R u29 Z596 29),Z3868,(R u29 Z596 29),(R u29 Z596 29)⟩,(R Z1319 u122 122),Z2017,Z2887⟩,⟨⟨(R u1 Z798 1),Z4095,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u29 Z1491 29),Z2302,(R (R Z3181 u58 58) u64 64)⟩,⟨Z980,Z1635,Z2583,Z3339⟩⟩,⟨⟨⟨Z457,Z3696,Z457,Z457⟩,Z1174,Z1869,Z2788⟩,⟨⟨(R u6 Z648 6),Z4020,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1362,(R Z2140 u58 58),(R u57 Z2923 57)⟩,⟨⟨Z849,Z4116,Z849,Z849⟩,(R Z1531 u93 93),Z2336,Z3231⟩,⟨Z1001,Z1694,(R u115 Z2674 115),Z3415⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z3508,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u6 Z1067 6),Z1731,Z2699⟩,⟨⟨(R u107 Z510 107),Z3801,(R u107 Z510 107),(R u107 Z510 107)⟩,(R u57 (R u29 Z1229 29) 57),(R u6 Z1924 6),Z2820⟩,⟨⟨(R u7 Z697 7),Z4045,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1415,(R (R u107 (R Z2222 u105 105) 107) u123 123),Z3098⟩,⟨⟨(R Z895 u66 66),Z4151,(R Z895 u66 66),(R Z895 u66 66)⟩,Z1569,Z2396,(R Z3262 u123 123)⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3572,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u70 Z1103 70),(R u107 Z1783 107),(R Z2751 u113 113)⟩,⟨⟨Z564,Z3839,Z564,Z564⟩,(R Z1294 u58 58),(R u7 Z1978 7),Z2847⟩,⟨⟨Z745,Z4068,Z745,Z745⟩,(R u29 Z1452 29),(R Z2275 u112 112),(R u57 (R u29 Z3124 29) 57)⟩,⟨(R u115 Z942 115),Z1616,(R u57 Z2506 57),(R Z3316 u112 112)⟩⟩,⟨⟨⟨Z433,Z3629,Z433,Z433⟩,(R u71 Z1146 71),Z1837,Z2768⟩,⟨⟨Z610,Z3876,Z610,Z610⟩,(R Z1343 u28 28),Z2049,Z2898⟩,⟨⟨(R u1 Z808 1),Z4100,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1497,Z2311,Z3186⟩,⟨Z984,Z1639,(R (R Z2591 u113 113) u122 122),Z3373⟩⟩,⟨⟨⟨(R Z468 u66 66),Z3712,(R Z468 u66 66),(R Z468 u66 66)⟩,Z1191,Z1883,Z2793⟩,⟨⟨(R u70 Z661 70),Z4025,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1372 u123 123),Z2154,(R u57 Z2928 57)⟩,⟨⟨Z860,Z4121,Z860,Z860⟩,(R u29 Z1536 29),Z2348,(R Z3235 u64 64)⟩,⟨(R u29 Z1013 29),Z1699,(R u115 Z2678 115),Z3434⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3467,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1034,Z1710,(R u115 Z2683 115)⟩,⟨⟨Z474,Z3749,Z474,Z474⟩,Z1204,Z1892,Z2801⟩,⟨⟨(R u70 Z673 70),Z4031,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1404,(R (R Z2166 u105 105) u122 122),(R u57 Z3003 57)⟩,⟨⟨Z873,Z4138,Z873,Z873⟩,Z1544,Z2362,Z3241⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3517,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u6 Z1076 6),(R Z1743 u66 66),Z2713⟩,⟨⟨(R Z521 u67 67),Z3817,(R Z521 u67 67),(R Z521 u67 67)⟩,(R u121 Z1246 121),(R u70 Z1941 70),Z2835⟩,⟨⟨(R u71 Z714 71),Z4051,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1420,Z2243,(R Z3103 u123 123)⟩,⟨⟨Z903,Z4161,Z903,Z903⟩,(R Z1582 u93 93),(R u107 Z2420 107),Z3295⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3589,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1120 7),Z1810,Z2756⟩,⟨⟨Z575,Z3859,Z575,Z575⟩,Z1301,(R u71 Z1997 71),Z2862⟩,⟨⟨Z771,Z4074,Z771,Z771⟩,(R u29 Z1483 29),Z2281,(R u121 Z3143 121)⟩,⟨Z963,Z1622,Z2560,Z3321⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3651,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u71 Z1155 71),Z1848,Z2781⟩,⟨⟨(R (R Z632 u69 69) u93 93),Z3882,(R (R Z632 u69 69) u93 93),(R (R Z632 u69 69) u93 93)⟩,Z1348,(R u57 Z2074 57),Z2909⟩,⟨⟨(R u65 Z826 65),Z4108,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1522,(R Z2325 u105 105),Z3200⟩,⟨Z989,(R u1 Z1656 1),(R u115 Z2630 115),Z3382⟩⟩⟩,⟨⟨⟨⟨Z161,Z3488,Z161,Z161⟩,(R (R Z1054 u69 69) u93 93),Z1720,Z2687⟩,⟨⟨(R (R Z496 u3 3) u43 43),Z3763,(R (R Z496 u3 3) u43 43),(R (R Z496 u3 3) u43 43)⟩,(R Z1213 u72 72),(R Z1902 u69 69),Z2805⟩,⟨⟨(R u70 Z679 70),Z4036,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1408,(R u107 Z2203 107),(R (R (R (R Z3074 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨Z880,(R (R Z4143 u48 48) u112 112),Z880,Z880⟩,(R u29 Z1549 29),Z2374,Z3251⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3539,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1091 70),(R (R (R Z1771 u3 3) u43 43) u51 51),Z2728⟩,⟨⟨Z540,Z3827,Z540,Z540⟩,(R u121 Z1258 121),(R u70 Z1949 70),(R u115 Z2839 115)⟩,⟨⟨(R u71 Z723 71),Z4059,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1426,(R u107 Z2257 107),(R u57 Z3111 57)⟩,⟨⟨(R u115 Z928 115),Z4165,(R u115 Z928 115),(R u115 Z928 115)⟩,Z1587,(R u107 Z2425 107),Z3303⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3613,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u7 Z1127 7),(R Z1825 u52 52),Z2760⟩,⟨⟨Z579,Z3863,Z579,Z579⟩,Z1312,(R u71 Z2003 71),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R (R Z790 u72 72) u112 112),Z4091,(R (R Z790 u72 72) u112 112),(R (R Z790 u72 72) u112 112)⟩,(R u29 Z1487 29),Z2297,Z3178⟩,⟨(R (R Z977 u28 28) u52 52),Z1629,(R (R Z2567 u52 52) u58 58),Z3333⟩⟩,⟨⟨⟨Z451,Z3658,Z451,Z451⟩,Z1168,Z1852,Z2785⟩,⟨⟨(R u6 Z641 6),Z4015,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1354,Z2124,(R u57 Z2920 57)⟩,⟨⟨(R Z840 u113 113),Z4112,(R Z840 u113 113),(R Z840 u113 113)⟩,(R Z1528 u93 93),Z2329,(R Z3209 u122 122)⟩,⟨Z998,(R u65 Z1679 65),(R (R u115 (R Z2644 u113 113) 115) u123 123),Z3388⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3500,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u6 Z1060 6),Z1725,Z2691⟩,⟨⟨(R u107 Z504 107),Z3780,(R u107 Z504 107),(R u107 Z504 107)⟩,(R u57 (R u29 Z1223 29) 57),(R u6 Z1920 6),Z2810⟩,⟨⟨(R u7 Z691 7),Z4041,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1412,(R (R u107 (R Z2219 u105 105) 107) u123 123),Z3095⟩,⟨⟨Z889,Z4148,Z889,Z889⟩,Z1565,(R Z2379 u112 112),(R Z3258 u123 123)⟩⟩,⟨⟨⟨Z368,Z3568,Z368,Z368⟩,(R u70 Z1099 70),(R u107 Z1777 107),(R Z2748 u113 113)⟩,⟨⟨Z554,Z3833,Z554,Z554⟩,(R (R Z1291 u28 28) u58 58),(R u7 Z1967 7),(R u115 Z2844 115)⟩,⟨⟨(R u71 Z730 71),Z4064,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u29 Z1449 29),Z2264,(R u57 (R u29 Z3118 29) 57)⟩,⟨Z935,(R (R Z1612 u28 28) u64 64),(R u57 Z2496 57),(R Z3313 u112 112)⟩⟩,⟨⟨⟨Z424,Z3617,Z424,Z424⟩,(R u71 Z1139 71),Z1833,Z2765⟩,⟨⟨(R u29 Z599 29),Z3873,(R u29 Z599 29),(R u29 Z599 29)⟩,(R Z1320 u122 122),Z2023,Z2890⟩,⟨⟨(R u1 Z802 1),Z4097,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1492,Z2304,(R Z3182 u64 64)⟩,⟨Z981,Z1636,Z2586,Z3341⟩⟩,⟨⟨⟨Z459,Z3707,Z459,Z459⟩,Z1176,(R Z1875 u5 5),Z2790⟩,⟨⟨(R u6 Z650 6),Z4021,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1365,(R Z2141 u58 58),(R u57 Z2924 57)⟩,⟨⟨Z854,Z4118,Z854,Z854⟩,(R Z1532 u93 93),Z2337,(R Z3232 u64 64)⟩,⟨Z1002,Z1695,(R u115 Z2675 115),Z3417⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3509,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u6 Z1069 6),Z1733,Z2700⟩,⟨⟨Z512,Z3803,Z512,Z512⟩,(R u57 Z1231 57),(R u6 Z1925 6),Z2821⟩,⟨⟨(R u7 Z700 7),Z4046,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1416,Z2223,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R Z896 u66 66),Z4152,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1570,Z2398,(R Z3263 u123 123)⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3574,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1105,(R u115 Z1784 115),(R Z2752 u113 113)⟩,⟨⟨Z566,Z3840,Z566,Z566⟩,(R (R Z1295 u28 28) u58 58),(R u71 Z1988 71),(R u115 Z2849 115)⟩,⟨⟨Z751,(R (R Z4069 u48 48) u112 112),Z751,Z751⟩,(R u29 Z1453 29),Z2276,(R u121 Z3132 121)⟩,⟨(R Z945 u67 67),Z1617,Z2541,Z3317⟩⟩,⟨⟨⟨Z434,Z3632,Z434,Z434⟩,(R u71 Z1148 71),Z1839,Z2770⟩,⟨⟨Z613,Z3877,Z613,Z613⟩,(R Z1344 u28 28),(R (R Z2059 u72 72) u112 112),Z2903⟩,⟨⟨(R u1 Z811 1),Z4101,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1499,Z2312,Z3187⟩,⟨Z985,Z1640,(R (R Z2592 u113 113) u122 122),Z3375⟩⟩,⟨⟨⟨(R Z469 u66 66),Z3713,(R Z469 u66 66),(R Z469 u66 66)⟩,Z1194,Z1884,Z2794⟩,⟨⟨(R u70 Z664 70),Z4027,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1373 u123 123),Z2156,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z863,Z4122,Z863,Z863⟩,(R u29 Z1537 29),(R Z2351 u48 48),(R Z3236 u64 64)⟩,⟨(R u29 Z1019 29),Z1701,(R u115 Z2679 115),Z3437⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2450056 ok2450056)
