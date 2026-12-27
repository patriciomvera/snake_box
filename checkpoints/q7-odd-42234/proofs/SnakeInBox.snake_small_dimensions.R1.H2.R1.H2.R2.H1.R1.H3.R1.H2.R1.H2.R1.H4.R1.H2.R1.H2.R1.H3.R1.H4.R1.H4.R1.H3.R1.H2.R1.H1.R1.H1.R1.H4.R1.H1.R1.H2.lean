import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2475526 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3424585) (lf 548869) (lf 548869)) (node (lf 128104447402149) (lf 14631305306) (lf 128104447402149) (lf 128104447402149)) (lf 97926681079912863791333380) (lf 57731273498665)) (node (node (lf 1433735) (lf 3375485) (lf 1433735) (lf 1433735)) (lf 12819226795) (lf 6241755211) (lf 132507057873125)) (node (node (lf 101715094462601) (lf 13422362631) (lf 101715094462601) (lf 101715094462601)) (lf 66524279136309) (lf 6241820693) (lf 8121032761)) (node (node (lf 10699336765825203077155) (lf 125354526933016) (lf 10699336765825203077155) (lf 10699336765825203077155)) (lf 106115557138605) (lf 69825364418639) (lf 3260685))) (node (node (node (lf 1089541) (lf 3178841) (lf 1089541) (lf 1089541)) (node (lf 58827831877675) (lf 138551887888456) (lf 58827831877675) (lf 58827831877675)) (lf 113812943986883) (lf 66527500509225)) (node (node (lf 1812111379) (lf 1089553) (lf 1812111379) (lf 1812111379)) (lf 8855234388183685070992) (lf 15906611405) (lf 62129856929895)) (node (node (lf 120409073868947) (lf 16643981319) (lf 120409073868947) (lf 120409073868947)) (lf 106115288703145) (lf 5839167561) (lf 1711436586065690716)) (node (node (lf 88255274378863047984037892) (lf 126455112319016) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 11732412989545260630046) (lf 140202699612319) (lf 3195173))) (node (node (node (lf 1630343) (lf 3457381) (lf 1630343) (lf 1630343)) (node (lf 4094009387) (lf 136353804124246) (lf 4094009387) (lf 4094009387)) (lf 5436416069) (lf 132506789159081)) (node (node (lf 86321931657363) (lf 1089620) (lf 86321931657363) (lf 86321931657363)) (lf 31339638464533) (lf 16040714443) (lf 132507192090831)) (node (node (lf 14832345237) (lf 1572881) (lf 14832345237) (lf 14832345237)) (lf 34638710399003) (lf 51133398278171) (lf 17114833145)) (node (node (lf 56628003266595) (lf 131953475846196) (lf 56628003266595) (lf 56628003266595)) (lf 140200551833759) (lf 1892515) (lf 3244337))) (node (node (node (lf 1417373) (lf 3457393) (lf 1417373) (lf 1417373)) (node (lf 8707709976289488486564) (lf 128658296356966) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 50032947060803) (lf 1941613)) (node (node (lf 118209782161559) (lf 16912523388) (lf 118209782161559) (lf 118209782161559)) (lf 34638307680295) (lf 8855378520966094717072) (lf 62129856946281)) (node (node (lf 14966579351) (lf 16107315312) (lf 14966579351) (lf 14966579351)) (lf 33539064504349) (lf 68725718605853) (lf 3187075)) (node (node (lf 8486322024707295297670) (lf 139650191573046) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 4765294659) (lf 1892455) (lf 3440955)))) (node (node (node (node (lf 548899) (lf 3293515) (lf 548899) (lf 548899)) (node (lf 128104984289445) (lf 16107700336) (lf 128104984289445) (lf 128104984289445)) (lf 918844288368394372) (lf 66527500755017)) (node (node (lf 1695919) (lf 3473789) (lf 1695919) (lf 1695919)) (lf 16040583343) (lf 7315529805) (lf 139104127639757)) (node (node (lf 828750302635278472) (lf 14362001415) (lf 828750302635278472) (lf 828750302635278472)) (lf 66524279119913) (lf 6376054807) (lf 8523849851)) (node (node (lf 11476983971) (lf 136349643374616) (lf 11476983971) (lf 11476983971)) (lf 139100905971869) (lf 14967070927) (lf 3211535))) (node (node (node (lf 565253) (lf 3440987) (lf 565253) (lf 565253)) (node (lf 10994736874783114616866) (lf 15301640276) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 127007486189767) (lf 132506789404873)) (node (node (lf 5570256915) (lf 11275378728) (lf 5570256915) (lf 5570256915)) (lf 3959857203) (lf 5436465223) (lf 62129856897071)) (node (node (lf 4093878299) (lf 17046683655) (lf 4093878299) (lf 4093878299)) (lf 136901614280873) (lf 8120885273) (lf 139104060407996)) (node (node (lf 99517413531813) (lf 138549740404776) (lf 99517413531813) (lf 99517413531813)) (lf 106115691405471) (lf 1827037) (lf 3227943))) (node (node (node (lf 110512261243017) (lf 3424615) (lf 110512261243017) (lf 110512261243017)) (node (lf 4094009381) (lf 126458467762266) (lf 4094009381) (lf 4094009381)) (lf 128106595147973) (lf 8855486620552901755048)) (node (node (lf 702645114753925252) (lf 14630821978) (lf 702645114753925252) (lf 702645114753925252)) (lf 11363464594523139899412) (lf 8781650092566125297862) (lf 140203907735759)) (node (node (lf 4228112411) (lf 688145) (lf 4228112411) (lf 4228112411)) (lf 94905178124558541550665754) (lf 104576584825607806998102042) (lf 2089201)) (node (node (lf 88859811084653856798556166) (lf 102266795671606) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 9371810785588483047582) (lf 1876069) (lf 3309875))) (node (node (node (lf 253969) (lf 3424627) (lf 253969) (lf 253969)) (node (lf 4228259887) (lf 139653412798566) (lf 4228259887) (lf 4228259887)) (lf 12175256455500821782594) (lf 68726792478821)) (node (node (lf 118209782210711) (lf 1187975) (lf 118209782210711) (lf 118209782210711)) (lf 11437260579666835849238) (lf 5704933395) (lf 13577312605488510795824)) (node (node (lf 10805829785) (lf 16912621692) (lf 10805829785) (lf 10805829785)) (lf 68723570810925) (lf 14832853197) (lf 3326211)) (node (node (lf 57727112241189) (lf 117660227125306) (lf 57727112241189) (lf 57727112241189)) (lf 13356277955) (lf 1612345848116068390) (lf 3162431)))) (node (node (node (node (lf 1597573) (lf 3244369) (lf 1597573) (lf 1597573)) (node (lf 128104984289417) (lf 13422461000) (lf 128104984289417) (lf 128104984289417)) (lf 1026932878649892996) (lf 62129454227529)) (node (node (lf 401425) (lf 3408255) (lf 401425) (lf 401425)) (lf 62125695672361) (lf 14027432139) (lf 139104127590605)) (node (node (lf 50031738740763) (lf 15301640199) (lf 50031738740763) (lf 50031738740763)) (lf 101717107974313) (lf 12617996332616565440534) (lf 8523833451)) (node (node (lf 24741763391523) (lf 100066832859176) (lf 24741763391523) (lf 24741763391523)) (lf 1564735) (lf 17114587351) (lf 3326223))) (node (node (node (lf 1613957) (lf 3211615) (lf 1613957) (lf 1613957)) (node (lf 129205167038635) (lf 16643981396) (lf 129205167038635) (lf 129205167038635)) (lf 127008023109831) (lf 128108608430249)) (node (node (lf 84672462880915) (lf 12214902838) (lf 84672462880915) (lf 84672462880915)) (lf 3691405347) (lf 7449731147) (lf 61030076833871)) (node (node (lf 6241624093) (lf 11274616849) (lf 6241624093) (lf 6241624093)) (lf 136902151184537) (lf 8120770585) (lf 1720444884832075838)) (node (node (lf 6641602578041397330052) (lf 12886376500) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 140200686117047) (lf 1810593) (lf 3522857))) (node (node (node (lf 237585) (lf 3391851) (lf 237585) (lf 237585)) (node (lf 11611234469) (lf 138553095848026) (lf 11611234469) (lf 11611234469)) (lf 128107132035269) (lf 61030211084331)) (node (node (lf 30238650343447) (lf 15436128358) (lf 30238650343447) (lf 30238650343447)) (lf 103366442524820) (lf 12396576851988690042896) (lf 140203773452495)) (node (node (lf 6375858207) (lf 14630469649) (lf 6375858207) (lf 6375858207)) (lf 105015911211163) (lf 122060556427466) (lf 16980517057)) (node (node (lf 127004935774371) (lf 117659958689846) (lf 127004935774371) (lf 127004935774371)) (lf 12953575609) (lf 13134568226422339960868) (lf 3473717))) (node (node (node (lf 385055) (lf 3375481) (lf 385055) (lf 385055)) (node (lf 4228243495) (lf 139653681234026) (lf 4228243495) (lf 4228243495)) (lf 129207314784459) (lf 68726792478765)) (node (node (lf 7896026205551489900678) (lf 11275395112) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 104465954168998) (lf 6107586579) (lf 16175194345)) (node (node (lf 12953329817) (lf 98966247473176) (lf 12953329817) (lf 12953329817)) (lf 106115557187757) (lf 139103053766813) (lf 3482023)) (node (node (lf 57728185999397) (lf 128655343566906) (lf 57728185999397) (lf 57728185999397)) (lf 1630403) (lf 15638257831) (lf 3350935)))) (node (node (node (node (lf 1335443) (lf 3391829) (lf 1335443) (lf 1335443)) (node (lf 8560118005452542083208) (lf 126457259802696) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 56630687899719) (lf 57731139051561)) (node (node (lf 1450129) (lf 3539327) (lf 1450129) (lf 1450129)) (lf 106114751783081) (lf 14027432133) (lf 8855504637150434525356)) (node (node (lf 120407060603027) (lf 15704342535) (lf 120407060603027) (lf 120407060603027)) (lf 106115288719513) (lf 14899929238) (lf 8255266875)) (node (node (lf 55528357437477) (lf 11274977320) (lf 55528357437477) (lf 55528357437477)) (lf 69823216705583) (lf 122610245099727) (lf 3162395))) (node (node (node (lf 581639) (lf 3514795) (lf 581639) (lf 581639)) (node (lf 837765199746654370) (lf 125358687682646) (lf 837765199746654370) (lf 837765199746654370)) (lf 1646665) (lf 136904835899593)) (node (node (lf 29139004497941) (lf 1572997) (lf 29139004497941) (lf 29139004497941)) (lf 92484965266054652776169490) (lf 14966989007) (lf 69826438291535)) (node (node (lf 14832345243) (lf 12214255633) (lf 14832345243) (lf 14832345243)) (lf 9150449853405299277976) (lf 52233044189267) (lf 17114718399)) (node (node (lf 56627600613411) (lf 119858847760436) (lf 56627600613411) (lf 56627600613411)) (lf 140200551866551) (lf 1876163) (lf 3309867))) (node (node (node (lf 630813) (lf 3342703) (lf 630813) (lf 630813)) (node (lf 12685025453) (lf 131956697071716) (lf 12685025453) (lf 12685025453)) (lf 1044945627757707400) (lf 109412288176133265261412394)) (node (node (lf 100615582834835) (lf 16107217008) (lf 100615582834835) (lf 100615582834835)) (lf 1499191) (lf 132505178595529) (lf 8855513644349823500462)) (node (node (lf 10671579287) (lf 15435874321) (lf 10671579287) (lf 10671579287)) (lf 103366643761306) (lf 122060489179290) (lf 2040001)) (node (node (lf 100617059360931) (lf 128655075131446) (lf 100617059360931) (lf 100617059360931)) (lf 12953559201) (lf 130307766132933) (lf 3424567))) (node (node (node (lf 1302673) (lf 3473785) (lf 1302673) (lf 1302673)) (node (lf 11879702695) (lf 138555109113976) (lf 11879702695) (lf 11879702695)) (lf 1053955576194228418) (lf 68727060930637)) (node (node (lf 88520954929301) (lf 12214919222) (lf 88520954929301) (lf 88520954929301)) (lf 104465886920854) (lf 51132995625029) (lf 1007667)) (node (node (lf 2885984291) (lf 109961363914776) (lf 2885984291) (lf 2885984291)) (lf 103916399665309) (lf 1826911) (lf 3227913)) (node (node (lf 89464347826477860678582280) (lf 139650460008506) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 55530505183301) (lf 1071984270166769830) (lf 3162439))))) (node (node (node (node (node (lf 286727) (lf 3162443) (lf 286727) (lf 286727)) (node (lf 128104984289447) (lf 15302393956) (lf 128104984289447) (lf 128104984289447)) (lf 112713432342723) (lf 66528037642343)) (node (node (lf 1695879) (lf 3391869) (lf 1695879) (lf 1695879)) (lf 16040452267) (lf 7315497035) (lf 132507057873101)) (node (node (lf 720660063086346376) (lf 13422878792) (lf 720660063086346376) (lf 720660063086346376)) (lf 66524279136297) (lf 12544200348022960848916) (lf 206716307046456)) (node (node (lf 11208532131) (lf 126454038577176) (lf 11208532131) (lf 11208532131)) (lf 106115557138589) (lf 69825364418591) (lf 3293453))) (node (node (node (lf 73733) (lf 3293529) (lf 73733) (lf 73733)) (node (lf 58827831894059) (lf 139651399532616) (lf 58827831894059) (lf 58827831894059)) (lf 118210990497987) (lf 136904835916005)) (node (node (lf 5570207763) (lf 1187973) (lf 5570207763) (lf 5570207763)) (lf 8855301943827497320592) (lf 8707854109071898132676) (lf 69826572574827)) (node (node (lf 837756402579759250) (lf 16644104312) (lf 837756402579759250) (lf 837756402579759250)) (lf 106115288703129) (lf 8120885333) (lf 1711436586065690684)) (node (node (lf 99517145063587) (lf 128654135607336) (lf 99517145063587) (lf 99517145063587)) (lf 11732696719070832476190) (lf 140202699579599) (lf 3227941))) (node (node (node (lf 40134926082057) (lf 3539301) (lf 40134926082057) (lf 40134926082057)) (node (lf 7315234859) (lf 138552827412566) (lf 7315234859) (lf 7315234859)) (lf 44535120437257) (lf 136904835670185)) (node (node (lf 99516071190675) (lf 14362001413) (lf 99516071190675) (lf 99516071190675)) (lf 11363464596172608782372) (lf 14966972615) (lf 132507192090799)) (node (node (lf 14832607389) (lf 1573009) (lf 14832607389) (lf 14832607389)) (lf 33539064487979) (lf 104576584825608357357961290) (lf 2089213)) (node (node (lf 56628540137507) (lf 136351522422836) (lf 56628540137507) (lf 56628540137507)) (lf 7084410014100092207262) (lf 1925315) (lf 3309873))) (node (node (node (lf 1679517) (lf 3482023) (lf 1679517) (lf 1679517)) (node (lf 1433647) (lf 131956831289446) (lf 1433647) (lf 1433647)) (lf 58829979623499) (lf 62129722712165)) (node (node (lf 100615985488019) (lf 17046683653) (lf 100615985488019) (lf 100615985488019)) (lf 11437260579666835947558) (lf 5839167571) (lf 62129856946225)) (node (node (lf 14966841503) (lf 16643981329) (lf 14966841503) (lf 14966841503)) (lf 68723570860085) (lf 68725718556749) (lf 3195139)) (node (node (lf 1384489) (lf 12886425658) (lf 1384489) (lf 1384489)) (lf 5033730115) (lf 61029942616103) (lf 3522875)))) (node (node (node (node (lf 9518817198302440767492) (lf 3342667) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 101716168319113) (lf 16644571256) (lf 101716168319113) (lf 101716168319113)) (lf 8412634141899923931268) (lf 66527500754985)) (node (node (lf 927837191354318982) (lf 3539325) (lf 927837191354318982) (lf 927837191354318982)) (lf 8781505959783715651750) (lf 6241755205) (lf 139104127639725)) (node (node (lf 828750302635262088) (lf 14362402902) (lf 828750302635262088) (lf 828750302635262088)) (lf 66524279119897) (lf 52232641470535) (lf 8389615723)) (node (node (lf 1368227) (lf 138548666662936) (lf 1368227) (lf 1368227)) (lf 7084401006900703232156) (lf 17114587355) (lf 3244303))) (node (node (node (lf 1122437) (lf 3490139) (lf 1122437) (lf 1122437)) (node (lf 102816082665643) (lf 15435874388) (lf 102816082665643) (lf 102816082665643)) (lf 127008023060679) (lf 132506789404841)) (node (node (lf 10134659219) (lf 12080021509) (lf 10134659219) (lf 10134659219)) (lf 3557187619) (lf 6376005711) (lf 69826572574799)) (node (node (lf 6241361947) (lf 17046757502) (lf 6241361947) (lf 6241361947)) (lf 136901614280857) (lf 8120868937) (lf 2089087)) (node (node (lf 125905692598437) (lf 139649252048936) (lf 125905692598437) (lf 125905692598437)) (lf 140200686117051) (lf 1827025) (lf 3309863))) (node (node (node (lf 6198790635083801870468) (lf 3457383) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 7315234853) (lf 128657491050586) (lf 7315234853) (lf 7315234853)) (lf 110514274869385) (lf 9150634525732254580904)) (node (node (lf 810733704834072708) (lf 15301640197) (lf 810733704834072708) (lf 810733704834072708)) (lf 103916265447573) (lf 1712209) (lf 131407411994831)) (node (node (lf 6375596059) (lf 1187924) (lf 6375596059) (lf 6375596059)) (lf 94905178115550791936065562) (lf 122610379350171) (lf 2089153)) (node (node (lf 88859811120685952352403462) (lf 12886392886) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 9371806279240076607646) (lf 1603340847951945796) (lf 3375413))) (node (node (node (lf 385041) (lf 3473779) (lf 385041) (lf 385041)) (node (lf 3154468903) (lf 131957099724906) (lf 3154468903) (lf 3154468903)) (lf 12175328513094859710530) (lf 59930565189709)) (node (node (lf 6715326495144419672198) (lf 10200743943) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 11437260579116744491030) (lf 6107619411) (lf 13577312605488242360368)) (node (node (lf 12953329823) (lf 17046683665) (lf 12953329823) (lf 12953329823)) (lf 68723570810909) (lf 16980353243) (lf 3350935)) (node (node (lf 31339370061863) (lf 119859250413626) (lf 31339370061863) (lf 31339370061863)) (lf 13624713411) (lf 13208364209916567142438) (lf 3211583)))) (node (node (node (node (lf 1204359) (lf 3342673) (lf 1204359) (lf 1204359)) (node (lf 6789194545579406164104) (lf 117661166649416) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1630279) (lf 62129454227497)) (node (node (lf 663569) (lf 3441023) (lf 663569) (lf 663569)) (lf 11215841098488869093392) (lf 13758980293) (lf 139104127590573)) (node (node (lf 50031738707987) (lf 15301927012) (lf 50031738707987) (lf 50031738707987)) (lf 101717107974297) (lf 122609976533143) (lf 8523833435)) (node (node (lf 29139809902627) (lf 102265856147496) (lf 29139809902627) (lf 29139809902627)) (lf 34638576148527) (lf 14967038111) (lf 3277077))) (node (node (node (lf 73735) (lf 3277151) (lf 73735) (lf 73735)) (node (lf 102816082649251) (lf 16912449620) (lf 102816082649251) (lf 102816082649251)) (lf 7896134315035445444742) (lf 136905372803301)) (node (node (lf 1220629) (lf 12482723845) (lf 1220629) (lf 1220629)) (lf 3691405331) (lf 6375989319) (lf 61030076833839)) (node (node (lf 10805813403) (lf 11275477032) (lf 10805813403) (lf 10805813403)) (lf 136901614182553) (lf 1549304248285069336) (lf 1720444884831944766)) (node (node (lf 8412490009117514285188) (lf 109963242962996) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 140200686117039) (lf 122060556337312) (lf 3162411))) (node (node (node (lf 368657) (lf 3441003) (lf 368657) (lf 368657)) (node (lf 12684992683) (lf 139652607492186) (lf 12684992683) (lf 12684992683)) (lf 128106595131529) (lf 13355992209000642732106)) (node (node (lf 47832446984211) (lf 15704342533) (lf 47832446984211) (lf 47832446984211)) (lf 101167217803412) (lf 114912858317001) (lf 140203773452463)) (node (node (lf 10805829787) (lf 14630920282) (lf 10805829787) (lf 10805829787)) (lf 104466222637226) (lf 122060556427418) (lf 2072769)) (node (node (lf 100617059377319) (lf 119858981978166) (lf 100617059377319) (lf 100617059377319)) (lf 12953575585) (lf 15906709733) (lf 3522869))) (node (node (node (lf 647199) (lf 3408249) (lf 647199) (lf 647199)) (node (lf 7449468967) (lf 136355548954736) (lf 7449468967) (lf 7449468967)) (lf 120410416439491) (lf 68727060930661)) (node (node (lf 7896026205551422750854) (lf 12080021511) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 104465954168982) (lf 102157552558725185994768402) (lf 16175177961)) (node (node (lf 7084274890716363292816) (lf 100065759117336) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 106115557187741) (lf 16980353229) (lf 3547567)) (node (node (lf 57728186064937) (lf 131953878499386) (lf 57728186064937) (lf 57728186064937)) (lf 1613893) (lf 16040911047) (lf 3547567)))) (node (node (node (node (lf 1597587) (lf 3424597) (lf 1597587) (lf 1597587)) (node (lf 8560118009301034123400) (lf 128656283091016) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 56630687883331) (lf 66528037642313)) (node (node (lf 1712273) (lf 57349) (lf 1712273) (lf 1712273)) (lf 132503030849705) (lf 15906513101) (lf 9298240007368015970476)) (node (node (lf 120409073885339) (lf 15704580202) (lf 120409073885339) (lf 120409073885339)) (lf 101717107875993) (lf 14430027926) (lf 8255135803)) (node (node (lf 55528894308389) (lf 117659019165736) (lf 55528894308389) (lf 55528894308389)) (lf 69823216705567) (lf 140202699612375) (lf 3195163))) (node (node (node (lf 1122439) (lf 3375461) (lf 1122439) (lf 1122439)) (node (lf 1053937981860438178) (lf 126458199326806) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 44535120453701) (lf 136904835899561)) (node (node (lf 46732801155093) (lf 13422362629) (lf 46732801155093) (lf 46732801155093)) (lf 1482805) (lf 16040730831) (lf 69826438291503)) (node (node (lf 10805813397) (lf 12215001142) (lf 10805813397) (lf 10805813397)) (lf 1531963) (lf 52233044189259) (lf 17114587327)) (node (node (lf 30239724216359) (lf 125356405981236) (lf 30239724216359) (lf 30239724216359)) (lf 140200551866543) (lf 1876131) (lf 3326251))) (node (node (node (lf 9887797121271134814212) (lf 3375473) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 12684992677) (lf 136354743648356) (lf 12684992677) (lf 12684992677)) (lf 1044949476249747592) (lf 13355992209000575352874)) (node (node (lf 118207768879251) (lf 16643981317) (lf 118207768879251) (lf 118207768879251)) (lf 34638441930803) (lf 14027432137) (lf 9372026984762365821102)) (node (node (lf 12819095707) (lf 15436226662) (lf 12819095707) (lf 12819095707)) (lf 104466155389082) (lf 1810525) (lf 1974465)) (node (node (lf 127005875298467) (lf 131953610063926) (lf 127005875298467) (lf 127005875298467)) (lf 12953460897) (lf 130307766132901) (lf 3522871))) (node (node (node (lf 1433745) (lf 3539321) (lf 1433745) (lf 1433745)) (node (lf 12819243183) (lf 139654620758136) (lf 12819243183) (lf 12819243183)) (lf 1679437) (lf 68727060930605)) (node (node (lf 84122774184073) (lf 12482723847) (lf 84122774184073) (lf 84122774184073)) (lf 1515577) (lf 51132995624981) (lf 679987)) (node (node (lf 3422855203) (lf 10201235480) (lf 3422855203) (lf 3422855203)) (lf 139100906021045) (lf 69825364451415) (lf 3178765)) (node (node (lf 89464347826477860678565896) (lf 13423345736) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 55531042054213) (lf 1908841) (lf 3211591))))) (node (node (node (node (node (lf 286739) (lf 3195211) (lf 286739) (lf 286739)) (node (lf 101716168335497) (lf 15436611686) (lf 101716168335497) (lf 101716168335497)) (lf 125907571876035) (lf 62129454243913)) (node (node (lf 1433759) (lf 3416479) (lf 1433759) (lf 1433759)) (lf 12819226791) (lf 5436448837) (lf 130307900350669)) (node (node (lf 828750302635278484) (lf 688135) (lf 828750302635278484) (lf 828750302635278484)) (lf 66524279136281) (lf 1761367) (lf 16712016057)) (node (node (lf 11476967587) (lf 128653061865496) (lf 11476967587) (lf 11476967587)) (lf 139101174472885) (lf 12913148743045081579550) (lf 3326221))) (node (node (node (lf 172037) (lf 3359067) (lf 172037) (lf 172037)) (node (lf 58827831861283) (lf 14362001492) (lf 58827831861283) (lf 58827831861283)) (lf 127007083520195) (lf 128108608659625)) (node (node (lf 1812127763) (lf 10201636888) (lf 1812127763) (lf 1812127763)) (lf 8855301943827363070096) (lf 1695823) (lf 69826572574823)) (node (node (lf 981871590655615122) (lf 16912449543) (lf 981871590655615122) (lf 981871590655615122)) (lf 136902151184565) (lf 5839167513) (lf 1711436586065559612)) (node (node (lf 125905424130211) (lf 131952670539816) (lf 125905424130211) (lf 125905424130211)) (lf 106115691405495) (lf 140202699579551) (lf 3309861))) (node (node (node (lf 79790579942186610048679940) (lf 3359079) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 4094042157) (lf 139652339056726) (lf 4094042157) (lf 4094042157)) (lf 7047094345) (lf 9150666052579048063176)) (node (node (lf 99516339626131) (lf 14362386518) (lf 99516339626131) (lf 99516339626131)) (lf 11363464596172608782356) (lf 16040714439) (lf 132507192058063)) (node (node (lf 1302559) (lf 13422362641) (lf 1302559) (lf 1302559)) (lf 34638576115755) (lf 104576584825608357357961242) (lf 2089209)) (node (node (lf 56628540203047) (lf 138550545711156) (lf 56628540203047) (lf 56628540203047)) (lf 9371810785588751548590) (lf 1925283) (lf 3326257))) (node (node (node (lf 1679533) (lf 3359091) (lf 1679533) (lf 1679533)) (node (lf 3288719403) (lf 136354877866086) (lf 3288719403) (lf 3288719403)) (lf 58829979639883) (lf 68727060930667)) (node (node (lf 118208171532435) (lf 17046741118) (lf 118208171532435) (lf 118208171532435)) (lf 11437260579666835947542) (lf 6107603027) (lf 13577312605488510992464)) (node (node (lf 8191210140627843104918) (lf 16644186232) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723570860077) (lf 68725718556701) (lf 3219847)) (node (node (lf 26940786663461) (lf 109963645616186) (lf 26940786663461) (lf 26940786663461)) (lf 5033746499) (lf 1612349146718330950) (lf 3195197)))) (node (node (node (node (lf 1204357) (lf 3178833) (lf 1204357) (lf 1204357)) (node (lf 128104447385737) (lf 16913006716) (lf 128104447385737) (lf 128104447385737)) (lf 1026930679425286276) (lf 57731273269289)) (node (node (lf 1187857) (lf 3359103) (lf 1187857) (lf 1187857)) (lf 1450033) (lf 7315497029) (lf 132507057823949)) (node (node (lf 1269787) (lf 14630469639) (lf 1269787) (lf 1269787)) (lf 66524279021593) (lf 52232641470487) (lf 8389615707)) (node (node (lf 1400995) (lf 139648178307096) (lf 1400995) (lf 1400995)) (lf 9298023808194401632412) (lf 14967070879) (lf 3260687))) (node (node (node (lf 1220741) (lf 3277149) (lf 1220741) (lf 1220741)) (node (lf 129204361732267) (lf 15704342612) (lf 129204361732267) (lf 129204361732267)) (lf 118211393151171) (lf 136904835915977)) (node (node (lf 10403094675) (lf 12080685108) (lf 10403094675) (lf 10403094675)) (lf 3557187603) (lf 7449747535) (lf 69826572574767)) (node (node (lf 4093878293) (lf 10200743953) (lf 4093878293) (lf 4093878293)) (lf 106115288604825) (lf 5704851481) (lf 69826438225983)) (node (node (lf 125906229469349) (lf 100067638165556) (lf 125906229469349) (lf 125906229469349)) (lf 106115691372719) (lf 1826977) (lf 3408169))) (node (node (node (lf 7379382255801213173892) (lf 3539303) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 7315365933) (lf 131956025983066) (lf 7315365933) (lf 7315365933)) (lf 128107132035271) (lf 9150666052579047833768)) (node (node (lf 1237015) (lf 15301910628) (lf 1237015) (lf 1237015)) (lf 846777897163456660) (lf 62127843434569) (lf 140203773485263)) (node (node (lf 4228112407) (lf 14362001425) (lf 4228112407) (lf 4228112407)) (lf 105016045559963) (lf 121510733373595) (lf 2072825)) (node (node (lf 96218610196643) (lf 109963377180726) (lf 96218610196643) (lf 96218610196643)) (lf 106115691421881) (lf 1603340847951945764) (lf 3391797))) (node (node (node (lf 647185) (lf 3539315) (lf 647185) (lf 647185)) (node (lf 4228243499) (lf 136355146301546) (lf 4228243499) (lf 4228243499)) (lf 120410416455883) (lf 59930565189677)) (node (node (lf 7895918115861830975622) (lf 10201653272) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 105015777091751) (lf 5839151123) (lf 13577312604388730732592)) (node (node (lf 106113677893785) (lf 17046839422) (lf 106113677893785) (lf 106113677893785)) (lf 11658617006051033448476) (lf 14832853149) (lf 3416479)) (node (node (lf 31339370061861) (lf 125356808634426) (lf 31339370061861) (lf 31339370061861)) (lf 1614019) (lf 1612349146650951718) (lf 3277119)))) (node (node (node (node (lf 1335431) (lf 3342675) (lf 1335431) (lf 1335431)) (node (lf 8560118009301034123428) (lf 119860189937736) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 56629748359235) (lf 66527500738633)) (node (node (lf 1187977) (lf 3473791) (lf 1187977) (lf 1187977)) (lf 11216124826914795126800) (lf 14832738507) (lf 9298240007368016167116)) (node (node (lf 10404224882845128286226) (lf 15435874311) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 136901614297269) (lf 14899929286) (lf 8523833403)) (node (node (lf 55528894275619) (lf 12886278184) (lf 55528894275619) (lf 55528894275619)) (lf 34638576148511) (lf 17114587343) (lf 3211543))) (node (node (node (lf 188423) (lf 3318163) (lf 188423) (lf 188423)) (node (lf 129205167055019) (lf 17046683732) (lf 129205167055019) (lf 129205167055019)) (lf 8486430125394151096454) (lf 132506789388489)) (node (node (lf 29138736029715) (lf 12483338298) (lf 29138736029715) (lf 29138736029715)) (lf 3959840803) (lf 7449862223) (lf 69826438324303)) (node (node (lf 10537361557) (lf 12080021521) (lf 10537361557) (lf 10537361557)) (lf 7084382990303170461848) (lf 1549304248150851608) (lf 1720444884026638398)) (node (node (lf 8412526040113556504708) (lf 12080283700) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 105015911309487) (lf 1892581) (lf 3195179))) (node (node (node (lf 630801) (lf 3457387) (lf 630801) (lf 630801)) (node (lf 15906218155) (lf 126459138850916) (lf 15906218155) (lf 15906218155)) (lf 1044949476249747652) (lf 13355992209000642732074)) (node (node (lf 84023517438318590189256710) (lf 15704563818) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 103366241058964) (lf 14027448525) (lf 9372026984762366017742)) (node (node (lf 10805829783) (lf 15301640209) (lf 10805829783) (lf 10805829783)) (lf 104466222637210) (lf 999920078253801626) (lf 2040049)) (node (node (lf 127005338443943) (lf 125356540198966) (lf 127005338443943) (lf 127005338443943)) (lf 12953559225) (lf 15638241477) (lf 3359031))) (node (node (node (lf 647215) (lf 3424633) (lf 647215) (lf 647215)) (node (lf 7449600047) (lf 138554572243056) (lf 7449600047) (lf 7449600047)) (lf 129207314800843) (lf 62129722662989)) (node (node (lf 1253401) (lf 12080701492) (lf 1253401) (lf 1253401)) (lf 101167352037526) (lf 6241820755) (lf 8892402629997261095088)) (node (node (lf 1335331) (lf 102264782405656) (lf 1335331) (lf 1335331)) (lf 139101174472891) (lf 16980353181) (lf 3383707)) (node (node (lf 89464347826477860678582308) (lf 136351925076026) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 55530505150531) (lf 16040911015) (lf 3195205)))) (node (node (node (node (lf 1597603) (lf 3424599) (lf 1597603) (lf 1597603)) (node (lf 8560118009301034107016) (lf 131954818023496) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 56630687948871) (lf 66528037642281)) (node (node (lf 1204243) (lf 1089543) (lf 1204243) (lf 1204243)) (lf 106114751766697) (lf 14832738501) (lf 9298240007367613317292)) (node (node (lf 102815008776339) (lf 16107044871) (lf 102815008776339) (lf 102815008776339)) (lf 136901614297257) (lf 122060220711062) (lf 2072701)) (node (node (lf 55528894341157) (lf 119858042454056) (lf 55528894341157) (lf 55528894341157)) (lf 69823216672815) (lf 122610245099679) (lf 3277083))) (node (node (node (lf 1237127) (lf 3391845) (lf 1237127) (lf 1237127)) (node (lf 3288703019) (lf 128657222615126) (lf 3288703019) (lf 3288703019)) (lf 5436416071) (lf 128108474212521)) (node (node (lf 46732801187861) (lf 13422862408) (lf 46732801187861) (lf 46732801187861)) (lf 33538661834789) (lf 13893198023) (lf 110620845065368920025317422)) (node (node (lf 12684894365) (lf 12482723857) (lf 12684894365) (lf 12684894365)) (lf 34638710399027) (lf 52233044189211) (lf 140203773386943)) (node (node (lf 56628003282983) (lf 126455917625396) (lf 56628003282983) (lf 56628003282983)) (lf 140200551866527) (lf 1925351) (lf 3178801))) (node (node (node (lf 1286289) (lf 3408241) (lf 1286289) (lf 1286289)) (node (lf 15906218149) (lf 138553766936676) (lf 15906218149) (lf 15906218149)) (lf 1044949476249731208) (lf 15772246187)) (node (node (lf 100615985504407) (lf 16644087928) (lf 100615985504407) (lf 100615985504407)) (lf 31339772796967) (lf 132505178579145) (lf 9372026984762097385646)) (node (node (lf 14966579355) (lf 15704342545) (lf 14966579355) (lf 14966579355)) (lf 1548349) (lf 68725718605909) (lf 1144052860462170304)) (node (node (lf 127005875364007) (lf 136351656640566) (lf 127005875364007) (lf 127005875364007)) (lf 7121298999747529801888) (lf 128108474179749) (lf 3359035))) (node (node (node (lf 1695889) (lf 3187075) (lf 1695889) (lf 1695889)) (node (lf 16040468655) (lf 139654889193596) (lf 16040468655) (lf 16040468655)) (lf 5436448843) (lf 68726792429645)) (node (node (lf 101715094462613) (lf 1572871) (lf 101715094462613) (lf 101715094462613)) (lf 31339772813353) (lf 46734814781461) (lf 203417839091762)) (node (node (lf 2886000675) (lf 117657945423896) (lf 2886000675) (lf 2886000675)) (lf 139100906021037) (lf 69825364451407) (lf 3195149)) (node (node (lf 101716168335525) (lf 1572948) (lf 101716168335525) (lf 101716168335525)) (lf 55531042086981) (lf 62129454243941) (lf 3227975))))) (node (node (node (node (node (lf 548883) (lf 3244363) (lf 548883) (lf 548883)) (node (lf 128105521160359) (lf 15705047146) (lf 128105521160359) (lf 128105521160359)) (lf 125907840344261) (lf 62129454243881)) (node (node (lf 1695903) (lf 3441021) (lf 1695903) (lf 1695903)) (lf 16040452263) (lf 6241787981) (lf 130307900350637)) (node (node (lf 828746454143238280) (lf 1106004) (lf 828746454143238280) (lf 828746454143238280)) (lf 31339638497305) (lf 6376054855) (lf 16712007864)) (node (node (lf 1351843) (lf 131951596797976) (lf 1351843) (lf 1351843)) (lf 139100905971885) (lf 14967070935) (lf 3162383))) (node (node (node (lf 303109) (lf 3391835) (lf 303109) (lf 303109)) (node (lf 10994520702001000833058) (lf 14630469716) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 118211393167559) (lf 136905372803303)) (node (node (lf 5570224147) (lf 11274616837) (lf 5570224147) (lf 5570224147)) (lf 3691421747) (lf 5436465227) (lf 62129856897103)) (node (node (lf 1946378261) (lf 16912539772) (lf 1946378261) (lf 1946378261)) (lf 101716973658265) (lf 8120885321) (lf 16980484285)) (node (node (lf 125906229436579) (lf 136350717116456) (lf 125906229436579) (lf 125906229436579)) (lf 106115691405487) (lf 9371950412022486253726) (lf 3211559))) (node (node (node (lf 79791760533807327459983364) (lf 3408231) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 7315267629) (lf 125358956118106) (lf 7315267629) (lf 7315267629)) (lf 99135754491495030974873608) (lf 9150666052579048063144)) (node (node (lf 99516339658901) (lf 14630469637) (lf 99516339658901) (lf 99516339658901)) (lf 11363446580124630417428) (lf 16040845519) (lf 132507192058031)) (node (node (lf 2080595991) (lf 13422960712) (lf 2080595991) (lf 2080595991)) (lf 94905178124558541550665770) (lf 104576584816600607743361050) (lf 17114800321)) (node (node (lf 88858040197222780681601030) (lf 139650057355316) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 9371810785588751548574) (lf 1053968771944300706) (lf 3195187))) (node (node (node (lf 918828892453732484) (lf 3391859) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 3288719399) (lf 138553901154406) (lf 3288719399) (lf 3288719399)) (lf 58829979607107) (lf 62129722712141)) (node (node (lf 118209782145171) (lf 1187847) (lf 118209782145171) (lf 118209782145171)) (lf 11437233557518980268054) (lf 5704933443) (lf 13577312605488510992432)) (node (node (lf 106113677910169) (lf 16912449553) (lf 106113677910169) (lf 106113677910169)) (lf 68723570860061) (lf 12839352759550854397980) (lf 3227907)) (node (node (lf 31338833174565) (lf 12482936890) (lf 31338833174565) (lf 31338833174565)) (lf 5570617411) (lf 1612349146718330918) (lf 3277117)))) (node (node (node (node (lf 1335429) (lf 3211601) (lf 1335429) (lf 1335429)) (node (lf 128105521225897) (lf 17047224446) (lf 128105521225897) (lf 128105521225897)) (lf 1026932878448541828) (lf 66528037642341)) (node (node (lf 139273) (lf 3383707) (lf 139273) (lf 139273)) (lf 62125695688745) (lf 7315628109) (lf 132507057823917)) (node (node (lf 50031738724379) (lf 14630838362) (lf 50031738724379) (lf 50031738724379)) (lf 106115288719541) (lf 52232641372183) (lf 8389615675)) (node (node (lf 1351717) (lf 98967321215016) (lf 1351717) (lf 1351717)) (lf 9298023808193998979228) (lf 14967038159) (lf 3293455))) (node (node (node (lf 1351813) (lf 3342685) (lf 1351813) (lf 1351813)) (node (lf 102815948431523) (lf 16107044948) (lf 102815948431523) (lf 102815948431523)) (lf 127008023044291) (lf 136904835915945)) (node (node (lf 10403111059) (lf 12214255621) (lf 10403111059) (lf 10403111059)) (lf 3959873587) (lf 5302214727) (lf 69826438324327)) (node (node (lf 6241361941) (lf 10201735192) (lf 6241361941) (lf 6241361941)) (lf 136902151184553) (lf 8120868889) (lf 1720444884832075870)) (node (node (lf 125906229502117) (lf 102266661453876) (lf 125906229502117) (lf 125906229502117)) (lf 106115691372703) (lf 1810641) (lf 3457321))) (node (node (node (lf 7379454313395251101828) (lf 3359083) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11879686315) (lf 136354072559706) (lf 11879686315) (lf 11879686315)) (lf 128106595147913) (lf 1925227)) (node (node (lf 30238247673875) (lf 15435874309) (lf 30238247673875) (lf 30238247673875)) (lf 103366442524836) (lf 62127843418185) (lf 140203773485231)) (node (node (lf 6375596055) (lf 14362484822) (lf 6375596055) (lf 6375596055)) (lf 103916399583387) (lf 122610245001371) (lf 2072817)) (node (node (lf 100616656707747) (lf 12214501430) (lf 100616656707747) (lf 100616656707747)) (lf 12953575613) (lf 1603338648727093284) (lf 3424565))) (node (node (node (lf 647175) (lf 3252619) (lf 647175) (lf 647175)) (node (lf 7449468971) (lf 138554169589866) (lf 7449468971) (lf 7449468971)) (lf 120410282221763) (lf 68726792478797)) (node (node (lf 7896026202252887867526) (lf 11274616839) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 105015642742935) (lf 6107586627) (lf 16175194349)) (node (node (lf 10805813401) (lf 92369177608216) (lf 10805813401) (lf 10805813401)) (lf 106115557187765) (lf 139103053766861) (lf 3449251)) (node (node (lf 57727649128485) (lf 126456320278586) (lf 57727649128485) (lf 57727649128485)) (lf 13624729795) (lf 15638257863) (lf 3309887)))) (node (node (node (node (lf 1597575) (lf 3375445) (lf 1597575) (lf 1597575)) (node (lf 8560081976655523119240) (lf 125357748158536) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 56630151028807) (lf 66527500738601)) (node (node (lf 1319057) (lf 3506559) (lf 1319057) (lf 1319057)) (lf 11216124826914660876304) (lf 15906480331) (lf 9298240007368016167084)) (node (node (lf 10404368998033204142098) (lf 15436144742) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 106115288719529) (lf 122060220711062) (lf 8255266907)) (node (node (lf 29140078370853) (lf 109962437656616) (lf 29140078370853) (lf 29140078370853)) (lf 69823216705591) (lf 17114587295) (lf 3227927))) (node (node (node (lf 319495) (lf 3342687) (lf 319495) (lf 319495)) (node (lf 129205167022243) (lf 119861129461846) (lf 129205167022243) (lf 129205167022243)) (lf 8486466157489704943750) (lf 132506789388457)) (node (node (lf 46732801122323) (lf 1572869) (lf 46732801122323) (lf 46732801122323)) (lf 3959840787) (lf 14027448523) (lf 69826438324271)) (node (node (lf 12684861595) (lf 12080783412) (lf 12684861595) (lf 12684861595)) (lf 9150449853405433495704) (lf 1794139) (lf 17114718431)) (node (node (lf 1368103) (lf 117659824472116) (lf 1368103) (lf 1368103)) (lf 105015911309471) (lf 1925349) (lf 3244331))) (node (node (node (lf 368669) (lf 3285391) (lf 368669) (lf 368669)) (node (lf 11879686309) (lf 128658162139236) (lf 11879686309) (lf 11879686309)) (lf 936859236700815496) (lf 13355938164705535279146)) (node (node (lf 87421443301523) (lf 16107044869) (lf 87421443301523) (lf 87421443301523)) (lf 846777897163456660) (lf 14027448521) (lf 9372026984762366017710)) (node (node (lf 12819112095) (lf 15302008932) (lf 12819112095) (lf 12819112095)) (lf 855787295844155546) (lf 120960977551514) (lf 16712081601)) (node (node (lf 127005875314855) (lf 126456051843126) (lf 127005875314855) (lf 127005875314855)) (lf 12953559217) (lf 15638241445) (lf 3408183))) (node (node (node (lf 9961593105864873607174) (lf 3449251) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 11879702699) (lf 139654083887216) (lf 11879702699) (lf 11879702699)) (lf 129207314768067) (lf 62129722662957)) (node (node (lf 1677910037) (lf 12214255623) (lf 1677910037) (lf 1677910037)) (lf 855785096552431766) (lf 5704933445) (lf 1007699)) (node (node (lf 2617548835) (lf 12886147096) (lf 2617548835) (lf 2617548835)) (lf 103916399665325) (lf 1135028616763637916) (lf 3211529)) (node (node (lf 89464347790445215167578120) (lf 138550948364346) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 55531042021443) (lf 131407143297191) (lf 3227973)))) (node (node (node (node (lf 873787397950718084) (lf 3473751) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1400875) (lf 136352864600136) (lf 1400875) (lf 1400875)) (lf 98530627489893313900199942) (lf 62129453998121)) (node (node (lf 1543675923) (lf 1187845) (lf 1543675923) (lf 1543675923)) (lf 132504104607913) (lf 15906480325) (lf 1957999)) (node (node (lf 120409073901723) (lf 16107233392) (lf 120409073901723) (lf 120409073901723)) (lf 136901614297241) (lf 122060220711062) (lf 68726792364093)) (node (node (lf 88253503491431971867082756) (lf 125355600674856) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 69823216672799) (lf 140202699612367) (lf 3359011))) (node (node (node (lf 1368199) (lf 3424613) (lf 1368199) (lf 1368199)) (node (lf 3020251173) (lf 131955757547606) (lf 3020251173) (lf 3020251173)) (lf 44535120453641) (lf 136905372803273)) (node (node (lf 83418980732527781374738436) (lf 688133) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 33538930286629) (lf 14966972619) (lf 132507192090855)) (node (node (lf 12684861589) (lf 12483436602) (lf 12684861589) (lf 12684861589)) (lf 34638710399019) (lf 51133398278219) (lf 140203706269886)) (node (node (lf 56628540153895) (lf 128654940913716) (lf 56628540153895) (lf 56628540153895)) (lf 140200551833775) (lf 1892547) (lf 3211569))) (node (node (node (lf 1679505) (lf 3441009) (lf 1679505) (lf 1679505)) (node (lf 15906349229) (lf 139653278580836) (lf 15906349229) (lf 15906349229)) (lf 1663051) (lf 1071986469458493610)) (node (node (lf 118208171548823) (lf 16912449541) (lf 118208171548823) (lf 118208171548823)) (lf 34638441930791) (lf 16174948553) (lf 1974385)) (node (node (lf 12819095703) (lf 16107044881) (lf 12819095703) (lf 12819095703)) (lf 33539064504365) (lf 68725718605901) (lf 3162371)) (node (node (lf 8486285992611741450374) (lf 138550679928886) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1597507) (lf 1062977070777794724) (lf 3391803))) (node (node (node (lf 1302663) (lf 3219847) (lf 1302663) (lf 1302663)) (lf 11745452199) (lf 5167996997) (lf 68726792429613)) (node (node (lf 101715631349911) (lf 1572999) (lf 101715631349911) (lf 101715631349911)) (lf 31339772813337) (lf 6241820741) (lf 2039929)) (node (node (lf 3422871587) (lf 119856968712216) (lf 3422871587) (lf 3422871587)) (lf 139100906021021) (lf 69825364451359) (lf 3244301)) (node (node (lf 92919941079177) (lf 14362869846) (lf 92919941079177) (lf 92919941079177)) (lf 97926090784102505085681668) (lf 66527500755045) (lf 3342663))))))
set_option maxRecDepth 524288 in
private def p2475526 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x241c460866315672acc5164c07855e0e5c1a44c05953e272a601c1db05f10f1e03180610d310f161e38085078930061cf85830e652ed65da8a9e97ff0a0c11d457595920b0a2b9c5730aea019a5fec3d5079e0bc25fdc5ff0e062bac2f44bf985a60b3c09f80c897ef0ebc06e82f297eb219c37e4b1b807e2c6a5f9c2a9054e27223c3c87d0f0d2fc61f58478969717945a585ca97df2ef402f4bed85520b0a5f5c70b0cd21c825f4c7090e412f9e2fe85ca903721dc40d4be590ee20fa5f1c65d0ab1017e02f8bdd92ca1d644a14bd58e1219cc5938bb70e41200643b880080bf017c4a74bcf8d5e2e6a5c1c75b12c1017e02f89610eb6250a3edc7f30fb52db600d80af170524ce388873091d319741ad48a38ce62dba02fc5a900be146407088e880bf16a402f895b0a2a10ac5e7894680bf2f9402f896917ba16a42ad851511462db44b648e9925e14bc4a548a3882624ec04c80970e121a94451887310f221d4442886310ee220c42588930e4a17ac3988a9f06ba06fc1c8893f12662f8c4a1832d07b9228e35287090826026404a88a311d21c0c17d8303060a0c044a58933125e24dc29580db128e108c00f81a3042608740db863d0bd6255c4238673110a2f525f2c5a90a31017e2b5805e97c701e44748be181d62f7e057835497bb186c5cf894695e32bc43974bdb97261cba02fc05d00be2f4c2bb4bd996061c0a5ebc39105e12f56441872097a71d4c4a14bd195e21c0a5cfc09b012a17ec3018b9f08b52f3e295894a979b10bc28a4bcb912a1bac5e4c86310c12f1e33185cc8f171e2c03b4bc58e1619943904bc3803604845c14acf959e19525e0c873151d2efe4a78bbd8a46252a5ddc6730b952ee638783630e492a56546867315292ede56b8880976b1b945d9c88d1763223c42d4baf969a1c925d6cb4d0e5d2eae54a87029753038418f8108974f1a842f24ba5833617325d1c3f308ad07960f286e697131c445c44ba18cc2172a5cfc42b12b52e7605d82c6973706fc2f3476d837e1bf42f3876d10cd2e661718b9791262e5643b87d89727224c5c8c87710912e3e070831902112e3600c801b0b8d2e2e209845697131a8c3974b87965e17325c2cacb0b992e0e23c855897031abc2f24a93952620fa5bfc4190bd12df635785e696f71c2c5bcc6690e452dde0df85e8955b2ab4172466b8cd60ff42e54b7581660b4a55cc6630c1e172a3b1c87f0ec51eee55c80768ed71eec234876b10152dce15382e48ef71dec02d4a95952a21d25b8c61516df0fec2e54b6d8e96250a3b0c39106a51d7e3b0875e96d702ec16241138abe158402d410f844208942a28543021e044c23384631561200e43e880296d30fac249840e8eeb1c2439288810eea223454f4b67862e0bc2204c49d08112aee24e840e8c33186455d89970c26285a55dc61f0c22267a30cca59143a18644d245718ae22aea5b2c32d16c705c408447d3870a0b423b9c7d30ee61c0a5b0c1cd04312d7e0e782f496bb163c5adc4270a392d66215851a96af237c3a988b696ab04245a9c5ad0a312d464618523117d2d3e3908b4d95de220240ec87710392d2e56b883a96932cac4654b4780ee0e845a2c78d10ae1fb23f2c87f0fc92d0e20c85e4895b12ac25647738ee621ea5a0c36f059d2cfe41b879180ee1dac3c84b3d86c60d2259dcb2f0e5d2ce60908558966f1ae43974b35862a1c1a599c12106b52cc634680668f631dcc3d84b2f95de20ea596c385059d2cae01480270b9d2ca654987ce964f1a942f24b258d4a17f42f34b23874a0bca590c3b906a92c7e58e88da8f5b2c543d64b1d8eb222da58dc285011512b6256872e963322143e64b178b0e146258ac88510792bce54786a515e517b635785ec8edf1dbc43a479990fa1e6257ac64315e92c4e0b183c896231ccc25a8730961f01dc08b87890f3721fc3cd4b0d8ce617f42e64b0b8d561cba584c37b06a91ebe43c8ac70bcd1dc63b887ae8b33166423a85588d271a4c0334b078af21cba582c725160721cc580c88511052bfe1d58aa08edb1db44234afd8af2146257dc30f05e52b9657287ae95f31dcc3e94af786220bd240cc88510312bd6194870695e71cc4578c87115df223c4464aed8ce6232a575cad710e12ba643a887710bd2b9e2cd851e95cb218c43c47a990de1ea2571c3470fbb1dd43ee4ae185522b7e0138025058d1ff643787fc95bb104c2f24ac995921f3256dc31505e92b66154836305852b5e447884495ab19e433d805a95a7198c32a4ad18cd2194a567c881109f223c4274acd892e09540334acb907a2b264428872958f218c4254ac5877a169439f4ac381660b1a560c35502c6154a55fc1210aa52af61d4835490831dc44204abb8ade019a55cc789156f016c3b2c7650ef92ad635085e68ebf1d7c0054ab38b86171400f4ab18016016c3af887d0ef52abe1718aad90e22aae44787d49553183c2e64aa78f0e21f440646898d161a240334aa588ea2a8e2cf855095430dbc1aa4a9f872e1cc254ec42b0a292a6e0e181c51533002c03b876310fe1e2254bc78900ed2a563908a938ede221a548c0e10a352a3e3018702951b183c3814a8b937a180c4e04a899456180c5174a87939a149c4e84a8585f60b3c541c9cb060226c2540ca7f14b629942fe8a7294ff29fc52a860314b129fe2ff860f14c5) (ReplayFast.packedGroup 6 0x28ac4378c2d0f4606825f0c3dd0b5a05c45f0851898671c2c613c6650e45307661a89b4983321dc41f88490b9610ec5934c11882614525bccc110dc92a9e5c487a1969a2f123b1c7090e450cbe3b1800a81df03bc197832d12f6305c4e78321136a0bec5bc8a291832078c2da8a2b0e96308421c8753146a28c4381887910c6212c616887510ee224c4308873110a1f3444182a7129222fc4828a330e1230bc3988269154e19ec3d0829310fe1efa553ca3514661c243728aa70e411e8633d87a098331d2c51a84dd18411d96149805b0eca1efa5bccb7918412ece43787f696f303bc17d832f1462305c4e7870310ea21dc449887910c6218421c874b146a13743a98a35146228cc33987090dca2a54553c487154d137635286a309ba28aa5a2c26904ce0b8a561c35d06a51fd643f87f4908b198c51647d5815a04d406547c183120d4a1bacbb30dcd080e024810881df03bc1ba85050eb2309a077cc17139e080c61a89b50c7a03341ba8505120e1f041eb8bdf186e03ba3e0cc17139e080c61a89b5054e18f406683750a0a241c3838a3106021c0c4398871110a223c3e687d505ce06dc10d8c3300920f740aa80f084071f041eb890706ea141460b8bdf01e6056455089b501de01245148203019a2b0c4e747c19452080c3838a3106ea23043e08c22907b0d7444288830e451f06024817102160f740558c1884070dd431886430c8228ac51787c1040620f42828c1c8f831f0441ec74b14691f063218a3106ea308c3218a310c8228bc3188a2b182e273c4a488bf009205c434b87c10e050dd641e8a2b0b6a0dd235fc6a309b90dd6512883d145610ac1ba851a89bb16f4516437586ea0f5c14c8a25107a28ac318842b182e241c61d89071296012406f845b011612e428a43759452289441e8a2b0c6210ac60b89cf120e252c3a5884512f60dd43838a31060a1d4c3818873110a220c6108a3514661c2433987230a3a0d742d683dc86eb252c4838a25107a28ac422897b182e273c51a8631168a28c418283750e0628cc4398709110a220c6208a2f17c213741ee86bf06ba2de4516437586ea30f2620ca35120e28cc33987090e460d7461ecbe107b92d163188706908b18c421580490436116c0ea851b0a2a037c25c808a907b28944228b45107930be180870310f2218c42586a5185a21d443b889310c221cc44287cd054e1c24398839f073a30f2616c1c30bcd2d8e33085de954f28d44a4890514661c243978731095a13440a8839d154d2d1631e8c35136a305c4e7870714620c04381887510ee224c3a58c210ea628d43528a330e122bf439743a38d4e1aa403b8b45074520f65b18a25185a28c4617874b146a20f46104c3f8d5e1cba553caa700ed20f660b89cf12f60c14381887910c6212c4308873110a20f451486a5181a06dc620828d187e1b9a620ca29042a063c2e68c3f8ce62aca617ca31182e273c4bd83050e0621e4431884b0c8228bc3a58a350d4a2c9c2098c2e987308dc1a94c2f946a28c44bd8c17139e0c14381887510ee224c6174c2d8c861c1a5b1c84516c51f06352843903c621cc43c8c2d110a218c33a8677107a21844258c0d164e06dc0e284130426063c2e783f307c20ffc22b87f7099621bc37587c10525211661c8844987b1c2435286e70dd619ec25680770f1221fc3d0c77d0f422b540d080b9058d30e631e87071462305c4e78c35136a0a9c0668c3912f60bfc381887310e2221444787cd0faa0b9c0db8c33120e30ee5ef80eb02b20d5261ccc35136a18f461bc04915871c1c51883010e060a9c4398871110a223c3e687d505ce06dc10d821907b6063c561810a98670d741eb8c32986b06b45a04c31851a06dc10d48458eb21d2c512884518623082619c2c3031e08525f0c15507b22f82618ca31146a305c4e7897b060a1c0c43a8877112621e4431884b0d4a2c9c2098c2f8ea628cc384872f0af21452422ca25120e230402480db108a28bc14f8641043a086c0c1801f08460fb422c4ab38ea628ca422c74b146a289406d8ab3108930262118514908b28a406d89071296230460488449567241c4608711156530b64398879110a218c41e88611096173437385e7031e306a615c59b0e7d306e14681b70425211635280df0092036c60d872f0af21454209842708462c9c045801f039a211260dc6a51126225443b8863107e212443085cb164e1b941f98413183530a63528893112a21dc431883f109221842e58b270dca12141f083fe96c701245b14c2794622894294897b184b01245b24c238a5225ea610c75b145d307e2ad8bc4983b1a945188a250a4e14a43a98a1112f628cc02487090ce6211459384130a0e1cbc449889510ee218c41f88610b961b941f98c1b8996115a422c847108a2214447883d10b61734373818f051a084a60bcc170eb228c25d8cbb11089305e18b82f1039e074c59189071296230460b8a250a4e14a4508897b01b201245fb8171003e042c045842109ae116c10183dd18330dbc1b980ca982f241c4a588c101d2039c045801f085a163c28a4c1589d6289a26ec94b11820f743a8835d06e60dc4519872300ce198426e86f498271b9c608c72316632c0442e469785f60c044da836f07b91a3e3478b308d2b1a540328696981f1c2c56947f990fa1fe2606c6a50bcd302e0eb82f09813)) (q (ReplayFast.packedGroup 6 0x6ca447c62d0e0d22160cc85cc90ff17f4593401f91b2007a43ec8c510fd21de460887c90df22e443b486d916221ba435c8e110d921a646e886a90cb2394434485791aa219241cc8bd10ad20d645688389057229441a482791a220aa412c8cd104d1fc64548824813323243f8403b805600ea045c2770131013e015804e809700ac025404d80560132011c08f004501160478044804700cc01140458066011200bc0170115005600a808a8027004c045401f923e007a43fc90b003d21f6483801e90ef23fc00f486f91f2007a436c927003d21ae491801e90d324ac00f48659236007a42bc903003d20e647a801e906b23b400f482b922e007a413c913003d2096478801e8fe3243c00f40818102007a03fc07f003d0106020801e807f00fc00f403b8076007a041c083003d00f601e801e80b71fc402d400b8fe2002a3e2c7f10f8901de41a8076904720d44114809906a20223c0c8570f011da642b87688ecf21bc3b347a390de1e8a3cbc86f0f2d1de64378778857321fc15c480590fe20123dac87f0f691fa643e87e88f6721f43d9479f90ee1e7a40ac88517e91fce44288268fbf22143ef478f911e1e3a0c0c88f03011f8e44788248f931fcc3f147c7907220aa37ec86d0df91e7e43486fc8f1f219437e478d90d61bf2279c81509e50ae63e382b88f0b1f2415c41818f3e060203bc78f00ed1e063c6807680b71e1402d477f8efe016a3b4c78100b5002e3b4800a8ecf1d9c005410f8e32043a559c5fd17a90e8e35283a2953700dc54d48a38c0a228a54fc31917ed220e3008ba481ab00d406a429581220a5214bc091052d02fe01280be89a31c5454f429381220a4a0cfc027033d068601381a0839300dc0e441c7806e071a0e5c0370395107e01c841e880300a420043ff80520ffa023c09309a1008e0118046808b008c02248758e121cc2431c70b15a10a8e31c8706813302641514861864230d2204c0310811212e0188aba886f010421b4433808210ca21ac04108691036018840c809f00ec02744e181361382064c02d0191032e01680ca8543026415042a581320a920b9c09702e5012e01d804a809b00ec02640eb807a03aa076c03d01d903c601e80f081e700f407941e1807e07820efc03f03bd103e018840e881700c42054411806210420dac02f036906ce01781b2836300bc0d847d5805a1f5241fc49317e11f660188b688547093c151477d80ca0e3a21dc4d308ad084621d86e481df1d6c10885b501dd1afe6178a1081df28bc0778759146208441d289cf075628d41c8833b14521d4c51986730e12183c0f18949117e1afc39888931122225443b888510c620fc3ec888310c21c843be84870dc91df633987210e4604c4373824500b61e043be885710fe1f9c3df836d17be173415382bf1689084607783a5139e0eac51a83910eb228c41088a2910961d6c5158a2f15121a94381887510ee224c49985b7145908463ad82109023012422d47f788ea1322108ca2b0eb228c42ff80ef074a273c1d58a35072228bc35287f714221d4c51987090ce61cc4108889318321b923fbca2b0eb210e455980ef075628d451786a5146217fc1d289cf120e252c1d383a9011612941c88949117e1c24339873104221b94614889311221fdc43b888510de20fc44188110b961c8424584d097c318ec3834ad58bf61c1a42ac86310a922362bc85b290cf0124085484b85f60c0460e47cf90ee1f3a077c75b0eb228c40778a2f0c1e28a42da884a90a315ec513484b8eb228c4077875b1511212644288508f9b10ac22a4789880e177a3c3c15d06a91a5e3c380768a73095411d40ef81de3082139c36b0e49044e13a827305c503be3ac8a3101de2844089832d109502e605c836b0589044e3ac8a3101de28440898c2e89bb04bc162411382262aca108c85f10b621dc447884910ea2234381873105be3032089c2110e9628d43ac84dd0e1214145188c17139e03bc5088907129222fc48286970ce619ec5148c35136a0a9c180870310e621e443a888510c621dc44187cd10ce218444987310e5e0e741cf853917c20a3437584cd00ee1e243c6887f10ae1df44198ad50b0a0dac08987248a7315e43398a290cc2252c460835d06e60dc439282c300ce156c0c786fd0bbe14e42498551144d1a5e3a58a350eb213743848a31182e273c483894b0d2e0a3414c86e710be216c43b888f109221d444687030e621cbc18282df0af225ec6068a2b0a2a146421880df01151a5e38489cf120e1a5c5f0421184222aca3c1c05b106a1e0a108c759146203bc5088211185f149c5124bdf8e461b9c12282928d2f0d741ec87230d2e2f62425c53112f508463ac874b146a13743848a31182e273c483894b1182212c1468299053a0f6c1eb821117be189451486730dce217c42e885b10ee221444788751106223454687210e5e0c04182855b0af226d44bd8b65021616cc06380df00ce13540454bdf8e121d6451886df182e273c07781e3129222fc48288c1145619142e48c35136a0c04617870312f621e443a886310ee2d94085886111262f7c375872f0196132c2bc8c37828216ca425c7590e9628d426e87091462305c4e781e3120e252445f8be106ba0dbc1ec89b50d2e0a9c381887310f2221443188830f9a212c391872505860b14339867b025e28a456a86250efe) (ReplayFast.packedGroup 6 0x23c04889630c3a232457281f88d7b1c54539891d11ae257c1848cf5147e28bc68e87cb15f22bbc445887b0e66244c3978bb90e0615942b186210c1614bc66e86bc9a3b0c241b1871505522b641628b6b0166261c0b88c5913b60e5c48981e991262e543b78c1703d21c0a62cc31918b134663ac8d189a3711241f4840a97971c5454b8cc51795345e2908a20978f184c5e34b3f967e1612677ccef1a2e34663a68a0c9a2f1d646774bc783362f1a68ac72f17121a945304cef99de265467787531351344e40680469a23164c2c78c729a1f2ae45978b889a1b0cfc3984d0b90821e32684c09301221baa654c71507321a4e35687308d231a443494b8f82e22e3a1b0c2a906c232a2683c3fd0cea31b2682c6630b95340e4fd8cf38a5627f2678cc55139533be6788cef19e633f61848a0a99e7282467e8d030e2a34143518cf29a0b1cc4449876f1192282a681c579168a282c4bb8d0199fe31544ff4cff8a4627f267eca0b19f714bc4fe4cf58a4628ba677c7150ea629e453a8cf510e22bbc67d87310d4633ba67dc579072e277c67b898b19f231545214cf98a4628ca67bc52f146533c667888930ede33d43a98a0b184223245044cf594f229d418488c899e31c543978cf114122e24679c6a5140e16f45024cf18e2a1cbc3a98a75171233be3528a6f0b7a299a5e5c6ad051e2f2a676c36510b319ec39141e5964a19cc0f285cc8d7b0e641cd87150f22310c42c83650d7a19c43914bcb97961cc2675c1b90bcd33a61f58493081522164428ab699cf09a40fc435f8ac61594621850106bd32ee3c187b906c60aa465d4ce586c61c543e58af915de222c3978bb90e461aac2b185650cf6310a666ca970d463332657c2a911021f741a3826f0692221c3e78ce10f022a5c3ce8caf09d2325408b819319512dae1838b6a96532ca41624cdd8d561ae44ed8987143a28fc6478a6299772b6465d8cdc99c70a4433d86e699c3009401382c899bf1ab411487b90f0625742de895899bb0d2c0c9822899b71fec20f4cb39246155a1afc2a906be32ca66cc4bd08f1335666a855099af2c0c5dc4667899e199c37245498a8a12042a44cd582ba155a669c1d905e133461548cd0961f0aa41628349068e02dc0a58b0e99a30d8426e4ccf952e33363da8228999721e456385ea999331544c44cc786ca1c8c1218346998b0e6c1cc8a96998719fc4424c49855e312249bc9370026005c00a8834998311842a14cbf94561a9451740a5828e029408b4cbd8c02173a65dc1491961028e051881495c70aa41b18bb90e46123c5718cb9025604bc1a482c50f9e1f8265cc5670ed220b265bc0150fe132d600a886895c70aa45714cb3832e0b22658c2a9189a0b143b480a10f3a045a657c2a9195b1e7c4434ca785520d8c6558b11112622443e78b010fbe31d46268bb90692158c65387990ef532ae15483630f021a5c3ce8cab17721c8c2b185650ef62b8e626824315c61f2a655c2a9110e22043e787dd194e0d22654c0bd0591329e1548c75058a329605b811699472b1c3c64ca186120aa41b1887310e22c0458c8bb9058a13ec3c74c9f84520d2a64ecc551481326e4e086a5137932664df86a31381325e61e814f05c9325627384e9065d324e0c4823895fb1f5c44882e50e66033457e4c9189c62912647c0e116b132360ed843118e5322e047809103f5322617289dc990f04342a94c3d85ca044c61e80d4990b0fec2e84c838d4a2812640ca0318b618cc3528a0898ff29643518a5698fb281c3518a0898f706dc5be41ef8dca07bc3744c7989ce1e7a63bc4e30f3d31d61548361017a0b12639c017002600fa021c04303f131c632a84830cb531be3cd87b504520d2c05081168ee7066c30b877317d931b60cd85d0961f09bc5874c6b897e20fa633cc67069131a635184d098cf1f2444c4c65851a1baa631c309189b0aa462644fd858e13f42e74c618d4a134262fc41310fd317627384e90ebd316e501862314093166070810489e313c43b344b189621eea62bc959122a1eea62ac0e10a31314e277881498a306f40dc8a9895e32bc43814c4f81c20bca626c35f032e0b0a625c1fb03f205dc0e5411189e213bc0888a989007200c3bd4c49872e0b92623c6af188b2054448872e98870e6c1cc87ba92a70abc61a409992a6005c0098015013131061548814821f1f8c427810f0ca930f63cb878a9877244c61ac815112130a63b388069843265418489b0983b30741818309135930764c783011321306638a8b26982f0abc171422d845a197a606c5a30b4a005a5fbc4b90986116a5facb7707e2146a5f8cbf113220c344b94bf1860a0c0c4b74bdf93b219a44ea4bd58e1e1c2c4f84b77808200f428d40f182c203c25b4c70d0e16292a593cb2713c52d161cb89ca964f244c4e5491f923e2b46538866914bd2aee48989db17122762495ca7114ee29a4493c6a10ca5248e0ae8122923f172c52f491b8cd2172a48bc5cb104923fe47f8a6b0cd22962489c3970e65243e4d58a6916ee2782485c70f0e1227e2483c6130c3a296a481c187059d013e04a804e91ff19943398a5691f3269c4fa89c311c2296a462c9d5118a26b247ac5c30b8a007a478c0e705e523b6386870f13d523861b1870f0ce62314594872291ab018c09148c98c3a1c0a462c19b15b122a616982d104b6))) (q (q (ReplayFast.packedGroup 6 0x7c2161c759140507c638a86ab0e5e22545e488910fbe224c5c882fb05522b540888ceb04520d2c08b80b70592079c0f685eb09521baa093c0a3163a07d417d8715055232e4097812b15aa0444352872f112622443e78b910fbe0b24675834b024e333a088c2fb0221049e0f6819303e20c1c37f871505521aac3978891112a1f7c5e4834b0dd608a426687b9104614d2088c7070eb2316a019c39907360d8c38a82a903ea2c740518033110e22043e787dd0fc62bbc56c82c5189a1cbc5c481930d562a5c3da82290696049c0508ab718de0cbc2af81111981028e3ac894080671c541b187230cca19e45dc8ced163a07d41cc82a90066310c3bf86ab0e5e224c44887cf0fbe2b641628cbb0326028c3b384ef0f3d07d63ac88fc80670e641cb839b0e2a0aa4668812b0fa21f2c3b887dd15de0d2c39786a50d561b8c37081f504521ee43db803300ed07d60c9817d03e907a63ac8a08814b33bc05281e9058615e41af8773060e0bf44c489dd0f9215ec64e47c983d20b0c17e89dd060e26244b189210af20d8c38a8c551482160c2c087c911022bbc3988caf14611f2667e8307131205c44b1892111b60d8c38a82a917721c8c676855b0cf216cc2658a310aca1da455b879d152e2f2c65481f1112622443e787df059232941a4477386be07a416189631242236c1b1871505521dcc2be857f0a7a221c44087cf0fba2bbc56c8c4d068e32a43988193199914f62bf857d06c61c541548bb919da14f42af856106922adc3e48a97113232a23b9c1e90586258c49088db0ee622043288a308ee707a416189631242236c1b1871505522ee43918ae30cf2159432887cb14160b145b580b3131205c43b9814b0b06053c1a48a410fc231645ca8c888ee70d8c38a82a9194e32c46338ca88ca30d8c38a82a90fba2bbc1a48ca91622052c655435f86be07a4161830713121dcc440839713ba15e438a82a918aa29043288a3083e71b940f986e8905b19cc37247738e2a2ee4676839713ba258c49088db0af228c4695858119390d7e0f482c312c6248446d83630e2a0aa41af87cb15f21f744458bb90e4633b433c86650ee6293c2be84608ee7156c1cb89dd0732258c49088dd11b615e438a8a310aca34ac3bd85810f66290458b85150aa2154c07383ef021a00f41a5817504510d7e161836306be220415482c50166282c1cb89dd0e2a28c45b5898902e23164520865189c61e3a1afcc4d072e27744b1892111b615e41b1871505522ee43918cd10cf21da4621882d0afa16042b38a4116d63322161c3630e2a0aa4184861d119221cc43c887116022c643ef8bc915de2ee43918ced19c20b0c6548cd10cf219940c9835f068e1cc43528cde86bf3344154836319c21c543968d090ef632ec3d9853d193d09be1a386510e6107a6539830912be235c48e83630e2a0aa41af81e90f962be43ee8aef11160d1c1a48731177209bc0a5853d194e2b8a0f4ca7306be0c241b1895f123a0aa416280b3145e2dac4c38523147e07a44ed81cb141107a6184836305520b0c0f483630a460c2415482c5016e2dac38a873116221dcc5dc8887172a325a3b9c3090d7b0aa41b1850105890d7e18483630ee629641af8af910f61c0c30585b514c50d7e504839713b60c241b182a9058a02cc5178b6b130e05c462c8523147d029667780a50e2a33f45048d1f14162504464887115de1ccc1af872e839705c462c40a599de0d8c38a86bd014a072c399889311221dbc5808bb90e46199447c8309060e0bf4520898913ba038458b8c4b9a52293a47cc33b1a39072e1c8839703960bec184830714822774627898883970e641b187150552347c56f8c4d0396224c448876f16021f7c4648bb90e46258c66886790cca34a465d41cb9a3e0e641cb839b0e2a1cbc5c486a511f234940e548f98d4a0cec1af88f90b6a29921afc6ab0d4a31341548adf07320e5c1b187150c3a2324439887916021dc45dc872319a219e4371877f188600ce3d480331895029667786bd06c61c541af8309014a1ccc4488b010e4619cc3328a5b0b6e29b2052c35f0612258c49088db014a339451840a587320d7c18489631242236c1b18715055228c42718d2f1126224444a881d16021f7c5e48bb90e4633b469685650ac6199435587690f061e743dc85010aba0b2415481f1032607b411486eb069612a405285109a5f138c38a82a90e5e1aac6568d2d8e2a2ee46768d2b8aca158c62144618abe1584621435f86c61c541548d1f058a0d7c399889311221dbc58088c917721404518435f99ba0d7c2758d2508c2224c448876f160223245dc8d298aba28c2692c963129223242ae8cd688c31c5439786ab15b2064c62682a906c60b1456f8cc51a4a23245188c75016e1574621832f17721184693c8810fc6150a692c7150552348640a887286bf0e6462682a915be0d8c38a835f112622443b78b010fbe23245dc872312c628c42b285630cca32ea1afc399072e0e6c66e87150e5e2e241af86a50395337649087a78a4624120e5cad9032631344b18cdd1192072c4398d210f4d0d7e38a872f0d562e241cc839b15b2064c62682a906c60b1456f8cc51a4221cc4648a3118ea0d7c6378bb91a471f244454d2185520d8c1628b010fbe2ee46688c6e9a3f0cec3e58af915de21ec5c48d1d919229b42db88f899bb) (ReplayFast.packedGroup 6 0x32ee5638879151d32c66908702995f14bc41547af837e0c0c3d788c8864b0c941694cab8dca329e21e85e4994b0dbc1a94ca183a60eb417b4c9f8f92229264ec39d02261cc264bc4f91029323e26f845c9913185c0cd8b85970a1c0a637cc6f003d32064668c6f83ca209a636c00d001e00443ac886e98cf10645d34c5b8e8e21ba558c3fd07ee2ac262cc19d0b993136343868500cd107620d841d15310e1e1c3838900cd30d61f484369797211c2f34bb1833626aa5d2c35504a60d6a441c2a70bfa220c0df883b15ae2aac2f382e705c605341d14ae98dca2ba43814b6b82a616ca135c26b02fa089a5a5c35506b20a0429c4885808e22144074b1d862a2b6c17880ab076e03b256ac3b906a52ace1fd84e51a16172a1fcc3690cfe1c8a108c2ab1029079638486730bfa1a940f287310e5e054456a82110bca2d2c5598847172200a42458b151602217c2e687231a121b94373813104921e0c3bd84ad0f861a5c149803703da2fec0fa892084231a9438481e50e5e17f4339821109660fe442f885d17ca2c042e5872107c22c743fd8507083d2c7624587f509fe0ffa57cc31505e12b8e01c8ae287f31c2435281e50e5e12cc10880390e622b540a885fd0ce634243728697101a0fe42e5884111121c8456cc487008d0fe62598485008d079635285fd0e1219cc4498891112a2f945c88b01179217342e58b2b164a079439087231a121b9c124848b04ce04c43b242118d4a17f4384867307f21cbc449889517ca2f2410885ca87f31a9456c86a50bfa19cc1fc885b887a1b921fcc0390d4a17f4384867310be217442d8be516022bbc2e685cb16561c84391873104920fe40988ad515c72adc44c4ad98bfa342442f8be51146252256ac6a50bfa19cc1388269164a2ec43734ac986462d0247cc5a30da21cfa470c15901d52266259888b82a22a5a43dc2e504e20b9a41bc63d00921162411c5db0bba128a410c6170e051f4600a801700791f260b8810a8ee715f459b46e18eb6280a35ec6e100661dcc37180330d7a14ac3ad89fa8d7b14d435e8b4512ee0c2438a8ca10e06182c2918a05191e27fa3b9c6e1006614bc371c75b14151b864fe86bd8eb600ca328c6210e05187e2be872e8a7b13942a2453580661d3c1b0c75b141900ce6778003134a00cc38a83610e621a8c35289a30a6716f44d0436186c6224458087230ce619944cf85b7134508fe56482c483df05e411f8228806726543ac89a7006615e41cb8991134a07bc185896f18aa07ce4cd8523133107c6307899e83df15e41cb899106c60aa44cc81ef110e1f3c16280bb0a4625bc62a899a83df15e41cb899111de229c4988d2d0b02266c037cc550a5e25ba019c9a7132a0e5c4c889a50e2a00cc185896f133207bc4408aef00de1cbc35289a10a46323c4cd41ef91de24c4453896f072e264438a82a9177234b42ae86ab133a1cbc4498c77014b266c039c58718a901be0278997171e149c4cd4033932a0e5c4c888ef114e24c41b182a91332339416280b3017625bc0b88c590a46266a001ccef014a00cc0f481ef163a028c00182fb00de0d8c38a82a903ea01cc44388810fba2bbc1a487311622052c65784e50f3d01ce00182fd03ea0bec183806f0af21c541548bb919da158c2b28ab700e6160c2c084e3152e30d4654407383e21d6467889fe80df2c7405181f506c61c5403988910e6201bc0cd86130ce61c8c443819397ca1732039c3630e2a0aa458087df17721c8c676853d069219e40958cb880df1d6464087068007028c0f98b1d06c61c54154806f032607cc58e80030f9601ca001cbb90aca1c5467685630f061ee41b187230cca157415487dd15de19441a38ca9000608a2039c1f30d7a2ee2037c71500e601bc03a857d194d07ce58e80a306c61c5415481f306c2064e44388810f9e1f745778ad9189a0d1c1a48ca90e62064c0a586a304521ee40fa807686c31c5457189050a7907ce38a857d16222d3457141ef80661cb40f483630e2a0aa408881ef0dc2221c444888117ca1f3c5e48aef19c214cc0cd86130ce60d846848d0719c607cc6368ab7095a0fec40780468a671b84443888115de22245e481ef0dfe07d4051853505520d8c3e78ce1060e1cb41cc839b0e2a07cc2568cc50d2e203441086e30af614cc023861f1826338c0f68361156d14ce26785328dc70e6c1cc8791106e0aa438a8c770b091b861b187150e4619cc37041ef8e5a0e641b187150552238458e81f501461b84443888911021f3c5e487dd15de31d456c82c5189a064c05b86e303de19e43328c430afa32ea371c715095a331463c832e8dc30d8c38a87230a6b19943ac8a0306bf16dc503426f8eb228020f8c75912ed049e38a87e1112609ba088c75913f900ce1b18715055207a40198733112622443e78b010fbe33845dc872319da0d2433c812b01461dec0fa8111024e31743cf41278f9e064c16484fb0f3d044609580a30e2a0aa40f88cb8806707a4093871511022bbc39786a500660444339888717ca184c5d2412780660bec1cc83630e2a0aa45dc872319da19e4339866503ea2c7405181270ac211843c186ab0f721cbc56a8111112622445c887df19d608a41a581f18a821e7a093c71506c61c8c33980a3163a07d4332867919da2ee401983990736049c2b28d2b19ca1da43c1879d0f72)) (q (ReplayFast.packedGroup 6 0x12f403d48e1815e238258dc05d002a004c00b882692db017400a8013002e21ba4b4c05d1635259600a8c7292c30c7c151495b8d4e336a4abc397182d253e00c81a717f102d605a82c680f309a403c494b87720bc24a3c0e106260bd24a1cbf91a9a0064696493f956e222a49dc70f06c600b249bc32705a524be1b1872291cf06b419082ce913f188c3834817830a06ca39ac37b0e51152656e84568963210443c8702886b073c178409b8032032a04cc2a705cd025e35d887504e2179a04ac66916f617341ae818f059d02360c181b280fb19dc3bd407b87de10d203cc6ad0dd5017602e894a80bf15842af8ab680bb01744a18bd312d2017c4b68709125e026c04b809500f601e403e87590eb625944b08bbd17de14ac4a785b3177e251c5c7857901322e7c49d855d09ca02342a4881710362bbc443872f1a821a944ab85b512b5023638488e7011a01ec03c889f00fa0bec1918703126e21cc43882a716021fcc5778aab10561c943e585430e5e1cd41b584b08a93026c04b80950216042405985131746140a02ec94317a625a402f896d0e1224bc04d8097012a01ec03c807d0ac62e0c390888711021dbc57787e30eb21d6c4b28961177a2fbc295894f0b662efc4a38b8f0af202645cf893b0e6613942a4870312260e4408682fb127e2a8402e4b8397a625a44a186791705356e2b2872480bb025c04a805d0216042405580ca9ab30c7c383405f8e8a2594291809b012e253c02f85910b65355e356839d10e9302e18b8c0a9aab069c16a4bdd8d7621d2497cbdd0a5e24ba6a0cbd312d21c2402f807b00f201f43ad8bbf12c202643398d409aa7032416a4d51895612d43724d4f88ee15425dfc09b012e16cc2c38bbe9a9b0b4c0558bf89a970fc421a4d4987e210da103c2f9040e0bca6a3c12106b1351633485cc9a870c5c1794d3b8ce634ec2e54d418aba1c8269fc3ed081d2dbe3088b6e9a7b04842ab4d3b908222243904ca3855e328a39ac39d0d5a1cd269cc10b021202ac0794c3588b630d422e4d37874a34d409a8aa09a6b0c3c1684d3386f60d4a698c6630ca534be4e489f9179e27c2696c2f518de0bca695c01b019134a61678d2586ee0de40334d1f87761b3c39f426984d21a4a688c7210e4a19e41b3877a912f0ca4195804a8f8f1f1c44b4b6f8cc62dba278c4a10286019a277c4ef09e1342e26f862908561f342da8d0b07da103c3ec849f1a22347c68385930b66055428e4d1f8d8a34762c784c89a231b1c2fc82790de9342e2da862909be1f341f6884a8fd30d8c1b483a10fd21dea087c717021d341e49d80150026005c4364cfd8b7216ec4364cf18052009c2e84cef951a2b2c55c43878d4226fa006c00d070d33960068d108fa300343e84691801a1a42626c00d189932360068c8c98e700346394081801a020203fc00d00fd00f6006803c81070034041403f801a00fa5bbc00d16ed0106006804097eb00345fa468f801a1a3a2b9c00d0ae52fe60068bf88ae300342b84acd801a2b32033c00d00cd1a26006868891070bf44414ce18a4e20e266fc7130af61cba636c137024515d618082a70aea1c0a445c4ab111507260be81c880430c5c1d28c0a80230c5c17b400f81d20bca006c011001e00346368020999f15ec5c44ccd8afe1cca657c0e905f123062c08b369173079400f48a58d5e24ca015c7130af61cca010c86911820084015852f0a46229443e8b8f1171327e378873e991f0c64640c0e1164531be14281de907b179c1a9883d108d303e18c817107b92f2e387872296c70ab440a416b82d616ca472c6a10dcd237615984e91029008601088b891b30dec16a48d18e162052466c55d0e1a1c9245ec3bb06a522d63d181a0916312cc2f248ad85120f22450c23507760d6a3e4c6a312650b363178706813f1ccc5888b3e804300843ac88dc806318b4637402f837e2f2a016cb290e450086010802d0022003c006802f006222b41b7809f059903de3518c0e806322c43a588e50022003c00680310fe203dc3e488cc8d6b1ad434b489d895a011a3e4c8d106021f243818879158e0044007800d037e2df42db88568f93182c46840f78f9203da415c39f05ca053c39947c98f9220aa08ac0a1022920ae3848301152a1d6c46c47c98602066c15386170e0621cc58c8ccd058d00c63a588e501ee22c401888bd0022003c00687c90a6220aa42cc27f04751f2e1b48858864b0e7c06882e480630044007800d064a007c3e4882b006218c431e8c8080630c04018802b0022003c006802f08ba1164265852910fa10ac41381e50d4a180c4668b6315d11f2619687c8864b1904018802b191d008601080f78022003c006875310d5008645a874b1162008445680f7064a237207bc8b10e96008407b88ac828f158c39040f7805a0044007800d005e0b4c04fc323195e2302010c8e50e2a0e5c15788a1113a00841b18c9f013e0b143e587cf15de2aac3ee888710ea244c58882e502260d246638bb90e46053c34b848f02561dea04fc3630e2a0e5c15788a1113a33345dc8775110e22045ca8aef0fba0b944898b110692027c07b81470a1230f2666c011001e00342808876961f2c3c65c47c9805a00ac3e44c9f805a00ac17d82ff193d33261e682d4998b0f8c23447e78ed21f9c1b648d18b6a2342660c52310ed0c96016802f0649) (ReplayFast.packedGroup 6 0x138c4f343d387a6021c3ec8019003a103c03181230b121552724c5cf123626fc0cd89a29c8f30743814e4594da296c48d8a789c7b1c243888a6e9c4f29b452d8a6514f22294597891a87a716ec2c4801d07a61f643788e269c5339043984ad194fa29ec4d58a5f15a230644e3432986520b3a441c96b125226ac52f8a69138e220c4f043d38b760f4c714801d081e1f642068499089218b42c48e3c9c871c4430f4e418e121c2c5384e3f948628cc292898a87a716ec1e94e3d8b8a1b542644e31934a29645398c1913810f4e2c48e29003a103c24c8e310b660f4c3ae4e3b8b12154271cc2cf05aa0c9c0644e3794ea29f453c8a6f1a1e297271aca29146a28b45178d0f146138ce5208a39147e2ae451e4e318aa211b46e187289c5316ec7144e2f936e270c29389b29c5b27f4715c52f12ed38a62cf801d0e721f64713c40f081a126422484c89c4b0bec18082f51a0d388e1228cb89c43121c65c48b99172209270fc15f02b20d6a70ec159015e03ca70dca670aba292270cc5ff15d7179c57587029c2f148c2c38a449c2b0e4c1ca8a969c27212442344c38b6a146c28c84c31a9538460de86b30bcd37de00a8df69c1f0a7c315821a9c1b019c1c08dde9c17068c6bb4e0993a2148c4e74e07856e1e3a702c1a905ad380e06f8d649bc710ac6f14e0181b20ce2129c15d06b61e1c129823a9b3707746cd4dff86c6309a6fec1d305f137ee14c821281c70f0407182f89b370be46cd8de492f314bc2958978995f0f046574df9874a0d526fbc013002e21926fac0e70a3d37ce1b387649be30ebc4b4830f075a359417a45f78b4a03a42fb851e9bdf005c009801510f937b630e89a0990f156c6434deb8d9a1cfa6f4c3111ab9379e6f381410191379e06480630276379a09ec38d00c604f40a18de789c216ca6f2c5c10b7e00f26f1c6310bf11b4e36886d31ac9208e16982d11152208c1c04de197921bb2606cc0d0a3d1b0e1dc873e8d6f1b0c14d86f48d6b1adc35a4ddf818e0b426eec1d705e90806381852305f614ac51c8a170402267c18189d514062a7e4a380e1189e2a7c6edcb5d12d1080617d8a0300922d940b880df10ce031c1008299053a359403384270b1e135c22b849d0b6508060248b6501b605c443380c71bb62e3c4ea80cd0e56084c0db820107ba0dbc6be89ec9bb706a40d18067104a136c211840308ad08060248b6501be2e3c4b48285084e135c1e5845b04022b226ecc07313010e061c1838100cd375e0db81bf128e27526eac49f00cd374e2a98551023611c40334dd18c86373e18e87069b9b25dc18289ca9b971c6438b89ea9b931874574461f8d5e2f6c5be44618eb627fa1a1c893112221243cf83430ca9017e38d887310e22c045778ca900be1184355861e88c30e6c5e9871b08c21a5c688405f90e22bbc654887316022f4c38d8733162215fc34b8a9700be34426e3c8730e0537161b9837100cd370e1bf837d00cd370623187ba9b7f266c30b8a389b7b0e941784dbb845e0d4a6dcc2fb05a63072360c6c10d86004a278c4f1133e182c52a44f18bfe185c4d0405d80ba13c244bc05d112d34a602e8d28801b01740064ce580ba33923e8c05d0fa11a4602e8690989b01746264c8d80ba323200ac05d0029004e02e8012802f017400b4c0d80ba3032347c05d0d1d15ce02e85728ae301742b84acd80ba2b32025c05d0095013602e804c80cf0174033468980ba1a226dbc24d0fcd36d627384e915352abe30581bf155e1c0a6d9c6290d8a10a42fc4db180ba25940098017002a01042fc4daf8bfe172a6d6cd21151d36ae12d81b49b530c6c6274da78b7216ec4344cb580ba005c65a4da58a462912692c05d1a4932de02e8017196d2cc659886e49b4713046d0c55915ce154409c8d6681d702ac075478782c61e1a6cfcd9d14fa1c345294d9d8e121c4c5284b858c1e2e1211cc65f0b8a0a0411c460d837e18342f44d9b81ce0be26ccc6d30e7d359e0ac8d669b2f14ac4d94d9582c636426c9c55d17d136460ad85529b1b36344b84d8f884e14526c6c52f1369362e35789be9b1326cc29589b49b0f1d6c4d84d85860a26b20cfc1bf0386067a6c1c74b1361052e29189b6822b151c2a1814b0229360602484569aff22442684d7d872e0abc1754d7b81ae01fa5d6c709175a2fa26bcc1e513812d9e0e98b669aef074410c4d758e162eb45f54d738eb226c26b8c9af055e26b26b7c49508f135b66568720918b23144c84d6b8ab2154409c81229ad327cc33989ec9acf02bc09148a3938226d44de88a31365359602e80130fa10e1e4e083871379358e06d80cb0215358611983529abf037c28c4d5d83a60bc26a0c2890db133b602e8015002e004c4354cc7886e330e22c845b0932103a650c0490439324e1438964991303a428c496580ba259229ac2bb0a69220e33988828d7b0aec35e400383c6000a639c66d18b11b5e02e813500cd1b5636a80890dad221604988848fd30dac3f446bd83c61af23d7c60b0f5d107601c841c80670aec0194c578e1e331a623c711188d314601b8c5095771c5455d4c1986123222603c8cf18ad301619d8c1897df1c546024bd38e1e33b2497c70f125d2efe3008cc2977b1814633488b8126222a3b9c7130ee5226601c889892271c544894ba38e2a301a5cfc31719412e0e13f8c9280f7)))) (q (q (q (ReplayFast.packedGroup 6 0x3bde0a0814305a93bd618882d29de72f144f84e5b9cb62702778ca6f1442290c5338bbd14e93bbe4f38a35006626d2776c52f0a4625f2775c36313613b866108a0a9ccb021c0ad883f0ab1398e3ac8a0c910728b42918a3c8e7b28cc521852314f108b62ea822c87a7349416a43c5910629da1a8ca450a522632116c22d078a0f4c3ec8e631a7a154473283510e7a131c00b840d01063bac2c38ee09dd718fc31686dc86a3197c1a885569d37224443a422d8baa08b2208c51d1dc108b611683c48473296c53d8a791d362992116c7d91cc608b42088551098e34fc032823888231f642088556845b0a2411682389dd339ac773cb9311493b9655f8ea50aa13b8e00984bf1a793386670887c9dc321a476fc8770a4621f2741c9f514da29e45398e8313853b7653d8ea10e053b6e45289ef05520d8c093892e9db329bc4ef8a67179e26a276bcc27145d3b564fc8a7d138e3ae44974d2f93de34bc4c94ed38b12005c0098cc1998237ba35fcd050d7d3b467608a34993332644e34e758a3239d428a4ecf93ea29ec01989c29bff21cc4388b0115de1cc44fc8a7114ee37fc4e34ecd87020b521e2c5d507893b2e61087029d9327d44e182a906913b1e4fb8a7d00662712762c9e9006626da761ca331a2f345c5214ec1944614845224ebf9b4a28d275ecd4d05e93aee53d8a6d143e290453288a508322e4c5c04eb994e2199453b4eb793d214a44ba4eb5940e27fc4fd8a05177a2822759c8711d632bbc7574ae195c222ca757ca071d5b22945024eab8a5e29ea754c08907853a9e2c585509d4b20fc1f580829d472914511852714f5362e6c589bc9d43278418089c69d170c3c4544e7581ce10b40204e67940e38d63578a049a0f02bc0764cb78d5e299a48bc9f113da27d467789f28e770c9c16843c5878a1d343ec85510e7615e473383d307e6245c71a85510e7615e473185870b123a2c66449178e9e0f1673383c507a6245c73887d91cc632dc2c48016996f103431685c68063103443588650062209248bc9170fb2398c1c883f31cea32dc7508550996f0fcc2fd8e710af2162400b8013196a341c20688d50c820c0c65b4e758fb2398c1d28e749d4315e42c48df71d17005c0098cb510ae2094687801e9ceb39c42c4896c9ce31f642a84aa38a4637ba48bc7d91cc63a341f985fb07722a8c683801700263594676840d10ee215c4128ae70cd237bc48b883b15ae148c65a863f0c5a190c00f8cb7163639ae0df8ab49ccf0f143ec83d30aae0484732c3ed0101398651e8525130939165418a0a9c6727f4682c52318db14ac50948d59c7a399474a873311261dbc3818e44878b0f143ec8e6311aa38ec20848d58fb2155a208c0170026235420743c58fb2155c1e28085082234143168b8d18da1ca2682c7d9078a154439d88230af20e441f985fb0e9e38d42c38cc90e66224c5f28e330a46296c5368d0514e533265228ab98a4629ea411c8230e2a1c444f8482393f21c6453843d194be29c453b8ab914f50f1604287d907a6155c20885510af20e441f985fb078a1cec73583ad07a218b43218e7487a3389c042841108a615e413d828507220fcc2fd858707a2208c3238e67031e084a411c085082218c41f98e3711fe389c4114ad1815a3982411c3ad1d261f641c883f30bf616fc69f808100ca02b40d98ad11992208a568cad10e66224c5f2876f0b96391c52d4e6b8fb2155c2a8873b010a10442bc839107e617ec3ae862d0c8639c4713873311262f947454e2797aa27dc38c8a6e878b02142088453050a0fcc314863f0eb617ec1c8873b1c4e39ac2bc83c5141e1ccc2c385ad11261dbc38182fb05ea02bc0768e6102153a2e7458e9f94ba29bc6828a749d3b23fc3914e9b83ca29ca74cca330a46290a74bca1b0a5628b274ac91f14f91046206841100362352749c45109321042748c20114513a3e031806507193a3622483e908193a2e47f8a0f0e663a264498be50b96280a743c8930ede391a738ca0f075a39c2742c1711a713a0e332892e9d03288c73fc527148939a647f8e7f14b90f4e2dd83d299670eec1de801487a732cc1e9801d07220fcc2fd87d9081a17142a88163002a0eec1da85c11cd2190c31f8e790af239d671e8e711cea1ccc4498be50b9623fc73fca6f0cc629d2734c163002a0ed41dd83a71cf239a273ec525131139ee6e687029cf31ca41a685569cd317142bc83910bf638f47138e690c8238d4507873311262f9429185871c6539a62fd83910b8a389c71e85791cd2063c2ab834d141e1ccc449876f1c8e1c0c73bc2fb059d39d64cf8a5514ae27544528e7397262f3a738c9ab14fa29a45388a7713c2247c0df883b15ae2ad271ece411c7932ce00e80190baa103c3ec806319661542737c90b0e2a27da736c52f12e939ae4858e3d9c7a29f2733ce271cce15e42e7883b15de1ccc70bce171469389e7138a7a9cd315e42fd85871cce173c41d8aef0e66283a733ca291472297c2918e269ccb20ec4208aef10f21ccc3818a7a9cc7058c0ad85549cc304d40914e5f95de22925bfca4514d22dfc5114e5d94ba397453a4b3d85522cf272ecab914dd396e4de89b7137e2ef44d943d38b760f4a72cc74b1caf27f45058e558a4627fa09dc107021204ec0654e53945e138c51f4e518d421eba727c3811c9b0c3c1674e4b93d2) (ReplayFast.packedGroup 6 0x3e142e281a31cd238f436a84c9117208cc0e683530516354c2a8835d051a3c9c2bc8f111c6e304c5044f1d823e3c727c8ca2b1f1f148c51d4f8d94523e2e2918a38976f2edc6134f89958e2f3a6a9c36f1592354a7c3ca791eeb28cc752c52b14412a1e54389dc87a7124c3ec8d250bba0d4c1aa83d302421b5c118822f1d49048e091874d1ee93e16040808300fe22e27c1c1e513d93e060ee82f09ef317c46964f7582461d647bc81230baa1034321863f1eea3dea7bcc1230baa1034321840f00ca1f6442587591d1e3de40c381b29eff2edc5e24f7d8d4a17aa7bdcf63141d3de679782d49eef0c54169818711513dd63a281229ee70b54167832b01913dc648587249edf161c28a4f579eae279a7b6ceeb13c53dae3a58a0a9ed31d2c67f4f678e423c345034f658ea6282a7b1cf5513c53d864388aef1ebf2fbc4f14f5d93ca149c4f44f5b8e2a3d66641872e9eaf148c4f44f55806626c25c1ced917263c8a5bfc9f514da269c53289dd0d5e2f3c5c984d0906727c44d18b8313b11fb64fc8a691356278464882af037e2dfc3c647818d5e2e045be872f007209c425981510f0220cc3f6858507422d0c4cb86bd1365338600a801319c13d4e4b28d6505ed3d4618986c09e9f161c2a84ed78cca1b9a73ecef11a0a3b5a55dcabb1cfa27c2728ca7714f629c453489ab1ca227827a6ca7b1e9728d42958a229e9327c45be89ee99ff33fc4ff4f4793e600cc4e04e238cca309c5e286a30dce1b9409884871c453cfe4f88033137d3c96057803c9e3b16342aa4b7f958e2dfa78cc159162d3bb64fa8f251d7532466488a349d6f3d0c3974e7d971227ca71dc36309a226b25c1c2af06062e0a008c03d007e0042641cc831411380618882ce984700dc2f54c0588ea38ea5b5c3470292045a123c6eb048e1b92360cc051dda308c512422986960d24136822888a31c3c700440b883217aa091c5d502450d4615789dc8247212c0918cd519d211442c68b6b0aa5034e069841c847f08fc381412382463c64205884b0d8208b42fd840f081a1f642de806308a615442ab8f2f0c8e359c2bc85890b0e1d4c3e885ad02060d44602ca411cfa28c21a8c35110e239ea1a8caef1d6e30141a845f1815600f2091c40b109608b47388589107e155c797840f0be2018c5c681228be3103c206806300ca114c31881231ace006439485f10ea616b41c58103066e22a26dcc9d513b2277468789da91ab0c84169440b909623542c6840b0aa611445b548d58d823c64425822d0bf63c742c4858711aa191432382391172114c2bc83f3081e1f6403185571e5e359c5978f3f0e06385c17d81071dda28a46dc8a3291ab16f446a497386020c2c4b94f4593da13444ea4f3f90e621c479f8b1515de2eec7a1cf410d4a276c48989f29e8327bc48989d69e7f21cc4388b1515de2eec737872e9173004c6768b1b002a22e46fb4f3d93b6270418082c49e77004c6768b1b002a209400f86731b5d3ce64f98bb91381341e339892e8fa31f44597c1d305e20be418d8d0692471cfc597855091ab235442589229e6f149c5114f3593aa07944ed4f33940a3cc65018a0d1e5b07945044923881e10343ec80630c6215442ab8b8d124536e651781e514552356360822d1e322352597c4c1107d235632383f30bf6212c20787d900c601942a885571e5e15e44918d67003217c40d98f27165e36e446a4ee18b120052360c74f0d8138061b1834a8d831d6c3604b83872e2aba360c84b0d8219042064b3b85f20bc4700803c8d831b043ec8cd4918b06fc70c46c196762e0c3a486c108922834485840f0fb2018c2a885570af204346b385c50a363cb47938bf3164e224c4488ee10f3e231472546c1967608b43604cbd959632f2797c551196e155a5c1c5bd0c951b0620787d900c601942a8855702ba248c6b386c10cbe2e0c17c4f2d881e1f640328e8f0aae06cc6b8cad105a92fce5f98d709e570bcc178803d03b2359259dc74f16753ca61cb89ce9e4f385c53d4cb782ba2b422f8c5f105f12cee3a485fb1e3a1034314864107e62f7c2bc8823196e296c5368a7914ca246c3578b3a996f0fcc425858d0b122f7c41f840f0aae0194031857912462b4400c81b30eb63a3c65b82fb05ae308265bc8230e06281c501887310e22c54577891b196e1cba5efc75b141d2cbe4fa8a5b14da29e44ee866912262cbc2e548d591aa1c0c78f8873162a2f7a3e8c0130fa2259417c4f25872e277278fc9f7072e277a5efcbdf072e3c7a74aca5f14e229f474a8a9317d53c8e4fb8a6714de277c790c6af09a13c7e78f89ec97bf2f7c4ea4f1f923627c25efcbdf0b953c764258e70918b1f7c58c88c51dd62e8a205cce9081612742a84f1b8336271278cc84b1e2f1f647534f1594062fac5034f119e221a943518a609e27298c50e8b43147d3c4653186af14d513262c484c89e1f18cc31f840a9e1b19945044f0b93aa0c044dd422d87da08b25ddca5f14ee2eec53e4e658c6e190420547f78792058c73246cd8b3e1b343fb4f098b361452116c22d0baa212a774ca7b14da269c5328a731dd22772783c9d90cca276a762ceef1d9e148c7628a449e0b27d45dc89c29e070c0c5574f018ada019a77cca2d1df228d277fcbb913822f144df4efd85aa0b3c18980c89df722045778ed11d2e341477cc8a51455)) (q (ReplayFast.packedGroup 6 0x29e45678a6c9ba72bc472382fb05e11fc63f88da69aa7048455f8ba519d11fc62dd85b918da007c413803f0fe20be43d78cfc9a3f3c4471e8d1f1aa6282a6ddc7b5113135865808c269aa70e441d28ee887b30f642d94d1f872232f439883a51d0d152e2db854a9a370c8c7064cb5802632d2674c5691e012f6e3ad89768a972f6c31a854b0b0e3a8a5edc54b0af238f431a85fb19d21afc5ed4d0f8eb628125edca65143e29b452086af17b62d0a674c5870a952ae66fa8ab899ab1a5c3de829488e711cc00b4cbd9d663b2a62dc559092a34943c0c35506b20a0411d454b8eb6152a2eec7811149152e2a58abf0bba18d47198da6967316e42dd886e957331b428f45dd8a9618d47a7807b0a29152e3ad86351f0e17ec31b86350ad215b40338b390bba152a3abcab91469177669281af1a520bec2dc85bb0bba0e4475d870310e22bbc77c8523148a28ec51e86af1c5117761aa81211dbe282a2a5c757140e3a8c2a58e350bba281259cc6350ad215b40338c5b1a4a06bc16a85b90b7617c428f807b1672010262dc5fb0c6e18d42b4856d00ce156c28a841300f632f44498a0719aa0e4462d4cd599aa38f42098cbd110e2b0c3924cd58ab20484117822b008210b45bb4cbd97221dbc7658c3914f531b62dc85bb0079316e7568a0e987329945c08a6c96ef005c08f85588bab3ccc5074031806212742ea8d3e95972d145074923933628ec5cd89d0923f28f4474c521145921b66928f7290d3221c412cb911d691f464cc81bf139d1d5e520874798da2892145c28b140d1cde020803d0a391bc650e86dd8a5628ba31fca190a5628aa018c3ed006118ce26386da8c4f28bc51f8525130d167e7348e888a9f1994503454b958e21e47658a0a89630c0c4e744539cce1cba152ca0b1c8a3a5c740828b8e2238d4578422d940e2e24504420f939604ee18189948247224c5c88b4280630a2c09d874d024600c41078c6b0aae046c09d82a5045a175420780650e8e0e3a116c13b0062083c1ae8e250af20fcc2fd822d0baa38f448f8f110e5e224c4488be516023a7474f422d841e048c152813b006231ac2ab811b1e1e01943ab838e8063083c09d8123045a1ca40188ee51b763c72018cc6b1a7a3354018859f18b6358400a40318962114c6358d3d0baa00c2258cc6b19aa3b8431386330b8d083e09d874d041e04ec3a281230b8a17542588d3d0b7a3e12258c5d50fb1083e107813b024618cc31f8ce90de1083e091822d0e52083c6e9823106a5083e09d8745041e08b40918c39027617542588d3d006112c62a7835489271d644b6420f827618cc31f840c827704ec2588123045a083c2e284930a961e1c69e85570102020c1a7865f0e6e1b72249c1230276152c3e88e6509261bc62ab834f0de2197a3e8c54b045a048c09d820f0b8a175415285fb06ba1e1c69e8869106a00fc01e87f1104a0be40cd857510d91e1e2a788e88a9704ec091822d1872083c09d8123045a0d4c1aa8787046a04844348b771da5083e09d84b102460a9411683f30aa2154c6e98d0f092611d411885d51a36083c7328353157e0dc42a585c51f09152e08f8d1f1e12005465a8b1b0fa2007c5418f3b15962a3a107c5d5054a04ec0918dd3046212c411683f30bf60d4c55f83710b8a21a441a8825104e1fc4765819b197904ee107874f0275083e091828b18d6335478d822d1dc204ec1078e6500ca0a94091828b18d6155c08d854a923f297c5388e5714f9083e2ea82a5024604ec78d822d0bf6083c229c18d06a5083e1f9835d0eb6280c1078a6d1cae29e2145c5d51ce1083e7658873162a280c7248d530b9d04ee25885d51246048c78d822d0bf637bc6358cd5123e1ca4091822d054a12c42ea8f1b124637bc63585570c8a33541a784530daa191c00c85890b0e00543e881cd1c3a0a2c107813b0d81247e2bc83f31c7a38dc48f8e9d06ba3b861a982331dc1247e443888117ca2bbc48f8f979e221cba6f7cdef1e39248e116858b12453e5651a8f938a5e263278ec5510aa6124c08d80669e3712c409182a5045a17ec772857918d634f44348835104e215c17b858b10ca3c5e3578ef78e222bc217bc03d007e0bec18082f710d9343e0918dd306fa1ca2315c7d91a7912c62de85d50246343c3148ce90bf60a943158d3d0b820fcc4348835104a1fc40cd83090962173a753cb890d460dd26f7c22f06a60df41b8875c9a1f175409182a507e61f6469e8cd50aa215e46f785c110d2209400f88571a1e21926f7c59f0b8221a441a803f007a02046f78824959f1c2c3328acf184d3896311862d081937be00f88571c4a33ba6a9cf1b135117765a189fa8a971d6c1c7444990921952208c23706b510265018669140d0f4e2938dee854b048c11682a5093a212c2048d250bba112431c835306aa0b541678ef70242152c36b80c901fa08bc20842a5824608b41e985fb0baa103c2068e931d1a01946a9863f0c8618b469e87350e8a3c747c285c51c7a1b5426488b904660d4c1ae836f141e0a947888a05051606dc2f38a0d108e2c0474e4d538baa10346a9840f00ca048c39a822d07a634f42de8f171d4e0dbc1a985c1010208ea753c6290eb9395e48d8a9316f5354e091822d07a6354c3ad8f4f1cad354e091822d07a63c742ea840f00c61cd47468e931a7a0fcc2fd86471d4e) (ReplayFast.packedGroup 6 0x10c31a8a230c6e2b3c18985311319010e5348a71144626ac53e8a7b1252238c4b58ea313c214141578303037e2abc3818395072621cc43c887111a21dc45638aab0bce183417386b1082a029c70a80770f160cbc3e18797044a06040c880d5052a010a093c0a5054a18d431b85fb024e29e45108b83159e0c4c298898a824f029415286350c6e17ec0938835161d2dfe1b28367067e31c46214b0f959e0c3c50548358c6e17ec41a88598e060bec56748359c4e18d431b85fb10f221c45638aef106a26844d189970d5e2e043978b43082615e455c899a906b17ec31a8637106a2164567c5b90b76175c7bc82d290b30c3c50248359c4e20d44388aef10f22b1c439885914362b3c2938a3c959f16e42dd885701ce130a42cc5370d5e2e045be88a51c221cbc01c841309660e6c2bc8ab910b22d0c285841b1176251446882b718a121661cd894d167d20d64388aef10f22b1c4f289ef13e21abc5c08b430e5e104c4f485791571049e5bf81270e0620ce2ee8303159d17764e685358a56273a1a6c99306062722093ce270a6e21cc43c88710ede2c045638aef1a5e17744198a6113ae0abc1cb834d024e1d8a1a6ca6110e22bbc4eb84d1122a256415785dd06062aac41586b510e61f7c580839718ae233c1b385350ef60d342b18a2a906720cc5e786af1702229447b8939139a2d0c3978e110d7b105c1cd8b3e8bb3176401845dd9342268c79089908a6b256448a88cf14c2275c33782af1056134435a877a814b17ec15286370c6a14dc052896b11c629ec4fc8a7d14e226ac4e382a906c60c2411f870310e62c0458c88d1177224bc63184fb19a2123c65c40a59c4e14dc052896714ce29e453789a9138a2e0c18482d90bba1c0a052c5351c4e02945328a6d134e270c4fa86bd06c63aec45285871122154c3ef810d1d91029671385370f420b640528935137e26f44d9898f0bba1c0c186852712e201cc4db45dd90f221c45638aef0bb902963d088350e060c24185899712de149c05248358f420b64713853710e621e4438876f16022c643ef8ac715de21645dc892f091e20d458789310bba268a587c36305521af46318309114a21d43998b1115be33444ae8919161d216643c8ac713ca27bc4c989f106121abc5c08af11686104c2bc851513d11e86723887310f221c43b78b01158e2bbc69787a1137e26f44d68bcf131d1e863d088359342216453047a190661abc76d84d10d7a264229ac55b0a6a29ec4fc8a7d1356271c5dc830917b114d63d089f70a6a27123d0c55b0f4229945368f05134e270c4fa88810d7a397a3d0c7a105b2156c29b88350e0636241848acf932e14ac4cc483590e621e4438876f16022b1c5778f71106a268453089bd13de216635e8eda906b389c41a89350bba26fa41ac363127a17744f847a18ab61e844fc8a7d138e335c76e47a197061e847238a6514da270c4ee89f50d5e1fc61b187748f4321cc43c887116022b1c5778f711a5e38ec1b18d8a8a9737146fc447d9eb21c24506437f9e221cc2152c5d305490df62bc8a7314f629b45c48893172238921a6c87310f22c0456387211db10a962db82a5069a18f47a6434d8b760a942dc886502422b3c23e856b0e6a1ca455f875306fa16242c68e510a96216217bc52314690a9623e8f650fe218f42dc847d0bf615ac39a87290ea60dfc1be806705ee0d3473c8d950aa611b42bc858719c20ed415242f78c7a17ec17b8abf0af2161c1528def040d0bde2dd85b9106a0bdc3d0857907a51fc6567847d0bf63c442b587350e521d4c3f8857905151fc655f8553069a1fc2614c56b0e512b3e3a7847c90b30d6c42c8b3a8517308414547a190ae3c5c413454b876a37da23ec5b708fa3c9c23e833b0a9638f453d8a7d159e271c2fd85b90b76175c3d0886510e6316c381806505f634a2567ca7114d229dc3508eb911c625ac2fd88db160221245e28c270f9624ac32a813109021e0c3dc87c304d62ad45638b9110f2217c38186e70612099414948db8bf6211c42e88730bca1b94381843d0612288c31e89aa8f4329c475c8a77160221245e28d1f125511f671e854b0bf614dc7888acf0f4215e47cb8893112222545c88849179233f446d892114ca29cc53c8a6d1b4e30e430f8665013a194c32a86e5094e11f41f2846902fa30a267ece3d0af23e5c4488b0111261dbc5c885d70b7616e478885fb15e20bec5a082d3059e17c41ae8cfd0c7a3a5c2618e7c99fb16e42dd85f105f634b409d8e7b018633f23d0cf111c6a1e825a7cb4f0e6138d62eb85bb0b7238d417d8b411a52019462d886e9c6b3c442fd87031c6a21c431e8aef07a61cc41c88d529c6b1c0c4388aef0e620e446a987f09bdf03643604c5b8242316c55f4acf9c7a152c567863d1bde3c4471e8e350f4329cc53c8a6d1b4e354c55f83910ab61e843984e359e2238f41e981211aa62afc2ac83910ab601ec398889311222e4458085151de234140778f6687a716ec2dc8c6d0106010403f80811072147c1e94e3382e216ca714c07312ed37be2bc8f9711262e446f78e2594ca287c5398a6d177a161c5204def8b0e33fc68280ee9ba7154c2a8811b08de019a32cc665178a196468fc55b08be1542567c54b1e2238f42fd8d1f0b761fc40908d5306b62e941aa8579043e08ec1ae8f9704fe224c3b78dd314e6))) (q (q (ReplayFast.packedGroup 6 0x281476c8e49012e3514396866916fa2e045f58b7b07c2122c124817710c61954259876b044d0d0e44883431ac1130e073842300810e264978e5a854b25e44bd85311421090e18789a91d320c3454f898a827737c4179409d8a5627ea021c0430ea6283c2db80430ea6282c09d82a500860e24121809d062206b41698e01001a15bc2dc85bb1e5e17c4236820715ee36544b44243861e0e1416785db035e15c4394409d82760e2404e88930ede17ec42c409d8ba60a9404e882306fe281c229864d071204ec78880430bb230a4006856f09b6128c22f8a050bf621640a885790a6e21cc43c8849158e194c32d886b17022df4121826d02fa12cc44e850b102a0d1449e8dbb044d0e26021875307120a9431e89fb18c614ac6174389813a0a9402187531ec504ee0218f65013a0a9402185fb0c1a04ec0d6838906422cb21c4c1ad0b7616e47888f5f11261dbc73d8937018621ba09dc60d013a0a9402185fb02761a442ed83890ea63c447af88930ede1c0c73d82fb098504ee788856b0e520e147b089cb02761c0a35ec9f309a2276a306c043013a0a9478885fb0ea6391428bcbd11ebd0e4e2c6855281a7215444a409d8e9e010e04e80430c7a288c53d8e7f054a335c021c0d3013a0a940218a7b0b6e0e4a1cac4fb10290e4e4d58a7d13f21c3c53b8a690bf629c475c83930d42283c18783951602309c5e2835d0ab6145c16843958d42211c1ca85e68a2f1c3c424865308be3cba1cac85d10e63b5c0f588c881a7010c04e82a514f6034c2db863d144617ec5078a7d13f21c3c53b8a6914e23ae43508393035a0c8428b865308be1834443888917222f241ca460d984e2f141ae855b1e5e0b5a28bc6a110a621245c8885d072b216c5d3439394e229dc3508a7d1d72271c76a8b0111b5034e152809d13f2278415785fb008629ec53e870f14ee29a449488e312d626ac1818703155e21cc1ca839316022f4c06986a70d2e344451a837d8aca158c3bd40d394d206fc18189f9055e17ec381887115560b9c43c8ac7155e0e4c1ca88e312d630b42f5841306fa034c522437d819a0cfe2c38516813b16dc19f809d14ca010c53986a514f20a9473785fb0a6e29b4306863d143e0df435e81ad06220b3c1ae8bb7177a21ac52046bd943e29b45328a730d4a27d44b189211d06221c4408b9115de30e45de8f970e6232a435e460d8086027419f82a513ea00cc58789c289eb2c044248b7f184d0cfe04e804314e60a942fd833f0c7a16dc4fa8a650d4a2774268889110922c0453c8e6f14da3bb4332865308be307c7a7433f813a2774532804314e61a942fd82a513ea13444498b911736269a04ec2a5013a18f4670409d867e183404e82a5008617ec32684f510b12a1e06c803c913b25344848b3e913733d451f44f59cde16dc4388aef10f22b1c43985fb1e220dfc7cb8399073615e427a88df12ce299c4d48a6f10d633ac5c08a430a16107415b881489eb21c45778f970af20e6c1cc8f1110f22b1c5e484390bf613d4684889b0cca29844358a86913721cc5808bd310f22f24684887115de1d8c5f486e51aa20d9c243889d101a203c34b889b156d2a1e4398b0117a60e6c1cc887115de19e4332891911a628f44608697188634442b28a2c90d72b7455c44f594120c3c567433f854a0cfc31e89e50a4e318c4f4433f854a27dc04e860d1cde010c2fd899310b227bc4f986a50bf614dc439887910e22c044248ac715de1cc439785b713de1a9449e8f4913e206f43328b81178a194c44c84f307ca12044028468813b0a9473780430bf6027431e85b7067d130e06382d6867f14dc7888b83067e130c381886b11222c04543876317d22e8c4ec89cf09ea0d0a5d1c2af0606268c4cc84f511a12a1e7838303134a19944d1486b9e223e5c1bf84d107320e6c4ec88f71272276c4eb8f07139e13cc2eec523167d13ce6a884b310be2e445c044c39e2221cc43c8871160221245e48aef1f2e0dfc26889d911ee22bc49c89db1e0e309c6a88b7e867f27bc4f989930f5e272204ec60d054a010c2fd864d035a16dc73785371e22049c19f85b90b76130c46f892514ce288479189df10d6149c44982af013a2e443cf8c2d0bca14ac20a800b09e5130e2dd85b91e2214dc78382af072e134444988910ede2c043ef870318ae0bec16982cf0be20d74261877517463414247812b129222fc65c433f9cde049c788833f14ce29bc5108a751e46277c5da8893172210f45c0433f8a6e39bc0938f11067e2a1c1cb84d1112a3a5c77d8d05179228bc4a488bf1c450cfe0938f11067e1c0c17d85dd09a2224458087630cb30d74167433f9e2221cc4388b0110922bbc2c3876306fe134419f89d90cb2276a306c5b70c19049e09389e499c3318c35f460d854a010c306863d0d7e0a94021860d19af18f4631c58717b3145428c807b116715442ac856d1acd20d62ad8f4e8fd31c0c3d0c7970a561ac23cbc9b306022732358c9b50602273a306ce6f0bf63b1c3d082d90c1a00cc7778ec500e614bc4b8460d9e7e3d1c3328f11116624f44f78993135e0c245478ae915e221cc43c8dff16022b1c0a88c27178a384424387e8808716dc021429580fe21bc040830f1ea506461b182a9068d0606184830d12e1049e29589e6814b06f46734043814a0a9431a86370dbe17ec0938a7b13f2) (ReplayFast.packedGroup 6 0x90e0b8804900e6042c08489df0156037c18089c51572224c44a8be517222f24174887f164a104c0db82429573134428a89f7084e108c02088a71aca25e60e68dfa84870c840b880490216115c06384cb09b61bac033828d0ff9025638481e51236002402182390c8a191c2fd886b04862ae4381889b0a5e0bec4c38171009201cc08489db01b60c044e08979012a1cba55cc70910e22bbc3978f970e660e4455c8af70b860c5c47a8f4295732ae44354af78b0e170c47a8f430a2a23c421a804091eb17142548f848487002443581e51236010c11c86450c8e17ec12187030a46226c29782fb130e05c4024807316ca276c06f80db0602270457b8b0f012b224404a88f514d52c3e4ed8579123a257c29b88750d7a0e440a8839d06de0f7459f829d053212946748dd311712bde0f2886b0a5e261c024889b16ca25e606d88f51e21090e004886b03ca235c4af891b008608e432286470bf6090c4bc8a6a959f0c045b9497983ca25e455cc52310c525e64bc8aaf8a5e261a4bcc04916ca036c47a491b80121d722edc1a90b8617142ed48db82360322453c1a9034633a46e98abf1f0921ae51781e51465218e51f81e51485216e62e8e070ebd00263ad8008856f0fdc27c8815056e0ad43af40098012283a42cc28106a92106154878e902f213c41d44fd962a2c6427e88149007006406447fd864206a4109478d8a5625223b5c711187d1b8e2958a1680230c5c21a88f100211a0e6398a9307f1002600486e28cdb179c138873086cb19fc1b2876280130024320864b8eb6340a2eec08308f1176e39b80c3126d167650b852b145115be0a08066895304846a9859906b6167411a8012801300243714461836e0bc21b0c3a50bb90026687874f001105ce25485e482a70034394400980861b843b5856f0012161c287852308c1002602181530c9605cc1f3850f00121c241b040098bf61c0c3ad8a0d1caa21c4577873307222cdc2fd8879158e15c426f85db087214143368009164e26c469285dd86aa0d4c08d85dc82e71d3c0b98d0e8bb71a0c01885da82e705cc3b5c75b13291bce1878427084637c44788f2a8cdb145428c842301ce171439b41738bf605cc381856f86060c343ad89fd0ade39520b9c3e702e60d8232dc1bd0d76179a30fc48f0b951836297898a82e705cc28743e78eb625020b9c87115de17ec43c8ac7012e1c2429b83e71622148c3ad817306060c344ff856f9c52272a0b9c75b0bf621e4563857110e22aac29b81730ade27fa2eec23100cd176e34184710bb315a425145d396022c5433e8daf09162fa22b8c039006e17a2004c873162a079c5df8b2b10f22b1c580819b067a173c55b877b0efe0fdc3fd800918ba2d8c3b3456f8eb6272c0398e2a87cf21c45778879158e025c39681510bce179401b83e68a1f1d6c4fe450b88e2128a1ffc52f13010f9e25985dc867b0dac6ad42e98bf60fcc5d080308373094440b415382a606e215cc413019a14720dcc75b140d002600481b9083e17a20f3c3fd0cfa172a0b9c1bf0bd20ba4287814f167d054e687871102a6010c32585fb0a6e1abc0b981e7114e24c415c872f11262e445c0833d13521d444ca433d8e221cbc44888491602224c5f28d751a8a246c5bd88630916092409884af1006331215cc74f0af224c445389a904861c0c17d8095108e2e0420985070a2a266a121c87310f221c458a8b01158e2bbc6a2891b17d62dec5c08097114a0924245813115c5079e388843905720c0c18681e70ea2272c4bb82430c3e06dc4a38cfe848715e468041e786060bec0f3833d12720f9c4b341e78d5e1c44397861f1126079c5f28b911a8a3b641218a0c867b0c0c17d86af0e2210e429b83ff0ade211c4488b81114a142c41d8841109e0cf22b7c2fb06060ffc29b8b1516022cac2b7824313bd15be48d8bbf17d62dec24584ff026232e219ec4b30a0e0cf4136865b18e20f9420f8469100a1fea19ec4b30072054403b878b0fde1ff41d0833d083e1e341f283450cb5142e5be81e71a8a090c76c43ff941a272c1f3c56f012b2c54580809485731d3c381887115de21e45638b8110e61abc70c81bd0e222bc415c83fe867b12cc28583e7083d0ae64528151072212cc58a8b2b037206fc0de81b70d5e1c4433582b9067a24e420ec30f05e10cf60a884b3109206e40df81bd006e226403b8c950fde20541d082b7068a31441f2865a857300dc15d85370572250454b42b990922c0401b8711192a205415c833d16f6283215cc8050f6a0ae21ffc70310e62c0458a86af0e2228cc4a4891b17d6122c1ff41738086267c0a9864b0bf614dc0b94177893e00c20b9c439145205cc186898102ee2df46eb8f8a82ef213456387db10f208020b9c91112aa232c35787110e062bc443c8871158e2bbc5c08e1119d6229425981510f161ff40b9841d167d05ce51480070a46107a0a9c74f02ed04ce0a9813302e50ae615c800708d2194c32d866d04d505de3ad817687ff1c0c4388aef10f22b1c57885e510ea22641f087f507fd15be423887311222df438188a5036e0bec5eb428b833635120bbc0430bf63b2c5038a050a6e38f40bb8879158e32f41c8864b09be0a2c5be8b81036e104c17882f90672040422b428b8de600c20bbcecb10e22bbc43c8ac710e621245808b15197a280c1458b45140e)) (q (ReplayFast.packedGroup 6 0x2822366c55b1e2a221c5c8889b11063e443608ba700922e2a2d8c0090d16191426b86cd089e109c0438475154a15642b685b11ace2b4408186c090830ef46a9807e9013175c6b8855283231c3c0c8473b8e322102394c2af10291be62cd815f0a311a2e3a480088cb3171404045db9dd62f2a2ccc12117c6351a2a4c0db007914a62cd84a98e6e036c28c4095958e2f2435485e704ce1b9a021c2590b862192004c0950ea6283c04a8043001212a228bc4db08ad12a63a98a0287ff20243e1400980123d9404a43f1808e0e2e40987c505250d861b089828013002404a87531c590d862978a2a85d316ac22b42e5935e0c2c4ba42598462351a004c0950ea600220bdc27f031207820bbc1210105046638a8c408013282c5028009023228241728663140d046650583ff06c2010c004864507fe0fc40bb86470092046404a85fb006205ec6e18a050d4a09641c5816f027e042c17d831b0a2d096617486a504b2096c43c8871158e2bbc59281b704260c6c7af43ff801228221f8c177012a0024504872906c3198450282e5808600243228647009204642fd82e505d31c0c67f80731c890b9635285fb10e621e458a8bc9158e1b9426585fb0d4a0ba42a44119812a1d4c08c8a0a82ef15ac04a4119812a1d4c04a81190086002432286470d8217ec1938049052a0b940068177001a136c024856b08ae0d8439384a286c311b4237843685cb15ac3948661059e06a46ea818f03521734033883b09b62b5c22b889b18be3e4214ac327018e05bc433417b89b6142a08cc0950086002432385fb0b0e15ac2a98f4f02f60adc08c82e51cf6238414a8879067e1c44563841310fe2982172c3110a2a2e341f885c7030e2fe208cc5870ad6154c7a785c308e200340a9868b0d121b5c08c82d503461cda15bcaaf145d05ee2c3856b0aa63d3c193807302f6282414a882306f61cd408d82cf092e06a403342959e22117c5038d3110aa22543988f5f072234cc39a811b159905ee2c3856b0aa63d3c238800d0bb61b5c39d414f8b86219409084a90b320ea41d38df6812b02540048043047217ec15b8703029e271c76e830b131a01cc75f414f8012010c11c80951f2a002402186450472025415b85fb0eba1c0c53e8647146a385c2918295108e053c48588a71591053e17d8a45153e278453b8a5f14fa19cc534892911c610e42fd814f110e2f945dd8b0d09ee0fdc3cf817b05ba0acc2f385e9065e256a0a7c1710e42053c2ad81a90b66136c70642b7812a0adc522804300120bdc11c42b78086025452f8a6910e62c5453e800914ee2c342fd8bbb10e22aac580867311c625ac11c86450c8e14dc14a89c7125e06744fc8a0f056e1be471e85c31f2a271c1968171009201cc085810913c23a8405980cd0be20b9411f823707222b0a15bcb010e461c841b582bd0916325c65c42958086002404a8a7d14be29a453b8b15161a063c2fd8bbb0ce624a4471896b0c8e0aec48d8321146a079c1218b411215090e58087230e4209242b287e7056e1dea0a7c6590e45025604a80430012191c322823912363e3452e870914aa296435285fb029e1cbc5788893172a1dbc12189bb1e160c2c6ec42438bf63a44100c3ff1451053e2c3850514ba1c2452a8a590d4a24444aa88cb03c617ec29b814f137608044c0830b0e0621cc43c887116022c645e48ac715de1f2c43a8391052a275415380b9048628a214ac51508460c5c47884351f09090e352887502a20c2c1538c2d1aae2e7459f81a11aa21e9433c8782840326ec28287091222255429b832d02e20124039810b0212275478580b301be0a9c381823f10e20d745778aab10ea355c4158391167e0f7425282991ac9053e2fd8a29029e224c5ca876f04020ffa0a7c3210b0e295452c86a514ba21d41c8814f04863d1428a88f1084e108c21a829484870c842c3836f114e0d546a988db05ad053e43a815107220c84282891112aa14dc0b8804900e604244ea8f4501be355c1b78355167e090c2528d64812b010c004864712360254322823914ce298c339814f06c23e42243c9830a5228ea1b0c5fb0b0e0d844de8487161e1c0a243ca670e12298c439887116022bbc390892f1a2a1ccc2ad89ef1a9e0e4447a43618b0e299c3848a630bf60c84515852f130605c41b08bad0e5e156c44a85b31792132c372414f9f22299c53186730bf6053c38182fb090e26f4587c30b0602260c03989d6890f14142bc8a670e12298c2fd8a2b0a5e260c0b8804900e604244eb80df06c2121c448889516022f2439086e50ab62bde26585b2890f24544ac85371aae21d4268839102a227bc59f836f094a2a841218b1a86c33c440b88049021604242e185c50be1053e2828a670e12298c33988cf122a25642fd853710e621e44388b0117922bbc55587210ec635442ad835d090e3c44356872d15ee2cfc4de8f4f029e24bc567847113de0d844eb448782621c2437386e510ea09141348487127d2bde1908a6714c619cc4398b010ec60d7438487210ab617ec43c8bc91aa214142bc891512b214dc78886ad180a2cfc2a98145163628ac1218ab98a5e260a121c29902e2012408583dd074e2b4204ac91b0012010c11c86450c8e17ec04a8ab90e063a641218cf71315090e2c382fb14ea1a942fd8242957329d443c8ac710fe104c7b78cf910c5) (q (ReplayFast.packedGroup 6 0x32820e0c6a90382179a57cc6a7152d1ace3598789838a179a050c0a1045119363a6864c8e4f1c9c3c4800c8d33125c34c44c38a32130c28a46cd8a4a25d2326c64d0d9a146457c8b0f81ce31b257cc64d0a320334366802f0e0e1d643a285b705f6283c4f18b4513963abc5cb8c4895af16ec0d6821d04320a640f0464d8eb21932568c1ad1c012b3635788d1112224ca561c6a5072e254c398464d941a00bc3268b3513c61b343a2875513fa27fc4e58a0f1906138c15784d1112223441af464d805e2b0c6ac89ff0c9a25d429289e68c9b1d140178ac31ab227fc3aa864d136a14944b8464d9ab22b343268a34959b373c0194ac38eaa1d144f1890b13fa27fc4e58a0f1906138c4a98bee955f0cac151424384861cfa4a1c33305451b363ac8a0d0eb21b3450145af8b5e250c22e46cd940a1d543a286cc9287116c1f4884a926f0bfc4bb486b93fe14944bb413590d628a208cc11911210326056813501911a2e1998706806327ec2968976805f00c43a6802e8c7728642908a2a805f00bc01882c38eb22812017c0310e8a00bc01882c30c761a2c491c7591ef5247e29089e491d33d1c53b48a394ea1a9453e489d94b21a9452f4869914626ea3f6c4a10d391f8651a8a450c9b14944c645d79e8a297a09ecf110d4229c2017c7e1005e24dc01882c30c761a2c2fd813d11763c443ac85150826175c5038ba7158e22547af45d794d626944ed8e730d7904f6018802f058618ec31c868b062a3154326894f035e34b40738c55062a1d6473a813d1bce0b42017c031058618e476189371c4e00c4161863b0c721a2c2fd853710d21fb401785d7142500be01784e18eb2278a248c49109c100be788802f123e23a451e892317262272474c94311d1247e33288e98eb2281a017c02f13e521a643488bb8eb2283a434ce271e2221a447488bb1202251450889e51426286c271866506861cc4460839109ea2be44238c7a91d3389c4348f11123e23a44f488c3121228944cd8a3d113a224c448889506862e444248bc909d2139c5c08ceb124e199c3b38417100e11a244ec72f0e6232a4279839b113923a6474852113cd23a64748943977a211c5638b01109222546138d0d0ca9247e332891e926f16dc161464d862a193248dc5f1115123d61fd8a2285870b0c73180308fc31d1401842c38fc20b0c0184869947e28bc2908a1c8fc300c43a287e090132cc439047e180621a2c3f047e98e7227e23f0c7590d9b28240f28a0e805f26944ed86cd005d1ce67c189f2807f060c01f46f9862a17147bb8d2d0b8617c2345c7550061193662a89428c8b221c3b1461f9e52279a2ebc997143628444f289cd09c6328c5e7457194361abc5114529945a1abc51a42fd85fa270a245c8b3162d0f4e0d58260806300243a5803114150f0e63b8a40871b06b477a4243810e3aa2018c0310e860022071c48b0c3d00c6018868b01c6193429480090e9633fc6c78519048631b2071c0310c7a038c7ba43898c8a2e9a071c68b0a520f0c0718287810e021436c40e38d1614a4018863d00120f0c1e982871eba16e471385fb0ae2220c1c480e3098211e403180650ad21d2c1c6880881c7175c2fd855101c615642b4888715a21dbc76689371cf50e263f4887310f22c043668ac70cca0e222b8c0310d1614a431e83d30bae0f0c2b88ef5062202ac56882f30ab213046a0457180121d2c018868b0a5218f41e183d3050e3d7471388250ae2221c1c880e3040e13041214287850e090c6a5851e878700c431e83c31ee919162098f08878700c431e80090e7e1d2c1e18031072214a4713868b0b720f4c6a582430a3e3d742b8864502b636442ac856908f119162dc8e270d16191423c85691d1e2022322c86901c50f0e00483910e96021c04483c300121d2c018863d0a52389c34585bb0bae0f4c73a8f5d0ae23bd406186c08ae320947178eeb0fc2221c3928c87167914a62db8030889f1d2c5064287898a368a121c0af16da156424a855281c7175c2ac855115a2156c392835d05aa038a0b7c4271e11038e77f8ef31e7100c6004874b141a00243a580310d1628140718e271cd217ec004868b0c8e19143a585290e060bec502816f0e7e1a7c36c827d050e090c7848cfe848717ec209844f0bca084c423818f162a28245868a0282df00243a58cff0bf61c0c17d80090df23c2428c824312d2113c226827b077e05bc1098e45035233a2294ca0510e62c044538d1f1ecd038e004874b00621a2c32385fb0a521b3c39c80e319fe090e28c8d6501d2037c73d40e38d3e17ec43c8ac70ae2090c367869f0bf6179c0db85c312da081c07185c5007915c643c8ac70bf62b747844243940621cc43c88f5158e2c0458a8b2b123615c4121452980121d2c018873f0a5233fa0abc15702be0422121c9e30d9a19cc5868daf125e122c4a0824313f92a9615789ca91eb1c3c7ab45298d16191432380090bf6170c37c85191e1225a46b2844f089a09ec1df816f0ab623d43818e7b05f6391429481a3042523d64398b0111ea256e48d8a0282df154c2d98d6702de238248dc7210ce6282247ac70f13c50ffe1ff829291b7380c28c47298642068c16b46cd9ca61ca44ed45b1853a0f72018c0090d1619146c784d70e9616c434a80310c8e17ec74c86cd0aa212f46c086c0914f212450386530d42) (ReplayFast.packedGroup 6 0x2abc151812101620ddc0d788590fed09663a685b705960c54692869d00c2096420643158ad211c469e85c50b863e12165c5b70b8a170c7c281210b3216242c68683115a0a041658858811b0e4c18f808d0a160dec2ea408d807e0c7c00f85b7155e0a8c59c801902422e94058403f87260c7c00f874d062a30ec151808d07220ed45e5858909ae1be436a8e691c7a0f145068a0f062a0dfc4488b011d3a2fa41ae855b059e0b4459e85b3007e2c7407c8ada811b007c18a82a30e9a0bc4179850b1a4a0ddc2b484db011a353416980d901f216cc2c486831e561964201846f0d2a17621c9c31f15ea007a18fc5ad0c4e0c7c1c8874d141a283c38485b70f0e0dfc2ad889114120e4c58083c90502153c391835d1a8e2ce23c3c37f11222c045038f0d17d1189e3a685d5003e1e1c3a68dd100960c7c1da83b7072218e42db8e3d0fc2283c025837f11222c043138be90ab625b42c484d708b616cc25e81330aa9189e41286650c4d20967308a2c8fc3299c53e8a7514de33b44d484d70c0e116c2098bd68f0f007c4b085ad8e9a17521e2c4d7084211cc264431f863e1d342d68e3f104e1f8218fc31f0b5a0cec00f874d1776283441383c4863f16b400f8dd10f0e021418f804b0e9a196471e8a0f1e2220945c680ec904b1964734808905f206dc13f8d4917de17ec4124659846a170c1ad81210cb10c7e6ac831f0e9a17ec17882f319a606dc13f80d91f0a170c7348e3d141e3c44412ca0d107a28123c3cdd1104a1d3461d86830b12354c076878705f120966e8831f05e21e1e0c581de8e7321ac4fe45ad8e9a1ce404485b71672006c0908859174a0d6c1c7806319d211e42d647398e7225b42c48be08e7316345f0401f8eaa007a2d6c34f0aad142e1aa8353023604840dc8f7288fb1c243998b4d0ec5103612e886c84572afc119822b1ba6020200fc6ff003e0462194c9ed13de27e44f981e513ed046608c8738841b1994753401f8eb208342d4801e841b007c2bc8825003e15e443e87870e9a04d468b8ec108fa218c2928857065616342e1840d0b5616b43838d390c9208341948d2906ba142c330892a88fb30fc09a847d10c61c2444984e317ca21a45cec2a70f3d1e1e00f85790f0e2096768874d10491e1e43e801f0b12170c3a68bcb0f0e171469e8f84904b38f4412492b88fa224458087631d8520964128f9690fb007c2bc85b71da220945ea401f8eb2007a432c709169d218e4318a3a90af260c4c381e5130120e60d7886c803f1d3400f8c56904f2e74502401f97c20e443a685b71c7a16ec2dc801f0242156422f882506fe29a45228a2314ee29c453e8eb91256384c5de4825904a224a00fc8571072007c413887d10ca106462cc60517ad0e4e08f839298af2edc09a4c3f93c22dfc4eb4bc3957e15a45e14be19aa62ce2199c33317c130ee08f83b7174a33a41c9495d94ee19cc52f4919937a271c4e28d79137514a62948a2a91a7234c48c895d0f752556465891112aa1eea61cc4730ab11286250869a85370a6c617c1d30435216642c83589853146406d8c6c85970b2c32f4c1f81d235925e8c5150a322f442138c1e984f0cac3834c1f91c22fe62ac8d6f0aa52fbe22c83ed19852f8e1da8d5c97af3b9c5c04bd5940a1dac5034bd18a2a14641f788e10ab12f2e1da83b70d052d7e0708b5e97332e643984b2996521c92198c33105452efe15987668b3304842cc82cb0ab110462d080151966104209ac13514550b2e2388d2481e3018c030869a8163316c09080f10f020b2c0584bb59a7a21925bbcd251a520b440d780c700cd1fde3fb85de91432e9411d441b88361792420c3bd082116865da81211141104608f8411010a16845bb88409777190c3454b7788ee2dda5dac5c30cb12e86209845490c7218c51c4b7f9e6a277a09ac13514691ce63ac89e313622e845028b7f0c9a15e43aa8f5b11262e445da831505461ce45dbc9fb0a4227fa39cca25145e1ce45084bb58c9a15e45bf89fd13fe138c5a189ca974328143a68ba097471c3c38a8a7c97431d547988b7e973b3cb45014b7f8c9a162c5074b438e2a0abc61d491f835a16ec13cc21d043209e40f046cd859e06bc68d42c3932a22144e5411985862dfc2c58579023227a472589f913ce1d3436647398d4a2d0a366c91f13ee2c9c15d875513e61ce435286390e5e224c3cf8bf31ab21b325a1c605168504665bf858b0af21d644fe89ff09c61d5408c8a0e97172d3448948778026005c43b411982323d6a43bc01510ed2dfe5bf87530c9a2e2c52d89f50552290451884e314f21c3c3c78881173a16dc5d041ab853a06ac58d4ba185763a0a5cec75b16fd2e5e12d85de97172dfc32687530b921d6c3a58238970712d425586e89023137c4084b7f8c9a282a33bc67718b10d0e332834296db2f4c5b64b73877e366a129c16304a522163038e6a827b1b7c09e437986f234da27ac70909e91c66678888486871c641a14b6d8e1e34425b1cbd51ecd2cbe38a8bb4812b17f404a48b981223352385c085165d1a0e00b88b884a7021412940978bfe025a001c2bb0005196e38586828c03180432d4a9f86262a7a5a2c59b1b4124ee154893a8ffb0a743fe413d8bc204f2228c2a908a12cf67718abe96631c3c59e4b2d83ba3232595c47f19892c9e3958e6e80bb097c02e4b1b865a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x366024832d01e6113406c848b018e03e410486430c8218f406b85a084130e141778efd0be206a4104806707ba100c6f884210875122e196817110cd11361968049089a3a12004c02f0011113607986430c7a190406b832d0092057c0b38867018e1e1c032848b089a144c2b985a18e9604d411c85178a4615c2289c1610b65122e0af8787091617c420185168917057c3c381610c7a00741ed441189ca138c51b43db89b6115c42585b285df068c1c28e3881e7035c196804901e6021c06f80dd15ae0bbc00e8cc685df0cb4079816710ce031c06f80d701ba01240438c3504f206a426d806681e7035c196804901e6219c2d082ef1aca109c210848b003203640f083db04350bbe2d080d7065a012414c8b1b0436068c0e9841101b6108c289873681e7035c19680490186031c07c84990be20bbc22c8421084635940798299185d126600e81a30b762d8400a848b084e330a177c5f108060e04033829d05dd035e19680490c62382c36780d71aca10a42d084590be210145f740d78c620cb40248e0b01ae057c0b3807f10ce1094063845b08b212643c3c3810b62019a367c1d50532086a177c5f704360f7417781e08bef02240428299043625a41ee45a1865a0124433845b08b205b424c858b87023814033441183c2022404284108ae3218c522448b807a03cc21bc1a3039e0862208c437003603ca05ac30b055a02d2165c4e514a509ee4fa893b138505de3a98e9882df00bc70b40e5946a23d452f40b18f0e28c2017c7451ed605bc017847501623da42c5848a816311d42c585c50ab2170c0bb402f82de00bc7b4858b00762c5c07480b080771b3c2b8402f8e961d240b7841114121d2c4e5858b0e961d0c165802f19fe2c5c4598477019a28344f18a05055e03946b286cf18560e444b4827b1e06265401d8aad151d00ee17d8a831b9a086c10a80db034600ea072c70f0b16037c0ac80e51b9a154c39b855b152a16ec50144119ed21d2c2c58a9d1a050b2e2d08411108221dc00b8d65002601045738aa284872174376416f82de3daa115c523151e28ea0b7cf69045617dc16587490b16090c14380b10b1605bc5ec424385961d2c2c582431e3202c22fbcf6905961d2c115858b023e02c478484271a0512f64ca830d12ed11e602386e4828f19e40a343898e961d0c506422b8e9608ac50542cb8b1612f2115ce590e861d2c3a4822b141a0b2c5048a071c4e1994502860308f2211c1c444799602229c5b1845f10690b2e044858b179a11e2115c74b140e1d243a58a090e961d0c72c8f09082628341658603174e211c580822a85971d2c2c582cb140908ae2c58bc51866156c1ae822a88db17dc6574243810e10c4121846d168902c600980b08697045c0bc834a86fb2f4c1be8b6c8f131aa43c4486f94ea21b630185e690d72c6c0c181e090d3274418089b6907b276c18089c0907317044544825835a1c9c70047f784a208ea3f0c1ad064e0b3a326c523121107c60f88a730c9a29620f8c90703e2269a2ecc5ad14e6296430a8a1c8b5b17642d68a1e8f0f287c1fd8a5a897b156425e8514833f067c17145d98c1e17623bec049123d166e2cd8a190c2a295237ccbc71405166631885988be717cc50c861b14c51b6e5128a2f1422319c515468389e21c0a32cc23b15a907661df81d905f10a6e18d80490535193630b89a48c671794533462b877e37f2313c9731b0a25c225ec4bd07de2fe2143c28702b61cfa101c32d040508ae11588bc8c23093c1ee45f38c06182450e459b8bfe182450b44738c06186c50c42438b36022421882431bea11ca2eeca5d138a30644d4447988f214622ecc61b142d16b63088a5a8b3f29d43078a5c84c30a741ee81fd04c111e6459847917f2018c6b3459983aa17e2121c6d1048511ce6b584730b8217722b8c3bf0e7d142e3098d3a886727cc60b89da87270cac44742cb877636620b1c745003e0b2c2e085bd0726047c0b184c2820316d42158bef0a361c1c080804a87271d543ac82cb0b12007c219862d0a16048400988590596007c2da85bd0af20d743a68e3d1cd20e4a285c5c10b7e21ba219c01f0b7a17042df82cb0b0e162428584330ae225a412a85f88ae315c46d885f9010209fc59945718c660a0c59980808a17007c16585ab0b5216242da85bd0b8216fc383874d0a1617cc0208db1024234f442c8c6b08f2117444b82ec8a17116c22a862b0075130e04283c489831c245d7872e872728341c98722881b19cc50143c591420d6a1c9c88711022f94577822d146a29dc5388a5f16de288a165c7550eb2007c2de85c10b7e0b2c5e1886e85971d3400f85bd0b6a17042df80870112020c0908d530ab20e441e484c1097a0b2c2fd862d141e27f463e8e3d141e1cc4501859f07f627ea1bbcc7d141d0c7e50e86a314350c5663f8a5e85db018c3be42cb8bf20bb43834259845e0d6212ac2890db5034e38880d282331a8c388866301a7194c06989328163005c00a8736803f1d1400f408d8ae2286200fc7590eaa007c2c3864d0e9a17542c385bb011a30a426185b717a102362c385150a3201ec2ac812118d9007e37f81190eb2007a01fc8571315007e3aa85ad063e00fc0468259003e1d3405880f10596349434d883904aa351a165c01f063e00fc0468259016215a424b8d3d167102c631c85bb1672) (ReplayFast.packedGroup 6 0x82e395820a882b00bc20a4043805e010a143c15d050d081638a820480ff01fc26141218bfa19da08ec5fd0f1101fe08e807e81cf039c03f40c1818201fa061c0c300fd032e090807e815b02b403f401b8036032a092c01b0249006600c812481db006407646d38da626724b6c3151401259654787030c16269249dc4d7084e11523f7c7590e7100ce3b98033169e1cbc0a883a10fde01dc01c8c22926f1d1445d492b941a26c46cf8a011396247c18a82a71ad9247e50084e513f923c670d8a2a886b23c421a807e86eb32a414783749237148c4a449179746242c4fb49078ab223d609085c300fd13e637b872109f2172a45ec2f5031634b206dc0db1bc917be45e85ef01b6146a450c8a1139523563ac8c7c918b00bc45d48bd8b7e170403f425b84b600bc3a68e3c8e83281c3888a0e84b7096c3a088a796d2229c537425b84b629c438b8a5291671d54504403f807e2632453c71714a1228649b89b088cb11946e0489f933a13944cc461f8c3e28d243bc9930552263a09cc13906a91f4e4fc82a9138d1f1e6e589f10e36292a165c2cb14690d5e3868b010fe61c942a2835d021a0d5a369c55d1331165e4c78c2105f63074185875b0b2e25bc62781f28bf30f742fc824f06a517e6150827706a5165e1d883a5135600cc4c945958d462cba296cb93173511f65d480e116a5103e3e38542836316ec0d843f5818e0c4c16840c5818a01fa1e6c59507990fce195889e87a3087c32f43cd8b2e00521e4cd270e4105ce2fe86a702e61b92040c08701010eee19783f5156d0e6618b8b22870b28745108a1703ca28620adc35906a6056c1e442e98d4a337a12ac3bd07760052105ce3d1f2d081635d83990e6105ae2c9816a82ab05542d941ff931a1a8c4c240af8cc6280a055c6731b250036360852d0a3614542c385911bca0a9400686310a5a1b0428a851b02c2006c05585f901ce00642da8579015e296c5188a4f03fe29ec5398a790ce615745d686a30b7a29b20ffc91b0ea60cda057c2a5001a18c4360852d0a36039c5f885fb0a2a058400d80ab0bf202bc00c870310e621c45808aef03fe146c0258515003602ac00c85b505aa06cc032840f05d107fe28a851b0b6a15e41ae891b0b7a0cdc1e68aa1070a208c55d8e9d14f9003629686c1054a145428d8161003602ac2fc80af01ce16d42bc8cc30b7a012c102818f041607fc1688de306ba131c369801504aa0a0c1ad88a107a20e0400683e11cd233ec23e43d19142208c1ae84db0f9a0fcc1e887d31cd221dc449889117ca2c0474e8e5c87a337341e848a1914e27d2102c01b0a5a1b0415285150a3605842da8cc3009616f405585f9015e039c2bc8d4d05aa235417d820506ba378c34f84c70da6005412a828306b60f841e8800d1cd211f467d8a7918960c7223ec98d08fa262a1e8c4db0f9a0fcc48b83d1114e39ec50787fd10d622846dc48a7946229ec52789dd114313945a145f98b6a18a43628cc30bf2012c10281ff05a514b6360842b054b0a944c48a310a5a287a35ec6bd14ed21ae4358a46912f33c446543a987520d4a447c3a9002921f64c6830513c121de07c8abb14ee29ec4c689e1060a2e12435c60f1499218e3518a7287a321cc4388b1515de2aec1e84845921225344618a43148a27a451f805f146d1b1e51a855d14a51b1636386c500292106672851e906b06fc5fd431d94f2130453d42cd863a0b323feca290c1e28ba3c3c24f05411cde53189db118a269236ac9e9055e2742367c313189d19d650286458c1626522d2c593002914365778aab1226143462440178092005a2d0c4e51ad901062118040878316942d1801484eb1cbc13a873281070f0400a408181120f2203fc083010201fc00a458b908a28a2289c6170515134e33883690ec512662b1866f17d1124e59b86b9096617aa245c717102911360df8879158e182c2f3401789be190422d40158926004e65a8013002a359400b8bf5198110ee209851c884310ac5f7404180920c9c06f80db0932010201ec0db0b8200f220bcb050e0510562e18bb488231c344f0802f13a5100e0c9864487db324401783b38766104451243e19596278a1e5c55d1d290ece2088c14862b28342ae89fc85df06fc20b86a70bd509863848be90e4a120c0948db684b71c443898a4a84a322ec2958a7a80fb19d403e423793c229a40df8098842706bc0334209882a105c54c41b587c2107a07cc3150bad03ce024832d0d9e0a7c7078b1b12ca059c079825d04a2096c0ab826081e7012406b829f065a383c58d81d10b6a06d206cc32d009221ac10d40d7984a03e417780d901be036c06b80f30c8600241f6812501c20cb402483b3046e0a6414282130346082401e42379aca0f2c213836f06b208c411b8067007a100c21d43b387663594213842085df03e407980d701b218f406f80db0c820cb40248209007a0bbc0d18e931d1a1f644bc8d650e961b5468e44218b4614521f6c32d018e05b4433420981b2108c06f804907da302422b84b912d21ff426d8d1a81f3036406f80db065a012410482ef0846115c26d80f887b729cc5328ab514d903e619680f910ce05b42c540f9865a031c07c878685df00f40d189791aca109c22b84d307020b3a104c17101b203cc31e8e8d01be0cb40248867018e1e1c20185f1034625e46b2858f07b5)) (q (ReplayFast.packedGroup 6 0x1da43c187930f720e54050456196021c3c1b186db0e4a24bc24787cb18661a2c3ef8b19055214dc4668561189622fc48287690f061dfc3c987b909de2fb4164830b014113be580870f06c61c943ef82a909de20523a6cb010e1e0d8c38e802f0e961c1e4b6872483df07bc0c84705949a233451743498e1e0d8c154834908a209b40f744ef8a8213bc0bc84508db71d6436d8b010e0a341c4594705803e16d450146db84de0444580836311991a2e34589488d7b1d644b1468b96022ee434586a78146258a345c55d12a22c641b182a90a5e24b434584e309f625341628073060224e2345c70f1881196e2b08416890701940308576822b2adc241848d022a140a13cc94718de313a0a7c02f0cb6291453b864914be231453d80090ab633a42b58a7d146a14bc295898d144601cc13c8ea1152a242c72085c5029e283a13cc04903520c9c0098279003a330a32dc02f118a1d5a324c649003e00bc2dd85b914f600bc51a85230a5e29144c68549162d19260178a35118a29ec291852b148a208c51146399d5628d2285cea108ff22ec53d439393c20cd618189aa8663047c55e42b5856a1e3a161c66f155d012e16180330726012c3f742c38eb200cc79988ba833f19f40cf81e6854707943398e1b17d109d62a2867317d22204577872f0e6609d43558149152e2014285847f07ee11aa12dcd9f02c6245a019c7590b6e1d34161833105460cd445d825b11aa16d400f89b1141a0b645048a07140227f42ae8665178a221c4408b9115de25044ca8a050c0e384401945d7969a364a161c2c3079716d400f42c38b6e18e43a68b350b6a0f2c1618a0d0bae29321e5ca0d079628ba161ca0d0aba0b0c504462f94961574516462389b6101c22e461990a22892198c74d0b6e0cc22f7c55d0af613022d3c353076e0ed400a454f811202142d3433182220cc42a78759117607a4088833112c2250c2eb83931402058c7aa84e08baf007c1e5454f94a2007c0b1839317763b1a198ce630aba16d44b081e917760cc4161447d949a1a8c52543778eb21d141bb443b827a29a20cfca9317d104ee017842114fe1c0c4388aef10e62c0458a8329122e2a545e98673033e156c44b8723125e30fc1ae8367123210ec5348a050d5632a4788813b028e28aa09dc30f005e29a448a8959180e310c0a287330af2353c6028553153204ec00a8cd31e4910ee01781e5161a283c0c78e4c8843228c533419f8e0621c455582af02262bbc4398b01162a00bc54a8bd30ce6225c391892f06ce067c53486ab1056038c603419f855e079458686a7125225ac0718ab70efe38543d1819e823b29fc381887115de0ca461f89170bae1af43818879179234244388aef158e21cc5808b1509a2238c53e8a69152a2f4c339811d01c61b9c3918b9b1be5100e20188590aa6155c25f80148807047c56043fb8e221a8c69840bf943a149c53940a1817e001405043f38e261aac2be8af0866710ec2f5432b8b72039a116c22d0eb20cac199804f07e60ccc3a681e908fa007c2db8a0d079725b4161ca05140e3dfc161432b845a309c2fd874d0eb21d142018163084216f4506832b146a03941e58a52865708b4613874d080617ec195875903d2280c4fe816312da19cc0b18be9110e2f9440d89fb123e0fec64287c70a0510862018163045a309c2fd874d0eb207a43a281351e66367c53e8a5f01ca294c2ae8d3a880708b461385fb0e9a0cac0f4874509c2245c2018649003e04d42068c3f055e108453e8a5f1446294c3398ab28843100c3a687591e6510365af8420880708b42f78c26845b1d342a78745045a1d64201862f0ba9100e116854f0bde1922116c7590e9a28343a2854f0eb21d343838d5903d21a2c50182fb141e272c30c89fb13621c2420682a71e66250445b88fd132a16f40cd8c7d140e100c6a2865b06d620ec58a8aef10ba2bf411686e50cce0e7449f440d881a28322a7c62303d235642da874d0eb21d142a746238666013c0f4874d0eb21c145aa80e10e8a188c2a7c01f125616dc2a78a0c8d5315843bf46138d522be22edc9d30aba273a204ca2b145a284430286da820f26ec4e08673020e176c3ac8107138627044dd86730e5624644da8d931372208c6cb4107910e1dbc4dd89c1131e184c39589191ae6270c3818e471d9606040708b8f16b2013a020c8ff0811004e2118427009201040838109018605a40d18b61002510de024843709be204422e83e901862a1c0834abf8b263222170c2e110292abe338876b114a2b8c5c042738ac209ca556c5c1154716fc07345a58b1e1692550c0e70a35136626c845a91ff1d6c47f40db81b6146a01ec42f00792a661d683af0029056654c815900312a667928159024922c63bd807d033a174235ccb370d7222c2541c301054e20aa26ec2a706020dac26e84169437278c16c84e113ea0c04182834d135e035c4ba49738b022c2a411c42b1edd1f1e0c78b7489fb065427e82108f771eec41146f78dee1f1a411c9f7122e00bc47647bb8f761d0c4fc47bb8e2a2c9c3a989e28843251c62a81d319c9012e57a804b0c5a108230dc6e70dd2186c02346fb8ba6025c3dd46f7805e208a163c2ad016e0b1a27ec6f70df613f21ddc5cd0b9606541dd47898b7e17042f84677925e348c0c844f5924e14ec39044c38d4613d20a7c02f029d) (ReplayFast.packedGroup 6 0x24140fa892100961932095c52f11d502862c88a9c809710ac06d40398a56240201bc755006b2bd4025401f803e242401b803503ea24840a788f311fa052409589110ea61d2c49289290e121a9401c813b109a2b1c17d87db112a1cc41c880a111de06b443088fb1afa23dc3678d4d15f502861868303014104ae0a488fd0ea61d2c49281e512510136190812b064218dc0d6829f043a16ec1c0868d0bbe16e41698407018601320a7c8fd029e1d2c4944149829223f20a7c1f51242007c48488fd029e0bec185830111d623dc64088fb0ea624940028847029200e601b80390c063df20a7c8fd027605263ad891c827707d449080370072180c3528ccb151d028647586cf11ed007e00f89290e8a007c494813b1242180c0a4401f99ba00e400f890d09d600d42bd8511103a224c282814f014104ee00f890d09d600dc01a80390f4e248409d8511103e2b1c2f587451252053e3528755123905263a4891c803f33742f0801e827715ec49b411585622efa049c3e30fea2014200866908d50246028857d0afe1c0c4398b011b262334126855d09ca1fcc40c870d0f162a5c5d988050122016409681290a06151c29583e308d62fac200409180a21e6c27287f310320452047c6af17ae0f94069406d93ce27dc46689ea80d71eec476871b14a101a604280870b4e056a02ac1671af6080a029c3d7043608740e88daa80a3250435e83e712be04ec4ac808f012201b4035806900aa014404980530b6a25542de860f151a234c43c86631bc104ee4a0808f0122024c3ad895f0c062a3c43c8bc90dd61a943a5896a825706b4167411782e20c5c31e8c250092219c0d580dd0c46019c09f81410bee005426b8bf71c6502fe188840c811f250405f808f1262045c49c8301060a24d406b892c822f246c4a6808f1262045c49680a380922e3a047c0a312c6023c186892d12820c0c49c8309027624d208bc52f1291023e1f3811700d201ac029806d00a201540478c070146258c30581e312be1a94684885f0ede259208bc96b0e962502047c05300da0154035805100d216f446980910126045c0c785b512aa028c4b18617011e257c3318aa9162a090a047c08f12ce1d444a0408f80a60154034806b00da01442da89550146258c30b8117031e16f44698091011e04ac6a289351076210c57787b1191607dc17d8303061a06dc49c8941125a0bc44a3814907220ec44a6896b0f92149c4af8db312890526048808f191607dc17d8303036e24e44a08a9905e104ae184819b0c2e144c3d68c8a822f028c4b1812b126a0c24029806d00aa01ac02880690b6a25540cd8617022d04ae353812b06060c3449c8941125a04ee48d878d129a2a7c4a2412b8dfe014c036805500d6014403485bd11a6024404785b512aa185c410887310f21dc40fc800d036e1e344a2891b129a251c4a489391046254438b84e5102a0abc49e8ac9128104761848820822f1c0c5728c8a817f1e344a240a1921a337c484407384d20a4a021c043131a22ec31c40438b8a010c2e18a35014215241288c251445010e039804313f222ec53d89ab0eb629dc30e80b9138e16f42e188bb0e3a29dc53d85b70b8a297c05f80ad02de154a05fc8a91d160bec09d811c817300141848dc680e701cc3ad80a98c92297c2ad88bb14f629dc54a8a3502de148c295852f148a288c4c68c55104627840a7833480e71c744858e411b3e010e05485c500e633a41b880428153170c2e280cb0cba11c46e28358804f19cc01340a1946a22ec66440738b8a1052013c75b14ed00163a68003000a2f7c53b400596021c3c03981e3004e0cf4002407381722c04387836300e61c9458c82bb18420b22013c07313f900165808073125e1c3c1b18725091e028412580270d161f7c15487690f3a205408b839b11fa02fc05480050695045e580870f06c61c9405087df03222cc40bc8541015102e636d8a0b00e701cc36d80030eb629ca054c0a1160224bc125870f06c61c94247868b004e1e0c3dc877f0f461da43ce87df055206845bd82290152045c038814903dd01ce3ad8b010e1e0d8c05c80a100062c6415482bb123a02fc5268349067a04ac16088151e7a01cc7294349800628ba05cc0030db61d6c539891d130e02fc2978b01125e1c3c1b18725091e028412580270d162c64154830b017232e2164ccd102571c3c154868b0142009c58083630e4a24bc247881504962c6416284fb1972241405fc0a1160224bc125870f06c61c9424780270d1613bc35440a196320aa41b182c916021c3c39285010a1e000c1b18b1917da1b6c539830b130e0c044ed8a0905520b243a6833b057623a405982fb02e2072c51f88670db602fc001cb010db602843a686df14621c3c19e8a7b0ac20d8c3928b190552000c3c98395059102862b08b010e9a1b7c49786730e1e1f2c1b18c330e4a1f7c0508757146a000c3c9812b08a20d240bc88b50f6d1e4e0138b01125e19cc38783630e4a123c3e58c330d161f7c15487690f061e743d287b9102a06841a480a90f251d5e0508027160224bc339870f06c61c9424787cb18661a2c3ef8b1905520cf41be87830f321ecc3d283490eae0b1418481a1000a1e4e0bc8b6a8eaf2c0438783630e4a0aa41ca40a196021c3c1b18725125e123c3e58c330d161f7c58c82a917da0b241858025025e))) (q (q (ReplayFast.packedGroup 6 0x13c446b89a5149a298c52c8601012105be278820d0e5a1cdc52c410586de0c8c3998391045218441a9406d8af2164c2c7820b0e66005411a876080d702a43a9850502de052406b80f504ea0e04035806d0e0621c455585ab02f21d2c10e832903ea0ae4624406d82e2035c19184f10b7616e4082406b82e202a406b832300d613c4121825080d705240b7875300d61d2c13182750702035c191870300da09dc2bc8e33090608a2036c70310e62c0413184170e0a01b4363825911e109d63a9806b015205c40b7814901ae0c8c26d874b04c609d42d9857904fa1c0c438827715de105c75b86c684fb13c4203825084ef21cc43887f315de3adc4d58a5313f229a416586c70a8a0abc1a08f0284eb05240b780a90ea601ac0b884db0e96098c37f850501ae0c8c07a855b093a094420b835d02f2191c5d081f484c729d44fb8a6714fa09661cb8af284a317ec27885bb08aa108c082424b8c16298a121c5bb080a0412114cddf00cd064601780a90a0a05bc0a480d7064603d4209842b084604142dd81f5066206420fac91703e904160618549020907d6278870310e621e44388ac715de2aac48780a713de27b441a8992814f014400f82af09a2244c1cb8c49105612d461e80a7102906461b78423084e00541d3885906a608cc0654187830e030c2dc81b281531d2c054417781860b42055c2770f0d02a60b7814901ae05c405487530156019423d84db0eb607d471985790a9e0a846cf8323057607dc438817715de0cec1b78e9907ba06441c887330d8d06460fb887115de21cc3f98b01032107d63ad8753015611ec054816f0292035c15d86ff0ab607dc439887102ee2c043f98aef06761cf40c8c1910452148c0fa42299336187451f41919b3e3afc02883b3082e1c840c888bf0c32289c6db81290a890646028801f082e148c4618a37147e36dc6ab8129012214f2055c0a90292035c3ad832303ee21cc580817716ee08740c88a25146e28fc52180ab147108766cf8a5314fa28d453b8a5f0aba2a520c8c52303ee21c45778d9f146628bc51381351452333c54a85bd0c5d05de4388aef108a0bdc291861f0056289a054c17102ee07bc3a9875b02de052406b81f710e22bbc55581910452005426b85b30486245c10e80a918021b54415424382e205dc0c880d7029205bc0f7875b07021d4c114801509ae16cc67481f710e62c041918b77049609442a68259085213243658e3d04863a6212cc5170269094612c8c390185092e16b8105037238741ac42438ab6005439088ff08ea1714483422987020514198821d83ee21c448b8f5700a2007c5558aef0a6e0abc75f8c9d072e0872054c0a914f906460bb875302de0524191817103de0e040c8875b01ae245c75f8051003e0c8c1c0819104c607dc4388aab15de14dc7ab82af072e20ac10ec09f0a1a1e3a106c3910e5a31941ee417782ee0c8c2c4858d002a1d6c0b8857902de052406b8e1703ee21cc4388b0115de244c106835d06de1d8c6b485b7157508360c88f5683ef07dc4cd88c9147d07de291870303eb266430e8a2e83230e9c1a9827707b905be3a989df032205bc0a481f5082e0d743ad89db152a05e44ea41f58ea6277c2ed875b005e38242c381f683231c24208416f81ae26443058617032227520a4c1f502920c0c3ad874b02de274c70481f782e207bc1c08753104605e461f41ef89b615a42d9416f82de052418189cf03ea1d6c3a989df0e9627842ae857d0af615fc4e881ef153a30fa0f7c01f00a20524181875b13b618743a989df0e96278438480d7087205e41ae838106de1c9423d834d110e222444085b517222f2457789d7040a1a943c88813008e1bac0f585e682df052418189cf0eb61d4c4ef874b13c238240b781ef13a505be0fa814906061d6c4ed875313be1d2c4f087090646208c4eb8c3f0d4a16ec3978891160207dc2ad8e3309b605ba0fbc70909821c841ae8f0705a2170c06141ef83de276a0fac14906061d6c4ed875313be1d2c4f08579139e38242c389d303df15740a789d502f20d7426086a5032316d44eb417986460b3c16881a70b72030a0a7c051003e157427287090ce60f24390888115de1f8c5c482748293035c19189990a46266c0b887531352053c3ad89a50e9626ac0a488230b0e26842d981e509b6267c0b7c3810d99052606b89990a46266c0b8814f0e9626ac3ad8753064605242d984db070205bc366899e82df26944d481e5153a26820a4c0d7133a26444cc874b13561d4c4d485790292035c4cc8753135205c43ad89a50a46266c3a589ab133a227c36985790b26163c00a816f0e020c8c1ee828d04fa09dc0bc820d134505e600a816f0e1a26440bc8661175a1a94299417986a6197c4c9845f081e244a0b7c70d07220a24140873311222c043f98bc50e42150c4d1866108be197a0a7c0d7029e1d2c4d5414f81ae0c8c4cc852313361d6c4d287531352053c411856919d226841c081e5133e06bc167414f81ae26444cc875313520c8c291899b0eb626944ce814f02b7120c2d482cf1852240c0d9414f8e12156c1ae838106de017446684951326220415783970eea2bbc3ee87c9068e1a7c1e889a282930d741b788cd1716264a095c7891071007e0fa8921120a007c095413b862e2ab46ee40398b261b1200fc90503ea248401c801f122a) (ReplayFast.packedGroup 6 0x292c23e866518662f143748dc906d601cc1e587be8a271d4c528874b0b7a144a299cc0f05db0bb44bf451384de293c52984f5099629240f286a50c06291c57486650b6e292a284c26f149e13d436f8a8f0a250f8e27783e30a11144e2898a488a1309bc527874b14a61d4c5288d9f072213bc4dc88c70eb629345798a490a2621c40f48aef155627ac43a8733074a1ab44e982a710562b3c284809e8a2709bc52787030b6a21aa288c3a7111d14366a882a08a0303246fc44fb8ea62942277c4ef144d13d651383e309de2802279c04f171d0b2e6548191059513be1378a4f0a4614ac2978a37142a12544bf44d98d720cba1f1c3e3137113262e682bf857e1c8a1f1c26f149e0c2c4bf830113a60c244ce8a0107c6130e0708b9f0983169462a4163835a058a1f1c26f07c6293a25ac563144d12be193863d0ef9125654f8008891f1d2c5294483881a0d4a235c75b14990f8e1f18a2688cf06943128d7682ab05840aa44658e3a346222cca3109ca122a1e5c3cb0abe157445f815a8797231c513856302b50bb61378a4f0a5e289a166c5910d85096e0b8831306de0e943ad85f8845b10ac2e085bf154107a6439800300be26e20b1c3d105a5053e153887a820301dc3e14037841a201a019c5c10b7e030c41c40318eb200cc3aa8031045a2eda01ac01b0a9100c60188033806e00cc1e5826e806700dc3ac8755141215740198bc506bd00ce3a2871d04b61d543ac8035136213944408033054e1e3a019c745006e1d5401987591ba2272a01bc7550e3a1d1401a875913621c743a28035006e1d647b684e112462eec4bb8a09055202ec3a288bb0e3a096c7998a03059a19cc450802c806f1d6401b810117761ce2080c745117600dc3aa816304de07a44ff8a030af6053c4ca40378eaa1c743a288bb02021d6479986430eb200dc215804b0a362a7416688e10b56163c2c987cd002a34fc176885882031d1445d81010eb2209a080c62d020100de3a2803688ab2e4420744518052009428143c196e60f0200fc467003d06ee35681bb173110f6023805b102510de1c68d2c885317f4423885d0bca30b40b9821d19b5060e0c181de882b02141de83c488231ed40fa440f8cca1c34429888709e9103609b8158841702dc05e820a8803297c5388cef14ed0fc618d8a8705e90f9e21484d884af086412b821a87cb0c6c43343e38a4628da1ebc641086d0dd63568374877f1aac0fa434d873a1a4a133c0e71a59084e1098e4e81070efc041417d8322344a000c60304821a940be82671712000442988491722217465542678c06224c44a8b91179232aa120c7110d4a13cc397889311222e4442485e5095e249a0bec7110c061a941a683e31712000442a8849111221743908ad90dc90006301826707ae05440f787a902f2202c0fa87110d4a249c32a8001110e22245c8876f17922df438186e705be05f40f581c680031d8c39081310482120429d815b000211a21f1c60311222254580884917921c8449386e50902011a1a6c60304ce1c44352880d10260d343e2872f15e2390c753889103d62c0442482930ec6090432a43d78c06099c38886a50e6221945eb8af301a6224c4488895090212bc5c88b0110922f245be87630caa1b9c372824103d610f41f8434d8ff206440a8858317ae023c20f42678e221a9413388950f9209a4136834d1dad099e3528bc9158e1b9c1338b7c872b1a9443c887117922bbc13486e686ef0ddc1ca43d18b7216ec0614197832e0da42ba43c99a4a21621ddc13104510ece53689bf060227621d8c4f117550e8e0208720872b218c536437d8b7616dc03f43578196155a1a8c6710cde05221a6c44910b90d2e405836700b50bf660e89a705fa2772130c829110e224c2a2854312260982105c20b02910d260c88148822b18ec51d401f803e0452028c0511c410b0e02882c2868f0144458409f803e014404f4341803e0144309433f80a2007c232433580a2007c1dd4331803e01445a3432f80a2007c37d407d80a201f2104c01f00a2082217bc01f00a22ac2130c05104c10b2e028837c859301443b242c1803e216a158c0510fcd0a8e00f88b88543014400f8b3e8513014400f84c28503014400f8e1484fb007c02886b480bf014400f805e84ef01446da410f803e01440874275803e222a131c051113109660288ae284a3007c64a4243803e317211ac051003e310a114c0511971002e00f800a843b007c197420d803e1d9a105c01f0ebd07d600f8051152d07be00f80510f150646028801f0d2d05e600f80510f2101de00f805100ed05be028878280b7014402d416b80a21dfa0adc051156d0526028877a825701446284105803e01441d140a980a22a6a048c9a1133e07944d2406d86a227d2035cf4114d1002605480090646035c21585b50256146a004c32301521d4c0b886ff00d6161c00481ef070205e40c8833f05a203ec22c85af0fb23d3a035c32301521d6c3a980d700d60dbc0ad875301520c8c3ad806b06de1d2c6cf81710292035c04884db04fa05ac2d987030af2163c4398871002a2bbc1d3806d07ba294c53e82cb0d8e02ac1ab40918ea602a4191875b00d60dbc3a58d9f067605c40a480d716ee13c410e81350e0621cc43c887116022f245638aef00da38cc265810502de1cc4210809115e60a8c52a4091803e)) (q (ReplayFast.packedGroup 6 0x4a1e5c301079506ee1ce81ba80a70f54029433599e20cd218cc3190bf1102637b845287cf102451743d790de062a1d4c5dd0315082e5a88b1e804b00941054093891a024a13cc31304f101a61d4806885ef0c4c1eb40f38c6203ca177c60705dd00a601482f6875b0eb45b343878c520f9a0d5c63d03550a6e320829a845b08b4685431b86360e1a236c32702c5119624380ec88c338240e742b7856e063222cc7fd02b1113e434815c882b33fc07f440d8b3e062a172c2e509c1100e3cb818887ff3c2c06e43ed8d620562093c12709c10f8e74b81d887b72a240ac43cd951604e21e2c59703b90f0e2918b1e8767101441b438f85fa30844d8830b12ee074c67f438781c237721bec55503d10d5e2ac81e8869f190431e891883a731542d281d301c20c6c17a43398e2a1cca018c03108c10cde0188458863b00c41d942fd80623912166c03105f907c601881f080db00c403640138062004a15ec03106390a9601885d8850f00c4152400d8062003213fc03107b509ee018827a816300c40584253806216b2127c0311c6108e601883c2846700c411c422f80623a0a103c0311d9d07f6018833683bf00c419c41dd8062269a0ecc03114d9073e01889dc831b00c4539418b806229e20c4c031143d05760188a4082b300c451841398062270a086c031131103b60188a6481bb00c452d408780622a0203fc0311b9a282a017c0311ed5007600e83b9005e01fc042808705f2076413f81dd06a60d6c2e381370249021e03f8089077200bc1ff82830d861644018874b141600c403f802f01120ee41ff827f12963d44018807f005e02241dc83ff04fe252c0fe803100fe0074017808907720ffc3a48e690e9609fc4a582fb0466087c0f4804303e22cec71885dd0e0616fc50189ff10e603b45c284eb102a0e1c15e813880ff00bc1dc807f010e063406e40ed8d0621cc42486551346295c60c89be810f0f14076848280ff00741dc802f05f201fc0eb81cf078a1d2414385c7071e049203fc3b905f2062c0ef85f500fd00761dc810d05f200743e08ad504fe057408683b905f200743e08ad504fe14e411d824f02b22c8404382f282b30ee417c815d040e16e41be80150d921b0c25c86f4803b0ee408682f9003a062413f834f078900763a483b906b6043417982f9003a18ac043c1d706360a1c1ab8015098e131428f8110803b00c43a483b906ba043417982fb003a00bc04383d502b1021e1dc835b05f200bc1298087045e022447c81de84a70a1c2368ac4845f0ee417c8c93059905762da81de821b0ee4017810d07c60d4a086c749006200bc1dc85bb01da0a0c13f810d06aa2ff41ae894b0d8600742c8815d03fb0c6c360415d80620bec0178159941604e602181f710e62c04383411180621b02086c5bb005e04341dc80ed04fe252c17d82830d8615e40f4872b00861d242c8874b0e160fb407f81f710e61fcc4b6854481ff00c450540ed878a08ec030815881bb387c043407f879a1b0a00ec01d0d8600c42018a78803b00741dc807f01ba03b41e2828306b503b6017815900c204dc5ff8ad481bb00c434f8a7907720be417981b719260bec36486d114ea299c65d886e80ff00741dc802f010e062403f82f8810f0d4c20a835a80ff00bc1dc8111129600741178283002a01fc0768319062603fc232814302720064590407f81c200c44c58cf714f1007600e80dd01d238fa00ec3b905f20074361825302ba06241ad401d80620ee417982fb05f206dc53c869f003a01fc0e78c031352299c3058aea803b007423684fa803b021c00e840d07720bcc17c80850db2077c3778c9f063607f471f85df07d23032021c043114e00bc71e40438086367c0f4870d089d100e2c88e9886af0f3439f40438a12170c017891700860d641188ce90805010e01783570e12010c5074357941a00bc48b83711b8a11c42e28ce906ad142601789170b8a23d227dc0310e7913d6018875c882300bc0f44185830a1fda113c411044d12ee4ca86f9140d119626384bb0b650e3e03081370cb1050e0a1838e822306241f187c08063119473180310221138627089f488c3078c305833908c22df221bc5bb0b6a0f445438313086d13be367808301c2168c5ad41fb8c3a07ea25ac2ad0419123e138833088fb30242a4446b873a2f72001c0031781105609b8018881b057420a41e983d228021ffc5a707c710341ad4095951e21cc58a812110f22b1c5e488490c062f1c3318cef0ca61b9c0b9809507fe2caa067c6791aa102a66248325019e02a21e5c2a719390bb60a88271054107a60f4846a84df182c70886b9179e22943b58151066107a627d84ef13721c743a58a531b3e14244398b0104de1f2c0f4426f867a289a0f4c2ed07c613bc463850910e621e443881e917922bbc55589eb04de19cc2db8a4684df2c0438e8d9d0e461c841e586a50d561ab452484b506ba1c746ce826f149e1b7c27789b9118e05240c88a8313a600841a980ab0a650f2e38e8d9d04de293c27a88c70e5e21d425a815b0796203c03a82690c350bb6525848f0a1221cc5808bc50ab60bb21e5c1510292056c0c887bf04ea2e0c6e4807285db292c1e5850910e22bbc5c485790b6605c417643cb8dbe09bc52784ef1372132c3a98a5109ea1d2c5298d9f0a1221cc43c887116022f2457787cb0a26) (q (ReplayFast.packedGroup 6 0x2caa0b0c6a51889051658a8b01099103c606c801b05fa0b3417d83011b061e8402a8919009601240b88c251a72055c0b080f100ba16c43f640f18c6216cc02984db0b621a7206cc01b01e20c046c189c701b205143408c9b189a0fb416682fd0c4e05b417d825702cb0124433820308ce17c421283b2828b0364166801b01e20c046c189c70c4e075417e8c991b1603cc3d040d987da006c0788301059a189c0ea82fd05f60364626816d0a56100c31e8137029503660a282cd02ca100c31e80d882cb14ac07840d9803603c418082cd1b06271c1cb89af0c4e075417e82fb02ca012414f868f01e603640b683730bed059607882fd059a189c0d580490c461d4c34d4145803603c41808d83063a271c33082fd0eb620f43e48893112a2f24166883d00360c0429584030c7a189c0248b9105f616d44de83cd10da30c437341378092080c19b810b002a00d409f85f681e30bf43ad805503160864021818d0a16006c09c82ff021a075433082cd05fa0bec0b880f1002a0a640a2889102ca0f741c8813682cb0bec17e86610272015402182190316006c17f810d02e207540788015059a0a640a28891031a142c0b284e1072e04da0b2c21900aa142c330818b00ba0bec17e81390086006c17f810d02e207540788015059a0a640a28891031a0dcc6e28c4d0936118418e41459602001439184e106ba0e9c1ee41378e621a9422b40f1803604e417f810d05fa05c402a818b0432010c0c6850b054e075433082cd03c6051422d80f106ba1d8c4438881172a2bbc12f8685189a371409b84e1072e19dc19c8ca918c22c442bc81ef02ca1ea406681c905d5097e10c80550a1619840c580f106ba1d8c4408aef04be017400d813905fe043417e8171031a0c7434d8b8909362232078c2fd059a006c0ea813905fe043410c850b031a01540c5845b02e2198417d85b101e23134033831d0942126c2308891160208bc2ba8d9302b111864468b8881e301542db80f088bb15d4270445b8a221384002889118c2115e2da80ec866f037c101421b809218f422e41d585fa1d2c0ea408980920224025842701b2219c22d8bf7051a1f5426584b70dd20df419b885c83ab0bec17e82cd03aa189c0b883ed04360c74626825707d3012431e84d710ce2fdc61b421b87da006c0ea830105fa1d4c4e2862702e2142c2d7883d0c9e03c410d83e90c4e0b3417e81ab04af14ac20141d58a1616bc00d82cd05fa0bec0c6813905fe04340b881d50d2231340c5831d06ee0fb410d825707d3019c25084d50b65095e3308065053a073443280d30ab6157422f41e18af6078210dc579098a07862ae8aa683ab0bf43a9806300c216bc2db869a839b0e441cb83dd1b8a13820aac06702361422060c475098a144a04dc4710a2501563a982fc8037006c2018535039d006e0e7801b0c4d00d604d803480370bf400d874b13c1006e0e7801b09ae16bc166804905fa2d9417d872b00aa118402580df13ae005414c821a80ab0b3402482fd16ca073c00d84d705f605c42d7875300aa005406f846080ab012404281d5039a34e461f80550a91006e31385af059a012417e8b6502e20bec10c850b0182006c04281d5039a34e44eb85490ea62dfc02ac4230765006e0248b6502e2006c0b085a51a71006e02481710216006c719814100aa026c0f0405582e2012402581d1084a015469c40c1809205c40858b650182275c318804b04ae117469c875302aa050424e85330b0d08663a582fc818301240b8810b04360a743a98b7f0c7a188c22d821908ba019c0d283e90181086e10d863d0b8d006e0248e3308b6115c0a0863d0036212a2e3c75316fd16be3ad82fc8b5b181c30181dc8b57298c3328a66878b0aec18483c4800729ac00189f08b4f0574185897c887710ec53b412399be181409145a38ad205722cbcf810b2d167e0c5875301fd165e60f82f28b1f06b41888ebc8a4314840ac43eb88de0fac5cb80668b1b032c284417f82fe30442f642b5856a0b022c4c06500c214ca2c3c483091a019a2bbc0c910061e022bac11f06a915b624387348ad71d6c07f45698a4206222b0cd5f050d156617f810c87df0fbc66c42d581fe1d6c2a18753031507f616882d5035a07f213cc5bb04f1155e5878d4284db087c652422784da089a23ec47d0a3115562da82678b72099a22fc45f0a25030e0928019018506161ac88590309154e042818500d115461bd8d331612032416882d5062206e2183c307021915362898cb703d102be50480af140d0f0651f8a3d0cca290a041c083078215322a7c55d0e3e28b46198a2e8a9b10c4556851e8a8b17042df8313150e3774019454383b219940c6421d883e1fec3ff821d038205e22a0c63d0bbd0a061408f0285cb0aec18582e5000a262a29ec4e5195a2332019c5b50065122637384890dd514ee2d28d8f00290a164a382850d9d14e6440892e852f1c24561407380e60a5a18cc3a5063114de2068e9e8003199400044378b7210da299c5370aed006629b8018824b14dc09241e98aae07a2289c55103d114262a981e88197032c0f4411b823607a208fc11f03d111be23781e8898f16340f444c58b1207a225cc58703d112362b681e8890f15ac0f444838ad207a223ac47503d111de23b81e888e311c40f444538e3a010c39243d58e3a010c54a4013864e) (ReplayFast.packedGroup 6 0x2bbc43c8ac710e628244e5819509a2278c01b871309ca1cc42de8a0505c22c920caca0f003216f4641418f897214520bec41315223e4a0abc5bd010d04de4f988d713b610cc157882b04ee205207ec1a90ae503a6244820280fb07d40c8815b00fa0ff45f3409588e2128a00cc1df0032105407f8095141d02be21580fc812b025450180e90dee10e445b89fd18fa281c50480af071e26c44f18b8515d21c0c77b8cef032a12ac438848507ee011c160880c81fb16642d28a9c812b280c04a80e9810e183c02582b6812b1bdc21c89fd18fa281c50480af13c602544498891112a2f943b78849179219ac5548a8d07f62b4c37286e7094e088c110804703da0e2a04ac4391ebe1f24654839107361b3c0ab82fb097a0bcc6f480e90a75006650780af03be105400c80fd0676282407f80870392281c0438a030e223c44502838f1362025454784e5026d055e3888ae919de12b41fe817c81fb03f405781f1049e03fc7658873162a12ec4d840fd88562a742e085930b4a16fc28d85991e4a039c14188ad06b5006605781df082a00647888087141203fc5038a0306f603f43e4889317ca1dbc5548703031e39da07ec71106f60e4469981ab043e281432a885317ca1dbc2e68a8f031e2a1200cc37b04220f1c00c88d9059e055c07e8b58803308441e3837b030a09742a980670d32136c24f81d10f9a006431881b284231cd42d48a9c826f1c44439887910e22c54424821117922bbc6398136839307245164037890e074425c850908ee00da0a9c48703a211c40a942158236019a104c52b1431080e21e86ea83bf340c07f41d18972121c28941c98e22162c51489b5071e1c0c5c2887310f221c40ce819510922f24577813683571b3c2a841a585e203840ef40f181e215b209bcb890f921a8c6a88151026d05b64e689db13b22dbc4e740e581ca10020b2c52102b9055e40180c9169505163d9814882830aac25a40f182361a42015c0f100561c4c5798a3a826f089c56940f194ee00ac51f40b1841e03fa044c52713c901562ae85a080a7170c01bc5c50195006e17e875b003500d60028d7e803700d400d821908fd006e01a8159006a072416680b100aa1cac04482330096057431880f107fe0ddc16a831d031606340218049003604e415382fd05f600dc0f0879f110e05c415f822f1a72014c2ba4089806a03c41bb82d5063a01540c5818d03920b34058801b05fa0bec1f6863d03560124044815d03c2138c0b8862302ca219c69c806701da055c09f829708b9022609c82a702e2219c044814101b10226044813681e316dc01a80550e5605b201bc18d09ca138c01b815d0096021a06cc0491ac6080a058c2fd0ea6011202bcc2d0bce17940e28208808b086401a818d0a1601141bb86a50b7a03b2022c03503120634022860508ae0a92022c0570ab6072417e81710a1600d40c580430312063409c80b1008a0da43e5867b053101162858035008a22545e480d901e21b9206cc035031604e42858045112222545e488491126010c00d82cd099a133c06c81450aba05620a2c035163e016c405818b0086006c09c82a7059a078c2db8229063a0b5463c8ed708d20b24132865681b3078c1b580f101b101162ad81c905fa05c401a818b008604e400d82cd069a1cbc3988579073e2bdc0d28b1f01ea078c0a28044834b158c0ac414586d62de4078c5b705a90116164825902b61bac3bb81f510be01142be8801088e13fc11440b180ae072417e81710a1600d40c58043031a006c09c82cd03c60ffc33980b10dca051442e40b1831619cc2ad804303122c7c26584cd099e02c406c836b02b6040422080f082030d3439782750e6103663918c1311022bbc1a6873100e60e7c08040b18316010c3e5825f1101015e28580350316010c0c4818d003604e458f82cd03c6036426684cf034a0ffc12986730e4221944438889073a0e7c5f28bc900ee064437387c30526015c0588346834b00d40c681a50c0a115a0d2c035031a142c0c581a5154e07362db81d8834b00d40c6850b039a16dc01a818b031a072400d82cd05f60c7416a8bc510ca221c44482df17222f2413f86e70c4a0d3c14681a4839b133401a801b0316072417e8171059a078c17d85b7063a0b545e28aa710ca22242bc839d073e2f2442a80770f86111476b828d0526073411e848308be195a06cc035003604e40c5850b0fe213840e482fd02e2010c0c4818d01b20b3417d83370bf6181415280ed0b6e0c7416a8bc5154e2194444857907222f24374828d07ba07341b981a5069e120c28983eb0b1906960d281d104290d3e2bc857b02ba16fc254433790120b5433985b701b90a7614e837104620f4a038c7bf10620a4c038830180ea161215cc2b90bd50bfe35683be85d7364c39084b90ab6145428985b30862124215fc0490096055c69c416582e2059214fc5a511b50a665bc88810996097e5778b070b6500d600d8301006a01544e2403583920bf400d830102e20b346c1871d0b5e0fb417d852b080630944338523089e012c01a8919069e095e1f4813681b30bf40e4875b01b1075606d803d0a31072600d86270ab204e2078c89311222f9458082bf0ba1036617e80f1043203643a9869502db16f4119403788722c7c27184e909ce057402580ed048210a458a884917ce17341fd8195006e))))) (q (q (q (ReplayFast.packedGroup 6 0x2bbc43c8ac71632108453a8a7d14ce386439886330e5e04840998151096601f40578c75066104ae09586e3000e04ac083803102a601141e28d0506360a1a0a9c043006204ac152870310e62c0435f811d0de214ac1438673144605c4175412b820e00c421c814b025614bc29181531471052e003801b078a0c2c01081d70b7a17042df8c0b07e20e444c5898d05ca261c0ff8e9a8257041c018814b032a13940e381c90aba0f5409541c98086001c20689df0e060a9c69041c7800e16f409d8e6903e2093c3818873162a172c27f83d50751052e003803109f6226c339860f151a0f5443984ff162a172a083c007006224644e38d97000e00c44e2814b003614bc2918971136e323c0518107135d052e00389bb138a00c44e083d50aba06540a541ab85520a9c2708c8f039d00c6018856a833f158c0cf40bd80860dac2b280bd165104ce02186bb0cd900c6018850e825f010c1b58417025e08fa018c74900621b8206ac4b909be16cc284875b026500c60188d8701aa166c08e8209035606c438141ab8d7e21cc43c8871000a2b1c5778aab050e14ac0938a2300862c0419e83f90b362c545a486b9065e2a0c4e68c8f13f504760038ea481ab00c406a85ff1a1d03560188d87023a036c06a81b1035600a602188e30e0621cc58a8b01000a13f40f383f9067a27e40a48243102a0a9c15689e1005204945d885ce8357010c0d880310e0621cc43c8871162a2c0427e8ac715de2aac5a483f9067a00f468785d3012e1ae40b78149065e1eac1218a83038e20545fd8413002e21dc4ca8c8f132103560038a7d14ce001c02185ff11be14140d880f50e0621cc43c887109fa2b1c5778aab0d7206ac40a84e509d2094425c8c5513be2a0c06a41ab800e0aa415389f713be323c506419b800e13ea08ec52f17b503ce27f85ca806315ac28785bd0061036e3ad8414807b010c30b819b023a21cc58a8b01163213f41fc833d058e00a42e74031800e010c01881ab0a5603cc0258a21142e010460c89970636036c4e6803d054e01540d940f3800e148c35f888309f628e43348c19133601241c380f3082906ce25c851883631d6c1c741ab8062148c29589b7009626ca018c56b022236340d585bd000e28cc5148041183226640188286835716f40218d8d022206940208287085608b40c781a7854e01520d2c0070c19065625c8a9c8087010c003c753000d060e5c385cd102e05da0bfc1b10bbd05f654c859682f70a140c1894682ef1c443e486a3072209b4569415f943627220a9c9810096285a0a7c89b025728bc15b852b0096287208fca2d0c3e1f2206ac79503ea03540a740f185aa23940ec40078e86001a058cf8910f102be13b82e081030f0c46140078e9e001a01cc29b098100c654e8039015d006608f84c70a11001e07f80190b6e006420a85b50102001c01888e9141e308437b8f111e7e2814301896515e202c443c4031810210540188007003216d45048279097a3e547888a050c061bdc4b28af110f2281c058c579158e30445d340818062001c20a801903be03c42db838f0dee16d45048081146a29a43e98dad0a5e13944c6809589723152040c38f140a28243018f110dee2bc42bc8c551c5900c600c85b7000e0f8400c85b5010200c4507801b0dee28245798a0481030f8450780b10dee3c4439888930ede2594502403183be006420a85b5000e1bdc1f0846d00fe00c40408a3514ee278453489f909ca0abc6d640819e221cc4449876f0e060f6c29782b715e6260a018c1ad08da18f424384b90a12032439381fc800f00642db8019010204ac00380951841001e0958019082a020404585b5000e00c451a8a7714e229a4547860310f22b1c0be8ba680631c4c0188a05151e180c579887907222b1c0a981b7034a0be20a9cb7d140d00c67888a6b134a298c305896510f221c45638aef170224cc2098391152200c2003c12b003210540ef8081011616d421c8a0f06f60aec16c833b1e221c4c0038a050c062bcc57883910af21b3c58480c91aaa0cac28c40078e263c442828a6b145e269453184e50c162594578887310f215e42be857f09162b1c0bf8e11170201dc0bc87850ffe001c20f412b882a020471681259b520ed4260408b89722c3c28c408183be105400c81250116006c04080b08117283c0458125082a14140ef84391e22282445b89fd0e82272c50289b115e62a3c30182a7073e21cc43c88711b5a23745638aef09ce1ae410e85e4824b16d400c408b83be105400c85b50102022c53b89e114d226ac21d87ae81173c4450489cb140a1ebc4ca408186f618f423681ad03fa0324584835910b20204589808b02f6005410b815f0a3a112c2dd8b4b0bbd03f6095886c81e318f4412409585f60dec04a82d1059e12f40638185034e154c0bb812501e102561bd8ad0806f136c2038094803303fc0ef8019082a00dc17d89fd141e03f42de852f12ee074c07088bc81fb0e3c4fe82fb139601fc107829500961a24641815301fa1c4c27289e312a63d7a0abc99303a625d207ec37b0e6a03f416740379412006420a81570e0621e44388ac715de27f45078a03032a0b642de8a05190621fc5928413006e278c7ad85790a3a038471540378e0621c4577833b006e1c4c1f987310e5e06a60a8848e832b280c50789fd003210540ab870310e2) (ReplayFast.packedGroup 6 0x35600288910fae0aa41cb8035047e044c04f406f81b61d6c038806f1b121d6c038806f097214141ca8127000a21cc448870308120a1c62a838a80df1d6c4d8875b09720e5406a838500de1c0a06ac3950eb6141401483870e060d3c0028891081203541c5c00511221f5c15483e10716275c11382f105d60a8206ac4b9007203540c78519090612341f78d6706ad0d3e25c89e70a5e16e42dd84a912e901be4f18a05069e182c4c8806f13310e562db802887170d3c4e5438790e600144f1438590e621e44388005158e2bbc4f7899304de27c21bfc60b0c12265a1bdc527032509f619a82eb04fa06442be81fe86e709bc4b74371839200144f3436b8486070c2f641a9914a1dac0d48b7c86a70e941a9435b84fa06441ce81fa869f00143eb80350bc6255a09bc399075a307a021c043026d04060218100869b010c1a64055808601520b0c04302c10ad602182b4800f001c2c44347800e16aa139c04304e50cf6021853c85cb001c1724337800e0f02194c00706510076003801c8287001c0a140a78086029a19ac043079506ee02181ba865f010c3b6432b808625ca137c04304dd0c76021839484c3010c130431b80860ec218ac04307450bfe0218baa80e7010c03942f980862bca178c04319390bae0218a82813f010c04f42e180861ae216fc00708410b5602184dc807f001c01f42cd8086314a15ec00705790b1e00383848583010c24942bf8086105a155c00706290a6e00385708533001c1eb41478086051a14bc04316510a560218eb68527010c1bf429180862de2146c04317310a2e0038c3e826b001c09a4239808608e2141c04312b509fe021892684ef010c19e426d80863e5a119c007046509a6003853684cb001c734426380862bc212fc0071e3d09760218e9c84a7001c7634251808636b2127c0431ad909260218d30805b010c016423f808620aa11ec0430f9508be0218cb0845b010c460422980863452113c04316210876021879e8433010c37e421780861e3a108c0431029080e0218c1283ff010c39741fb80861cc20f6c00709e9077e021854683af001c53741d3800e277a0e8c0071389072e003898a8393001c51941c7800e29d20d3c00714cd06760038a7c832b001c5104193800e290a0c5c04315a5054e0038a5c8297010c390413380861952095c0430ca504860218722820f001c4d440f7800e27da074c0430ed6390c448826b089102ce021867f0e4609242e640a3808617fc381887115de21e4563887301460d9c32d40a380862c041b285ff0d72174c1978235199901e6021807880fb010c33c855f175500be339802e8063010c1ea8673151a21cc58087230262183c1f9805f0abe0ac454688790ee22f244398b150c1e092414885d10dda07ec2218718805f04c42e680e3049208a2014c007006200a403e802f046501f600380a300360bec0148159027200c403e81f103ae03fc09d85bd1b7a057411784e3020e220203ec0a301661d2c03e80b3805203fa03ec02908fe006c06e8031031a056409c80f7110e22045f2807d020e138c09d815c80fb001c09c807d0315028e014802f006200a4051847f02b204e407f804301ba06340f882a5016622440748887110204840ca815d09c6041c5ce81ce8243010c00381f101ba062c0c6867309ca041c0d381ce820f008427085bd0e760762074c0070086062c3398b1f067a341c6c9812b01fe13840ca802102ba073c6008973069a07d2059c0070086062c3398b01000a364c27080ff032a00840ae81cf09c603a2051c02901fe001c0218107112221743eb802908fe03740c58031031a19cc0ac8139163e052c4438be5103604cc05181cf054e20ac1a680bd0242056c19a856307fa13a405b85028147001c01480dd02720564018818d020e1f5c42e88910296221c0c58673014609ec10380b3017604340b881cb07ca168a0a5c007008611fc0c58b1f067a03dc09581cf054e20ac1a68120826706740c9412b80860fe40a3815a8243010c0fa82ff095a20b2051cbe5014503de0038043031619cc683872309c20d741d280a30b7a0d4c41d81d9043e213c07b4107800e010c01480dd031600c40c6867302b204e458a8b01000a13e427080ff0146073c074c2a71029028e003818b004201f62de81dd0516076201ec04309ca2052014c007006200a44fe803d0e9604d201ec029145226d40188a2f13fa00f43a5814a807b001c51989b513fa19cc5468873000a279c0778c19133100a60148a03006200a401e804508220e3c038855d07aa2822038c0071419011600385d4807b00c4014803d000e0e3c2958a0907aa27ec20a8315032900f60038a0d00531d2c01e86e3000e00f4095810700621afc0148045078a0c2c261803e807b001c02180310256021c0838439007a1c0c014887310f221c44658a5d14b2297c52a8b0117922b1c5778005067a1f2c0a3889d15e6056c39781510fd601d41d0826304ea255429185eb0dd61dcc0df807080eb010c03a826901d100f600380310256041c00d83c5061600fc05185168053001c043870310e62c545a4807d000a14bc2918329007e15c46478c3f0052010c153870310e62c0419e83f910e22aac5778879158e2f2401e8a83193a02bc5318673028e056c16482ff0dcd02be02184d880fb001c02180870e0621cc58a8b4910e2)) (q (ReplayFast.packedGroup 6 0x7fc4398b01067603bc04081150a46033a03cc023028603343a5807913ae29a405a8ded0046033403c814313ae1d2c53480b508e603d401440b5854e1c0c03e83f3025e21cc4388b0115de2aac11e8d5705d6301a03cc0030e9603340a1833b0046180c547887910e22b1c55580b500f226ac11b89e1037e0a9c171814d020a179a03cca8f10e62c04139823d10e22bbc58c860300fa1a941f981ff0afe01e4153846b15be0d2203cca8f10e22bbc43c8ac70ee22f24457899102b61fac03c40b5951e21cc5808273047a21c45558879158e2c64301807d0e9600a42e481e301aa238c4f082a7059a02d44c680b91e9502d6153815b0c06034405a40d583c62a3c4398b0104e608f44388aef10f22f24301807d06761a9417c83f303fe15fc06a88af066201d429580ee81ab2a3c4398b01047a21c4577887917922c640cb40cd828614140148023000e104406689d714d20a9c06a80d9134221e4438861d03762f245778aab05d616dc2088a6914c208a41a3850c81ab03341b080cd005228ac05c8208819b12e4001841102860cec0118603151e21e44388ac71556068406a89ab13c208dc0df82a71e0603340a6810506650356547887115de21e456386030a0a0cec35282f904c606c417c86030d4a098c0a88a8f10e62c0411e887115de21e45638bc91632051c13b817f054e0e7456f82a101aa06fc16041b182a21f444e782c1073a0a820d0c023151e21cc25c8003028600a40d085b70822001c21d8eb9025629c20d0c1e3151e21cc580823d10e22bbc43c8bc91632180c282833b0d4a0be413180ef028e09dc0bf8197854e2b7c06a417f915e045406741438006050c64783608287000c647874b05b20cec01181431f2a2a3c4388aef10f22b1c30186a505f21dcc131857f066205a6138886c8287022c0144115847a051c13b815a819f05443f5883106020e82060c3a500220eb409b85a5085a1452001c023000e000c4558d83079a26f44e389af0e06326c17c887310e2098c1cd8b0115de03044db8581059626d2060c0031b06271c00383cd1936098c2bc814318aa3632001c00300463e445478873000a27a42918068814b045408b84648007008c00180d910e621e44388b01163200145e48771158e2bbc555823d15c227bc4c98603018209cc03e815b014a2fcc4e481bf1e061d2c04c89f9029a1dcc0dd81f4814b180c03e815b0fd60b6406780798c061a9417c82630afe0e8403c81bd00ea029421f85ea81830364060802881b3232454789a081831044439800513f216dc1c240038052008c0f18003018203644f7800510e61c0c23980f581720d8206ccbf30c062a3c03e812f10e621e44388b01163200145e48aef047a2b844e480cf01ab180c3528d57020103060018029004603044f7800510e61c0c239811706c103063018a8f00fa21cc580800504e60304067c74b13f10306547887316322b84580823d02b61efc4388aef10f22b1c5e480050c06078c01485c90d4a0be4039826307221bac0ab801104ea0f7c0e080b48007078c28280230822000c0608a6913ae03544f740c197e610440038603151e04bc439887910e22c0458c800517922bbc555823d15c227244fc8d57052a0bac35282a1019e0402001c4b918aa0d8420880290046001c5478873000a27e400085b70005006600c80c1002902e6196817101b1008e00382b7000e05fc07a800714c627040b483c512ca21c45558aef10f22b1c3b880b9134a182c0d089db037e065c23582eb058207bc151877903f21b7401141a1991e226a0c0c58307360ce20b4c00702d2226a0bfc74b14ed05a60148007056e0cb40b886f101b318f412b80d8816b05bc0b587a5034202d410640d1838630b417380d1068102e653189f3134a182c05c410182b60b2408086ea8287006c00389bd135a27044d7839705f1040e10a854a81bf06041838138810b16e42a685090be212fc54c8d42800f15ac0d8800680df108c2138a990021001e3a4800680d30dc44da40078436001a007c3b7001d001e003856a8073175c0ff400781b6192c01c875b04b201bc0148069000e0d82034c75b00e200a431a84df00721d6c06f806e800f137c2c9808502d216cc003814300d216dc2dd823a81bf164c15589fd0a5e25dc0b480df0b66147400381030092112c4ca817f0c16198417f41038c4615bc08140398eb600e4507426f832a14ac0e440b193f626544e58a070c1202c432840398072192a10cc531039500e63ad89b10eb600e471641a5834a072201cc75b140a00a4037875b0072096410c86450e05086619d887910e22b1c577899504de0d7a01cc63509be00e400b8427002a0cf403889fd116e139450389cb054e02f410e821900aa224c3ed827d06a10cf634086b685871c0c17f82bf10f221c41b38ac715de081416143358a4e065212cc75b13621d6c03789e3055201c47b6833d13f901be037821b8b6a00a2037c06f0ad504ae5808849029604ac2ad845e80df2f7c6c3875b082a1d6c502875b00e21d6c4fe809d005201bc3ad839513fa0964381852f0c16137c25c8977132a005c10d8427084620fc1ab85bb01950966014875b072a27f4045887115de2f544398b0104ee2aac43c8ac7116e272c5038eaf054e0cd424c84d311a209641b5814882271c0c291860b133501be5ef806f0ad5) (ReplayFast.packedGroup 6 0x144f1801d077227f42c8852f1bd600ec14f89768023000c00381ec8007086c3a580250222000c01680ed000e063423f86a50046009406f81dd050e008c00d80030272167c008806909c205642ae8363057a15e40144025800600dc0c48165000e008c00d80030986009201bc171000603b4003818d08fe1a9401680230036167c08b81dd0b5a081c647831902ba0d746e281590bde136c00180ed000e063423f86a5005a008c2cf8483006a16cc2a181d90af2080c0f58e42805b000c003874b04650096647820680471d2c10d8007000611fc0c6859f04660564011815d004a07840e6402580060564011815d0ad2000c09c8007031a11fc0ac8023005a057407686a50466167c01b854303b201bc0e78067004a07742d6832b03fe07ec0d4858306622e44147885f01e101be076815d09c62c7c2cf82a7017a234411c824f188e224444385630b0616041ad823d0291019e0018075039d00de0018139000e063423f8159004600b4270815d09c603b43528233006e07742d6803500ce01e40e740679b8a040c1188352806b120c01a4025800e000c0c680ed0b5a077409c847f02b2008c01684e102ba1a9458f859f112622443e78b91160233ac20d823d04ee051c012816b02820b14292835d021a05c418c403780de161c01a8dc500ce046c42c8018806b1a1401b402d82ba2c7c2cf82a9000a22440c0832b059608e44434023800e000c0c680ed005a16b40ee80230676056423f86a5046604e42cf80350aba020403b854303b200e44328241081e15fc1988b911c210206272847f0d4a01e6153832e80ef000c00380738b6e08ca01ac33b000e000c0c686a50b3e12e42db854303b209040958847112222140d4402d8046000c0ac8007031a03b411981390b3e00d408680810a86076414380bb03c6141423f86a5163e167c0088079039e12e4153812b017a01dc01687d7108e21744488369064a07fc1508b83096601cc16485ed0f7a158c0e18243049d02060ac806f00ae0a1c03cc4e508fe1a9458f859f0022073c15380790afa15fc03b81f5022a085c4404077838a0e7414640118c7a04dc1d2893b080a004202bc4b90b0e026c0aa403583c61414001815908fe001c0c680ed0d4a08cc09c859f098602e40d581cf0312181401a84b90b6e150c0ec824102561f5c42388910d6608fc15081fe806b167c23f8b1f09ca157403c857d0afe00d430286a5069a01dc0fa87c3022a221c444881b17222f2402b80b5016e1104281407989ca058423f4035843a224a011c00302b211fc003818d01da1a9409c859f040e138400280351122073c0ff81fb09860c5c2bc8391021a10d405d802304f6156c2ae854308ee144a037c6870539008e1548363052d000e10d800300460692014c06f0a29008e3a580790676001c00181c703a2008c1e280d910e22aac5778879158e00a408381a70c060b7c0ce82630af202240c9832b089a06a40404089991e074c0df82b9013101e6003800300461d2c12940238e96001c00181c7034e180c0e88b5705be067403c81930046006c0e98a8f05f2098c153887902a20e742c08ac703de106c616820d09da0942011c00300f2064c0118028810316dc0eb4079800600a405c826e8047045c19a40038046000c00d89bd078a0c2c4c184c3014a00a2011c02300f101d608b811080d301bc0c740238006006c01183c500d200a408881170d7d01a600180c10035008e001830b078a006c03a808900461d2c4c680811489008e0118003003601d40448069000e0334275874b13f21f4c52f8673042e14e2066c74b053502261e284c306161d2c4c6407580d2000c1858309078a008c301801b0d4a00a403a8089108e217444881ff05d21dcc2bf85a713d2045c1028a1303221ef465380b5848e01cc3754089878a001417281171eb901d6352860302ae0014423889103fe15e456e851480d3000c18583c5003610440348075131a049401481171da101d6001801b00d20c2c1e28023000e0004044802900ea16dc51e40898822323c4c285b7007d01a620880030616006c034898d012a3afa034c4110006008c30180070d4a02d406680cf00d2141c04488470bc902261e2801b000a0b9408b808880d31a940ff852300d22242067c3c50036169c08b8746819b1a9430187e905360014423889103fe141c2f240b5878a006c25c8c55031e01bc143407d8cf61b9c12281208007000c4de80798046360c4e38001072a26fa001c00300f23e42028c0190462161a001c0790046014400140758a4603ba028c02900a22a3c4398b0104e6180c03e823d10f22b1c3a58a4511c613ac0b58075083605041284081822e3cda03ac5b7027901465478873160209cc301807d047a21c45778879158e1a9417c82e907e607fc0a888c302b605a40fa40038822000c03c8ebe800701440118a8f00f2000c35282f900ea11340f94075867607cc105887115de1a940ff815110f22b1c4398b010c0601d413b812f144a0ab4116841b01f901d64388aef0d4a07fc0a88873160208f443c8ac7179201d408a815b144a19e4116831d066101d635281ff02a21fac06783a104e2102c03a40518822008c00180791d7e078c5478873160208f44388aef10f22f2458c86030d4a0be404082a708d60b5456f81010cf2051c17f80510dc902064388aef0d4a))) (q (q (ReplayFast.packedGroup 6 0x2c0c141402380f6010403b841100de008a040c0030096003203dc5bd002101e6381889b08b22a347c54077806a07b4037c003002201bc006405f946a017c4f3407583e20bfa037c00300221514004405f80be28ba01ac00300220034008804b01b500460088035071101ae00180bf04f100d601a806b1c5601ac4fe4035800601bc236803500d600442088a0901b221cc58089fd0aba16dc5b1406f806a0044208808700d61c0c4398b0105560a0a035c74b0021018e2778002806b1d24008402385560bfa00dc00713da02cc15840118022006c03840118036283c00d8a050046006c00880630069019e00181ad06222b441c6813f07a234ac088858f1a9a0a1c21a8abf1bb500d600189e3116e281c4fe82ab0586182c4ca846d1c55008e00d81ed0006006c008802314d227e451a803513c20f841578f03135614ac2978a23095e263201aca351b4a02547c9402380362814001801b006a0f84008802300c63ac4438811108da044c4fe4023803600d428280630046182430589fb0036004400189fd132a14bc257897680c716dc0084035806a28ac7c78095157100d601a86bf00c6182c01a81f300060bdc0884063802216dc381887115de21e4563801b0046281c2048507170100d604580108047006c381887910e22b1c5778409140e2df445282e105d9006e001801b034e06743ad82df038e2a3c17c88790722097c563841d036e0a6200dc02314d227e400d875b14ee180c51a84e5006a2784157822e806b148c2978a450076263200dc023146a36943ad802313f229a453b8a8f10e62c040088035146a006c4718bd3028e056c4f082af10f22b1c5e4860300c6288c03389ab05de0a02033c4b914ee238c53481e300ce120c04d8eb914e210ec37386b30591019e001838111cd018e00184951f2500d60118a351b4a00b60148095050d00ae001830f012a253c25c8029035a0e341d6858f1c9e35340648841090601ec1be40238006008c016875b006a01ac015870300c617ca015c87100ce2bbc1cb802a80d700d43ad802d00460044035870303ee0294301889a80d7082c02f889a806b00b401a86bf0006018e0048110806b000c3ad802d00220c3c01a806300c20e0c24683f51a6a2b444a786d7018a07dc4388aef00d301a423b854c80d309b42bc8508806b000c0088023005a1d6c109847b006a17cc381887310f221c45808bc9158e082c2db8aef0be63c4478983e704da0a4c5e9801b046a148c19b8d50806b120c01a84db1e2201a42bc81ff04c6224c1ed876f0a4608ac51f40699c660442021c003035a1502016c003002200b43ad85f3092a010c0018abf0de62c3c28d40438086180c15b404d8496269201ec37f143218844d0402d80461c0c439887115de00b43ad804d00ce0abc268803d197d019e457805f13b5013600180110e0621c4577875b061e00ec4a785b7052615541c885568077000c54f84c309e500b6381887115de14140118011004e1d6c016803b13b600042db89d8805b000c1878095129e00b41c18ad10aa900b60018095061e253c25c8213090616dc149839105e6039c6b3846f06f9008e008802d00463d5a016c00313de182c3018993009a27ca011c0110e0621cc58089e7004623341ae803700060c3c56882cf02f639b2011c127005200da008c0110336004475f80111f1a00447c88023002217fc381887310f221c458a8b01158e2bbc5a480b31eae27fc0c080af003627f2011c0230022066a011c0111f1a00447c880111d7e00440f2875b1135006e2b2836708a50046016801b140600b400d8a0f005a006c5028023005a006c4f185050bfe1c0c4398871162a2bbc5558b490022009c4e5402d804614140d380f7033a054c0e481d30bfe0abc381887310e2084427280268037008c282801b14aa297c4f688cb13aa28a4016887310e22bbc5558011004d00b600187030a5e166c0048980804f0e5c1578aef155600b4489401b803629a451a88e3004d006e011801b0087000c515863f0a5e00244c1403b93de275c1cb82af15de2aac035802d85e2089c016401b804614142ff81e50e0621cc43c8871162a2b1c5778aab1692025c170801b014600ec3ad8043072e0a2a01dc9cf0c3e0abc11f809e806f000c4f381270a5e00244ba402d847e0a82011c02300e2000c0a981a70bfe1c0c4388aef033a1d6c16f8e1903f606dc1c8841c804700b4501802d141e00b4502802d0bfe1c0c4398b150ba62d2401b80a30046010405189fd013a063c0d984230b8a039a01bc9e3005b000c282803b005a295452f89ed11961c0c43c8871158e2bbc102875b14b2227402f82f903fe0e441cd841d054206dc160402d807600b44f7803714d100ee3ad8086806f233c381875b14c6017c014863e805b17fc3818873162a2d240168a35004f27e401385ff0e0621cc58a81e705fe1574011402d8bfe1c0c4398b151692079400d80a3012a1d6c15b402980062afc379818e804b14ac16340238bfe1c0c4398b15160202cc43882ff024236bc1b383bb07ee052427c82b480371d6c194401181461dcc4ea82af12ae029c16680a8800f0aec001c21b0005001620881ec8007000c07f8003000a0bf40088d830822001c5028a0913962a3c1538873007a27f2002c00301fe000c20a8011000e000c6c18071071e28245028a8f10e6) (ReplayFast.packedGroup 6 0x60c001409182ee000a046c1fd0005022e14280028107096c00140819a6a000a03dcd29000501e61c68002800f001c15840719c9e000a037c94f000501a64a3800280c73534001406186f2000a02fc861000501765a0800280b32bec0014057861e000a029c2d7000501461b78002809f06bc0014041835a000a01ec1a3000500ee1908002806b0c44001402f8626000a00bc3270005004600a802f1e9600bc0088037002e16d401e4017802216d400b8011006e00ec004820f13fa14ac01a403b800610dc0084017802216d401786bf005e004401b8009002e083c381887115de00ec0fd85b70a5214ac046403b841e00341c88a050162014c5d28056806f11b4001402f8012283c00180110b6a11b401780090ce900be004841500060024008846d002e083c0178439009627f401ac703001200c600388731602364c466824d09ca157440c845110e22bbc3f9876f001a0cec4e58a05006e0984235877300b215fc0fa87e506d900be0088027097230a200bc4370005004600a8011002d004e00482aa802300440048013006a283c004820f087200ec02582ab006200bc17f403b8012083c2788683055621cc438876f06362c545778b491406002410782bf0fe6206433e8037800e0934006833b13fa28144e582b109ca11ac3b98261025a04a42bf850303be024c0fa4035801a009c00cc0030626251c62780e1001e376a009c01100320024009804b004d00c62de8040805f00bc2918dbe805f266430b8a28804f002420a4013841e0034278868310e62c54580801308a60c541ae805310b201441ac40138006156c01380530025009e501804101e627f200cc009012a1052008c011002f00246814015801201c2009c1e9003211c41e440118012004c20a400980060c8c006836f00120b443f08b7700ca061c1674009800600343ad8011002e00540e4825b0012047200bc00306460dbc2088aff075632940dc80ab05ae0f74063816701850056001875b0022003412d8009002a1bc400b855d0a5600ec1ea8a16802f001c45f8999146a28a401b8030802b000c008800d04b61d6c00b8014804700d446b401780060034008875b04b600240278171064614ac08581090f12020a00ac1f1117e266451a8a29006e28bc46483d50ce621cc58a8b01005e1d8a008c003001a03bc06b811d0e96000c3ad80d7001a03bc008855d0de21afc2958015191e288c4e68a17063e01041ea886505b6015200ac003001a03bc06b875b0a5616f404140118006003407780d70eb61afc29584b903aa020a006c0151c5a005400680110046000c2368015001a004400b8023841e10540318d02802f00546818011002a009c038800d0822005c5048a030ce6008c44089fd09ca057c5528216804f000c05f8415002b1d2c006c00d002e07b2006c003004e003400a40438c0637b200ac027002a044200dc00304260e04030848d1a6a1b5c03480c4802b000c00882fb0036009c4a7801504ce2fc2013c003002a00440138009106500ee4cb8303139900de25889988067136c2db848304da15e47194027800610dc00d40258006084c0308d1a8037000c00a801700220094013800d00350096001802500220bec00a8032804b000c00a8017002204d401b829b007612540128392806f148c09a401b80be215c1868090802b000c00d800d0006035c35f800301ae09bc00d85b50006035c7a58003002e035c152801b0086078c00882fb006e053c02e8893112222545f28b01179201bc25c818f036616f42b0842f0862097400a854906ba068c4bc80fb0e5101be0378d930a5619cc50b406f97a600d45088a290ce62fa409083670abe172c22086e50dda1ab4164405d8006006c00b814f008600dc06b805d023e0f8c2958c69139901762de801a8087000c00d807b0019006e00b8011010201e400d8287002201e417d81630005006e00181ad05f60024473887d00de253c00d83810b7216dc169840709b602b478880430cc2125c02e81e9007215e41ec40798006020400b801100f204d406b80898a56020e1638a228103000c04086bf01ae0442040c00301022b441c1838d00220bec05f8d2b079e10d2040c01700f600fe01f852f026901ee00180d700761afa03cc28b060a00fa037c1d3060a072a02fc107061a072a00bc75b00be1054008807f041e340c009c003002e1904009405f8eb6004402f84bd082a000c14284c080bf017c088800300be0bdc35f405f80061d6c05f8e2c804f26ac186898c8037273c182897a802300442da801b02a601bc0e38a8d10e603dc008802700be074c1578b150b7a09a410884f7039101de006800280df1d24013405f80be06541bd8003032a020c367821880bf02840cd4027803601dc13740238556052a00dc01b0b6a004200dc06f00460a9400d807b00461c0c03c887280371d2c03d802300de0a94381887300f201ec020806f00460a9417f87030036157402f401b80de01ec01182a50e0621cc5808871162a006c35f80e515de004428284b9004e02042e08aa300060c3c17a8afb0a3e0ebc596408182da03e2037c07b00461d6c03c887300de1c0a03cc041162a27ec5018b7113f901be4fd86151405006e0208897062a048409889ed01c6006a02fc8bf00bd00d65768896804700442da803500de004403b841100461164040855d00f2)) (q (ReplayFast.packedGroup 6 0x6c01e81850b7e032a00dc03b00b9006600780050012003400a80010022004c06e8017039e11fc1bb8c69072e22441a1886502322c04424848104ba0d940c5836700b60524112882f0486159a00bc00b0b6a000407f800d000a005400880010016005c23f80571b7a2c8c0ed801902b2364c4408aef199e2a8c0ae40198016004c02b80171b7a076c1d2806100a200841a98df9015606e40658c0f1a56014a00bc00b0b6a000407f800f00020044004800b00260034002801509c2005c00c80dd08fe0ddc02b817d094a0564272855d1b26221c444888117ca21540878b6f026609242bf82230442118c19f817902760d9c40981f1008e0a4200cc013001e00040028011002a11fc1bb815d199e13ac1a14017800213840ac8017005a03fa00bc013001e000400a800500120044006847f06ee05742718343065606043e482cb110e222410e8855068a04ca008c00f00020762007c5bd0015003600a80050016000433985b501b9002e00080ff0e96004c0008015000a03b423f82330d4a003c0c48605001600340e7801d0a860764008805f00360772008c001002a00140e786a509c201b41cb8acd10ca14fc069400d80020054005800f031203b423f86a5001a048c0ae400d8002004c1198057001e03b400e80230002062423f805f09c2005c0ae84c3050d002e0008013000a005400480ed001e0624302847f0d4a00742a181d90032077400581cf001a2f3c4238ac717222c0444a885f05260d3467186670dca2f14619827500220eea005c00500260054000801d03b2150c007818901da11fc352802502ba2ef400b884709c22124028800b06a5009600980010466006402b80238b76155200cc01300020054002800901da003c0c4801d03b211fc2a1860504821a94119805f09c2005c0ae802b039e16546308397099e224404780d3160211a46198bd30695005e0098001000a005400485430c0a07641208419177a31641448846801f004c0008015000a03b423f86a50466003c00b81cf003a076400c81dd0b5a006e5e78455001900660098001000a150c02f806d00aa056200bc015000a004c000800f01da11fc3528233003a150c0ec81590aba0784432815d07222c3c02c400f8026000400a800501da11fc352823302b200640ae84e3002e00740ec801b039e008c270805f03ba16b45e78847158e2e44580889510be051c0a5834d19c6003a011c005002a1a941a18c6080370004009801d0466015c012801b00a2018401385770101006e0008013000a002400a823300ae0094037847f002e00740ec80ed004616b412081dd02b200640ae84e308721a94270834306ea0a4c00d818102f20a2423d881310ba11e2012c0010026001400a8233004603b400e81d902b200640ae84e308fe1a94041802509c20d0c019402380ae017c020803700f201c403780c90906021200ec013000201ca00bc013000a000400b82328033000425c8029039e00642db81d9003a010401b803b00c606ca00ec0150002001423f86a503ba16b45e7812b108d006600980050002005e2db8542802b004c000818c802700042b5400f800a00242b2801102de1ee400780e88023001400485630aca056a007c5830b0207d2006c52d03fd002e10f81328013000458f40058b3e0006000800500ed000600980010016003402f875b0011002e00080110bfe0052000c005034a00340008411001e0014005802f003a005c73d8873160200641ae808d01920d541de825501d604445ae82868033114c2a78120802f1d24000400b8e96000600281a50002003c005800f000a12f4033807e80170014006805f00462fc2000c00500ee000401780170e0621e45638bc910e62124580800d0676238c5348eb914e229dc21d82ff02422ad4099827f00fa04c413584810289000601780170e06003c006800100be0064297800a805f16dc007400b801628ba000ca05140e0004504402780ca013c03d4023801a01440028501010100664388aef10f22b1c002800d067626344c183731309003e00281a5000a01dc01180190822003c002874b097a009c155831a804f001415b86730021008e3a48019800a00fc00bc75b00250056002836080230014100400f80221d2c20880050e9200542ae8111000a003c15b852f00fe0f544c0401580221d2c4fe40118022004e0028e2c801f003401a8be3001e001429d82868023003407780050a5e1d6c42b898c800b001400a400b945628d40008a2c800b009c00285b5001500160088013000a0026021804c800b002c2dd80050b7216442544005801233cc0048011001601ac0028013041e1c0c4fe80090062283a009c0370017002c004804b1a05002e00c8093001200bc00582ab00e9002e0048d03012600240088019005e004c0a5888713fa1394295808717ca008c4448bc917220bfc50480450b221414024847d02ea005c5018a051b5e05cc12783f705660b7400585e90ffe06d200bc03d0022021c004814b110e22245e48b911412005c4eb85c5140e1a842f38c1b1dad01160088009008900be008808904ca00bc2c880688113004437886730b3901a62e2847c805f00444ae80110012209a00cc011001a00bc00c8069189e0384045800f077225a42d2851d0862022409a40938022104400481ec80eb0024008820f00e900463a480108007) (q (ReplayFast.packedGroup 2 0xddc0ac80390afa073c2ae8865073a15fc0f78d931112215406e8249003e0152001c00b0b6a000407f8001002600140068011002a006427080dd08fe056400d81dd03e2067c0018199000e2224440885515de0242003c0010022003c0098005001203745f5825d0aca001a00dc00100321384005800f00a2) (ReplayFast.packedGroup 0 0x407f874b001616d4009800f0002005400680050022002423f8003002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2475526 : (runProg 6 (evenMask 217) (s2475526,get4 s2475526 0) p2475526).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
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
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1323 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1324 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1816 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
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
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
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
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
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
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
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
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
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
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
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
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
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
  intro h32 h44 h58 h59 h106 h112 h113 h125 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u108 := (R u44 Z2223 44)
  have u48 := (R u112 Z2435 112)
  have u49 := (R u113 Z2488 113)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2475526 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3654,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z981,(R Z4093 u32 32),Z981,Z981⟩,Z1716,Z2651⟩,⟨⟨(R u71 Z309 71),Z3873,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1150 71),(R u6 Z1914 6),Z2780⟩,⟨⟨Z561,Z3955,Z561,Z561⟩,Z1379,(R u44 Z2130 44),(R u44 Z3072 44)⟩,⟨⟨(R Z814 u49 49),Z4025,(R Z814 u49 49),(R Z814 u49 49)⟩,Z1518,Z2399,Z3376⟩⟩,⟨⟨⟨Z35,Z3725,Z35,Z35⟩,⟨Z1013,Z4111,Z1013,Z1013⟩,Z1773,Z2667⟩,⟨⟨(R u1 Z373 1),Z3901,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1212,(R u70 Z1951 70),Z2807⟩,⟨⟨Z625,Z3973,Z625,Z625⟩,Z1412,(R u44 Z2225 44),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z868,Z4042,Z868,Z868⟩,(R Z1555 u32 32),Z2424,Z3489⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3780,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u6 Z1065 6),Z4129,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u44 Z1810 44),Z2692⟩,⟨⟨Z448,(R Z3918 u106 106),Z448,Z448⟩,Z1283,(R u71 Z2000 71),Z2835⟩,⟨⟨(R u70 Z677 70),(R Z3989 u32 32),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1431,Z2283,(R u128 Z3291 128)⟩,⟨⟨Z911,Z4059,Z911,Z911⟩,Z1579,(R u121 (R u113 Z2529 113) 121),Z3547⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3829,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1105,Z4153,Z1105,Z1105⟩,Z1857,Z2753⟩,⟨⟨Z510,Z3936,Z510,Z510⟩,Z1333,Z2060,Z2860⟩,⟨⟨(R u71 Z730 71),Z4008,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1487,Z2339,Z3318⟩,⟨⟨Z950,Z4076,Z950,Z950⟩,(R u1 Z1644 1),Z2594,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3668,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z990,(R Z4098 u32 32),Z990,Z990⟩,(R Z1741 u106 106),Z2655⟩,⟨⟨(R u71 Z313 71),Z3877,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1156 71),(R u6 Z1921 6),Z2787⟩,⟨⟨(R Z578 u108 108),Z3959,(R Z578 u108 108),(R Z578 u108 108)⟩,Z1390,(R u44 Z2177 44),(R u57 Z3106 57)⟩,⟨⟨(R u65 Z830 65),Z4029,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1526,(R u112 Z2410 112),Z3384⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3737,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z1027 u5 5),(R Z4116 u106 106),(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1778,Z2679⟩,⟨⟨(R u1 Z386 1),Z3906,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u57 Z1223 57),(R u7 Z1965 7),Z2813⟩,⟨⟨(R u6 Z641 6),Z3977,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1416,(R u44 Z2233 44),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z882,Z4046,Z882,Z882⟩,Z1563,(R u128 (R u112 Z2464 112) 128),Z3501⟩⟩,⟨⟨⟨Z187,Z3787,Z187,Z187⟩,⟨(R u6 Z1074 6),Z4134,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1828,Z2696⟩,⟨⟨(R Z469 u106 106),Z3922,(R Z469 u106 106),(R Z469 u106 106)⟩,(R Z1294 u58 58),Z2005,Z2840⟩,⟨⟨(R u7 Z700 7),(R Z3993 u106 106),(R u7 Z700 7),(R u7 Z700 7)⟩,Z1451,Z2302,(R u128 (R u112 Z3298 112) 128)⟩,⟨⟨Z921,Z4063,Z921,Z921⟩,Z1585,Z2541,Z3560⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3837,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u7 Z1118 7),Z4157,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1874 u5 5),Z2758⟩,⟨⟨Z519,Z3942,Z519,Z519⟩,(R Z1347 u59 59),(R u57 Z2074 57),(R Z2883 u64 64)⟩,⟨⟨(R u112 Z772 112),Z4012,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1499,(R u112 Z2357 112),Z3327⟩,⟨⟨Z955,Z4080,Z955,Z955⟩,(R u65 Z1670 65),(R (R Z2618 u49 49) u59 59),Z3606⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3691,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z996,(R Z4102 u106 106),Z996,Z996⟩,(R Z1745 u106 106),Z2659⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3882,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1176,(R u70 Z1935 70),Z2796⟩,⟨⟨Z596,Z3965,Z596,Z596⟩,Z1403,(R Z2196 u59 59),(R u57 Z3116 57)⟩,⟨⟨Z846,Z4033,Z846,Z846⟩,Z1534,(R u112 Z2414 112),Z3390⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3752,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1039,(R Z4120 u106 106),Z1039,Z1039⟩,Z1789,Z2683⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3910,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u57 Z1231 57),(R u7 Z1974 7),Z2818⟩,⟨⟨(R u6 Z653 6),Z3981,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1420,(R u44 Z2243 44),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z892,(R Z4050 u32 32),Z892,Z892⟩,Z1567,(R u128 (R u112 Z2477 112) 128),Z3515⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3803,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u70 Z1089 70),Z4138,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1837,Z2704⟩,⟨⟨Z480,Z3928,Z480,Z480⟩,(R (R Z1318 u89 89) u122 122),(R Z2033 u48 48),Z2849⟩,⟨⟨(R u7 Z706 7),Z3997,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1468,(R (R Z2323 u105 105) u125 125),(R u128 Z3305 128)⟩,⟨⟨Z928,Z4067,Z928,Z928⟩,(R u128 Z1620 128),(R Z2567 u58 58),Z3568⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3858,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u7 Z1127 7),Z4161,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1886,Z2762⟩,⟨⟨Z525,Z3946,Z525,Z525⟩,(R (R Z1370 u89 89) u123 123),(R u57 Z2083 57),(R u128 Z2890 128)⟩,⟨⟨(R u112 Z784 112),Z4016,(R u112 Z784 112),(R u112 Z784 112)⟩,Z1509,Z2365,Z3335⟩,⟨⟨Z966,Z4085,Z966,Z966⟩,(R u113 (R u65 Z1682 65) 113),(R u113 Z2624 113),Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3708,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1001,Z4107,Z1001,Z1001⟩,Z1754,Z2663⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3886,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1194,(R u70 Z1944 70),Z2802⟩,⟨⟨Z613,Z3969,Z613,Z613⟩,Z1407,(R (R (R Z2219 u105 105) u108 108) u123 123),(R u57 Z3123 57)⟩,⟨⟨Z858,(R Z4037 u106 106),Z858,Z858⟩,Z1549,Z2419,Z3441⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3763,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1051 u69 69),Z4125,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1799,Z2687⟩,⟨⟨Z433,(R Z3914 u32 32),Z433,Z433⟩,Z1237,(R u71 Z1993 71),Z2823⟩,⟨⟨(R u70 Z668 70),Z3985,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1427,Z2277,(R u128 Z3246 128)⟩,⟨⟨Z902,Z4054,Z902,Z902⟩,Z1573,(R u121 (R u113 Z2522 113) 121),Z3524⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3825,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u70 Z1097 70),Z4149,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1849 u108 108),Z2724⟩,⟨⟨Z503,Z3932,Z503,Z503⟩,Z1322,Z2043,Z2855⟩,⟨⟨(R u71 Z723 71),Z4003,(R u71 Z723 71),(R u71 Z723 71)⟩,(R (R Z1479 u89 89) u125 125),(R (R Z2328 u105 105) u125 125),(R u128 (R u112 Z3309 112) 128)⟩,⟨⟨Z935,Z4072,Z935,Z935⟩,(R u128 Z1629 128),Z2579,Z3575⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3862,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u71 Z1142 71),Z4165,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1901 u69 69),Z2767⟩,⟨⟨Z554,Z3950,Z554,Z554⟩,(R (R Z1374 u89 89) u123 123),Z2122,(R u57 Z2925 57)⟩,⟨⟨(R u1 Z798 1),Z4020,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1513,Z2382,Z3353⟩,⟨⟨Z976,Z4089,Z976,Z976⟩,Z1705,(R Z2645 u123 123),Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3661,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z984,(R Z4095 u32 32),Z984,Z984⟩,Z1720,Z2652⟩,⟨⟨(R u71 Z310 71),Z3874,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1152 71),(R u6 Z1915 6),Z2782⟩,⟨⟨(R Z575 u108 108),Z3956,(R Z575 u108 108),(R Z575 u108 108)⟩,Z1384,(R Z2142 u58 58),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨(R u65 Z821 65),Z4026,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1519,Z2401,Z3378⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3730,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1019,Z4112,Z1019,Z1019⟩,Z1774,Z2675⟩,⟨⟨(R u1 Z377 1),Z3902,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1213,Z1952,Z2808⟩,⟨⟨(R Z627 u69 69),Z3974,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1413,(R u44 Z2226 44),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z873,Z4043,Z873,Z873⟩,(R Z1558 u32 32),Z2425,Z3491⟩⟩,⟨⟨⟨Z161,Z3783,Z161,Z161⟩,⟨(R u6 Z1067 6),Z4130,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1812,Z2693⟩,⟨⟨Z450,Z3919,Z450,Z450⟩,(R Z1291 u58 58),(R u71 Z2002 71),Z2836⟩,⟨⟨(R u70 Z679 70),(R Z3990 u32 32),(R u70 Z679 70),(R u70 Z679 70)⟩,Z1433,Z2297,(R u128 (R u112 Z3293 112) 128)⟩,⟨⟨Z913,Z4060,Z913,Z913⟩,Z1581,(R u121 (R u113 Z2531 113) 121),Z3550⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3830,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1110,Z4154,Z1110,Z1110⟩,Z1860,Z2754⟩,⟨⟨Z512,Z3937,Z512,Z512⟩,(R Z1344 u59 59),(R u57 Z2067 57),Z2863⟩,⟨⟨(R u71 Z732 71),Z4009,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1488,Z2346,Z3319⟩,⟨⟨Z951,(R Z4077 u32 32),Z951,Z951⟩,(R u1 Z1647 1),Z2601,Z3596⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3670,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z991,(R Z4099 u32 32),Z991,Z991⟩,Z1742,Z2656⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3879,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1158,(R u6 Z1923 6),Z2788⟩,⟨⟨(R Z579 u108 108),Z3960,(R Z579 u108 108),(R Z579 u108 108)⟩,Z1391,Z2181,(R u57 Z3110 57)⟩,⟨⟨(R u113 (R u65 Z834 65) 113),Z4030,(R u113 (R u65 Z834 65) 113),(R u113 (R u65 Z834 65) 113)⟩,Z1528,(R u112 Z2411 112),Z3385⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3739,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1032,(R Z4117 u106 106),Z1032,Z1032⟩,Z1780,Z2680⟩,⟨⟨(R u65 Z396 65),Z3907,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u57 Z1225 57),(R u7 Z1967 7),Z2814⟩,⟨⟨(R u6 Z642 6),Z3978,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1417,(R u44 Z2237 44),Z3211⟩,⟨⟨Z884,Z4047,Z884,Z884⟩,Z1564,(R u128 (R u112 Z2469 112) 128),Z3505⟩⟩,⟨⟨⟨Z188,Z3789,Z188,Z188⟩,⟨(R u6 Z1076 6),Z4135,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1829,Z2697⟩,⟨⟨(R Z472 u106 106),Z3925,(R Z472 u106 106),(R Z472 u106 106)⟩,Z1307,Z2011,Z2844⟩,⟨⟨(R u7 Z701 7),(R Z3994 u106 106),(R u7 Z701 7),(R u7 Z701 7)⟩,Z1453,Z2306,(R u128 (R u112 Z3300 112) 128)⟩,⟨⟨Z924,(R Z4064 u32 32),Z924,Z924⟩,Z1586,(R (R Z2562 u49 49) u58 58),Z3563⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3839,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u7 Z1122 7),Z4158,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1875 u5 5),Z2759⟩,⟨⟨Z521,Z3943,Z521,Z521⟩,(R Z1348 u59 59),(R u57 Z2076 57),(R Z2884 u64 64)⟩,⟨⟨(R u112 Z775 112),Z4013,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1500,(R u112 Z2358 112),Z3328⟩,⟨⟨Z956,Z4081,Z956,Z956⟩,(R u65 Z1673 65),(R Z2619 u59 59),Z3608⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3696,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z998,Z4103,Z998,Z998⟩,Z1746,Z2660⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3883,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R Z1184 u32 32),(R u70 Z1938 70),Z2797⟩,⟨⟨Z599,Z3966,Z599,Z599⟩,Z1404,Z2214,(R u57 Z3117 57)⟩,⟨⟨Z847,Z4034,Z847,Z847⟩,Z1545,(R u112 Z2415 112),Z3417⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3754,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1041,(R Z4121 u106 106),Z1041,Z1041⟩,Z1794,Z2684⟩,⟨⟨Z421,Z3911,Z421,Z421⟩,(R u57 Z1232 57),(R u7 Z1976 7),Z2819⟩,⟨⟨(R u70 Z661 70),Z3982,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1421,(R (R u44 Z2248 44) u48 48),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z894,Z4051,Z894,Z894⟩,Z1569,(R u112 (R Z2483 u108 108) 112),Z3517⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3805,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u70 Z1091 70),Z4139,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1841,(R Z2721 u49 49)⟩,⟨⟨Z490,Z3929,Z490,Z490⟩,(R (R Z1319 u89 89) u122 122),Z2038,Z2850⟩,⟨⟨(R u71 Z714 71),Z3998,(R u71 Z714 71),(R u71 Z714 71)⟩,(R (R Z1476 u89 89) u125 125),(R (R Z2325 u105 105) u125 125),(R u128 (R u112 Z3306 112) 128)⟩,⟨⟨Z929,Z4068,Z929,Z929⟩,(R u128 Z1623 128),(R u113 Z2568 113),Z3570⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3859,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u7 Z1129 7),Z4162,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1889,Z2764⟩,⟨⟨Z526,Z3947,Z526,Z526⟩,(R (R Z1371 u89 89) u123 123),Z2086,(R u128 Z2896 128)⟩,⟨⟨Z786,Z4017,Z786,Z786⟩,Z1510,(R u112 Z2369 112),Z3339⟩,⟨⟨Z969,Z4086,Z969,Z969⟩,Z1693,(R u113 Z2632 113),Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3710,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1002,Z4108,Z1002,Z1002⟩,Z1760,Z2664⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3895,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1196,(R u70 Z1947 70),Z2803⟩,⟨⟨Z616,Z3970,Z616,Z616⟩,Z1409,(R (R (R Z2220 u105 105) u108 108) u123 123),(R u57 Z3124 57)⟩,⟨⟨Z860,Z4038,Z860,Z860⟩,Z1550,Z2420,Z3443⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3775,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1053 u69 69),Z4126,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1800,Z2688⟩,⟨⟨Z437,Z3915,Z437,Z437⟩,Z1269,(R u71 Z1994 71),Z2824⟩,⟨⟨(R u70 Z670 70),Z3986,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1428,Z2278,(R u128 Z3247 128)⟩,⟨⟨Z903,Z4056,Z903,Z903⟩,Z1575,(R u121 (R u113 Z2523 113) 121),Z3525⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3826,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u70 Z1100 70),Z4150,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1850 u108 108),(R Z2726 u49 49)⟩,⟨⟨Z504,Z3933,Z504,Z504⟩,Z1323,(R u112 Z2048 112),Z2856⟩,⟨⟨(R u71 Z726 71),Z4004,(R u71 Z726 71),(R u71 Z726 71)⟩,(R (R Z1480 u89 89) u125 125),Z2329,(R u128 (R u112 Z3310 112) 128)⟩,⟨⟨Z939,Z4073,Z939,Z939⟩,(R u128 Z1633 128),Z2580,Z3579⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3864,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u71 Z1144 71),Z4166,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1905,Z2768⟩,⟨⟨Z555,Z3951,Z555,Z555⟩,Z1375,Z2124,(R u57 Z2928 57)⟩,⟨⟨(R u1 Z800 1),(R Z4021 u106 106),(R u1 Z800 1),(R u1 Z800 1)⟩,Z1514,Z2394,Z3372⟩,⟨⟨Z977,(R Z4090 u32 32),Z977,Z977⟩,Z1707,Z2647,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3663,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z985,(R Z4096 u32 32),Z985,Z985⟩,Z1722,Z2653⟩,⟨⟨(R u71 Z311 71),Z3875,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1153 71),(R u6 Z1918 6),Z2785⟩,⟨⟨(R Z576 u108 108),(R Z3957 u106 106),(R Z576 u108 108),(R Z576 u108 108)⟩,Z1385,Z2170,(R u128 Z3096 128)⟩,⟨⟨(R u65 Z824 65),Z4027,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1520,(R Z2404 u48 48),Z3380⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3733,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1022,(R Z4113 u106 106),Z1022,Z1022⟩,Z1775,Z2677⟩,⟨⟨(R u1 Z379 1),Z3904,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1215,Z1958,Z2811⟩,⟨⟨(R Z628 u69 69),Z3975,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1414,(R u44 Z2227 44),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z875,Z4044,Z875,Z875⟩,Z1561,Z2427,Z3495⟩⟩,⟨⟨⟨Z162,Z3784,Z162,Z162⟩,⟨(R u6 Z1071 6),Z4131,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u44 Z1816 44),Z2694⟩,⟨⟨Z453,Z3920,Z453,Z453⟩,(R Z1292 u58 58),(R u71 Z2003 71),Z2838⟩,⟨⟨Z686,Z3991,Z686,Z686⟩,Z1439,Z2299,(R u128 (R u112 Z3296 112) 128)⟩,⟨⟨Z916,Z4061,Z916,Z916⟩,Z1582,(R u121 (R u113 Z2532 113) 121),Z3551⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3833,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u7 Z1113 7),Z4155,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1866,Z2755⟩,⟨⟨Z513,Z3938,Z513,Z513⟩,(R Z1345 u59 59),(R u57 Z2070 57),(R Z2880 u64 64)⟩,⟨⟨Z735,Z4010,Z735,Z735⟩,Z1490,Z2348,Z3320⟩,⟨⟨Z952,Z4078,Z952,Z952⟩,(R u1 Z1653 1),(R (R Z2615 u49 49) u59 59),Z3599⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3689,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z993,(R Z4100 u32 32),Z993,Z993⟩,(R Z1743 u106 106),Z2657⟩,⟨⟨Z315,Z3880,Z315,Z315⟩,Z1163,(R u6 Z1924 6),Z2791⟩,⟨⟨Z580,Z3961,Z580,Z580⟩,Z1395,Z2183,(R u57 Z3111 57)⟩,⟨⟨(R u113 (R u65 Z837 65) 113),Z4031,(R u113 (R u65 Z837 65) 113),(R u113 (R u65 Z837 65) 113)⟩,Z1531,(R u112 Z2412 112),Z3386⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3746,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1034,(R Z4118 u106 106),Z1034,Z1034⟩,Z1783,Z2681⟩,⟨⟨(R u65 Z399 65),Z3908,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u57 Z1226 57),(R u7 Z1968 7),Z2815⟩,⟨⟨(R u6 Z650 6),Z3979,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1418,(R u44 Z2238 44),Z3231⟩,⟨⟨Z886,Z4048,Z886,Z886⟩,Z1565,(R u128 (R u112 Z2471 112) 128),Z3509⟩⟩,⟨⟨⟨Z189,Z3792,Z189,Z189⟩,⟨(R u6 Z1077 6),Z4136,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1831,Z2698⟩,⟨⟨Z474,Z3926,Z474,Z474⟩,(R Z1316 u89 89),Z2017,Z2846⟩,⟨⟨(R u7 Z703 7),Z3995,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1457,Z2311,(R u128 (R u112 Z3302 112) 128)⟩,⟨⟨Z925,Z4065,Z925,Z925⟩,Z1614,(R (R Z2563 u49 49) u58 58),Z3564⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3841,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u7 Z1124 7),Z4159,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1880,Z2760⟩,⟨⟨Z522,Z3944,Z522,Z522⟩,Z1353,(R u57 Z2080 57),(R Z2885 u64 64)⟩,⟨⟨Z777,Z4014,Z777,Z777⟩,(R Z1502 u32 32),(R u112 Z2359 112),Z3331⟩,⟨⟨Z962,Z4083,Z962,Z962⟩,(R u113 (R u65 Z1676 65) 113),(R (R Z2620 u49 49) u59 59),Z3610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3706,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z999,Z4104,Z999,Z999⟩,Z1749,Z2661⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3884,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1187 u32 32),(R u70 Z1940 70),Z2800⟩,⟨⟨(R Z601 u5 5),Z3967,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1405,(R (R (R Z2217 u105 105) u108 108) u123 123),(R u57 Z3118 57)⟩,⟨⟨Z854,(R Z4035 u32 32),Z854,Z854⟩,Z1546,(R u112 Z2416 112),Z3424⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3756,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1045,(R Z4122 u106 106),Z1045,Z1045⟩,Z1795,Z2685⟩,⟨⟨Z424,Z3912,Z424,Z424⟩,(R u57 Z1234 57),(R u7 Z1978 7),Z2820⟩,⟨⟨(R u70 Z664 70),Z3983,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1422,(R (R u44 Z2249 44) u48 48),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z896,(R Z4052 u106 106),Z896,Z896⟩,Z1571,(R u121 (R u113 Z2516 113) 121),Z3519⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3806,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u70 Z1093 70),Z4147,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1846 u108 108),(R Z2722 u49 49)⟩,⟨⟨Z496,Z3930,Z496,Z496⟩,(R (R Z1320 u89 89) u122 122),(R u112 Z2039 112),Z2853⟩,⟨⟨(R u71 Z717 71),Z4001,(R u71 Z717 71),(R u71 Z717 71)⟩,(R (R Z1477 u89 89) u125 125),(R Z2326 u125 125),(R u128 (R u112 Z3307 112) 128)⟩,⟨⟨Z931,Z4070,Z931,Z931⟩,(R u128 Z1626 128),(R u113 Z2570 113),Z3572⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3860,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u7 Z1130 7),Z4163,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1892,Z2765⟩,⟨⟨Z527,Z3948,Z527,Z527⟩,(R (R Z1372 u89 89) u123 123),(R u44 Z2118 44),Z2908⟩,⟨⟨Z792,Z4018,Z792,Z792⟩,Z1511,(R u112 Z2371 112),Z3341⟩,⟨⟨Z973,Z4087,Z973,Z973⟩,Z1699,(R u113 Z2633 113),Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3719,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1003,Z4109,Z1003,Z1003⟩,Z1763,Z2665⟩,⟨⟨Z368,Z3897,Z368,Z368⟩,Z1200,(R u70 Z1949 70),Z2805⟩,⟨⟨Z618,Z3971,Z618,Z618⟩,Z1410,(R (R Z2221 u108 108) u123 123),Z3158⟩,⟨⟨Z863,Z4039,Z863,Z863⟩,Z1552,Z2421,Z3446⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3776,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u6 Z1060 6),Z4127,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u44 Z1804 44),Z2689⟩,⟨⟨Z440,Z3916,Z440,Z440⟩,Z1274,(R u71 Z1997 71),Z2829⟩,⟨⟨(R u70 Z673 70),Z3987,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1429,Z2280,Z3257⟩,⟨⟨Z905,Z4057,Z905,Z905⟩,Z1576,(R u121 (R u113 Z2525 113) 121),Z3545⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3827,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u70 Z1102 70),Z4151,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1851 u108 108),(R u113 Z2745 113)⟩,⟨⟨Z506,Z3934,Z506,Z506⟩,Z1324,Z2049,Z2857⟩,⟨⟨(R u71 Z727 71),Z4005,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1481,Z2335,(R u128 Z3312 128)⟩,⟨⟨Z942,Z4074,Z942,Z942⟩,Z1634,Z2583,Z3589⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3866,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u71 Z1146 71),Z4167,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u6 Z1909 6),Z2770⟩,⟨⟨Z556,(R Z3953 u32 32),Z556,Z556⟩,Z1377,Z2126,(R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59)⟩,⟨⟨(R u1 Z804 1),Z4022,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1516,Z2396,Z3373⟩,⟨⟨Z979,(R (R Z4091 u32 32) u106 106),Z979,Z979⟩,Z1710,Z2648,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3665,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z986,(R Z4097 u32 32),Z986,Z986⟩,Z1731,Z2654⟩,⟨⟨(R u71 Z312 71),Z3876,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1155 71),(R u6 Z1920 6),Z2786⟩,⟨⟨(R Z577 u108 108),(R Z3958 u106 106),(R Z577 u108 108),(R Z577 u108 108)⟩,Z1389,(R u44 Z2175 44),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨(R u113 (R u65 Z828 65) 113),Z4028,(R u113 (R u65 Z828 65) 113),(R u113 (R u65 Z828 65) 113)⟩,Z1525,(R u112 Z2409 112),Z3382⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3735,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z1025 u5 5),(R Z4114 u106 106),(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1777,Z2678⟩,⟨⟨(R u1 Z383 1),Z3905,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u57 Z1220 57),(R u7 Z1962 7),Z2812⟩,⟨⟨(R u6 Z638 6),Z3976,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1415,(R u44 Z2231 44),(R u128 Z3199 128)⟩,⟨⟨Z880,Z4045,Z880,Z880⟩,Z1562,Z2434,Z3500⟩⟩,⟨⟨⟨Z163,Z3786,Z163,Z163⟩,⟨(R u6 Z1073 6),Z4133,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1822,Z2695⟩,⟨⟨Z459,Z3921,Z459,Z459⟩,(R Z1293 u58 58),(R u71 Z2004 71),Z2839⟩,⟨⟨(R u7 Z697 7),Z3992,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1450,Z2301,(R u128 Z3297 128)⟩,⟨⟨Z919,Z4062,Z919,Z919⟩,Z1583,(R u113 Z2537 113),Z3555⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3835,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u7 Z1116 7),Z4156,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1869,Z2756⟩,⟨⟨Z516,Z3940,Z516,Z516⟩,(R Z1346 u59 59),(R u57 Z2072 57),(R Z2881 u64 64)⟩,⟨⟨Z771,Z4011,Z771,Z771⟩,Z1491,(R Z2351 u48 48),Z3321⟩,⟨⟨Z953,(R Z4079 u106 106),Z953,Z953⟩,(R u1 Z1655 1),(R (R Z2616 u49 49) u59 59),Z3602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3690,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z995,(R Z4101 u32 32),Z995,Z995⟩,(R Z1744 u106 106),Z2658⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3881,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1170,(R u6 Z1925 6),Z2792⟩,⟨⟨Z590,Z3962,Z590,Z590⟩,Z1402,Z2188,(R u57 Z3112 57)⟩,⟨⟨Z845,Z4032,Z845,Z845⟩,Z1533,(R u112 Z2413 112),Z3388⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3749,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1035,(R Z4119 u106 106),Z1035,Z1035⟩,Z1786,Z2682⟩,⟨⟨(R u65 Z405 65),Z3909,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u57 Z1229 57),(R u7 Z1971 7),Z2817⟩,⟨⟨(R u6 Z651 6),Z3980,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1419,(R u44 Z2239 44),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z889,Z4049,Z889,Z889⟩,Z1566,(R u128 (R u112 Z2475 112) 128),Z3512⟩⟩,⟨⟨⟨Z190,Z3801,Z190,Z190⟩,⟨(R u70 Z1086 70),Z4137,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1835,Z2700⟩,⟨⟨Z477,Z3927,Z477,Z477⟩,(R (R Z1317 u89 89) u122 122),Z2023,Z2847⟩,⟨⟨(R u7 Z704 7),Z3996,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1462,Z2317,(R u128 (R u112 Z3304 112) 128)⟩,⟨⟨Z926,(R Z4066 u106 106),Z926,Z926⟩,(R u128 Z1617 128),(R (R Z2565 u49 49) u58 58),Z3566⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3854,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u7 Z1126 7),Z4160,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1883,Z2761⟩,⟨⟨Z524,Z3945,Z524,Z524⟩,Z1365,(R u57 Z2081 57),(R u128 Z2887 128)⟩,⟨⟨(R u112 Z778 112),Z4015,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1508,Z2363,Z3333⟩,⟨⟨Z964,Z4084,Z964,Z964⟩,(R u65 Z1679 65),(R u113 Z2623 113),Z3611⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3707,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1000,Z4106,Z1000,Z1000⟩,Z1752,Z2662⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3885,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1189 u32 32),(R u70 Z1941 70),Z2801⟩,⟨⟨(R Z602 u5 5),Z3968,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1406,(R (R Z2218 u105 105) u108 108),(R u57 Z3122 57)⟩,⟨⟨Z856,Z4036,Z856,Z856⟩,Z1547,(R u112 Z2418 112),Z3425⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3757,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1048,Z4123,Z1048,Z1048⟩,Z1798,Z2686⟩,⟨⟨Z431,(R Z3913 u32 32),Z431,Z431⟩,(R u57 Z1235 57),(R u71 Z1988 71),Z2821⟩,⟨⟨(R u70 Z667 70),Z3984,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1426,Z2276,(R u128 Z3245 128)⟩,⟨⟨Z898,Z4053,Z898,Z898⟩,Z1572,(R u121 (R u113 Z2519 113) 121),Z3521⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3823,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u70 Z1095 70),Z4148,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1847 u108 108),(R Z2723 u49 49)⟩,⟨⟨Z501,Z3931,Z501,Z501⟩,(R Z1321 u122 122),(R u112 Z2042 112),Z2854⟩,⟨⟨(R u71 Z720 71),Z4002,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1478 u125 125),(R (R Z2327 u105 105) u125 125),(R u128 Z3308 128)⟩,⟨⟨Z933,Z4071,Z933,Z933⟩,(R u128 Z1628 128),(R u113 Z2571 113),Z3574⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3861,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u71 Z1139 71),Z4164,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1895,Z2766⟩,⟨⟨(R u44 Z531 44),Z3949,(R u44 Z531 44),(R u44 Z531 44)⟩,(R Z1373 u123 123),(R u44 Z2119 44),(R u57 Z2924 57)⟩,⟨⟨(R u1 Z795 1),(R Z4019 u32 32),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1512,(R Z2380 u106 106),Z3352⟩,⟨⟨Z974,Z4088,Z974,Z974⟩,Z1701,Z2639,Z3635⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3721,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1004,Z4110,Z1004,Z1004⟩,Z1768,Z2666⟩,⟨⟨(R u1 Z370 1),Z3900,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1207,(R u70 Z1950 70),Z2806⟩,⟨⟨Z622,Z3972,Z622,Z622⟩,Z1411,(R (R Z2222 u105 105) u123 123),Z3178⟩,⟨⟨Z866,Z4041,Z866,Z866⟩,Z1553,Z2422,Z3477⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3778,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u6 Z1063 6),Z4128,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1806,Z2690⟩,⟨⟨Z443,(R Z3917 u106 106),Z443,Z443⟩,Z1280,(R u71 Z1999 71),Z2833⟩,⟨⟨(R u70 Z676 70),Z3988,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1430,Z2281,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z907,Z4058,Z907,Z907⟩,Z1578,(R u121 (R u113 Z2528 113) 121),Z3546⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3828,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u70 Z1103 70),Z4152,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1852,(R Z2750 u125 125)⟩,⟨⟨Z507,Z3935,Z507,Z507⟩,Z1327,(R u112 Z2054 112),Z2859⟩,⟨⟨(R u71 Z729 71),Z4007,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1486,Z2337,Z3317⟩,⟨⟨Z947,Z4075,Z947,Z947⟩,Z1640,(R Z2593 u122 122),Z3591⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3868,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1148 71),(R u6 Z1912 6),Z2771⟩,⟨⟨Z559,(R Z3954 u32 32),Z559,Z559⟩,Z1378,(R u44 Z2128 44),Z3052⟩,⟨⟨(R u1 Z806 1),Z4023,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1517,Z2398,Z3375⟩,⟨⟨Z980,(R Z4092 u32 32),Z980,Z980⟩,Z1715,Z2649,Z3651⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2475526 ok2475526)
