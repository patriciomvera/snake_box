import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1819945 : Store4 := (node (node (node (node (node (lf 141841429446674) (lf 9298023808194401697948) (lf 15504007331) (lf 128655746220096)) (node (lf 7969822190145161560200) (lf 963883583378350274) (lf 132507192090831) (lf 7969822190145161560200)) (node (lf 1384489) (lf 1080987069898670280) (lf 140203706269886) (lf 1384489)) (node (lf 101716973740181) (lf 999920078253867210) (lf 3482023) (lf 101716973740181))) (node (node (lf 1679533) (lf 140200551866527) (lf 1071983720075411622) (lf 126458065109076)) (node (lf 14832345237) (lf 8560262142083443769540) (lf 9372026984762097385646) (lf 14832345237)) (node (lf 837765199746654370) (lf 121510599237781) (lf 3522841) (lf 837765199746654370)) (node (lf 4362543129) (lf 121510733455517) (lf 109961363914776) (lf 4362543129))) (node (node (lf 29138736029715) (lf 869299194305118384) (lf 131407546245291) (lf 128657491050586)) (node (lf 53330676293661) (lf 13758980293) (lf 1859763) (lf 53330676293661)) (node (lf 11879702695) (lf 48934106603593) (lf 3522881) (lf 11879702695)) (node (lf 103916399583387) (lf 53332690001999) (lf 128654135607336) (lf 103916399583387))) (node (node (lf 5838725143) (lf 117111747289283) (lf 139104127639757) (lf 139653412798566)) (node (lf 99517413499043) (lf 13893198023) (lf 1040443) (lf 99517413499043)) (node (lf 132504104607919) (lf 119311307448473) (lf 3391835) (lf 132504104607919)) (node (lf 106115557187765) (lf 8265145767599913156766) (lf 139650057355316) (lf 106115557187765)))) (node (node (node (lf 13020446866) (lf 35738356244527) (lf 1892455) (lf 116561655005256)) (node (lf 120409073901723) (lf 1646665) (lf 132507192058031) (lf 120409073901723)) (node (lf 6789194545579406164104) (lf 14295916691) (lf 3547567) (lf 6789194545579406164104)) (node (lf 846777897163571348) (lf 999919527894007962) (lf 3219847) (lf 846777897163571348))) (node (node (lf 1695903) (lf 1581121) (lf 57731273269289) (lf 139652204838996)) (node (lf 12819112095) (lf 8560262142083443769480) (lf 13577312604388730732592) (lf 12819112095)) (node (lf 11611234469) (lf 990910679573217428) (lf 3375413) (lf 11611234469)) (node (lf 35737953443865) (lf 139103322218653) (lf 123155503644696) (lf 35737953443865))) (node (node (lf 46732801155093) (lf 869298094524989600) (lf 129207851638955) (lf 1835104)) (node (lf 1008911880453079196) (lf 14832771277) (lf 1900760) (lf 1008911880453079196)) (node (lf 12819226795) (lf 48934106505241) (lf 3375445) (lf 12819226795)) (node (lf 102816351084699) (lf 123710025195727) (lf 102266661453876) (lf 102816351084699))) (node (node (lf 117658348609682) (lf 116561924366530) (lf 1135039063399416012) (lf 138554572243056)) (node (lf 98967590576290) (lf 16040714439) (lf 2072701) (lf 98967590576290)) (node (lf 1080961229026328744) (lf 14564270233) (lf 3473761) (lf 1080961229026328744)) (node (lf 103916399665325) (lf 12986944728738600517664) (lf 119859250413626) (lf 103916399665325)))) (node (node (node (lf 145140367032329) (lf 8523358271) (lf 13208364209916567142438) (lf 1638472)) (node (lf 10805813403) (lf 128106595147973) (lf 131407411994831) (lf 10805813403)) (node (lf 129204361732267) (lf 14698569923) (lf 3178765) (lf 129204361732267)) (node (lf 170428463513638) (lf 68725987057749) (lf 3539325) (lf 170428463513638))) (node (node (lf 10403094675) (lf 11806208974138999439392) (lf 15638257833) (lf 126458199326806)) (node (lf 14966579355) (lf 120410416439491) (lf 132507057856689) (lf 14966579355)) (node (lf 15906250925) (lf 1540282755513507862) (lf 3359031) (lf 15906250925)) (node (lf 12416622745) (lf 8265136760400524181660) (lf 131951596797976) (lf 12416622745))) (node (node (lf 117110136283283) (lf 13624729795) (lf 1062978719843958954) (lf 1884262)) (node (lf 15235063971) (lf 15906611405) (lf 15571026104) (lf 15235063971)) (node (lf 16040583343) (lf 53332287234073) (lf 3490133) (lf 16040583343)) (node (lf 846779546229620890) (lf 140202833862815) (lf 117659824472116) (lf 846779546229620890))) (node (node (lf 84628054252200188107194376) (lf 56630687899719) (lf 1135039063399170220) (lf 84628054252200188107194376)) (node (lf 6912548903) (lf 62128917192783) (lf 16980476092) (lf 6912548903)) (node (lf 12148170899) (lf 122610379350219) (lf 3359079) (lf 12148170899)) (node (lf 139100906021021) (lf 123709890961617) (lf 139650460008506) (lf 139100906021021)))) (node (node (node (lf 13423149193) (lf 140200686117051) (lf 1071984270166999238) (lf 117661971955796)) (node (lf 10805813397) (lf 128107668906183) (lf 140203773452495) (lf 10805813397)) (node (lf 102816082649251) (lf 1531274456747122756) (lf 3211535) (lf 102816082649251)) (node (lf 4362543157) (lf 139103322218715) (lf 3473791) (lf 4362543157))) (node (node (lf 12013756563) (lf 106115691389089) (lf 15638012073) (lf 139652339056726)) (node (lf 8191210140627843104918) (lf 1053955576194228418) (lf 1085498367919390896) (lf 8191210140627843104918)) (node (lf 8707709976289488486564) (lf 972895731106496662) (lf 3506487) (lf 8707709976289488486564)) (node (lf 864792845361676440) (lf 53332690034775) (lf 105564391079976) (lf 864792845361676440))) (node (node (lf 954848893111279762) (lf 8338874188302428700867) (lf 62129722712141) (lf 2080894)) (node (lf 8338730055520019054755) (lf 5436465223) (lf 1024091) (lf 8338730055520019054755)) (node (lf 62126769446953) (lf 14564384969) (lf 3424599) (lf 62126769446953)) (node (lf 68723839311931) (lf 140202699612367) (lf 126455917625396) (lf 68723839311931))) (node (node (lf 6789122479188201341064) (lf 127007486189767) (lf 69826572574823) (lf 6789122479188201341064)) (node (lf 127005338443943) (lf 123709085573321) (lf 140203773386943) (lf 127005338443943)) (node (lf 1482805) (lf 121510733373595) (lf 3539303) (lf 1482805)) (node (lf 139100905971885) (lf 1013431976446263456) (lf 119859653066816) (lf 139100905971885))))) (node (node (node (node (lf 1335443) (lf 9298023808193998979228) (lf 15772442819) (lf 131954281152576)) (node (lf 10404224882845128286226) (lf 1035941177416278210) (lf 132507192090799) (lf 10404224882845128286226)) (node (lf 22542605918217) (lf 1080987069898653896) (lf 3195139) (lf 22542605918217)) (node (lf 103916265447589) (lf 999920078253867162) (lf 3252619) (lf 103916265447589))) (node (node (lf 13691617436) (lf 864796144299262110) (lf 1908841) (lf 128657088397396)) (node (lf 14832607389) (lf 7969930299079227113608) (lf 13577312605488510992464) (lf 14832607389)) (node (lf 1053937981860438178) (lf 119311307415701) (lf 3162395) (lf 1053937981860438178)) (node (lf 3825541145) (lf 139103053766861) (lf 116558433779736) (lf 3825541145))) (node (node (lf 46732801122323) (lf 869299194305118368) (lf 130307900334251) (lf 131956025983066)) (node (lf 53330676293657) (lf 14832738507) (lf 1728691) (lf 53330676293657)) (node (lf 12819243183) (lf 48934106603545) (lf 3547567) (lf 12819243183)) (node (lf 105015911276715) (lf 69825498701911) (lf 131952670539816) (lf 105015911276715))) (node (node (lf 86871620378770) (lf 117111747322053) (lf 139104127639725) (lf 131957099724906)) (node (lf 99517413531813) (lf 14966972619) (lf 876635) (lf 99517413531813)) (node (lf 106114751766697) (lf 14564368537) (lf 3375457) (lf 106114751766697)) (node (lf 106115557187757) (lf 9371954918370892693662) (lf 105565599039546) (lf 106115557187757)))) (node (node (node (lf 1122313) (lf 35738356244511) (lf 1612349146718330950) (lf 117661166649416)) (node (lf 120409073868947) (lf 40136939708425) (lf 140203907735759) (lf 120409073868947)) (node (lf 8560081976655523119240) (lf 14698602707) (lf 3383707) (lf 8560081976655523119240)) (node (lf 828761849185206420) (lf 1810525) (lf 3391869) (lf 828761849185206420))) (node (node (lf 1695919) (lf 11806208975238779568176) (lf 62129453998121) (lf 119861129461846)) (node (lf 14966595743) (lf 120410416455883) (lf 132507192107241) (lf 14966595743)) (node (lf 12684992683) (lf 972894631594852500) (lf 3391797) (lf 12684992683)) (node (lf 106115288703145) (lf 139103053717709) (lf 1245208) (lf 106115288703145))) (node (node (lf 46732801187861) (lf 13356277955) (lf 1071986469458690250) (lf 131956428636256)) (node (lf 1008911880453062808) (lf 15906513101) (lf 1900728) (lf 1008911880453062808)) (node (lf 16040452267) (lf 53332287332425) (lf 3391829) (lf 16040452267)) (node (lf 855787295844221098) (lf 140202833862875) (lf 105565196386356) (lf 855787295844221098))) (node (node (lf 18143619768341) (lf 116561924391109) (lf 1135039063399415980) (lf 139654083887216)) (node (lf 98967590600869) (lf 16040845519) (lf 1711436585126035516) (lf 98967590600869)) (node (lf 1080969475564880040) (lf 8265118743802991411352) (lf 3490145) (lf 1080969475564880040)) (node (lf 103916399665309) (lf 12986944728738332016672) (lf 1523770) (lf 103916399665309)))) (node (node (node (lf 110512261243017) (lf 8523341883) (lf 131407277777095) (lf 126457259802696)) (node (lf 10537361557) (lf 110514274869385) (lf 131407411994799) (lf 10537361557)) (node (lf 102815948431523) (lf 14698569875) (lf 3195149) (lf 102815948431523)) (node (lf 170428463513622) (lf 53332555767837) (lf 3359103) (lf 170428463513622))) (node (node (lf 12013707411) (lf 106115691421881) (lf 128108608430249) (lf 128657222615126)) (node (lf 12819095703) (lf 129207314800843) (lf 1085498367919587536) (lf 12819095703)) (node (lf 12684992677) (lf 1540279456911376406) (lf 3408183) (lf 12684992677)) (node (lf 12953526441) (lf 9298167940976811344028) (lf 138548666662936) (lf 12953526441))) (node (node (lf 117110136316053) (lf 15235342531) (lf 1071985919098699946) (lf 1917034)) (node (lf 11476983971) (lf 8707854109071898132676) (lf 15571026104) (lf 11476983971)) (node (lf 1450033) (lf 119311441764553) (lf 3539285) (lf 1450033)) (node (lf 855786745484361882) (lf 122610245099727) (lf 119858847760436) (lf 855786745484361882))) (node (node (lf 101715094462613) (lf 56630687883331) (lf 1957999) (lf 101715094462613)) (node (lf 6912532515) (lf 62127843418185) (lf 16980345020) (lf 6912532515)) (node (lf 12550824099) (lf 122610379350171) (lf 3424615) (lf 12550824099)) (node (lf 139101174472885) (lf 1013431976714764496) (lf 109964048269376) (lf 139101174472885)))) (node (node (node (lf 147339658756124) (lf 140200686117039) (lf 1071984270166999206) (lf 119860995244116)) (node (lf 12684894365) (lf 128107132035269) (lf 140203773452463) (lf 12684894365)) (node (lf 129204361715875) (lf 12544200349672429617172) (lf 3375385) (lf 129204361715875)) (node (lf 3825639465) (lf 123709890977949) (lf 92369177608216) (lf 3825639465))) (node (node (lf 14161240211) (lf 106115691323553) (lf 1080992019110232232) (lf 123159932829786)) (node (lf 1318945) (lf 5436448837) (lf 1085498367650955440) (lf 1318945)) (node (lf 3288719399) (lf 999917328870719638) (lf 3522871) (lf 3288719399)) (node (lf 1531963) (lf 53332690034767) (lf 109962437656616) (lf 1531963))) (node (node (lf 954862087519248530) (lf 1613893) (lf 139104396091627) (lf 128658296356966)) (node (lf 1351717) (lf 14027448523) (lf 1024059) (lf 1351717)) (node (lf 106114751783085) (lf 14564384921) (lf 3473751) (lf 106114751783085)) (node (lf 35738221977645) (lf 140202699612319) (lf 128654940913716) (lf 35738221977645))) (node (node (lf 7969714099905612644488) (lf 127007486173379) (lf 69826438324327) (lf 7969714099905612644488)) (node (lf 127005338427555) (lf 132505178579145) (lf 17114710238) (lf 127005338427555)) (node (lf 1387141674337476644) (lf 122610245066907) (lf 3375473) (lf 1387141674337476644)) (node (lf 139100905971869) (lf 1013430876934635680) (lf 123158187999296) (lf 139100905971869))))) (node (node (node (node (lf 1597587) (lf 1564735) (lf 15772442787) (lf 138551351017536)) (node (lf 102814874558611) (lf 1035945575865450695) (lf 140203907735783) (lf 102814874558611)) (node (lf 89464347826477860678582280) (lf 14430150867) (lf 3219847) (lf 89464347826477860678582280)) (node (lf 103916265447573) (lf 999920078253801626) (lf 3449251) (lf 103916265447573))) (node (node (lf 148439304618014) (lf 1144019871287591070) (lf 62129454243913) (lf 131955623329876)) (node (lf 6375596055) (lf 8560226109437932765320) (lf 13577312605488510992432) (lf 6375596055)) (node (lf 3288703013) (lf 121510330671253) (lf 3457321) (lf 3288703013)) (node (lf 35737953542185) (lf 139103053766813) (lf 117657945423896) (lf 35737953542185))) (node (node (lf 29139004497941) (lf 869299194305052832) (lf 130307900137643) (lf 138553095848026)) (node (lf 864779649745649816) (lf 15906480331) (lf 15168323762) (lf 864779649745649816)) (node (lf 16040468655) (lf 53332287348809) (lf 3375433) (lf 16040468655)) (node (lf 105015911276699) (lf 69825364451415) (lf 138549740404776) (lf 105015911276699))) (node (node (lf 117657945956498) (lf 112163609419970) (lf 139104396091597) (lf 138554169589866)) (node (lf 94569275629730) (lf 16040714443) (lf 876603) (lf 94569275629730)) (node (lf 132504104607913) (lf 15101272265) (lf 3408225) (lf 132504104607913)) (node (lf 106115557187741) (lf 12986944728738600517712) (lf 116560715481146) (lf 106115557187741)))) (node (node (node (lf 145138219417609) (lf 4362592303) (lf 1612349146718330918) (lf 119860189937736)) (node (lf 837756402579759250) (lf 99135754527527676485877828) (lf 140203907735727) (lf 837756402579759250)) (node (lf 8560118009301034123400) (lf 14430134467) (lf 3178761) (lf 8560118009301034123400)) (node (lf 846776247694688404) (lf 53332555817045) (lf 3416479) (lf 846776247694688404))) (node (node (lf 13825851550) (lf 11806208975238779568160) (lf 16175145191) (lf 123159664394326)) (node (lf 10671579287) (lf 120410282221763) (lf 132507192107185) (lf 10671579287)) (node (lf 15906218155) (lf 990909030104334484) (lf 3424565) (lf 15906218155)) (node (lf 12953526453) (lf 139103053717661) (lf 126454038577176) (lf 12953526453))) (node (node (lf 117108257235091) (lf 13624713411) (lf 1071986469458690218) (lf 138553498501216)) (node (lf 11476967587) (lf 14832738501) (lf 1769656) (lf 11476967587)) (node (lf 12819226791) (lf 53332287332377) (lf 3424597) (lf 12819226791)) (node (lf 855787295844221082) (lf 123710025195679) (lf 109963242962996) (lf 855787295844221082))) (node (node (lf 84628054252200188107210772) (lf 1630279) (lf 1080994218401956012) (lf 139654889193596)) (node (lf 1368103) (lf 8781650092566125297862) (lf 139104127525053) (lf 1368103)) (node (lf 12550840499) (lf 12765570287955624935450) (lf 3514795) (lf 12550840499)) (node (lf 139100906021045) (lf 12986944727638820388896) (lf 128655343566906) (lf 139100906021045)))) (node (node (node (lf 11275534473) (lf 106115691405487) (lf 131407277777063) (lf 131954818023496)) (node (lf 12684861595) (lf 119311039013063) (lf 140203773485263) (lf 12684861595)) (node (lf 129204227498147) (lf 8043744303020015894674) (lf 3244301) (lf 129204227498147)) (node (lf 170428060712982) (lf 123709890978005) (lf 3383707) (lf 170428060712982))) (node (node (lf 10403111059) (lf 106115691421857) (lf 16175145161) (lf 131955757547606)) (node (lf 14966579351) (lf 129207314768067) (lf 1085498367919587504) (lf 14966579351)) (node (lf 15906218149) (lf 999917878962176198) (lf 3424567) (lf 15906218149)) (node (lf 12953526425) (lf 9298167940976408625308) (lf 139648178307096) (lf 12953526425))) (node (node (lf 117110136348821) (lf 14161633475) (lf 1941613) (lf 1966192)) (node (lf 12013854883) (lf 1695823) (lf 1040509) (lf 12013854883)) (node (lf 62126769446959) (lf 14564384981) (lf 3359063) (lf 62126769446959)) (node (lf 1548349) (lf 140202699612375) (lf 123157382692916) (lf 1548349))) (node (node (lf 119307280490633) (lf 56630687948871) (lf 62129856929895) (lf 119307280490633)) (node (lf 6912598055) (lf 62128917192781) (lf 139104060407996) (lf 6912598055)) (node (lf 12550824083) (lf 121510733439179) (lf 3457383) (lf 12550824083)) (node (lf 139101174472877) (lf 1013431976714764448) (lf 116561118134336) (lf 139101174472877)))) (node (node (node (lf 1417373) (lf 140200686117023) (lf 1044962122311188646) (lf 123159530176596)) (node (lf 14832378013) (lf 128107668906181) (lf 8855513644349823500462) (lf 14832378013)) (node (lf 129205167055019) (lf 1531274456747122708) (lf 3424537) (lf 129205167055019)) (node (lf 3825639449) (lf 121510733455565) (lf 98966247473176) (lf 3825639449))) (node (node (lf 7748434236364146507923) (lf 106115557171377) (lf 1925227) (lf 1785946)) (node (lf 53330676293663) (lf 6241787981) (lf 1085497268139327664) (lf 53330676293663)) (node (lf 4228243495) (lf 1777753) (lf 3375425) (lf 4228243495)) (node (lf 105016045559963) (lf 69825498701915) (lf 1376296) (lf 105016045559963))) (node (node (lf 5838675991) (lf 46734412161093) (lf 132507057873101) (lf 131956831289446)) (node (lf 29140078370853) (lf 14966989007) (lf 1040491) (lf 29140078370853)) (node (lf 106114751783081) (lf 15101272277) (lf 3490135) (lf 106114751783081)) (node (lf 35738221977629) (lf 140202699579599) (lf 131953475846196) (lf 35738221977629))) (node (node (lf 7969822190145161576596) (lf 127008023044291) (lf 132507192090855) (lf 7969822190145161576596)) (node (lf 95668787273890) (lf 1008921229322191048) (lf 17114710206) (lf 95668787273890)) (node (lf 1387141674337476628) (lf 122610245001371) (lf 3441009) (lf 1387141674337476628)) (node (lf 7084401006900703232156) (lf 15772475619) (lf 1572928) (lf 7084401006900703232156))))) (node (node (node (node (lf 1597603) (lf 4362592315) (lf 1053968771877191842) (lf 139650862661696)) (node (lf 120409073885339) (lf 1035945575865442498) (lf 132507192058063) (lf 120409073885339)) (node (lf 101716168335497) (lf 14698586323) (lf 3482023) (lf 101716168335497)) (node (lf 846777897163571364) (lf 990912328639266970) (lf 3187075) (lf 846777897163571364))) (node (node (lf 1433759) (lf 1144019321196232862) (lf 62129454243881) (lf 138552693194836)) (node (lf 10805829787) (lf 8560262138234951729288) (lf 13577312605488242360368) (lf 10805829787)) (node (lf 4094042157) (lf 990910679573217476) (lf 3522857) (lf 4094042157)) (node (lf 35737953542169) (lf 139103322218701) (lf 119856968712216) (lf 35737953542169))) (node (node (lf 46731190542357) (lf 869299194036617376) (lf 131407411962059) (lf 139652607492186)) (node (lf 1008894837821505688) (lf 14027432133) (lf 15638143161) (lf 1008894837821505688)) (node (lf 11745452199) (lf 53332287348761) (lf 3457353) (lf 11745452199)) (node (lf 105015911211163) (lf 123710025195735) (lf 139649252048936) (lf 105015911211163))) (node (node (lf 117658348617879) (lf 116561655931074) (lf 139104396091565) (lf 139653681234026)) (node (lf 98967322140834) (lf 14966972615) (lf 745531) (lf 98967322140834)) (node (lf 864788446912544936) (lf 15101272217) (lf 3440993) (lf 864788446912544936)) (node (lf 139101174472891) (lf 106389051217826615441096736) (lf 117660227125306) (lf 139101174472891)))) (node (node (node (lf 145140366901257) (lf 4362592287) (lf 1612345848116068390) (lf 123158724870216)) (node (lf 981871590655615122) (lf 99135754527527676485877768) (lf 140203773485287) (lf 981871590655615122)) (node (lf 102816082665643) (lf 14430134419) (lf 3227913) (lf 102816082665643)) (node (lf 846777897163456660) (lf 53332555767885) (lf 3441021) (lf 846777897163456660))) (node (node (lf 10134659219) (lf 11806208975238511067168) (lf 15638257865) (lf 1753174)) (node (lf 12819095707) (lf 129207314784459) (lf 132507057856721) (lf 12819095707)) (node (lf 12685025453) (lf 1540282755513507910) (lf 3506485) (lf 12685025453)) (node (lf 12416622761) (lf 9298167940976811344076) (lf 128653061865496) (lf 12416622761))) (node (node (lf 117108525670547) (lf 15235326147) (lf 1071986469458493610) (lf 139653010145376)) (node (lf 12013838499) (lf 15906480325) (lf 15571026104) (lf 12013838499)) (node (lf 16040452263) (lf 48933972287513) (lf 3473749) (lf 16040452263)) (node (lf 855787295844155546) (lf 140202833862863) (lf 116560312827956) (lf 855787295844155546))) (node (node (lf 84628054252200188107210760) (lf 56630151028807) (lf 1135037413930401964) (lf 84628054252200188107210760)) (node (lf 56627600613411) (lf 53331750412361) (lf 16980476124) (lf 56627600613411)) (node (lf 12148170915) (lf 122610379350227) (lf 3539297) (lf 12148170915)) (node (lf 139100906021037) (lf 123710025113761) (lf 138550948364346) (lf 139100906021037)))) (node (node (node (lf 13423018121) (lf 106115691405471) (lf 131407143297191) (lf 138551887888456)) (node (lf 14832345243) (lf 114912455614601) (lf 140203773485231) (lf 14832345243)) (node (lf 129205167038635) (lf 1744981) (lf 3162383) (lf 129205167038635)) (node (lf 1515577) (lf 123709890977997) (lf 3441023) (lf 1515577))) (node (node (lf 14161207443) (lf 106115691389105) (lf 16175145129) (lf 138552827412566)) (node (lf 14966841503) (lf 981897982156300482) (lf 8892402629997261095088) (lf 14966841503)) (node (lf 15906349229) (lf 999917878962176150) (lf 3473719) (lf 15906349229)) (node (lf 12416524441) (lf 1826911) (lf 98967321215016) (lf 12416524441))) (node (node (lf 810733705035423890) (lf 15235375299) (lf 68727060930667) (lf 2064508)) (node (lf 12013887651) (lf 5436465227) (lf 1024107) (lf 12013887651)) (node (lf 62126769446957) (lf 15101272279) (lf 3408215) (lf 62126769446957)) (node (lf 35738222026805) (lf 122610245099679) (lf 1474612) (lf 35738222026805))) (node (node (lf 101715631349897) (lf 127007083520195) (lf 69826572574827) (lf 101715631349897)) (node (lf 127004935774371) (lf 62128917192777) (lf 1720444884026638398) (lf 127004935774371)) (node (lf 837768498751226002) (lf 121510733439131) (lf 3506535) (lf 837768498751226002)) (node (lf 139101174472861) (lf 1013431976714698912) (lf 117660629778496) (lf 139101174472861)))) (node (node (node (lf 1679517) (lf 140200551866543) (lf 1071984270166769830) (lf 1736788)) (node (lf 12684861589) (lf 128106595131529) (lf 9372026984762365821102) (lf 12684861589)) (node (lf 129205167022243) (lf 121510599237829) (lf 3490073) (lf 129205167022243)) (node (lf 4362543145) (lf 139103053766869) (lf 105563317338136) (lf 4362543145))) (node (node (lf 1220629) (lf 106115557171361) (lf 131407546245323) (lf 126458467762266)) (node (lf 35736342732825) (lf 14027432139) (lf 1859795) (lf 35736342732825)) (node (lf 11879702699) (lf 53332287348821) (lf 3408193) (lf 11879702699)) (node (lf 103916399648923) (lf 53332690034719) (lf 126455112319016) (lf 103916399648923))) (node (node (lf 5838659603) (lf 117111478853827) (lf 132507057873069) (lf 138553901154406)) (node (lf 99517145063587) (lf 16040730831) (lf 1040475) (lf 99517145063587)) (node (lf 132503030849705) (lf 14564368585) (lf 3539287) (lf 132503030849705)) (node (lf 68723839311925) (lf 140202699579551) (lf 138550545711156) (lf 68723839311925))) (node (node (lf 7969822190145161576584) (lf 127008023109831) (lf 140203907735787) (lf 7969822190145161576584)) (node (lf 126455515504802) (lf 1080987069898670284) (lf 17114579134) (lf 126455515504802)) (node (lf 1387139475112755220) (lf 120410684874907) (lf 3457393) (lf 1387139475112755220)) (node (lf 9298023808194401697964) (lf 15504007363) (lf 126456722931776) (lf 9298023808194401697964))))))
set_option maxRecDepth 524288 in
private def p1819945 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1ebe0a5814f01b11eb607d84208f571e0422547a980560b8c229856102411e9e26d84d70bd9019e05a80668f4b02c4046445788ae19523d1c2eb09421e8601383e28f3f10140b784c48f3b136c26a85f08f37097c1514799816a01a23cbc3ff08311e560c4818f02de039222bc4570ca51e4619580a1064d0c260b88309098916361ce858c84c3093413087908f27007c046479188961584238458d86e20e842b080228b070c1c15a82af06e20994193456d856a09622b0c44b025a114a2aec207033e03c40c881058a7a08aa007c19f01e2041400783470e31143e2c1850e8a8716342b045218a86148228ac56d0ab9006e28a801a8d531014354403b807200ea2a0c3130a8101160d380448ee706dc3b946ff88021bfa353c4010d4d1b8e0d686e28e8f0b043a3478f8186069c116478d81460ed401082028f170bac16e84ba8f1312d416f84bc8f0f0acc1fe84910895161615982ec888b11141c3452d8b0a14b23c2c09703991e0e05881cc8f03117422f80228a2f045c0e540258a2e00923bfc12d02451df625a82cb09751dee05582468b17162c2ab4779813a008a3bbc1e709e1134e1b484d28eeb00c4049805a8ee7004c1b4807e8ee301742d1476f8252072a267c439099d1db608f81ca8ed70bac016473b82ea1cea3b4c3d50a011d9e18584c48e4b029c04880c68af7128c2b8c57b0ae119fe0e981cb012a19fa235c0250a2e1432234c469004211aa01dc03b0e491d9600f801d08d91d8e183839f09e61b0c3b0c381026e025435080228ebf0eb41d5802287830e9c1d4802285b30f041f582d9065d1d7600f802103f91d6e17b8475084a115c2514759867e0c623abc18b030e027c02c475585960bf23a7c19f040e06423a6c4370e211afe3a786bf0e9e15d43a6863d09ce17aa3a6c74f07aa0c2c27f84fb0dd2123401680af01660e0c1c4833b07461d323a9c48d0ea3087c27e474f87ba03ca3a6c25105710f7e1ef802c8e97194c271863c8e93086c016425587060e1412a82b88b0f02541c345178b0e145a3a3c24d05711d1604f86cc8e8713942f547378e6e0cba254c159095115362c2854c8e83123c27d451d8b0a1472224c449071114ee2a1853a8e7f11240e9473d8072023239dc0350399121624284fa8e730cbc205873781ea156a2c0c177098915fe2c0857e8d730c1419a45518aa21ae40be473580ba068438c82110e3e064a18ac003000e0c5202fc19300be0642399c4c7048d1b5e36b83e88ad715b42b54541800a022c2a0473189860ad433b81c907111656061871907d2158e2aa85628af716542bd472f82da0732396c47508151cae10281908e53081427e472788e613f2392c71d0989133e1ac84ce8e4703c420643e586960bdc1f245358b0a14d22b9c5850ae51c861fe844a8e3f15742b685388e3b000c00284068e370564082471980ba0cc238bc71702f912960ac84a48e2f1554294471586260232389c26d05491c460d784ca8e1f0e64279454185720e22284c5090a811c3623d840a8e170bdc254453188f6103228dc5310b2a146a022c0bf008a01b2289c513004919c613882f7094615ec2ca86708e1302f4107822e8a23144400d470780920c72382c271065d1c0e024817c8d930c2c3644201849a0b0413441ff840200740ff46c3860e0e0a232c7010d761194361470189e613c41d686cc8d7707dc35d46ff891203ec20d46fd89f613fc10e86ac8ddf09fc377446f85a2008c1d4846e8df70b3413446f9891212ea37bc6f308ce119434480230deb07dc27946f389de13c40fa8689874a1a22378c2790831151e2c085468ddf121c20c46ed83621332375c1b109951ba623f84fa8d671acc19745598b0a15622aac5950aa91b960fd81f90dc91b9e192818c8dcb119401146e382da07840c345458ae216542a2454b8a9616342b246e184960a0a36fc08b03a51b760f984f28a4f142429346cd88ca1b3236dc3dd0db3126427d46d78b26158a35fc4fd0d7e13fa36ac14d00591b4e21684c88da314ac29f46cf835a1332295c58d0a551b3623380228a3f15b428f46cb886a132229ec5310b2a14f2291c5870a45149615a83868a0f141c29246c987a61b1e15983888d8b10c40d984ca8d870eac277458b8b1a162a339c6730a511b0615a83888d7f0f7c35ec48d00591aee0fa802282ff05fc2a886b98ada14ba35bc58d0a95164e2ca85928d6b0f5419d46b38ab216142cb46b1835a132a1a9c30506a60ce2350c2c30d411abe1828355066d1ab617486a48d57126c174802c8d53047c22946a781ee10c420e46a582a200b2351c2c5070d1a8616284ee8d3f130c0df83828d3b043c0e745758442087c01640f3891613ea02fc06100be03ca281c53701eb16042ba40f381e603d4000c50300011a6e11083df0a01032e06580b88d33022c1c1469780ba064a34ac0f10321142e28585548d270f6c348c3d900591a3e1fe84c48a17142c2a4468d86261a2e18880088d130e8c011468783e21622342c1f103de008a341c1730d0305d4004467f889a114c09b82c5004519f604385888cf70abc0114519892a00b2289c5190a0b006c28285128cf311d4206467788060ad422846758806101400446738b2a14c2338c5710815162623184610045140e01285030b121462337c51900490c3e127824d08950c36186830f0011) (q (ReplayFast.packedGroup 6 0x1360268360906307440e580af1061107e0e581cd022e021c011427984f2107a458c45b089d22be1d0839d004522b61dc87049157200c2788135031922a61db84fe914f04dc09a818e854310bc15282a106d20052452c1f103de06f40118689055e0e1243fc2e506160e2435a8381012e21fa3c1c02f00c50bbe05b878284df09bc177828e8f2f130420e8797029e03f2451c3450e09228610884f6913f0f0c39a46458c8a19b426c86468c8b135426f8644913b19a426a866a82431144225814b024102e603280b89137112c22784050292048244cc3a3074a200c3b141fb83f613ba44bc5770a2a0d141e18704912b03c4214840e91270b8412882b6912305cc004488f8936140243fc0ad10fd223604381d0911702cc01e488986ae0cd2443c2b5050116de16182b883b3172c2e481d90b6d2216059822291070e241c080970119220600e83b490ff00d4046487389fe21cc27d422d8b9616742e481a1040e08b214bc49700590a4e149829705a50afe16d82bf05fd21f610083890702025c16683b490230d3440848298092069c414487b813e080a1eec3dd10f3125427d4877892e13f243ac151093901b60cc833f00ba012406186970a3601b215ec2bd0d2d1d2610e874890e702cc356487180260432437c14f00590ece0ce8696875f0ebc00f83b280d70d0c035428788ea0a1a38bc19d0e2d0986127826081bb069406e47a985d61ea240ac42510291eb620087ac909b1014426482f891e20ba42ec2e110b91fe601a87f88de31bc4016486d83ce13ca435c19902f521a6263807a8e5714ec39584fc90cf035407e4195832a15e2432c0cd01c9218e0f684f486c30d8419446b586161ad2430c21909f9217e3dc86cf00ad2176128828290b7116c277451382aa144a42cc22501a6074a42bc31109891a66189869886930ad41c04287884a0d22129c253050d215604581d082fb077c0be4853849e09a2428c08b070d20e612782648103093c41c407f810201fc017806880a7014c194484f83da05b40e5450f861e143a426c11f08a1212e0b6818703d707a40f580228f8b06bc0d880148e0f0d0c383434986921f12424c2d10146008a1d4c84707520f0436681ef09e1211e27984ef03e21b320fdc58903f613ca422c0f90835210e10e84fe900f126c10d84fc8a9705c400443e9860e201c361404b867e012c1f4854b063921060cc819087d303041c983e8907f027c02b45b78b6e17642ee85cb0aba172241ec4c70211144e0ab85129077028c04b81ce90730b3c1324837812a023241ac099048920ce04e80c69063025c047482f87fa10820c4c189031a06bc07244eb83be13aa416c05d00d920761fe8493103920ae24784fc9053030c036482787020bac225413d892a0f64280413b827a04ec11548258e3e0cca411c3430e31076e0ac812585ee129a06ec1db01ba05ea00dc1db02f60494115400d803600320c9c11d043e074a030c199041e01840c948218e3e1c622a8c0490686154438344d1886a1342339c0fd08350fd607e842086330c1c19642bd8ce605f20cac53b032908e611c83f4817b082c05e42bb85760af418c481f879613fa40ec11d0899206e1e780f290330d6c40bc1b709992056138872c8e2f0d0c02487170e31158e382856307c9204e19f881181861c1c2a583e8901f106c210880d885e0a02405c21909fd202619f87190a161f42064c4c30192029c4028382900f0b8c1c34805815603222a2c545051d000613982750001200e0fc81fb004520062c3839f09e613bc0f781f1059e008a095c1cd0256074a3ffc1d90ab91ff639781d102921dfa3fdc0ab01891f561fe87d48ff302b403147f787fe100400447f5832604f40ca47b786720b9c3704703834e1c0a206c13703f90cc61ae84cc851b1edc1d4833084bb097414643318f6e1d8c0fa83c080d715642a6833100d60c720d4c1a9018608ba077c0ef08191fce126850f8582099200dc50f00351fc6183839f06511f7e0d387de8f4b1e941c347eb84960a4413244a38fd60e0222cc1d70f1d0bce179845909451fbe20284c48fdb0ad400447eb81620e1a3f4c0930062015a3f3c2bf05f908b60ec80c3045907de1cf84ef09e60c1c0fb876080e3011c03847e58716075427947e389c219623f0c6f50b121bca3efc1d70da11f762a8831c8fb70f4c01647d984fe00b237ac3a50de91f4e2d5862f036a1f4a3ebc3690f81153e2bf854e8da301243c786d102f902f60eb80bd045907de0fb86bb0d420b3c1c387d706591d8627984ef0ec20e0a3b1c58909e1161e1cf84f309de04dc18387630b0e027c01186a1070e1f5e01887a48b0f04dc183839f06520cb41af82cf04ca008c12685868fab11f420c47d386b61332282c393071e14120bfc04902fe1f461a68706875b13c427983ad0b111f3e1de863c8f9b0d5426447cb81e214c23e4c0a307611f1e3e3861d0682183a3e3c33f068a18223e2c2710e711f0e21686508f730d8c3dc47c1885e13223dfc7b7075a0eac2c486bb09e11ef61b484cc8f77192431783b90c7915760ac855c8f7306d426647b789de13cc0fb85888f6b1a8412c82cf059a13ba1e2c7b50f6e18ec1e2862c8f6f0ef41e1862a8f6b193c31c83b90c8d0446088844e8f670f741ef467f85ba0b9c15442f5823e19fa178c2f505e2144a3d8c0ab018d) (ReplayFast.packedGroup 6 0xf6424a85848ff70f54462404f82da013a3a3c8d9022e113422882b30941152e1b8844b05d612820d4c53d035107660ec85de82e3061c0c7817100b108d618882348a3313143cf854a846b001415a82348a1f193c31485e10c0e20442da44478736008a184c0b707a61b54016815108410a7e05080a30319089e46585dc8243036400441118242013414f8371022202dc11380b70d210a7e46b804d0242143c3a3825f064a0a6c14f829d059a1fac184821d04361462184c307087213ec0a88223110a133405480af00f606e41c4879f088e0c24004435383ae0d4a3d4c03d0011146628c858500591d1e10086fb000a0c4411a466789b617aa287c2cd04d60c1c3f98265000a08d2090c04d02420e7c3d343538bde181432f86690aba1712148c07b037108d603f838883ff00a405787470711048602682cd0df6214c3d38311000e001427880bf9006160203fc097015e0232027c1eb0319013628788e902421ea402688f50cce01fc44d87f3017d01363d4850f11d20c1c090866700fe00ac0a88215043e07fc11a87f3053a0a4414d804d06521e0c02783530ff60f8a3d4c1210cce01fc1a4875b8d320022287c8e3024102fe05f82358896113c25f81c7070d07fe0a8830f001104860ff807f0cce1ea44748307046a0484002802d07d20bac049875b0a1d048603f86670f5223a418381211137097c00441218fe60e1c046801f003a20e4090450f8a1e226c1324235860e0e041c187f301261d6a0ffc07f0cce1ea44748307005605440a4814302220c3c28782af00120a74148829b009a0ca40498051005e013c3618353004607fc1f1843901ce04e411a87fa83ff01440a18149043613bc0ff843901cd1ea610082c1022200b434683810f520bac429889b8042226a088c1510222226a47ac02d05c6214618988508ff30cec19a835b0ff107fe028804f03fe04e401147938056088a333c66711ea01fc3c8808b038a0c1c3c948f7849a002247ac4ef0f4d23ce028800891e31d1c1c0424b84960a02143c6550c22194c328862f050e16aa1fac43107e923be1e4802c91db0d2c31648eb8d1a0e1c472c08b001119e607886788ccf199c471c20100fe1a341c3808b038a1e4e004824f0989199e03f866704020b041138201005a0fee1ec868d070108d611a83fa8ccf080403f868d070e1e9c0138793085e00ec41b84f48be317c427084dd0bd917c62f884e50ccd024e01880928f4f1e9c2f788d189ca19923c9c26704d600143c947a585360b1c135407f80fe1e94474802d11ca238c03f87a511d200b410f88d10f21238e03f87a511d2238c01648e9816e02bc36148e782b217f222bc4570cad238e47188e5880a2362471c0270f4a0c1c00380030f220234049801f0eb60992470c11901b1237e110802c8f4b1e9403f8201109a238405b88de91c321341c2808911bf00b410f88db8cb2234e26e86528f4b001c00188d3097e09a4100801f0f4a0e023cec79d09c217ba46cc15102921132469c07f04020b040168151089613bc46642c1816e02bc1c2407f80fe0b04469829d00520c1c00183e901260ca246bc7e30bd5024e049808c91a700a403f82c1000e000c132801f011a0fa23adc29d065115c62b8875a919717642e885db102a173206ac42101aa1312462c30b06690b0603f802b0052001c00182690402007c04682c1044d122e465861e85830f641c2407f918a01fc003843504ca0b04245884d07d223460de84f51193234c32b470d8ca618bc328861104e21c32462c07f000e10d4133448b87b2122c462407f82e6236418388dd07d206f427a8087038e232400188d107a60b8c1e4884d11ae0a7414f843904c60ca403f802291af234c46b48b7835e22da46bc61711b619a2468c17311b20c1c1f481bd010e071c003800307020aac1708265004622e414e829f08720ca403fc8d700fd1b8e336863707861932325c8d10c5d08ee33586350786192a03fc02b005204e40b5823704761b8c03f805691bb100426248db8cda18dc332864d0cbe225c40a48d99192080442688d309de195a46bc0d1098923560b984c491a7135426b866691a30f0c32448c987b22324183838105ca13ea464c3d911920804467c84d119b231c32b4343919a0d0c2d183470c390d0e19f83430b5123363168619069a1692465c3910c91232646482ab0d0a13d2464c385037a13d2463c4d70ca523161c0830704d2099c163829105d9230e0f880228f57008c15787aa911b05b4226845d0f0202b60f5888c806b02b401a806886930c441a448c183f2119c2784791860e0fa43a383868ef3123c28040c18982062a006c0c101860032392c38d0fa110ce24684fc85770cac3c8805684f310cc24c827882d309f400440bf85d602dc3524071817e01c209fc0d5019e042a047c2d1027e0914120809d036a008c09681cf03961c9405381750732023a09fc2d10262008c04b883b039a04fc0b9816908b6048a121c1b30482090c0b1877884bb0aec12e467b8cf60e0a45fc3070d8619ee1c080870cf522f6189800891771bac3768369087522e61aa86b88a2f07bc28b47fb87f61fec1f945e989ca138c2f446cb86be1b2a0d4c159035122de06f81868dcb13cc37284ee8237046c01648b5893613f20f2c1e503c6008a459c4bf0d5211343438137058a11c21b0c1130395))) (q (ReplayFast.packedGroup 6 0x11e4450444784b200221e9c3d901e50e860e282b107110dde0f7868886df05d442a432586220e0c1c08087055a008a187c08b0d3204ac0e68389115e09a405182c307690a7626181d284d30e5c223424d90ba0cea0e4c2b30902112a053c2b1005901f60108880809f04cc101404d80fa013427f80a7009e0b3413181c9073e1e72100c431085e127c44b41c9814e013c1668263060e10bc41c87f300fa0e241328007073e22bc3f58431085a07243b683f502ee12644644177862200b40448388814f01f402684ff014e01f4126804f059a09a4188817704020e241d2800510a60a740468029061d0a76126804f059a029c100868910a6232c46d40a7809e0b341268269062201f402680a7103e21f2053c325049a013c166826b04d20c44002829d0f4a080403e887d07120e6c04680a707f10c96126804f059a09a41888853040201f443e839b0046232c464431f89860ddc095424f83d605b43b4424d80fa013427f807d009e0b343f588b9072a0c941d0830708460c7c4768005049a093c12f8389011a00a4250870c863f013c1cf804d119222bc18f81170ced0c96027839f119210d43f9804f059a20e41cf88af11961e7218fc8af063e130420288e502550c7e46583790d01056e1c4815b025605d447b4263885e09aa0bbc43504d501f60278371059a1af403e83d507a605dc131842f10a60c3e25088da84c705dc02782cd04d505de0278373009a22bc0bb825f11d105de027839f00fa0f541b882cd0fd620e4480875a817f07940e7407d809e0dbc166807d0d1213c40f788ed000a001c12780be80fb0c3c1ed83d9009e0dc4166807d10a600b447e88cc80fb0c3c02688cf0d7a0c3c02788af064a0e8418f83db07b2013440f837306e20dbc166807d11da0014003824f04be131421d826302ed01f609584c1119601f412f868280fb04ac0ba8799076e10ec016810f039e07944028287036e01f2187c6bd009e0b34187868907320e7c47187a1049e09ac217854b11b50c3e35e804f059a11dc3d0830f10a609ac217854b11910c3e23b87a1009e0b343f586bd115e238c003824f061e1e8c42883f48f47013c45788eb11c50c3e23b804f115e238c12f86bd08461e8c187870d8e1a1942471c04f06e60134474430f809e0dc4187844f022e23b223bc04f06e211dc12788e3120323f446448e991da1a060ad868102551af602686bd11b6013c166843504d60e7c45788e911d719dc08b879c91c3052c0a38420919f0f641ed88b500591a760f7869c82b705cc08981d2809f013c0028311049a093c42f815a912f0fd421d485f89ea0e1c25184c5037e20da428c2eb093d1ebe1e6802c82b7013c126824f02b6233239cc73904e218423b7c4d50cad1db6087843b098a06fc4628139028a0504210475b87ae1f6a39fc7e30bdd1c8e04f885e8243078c087812082b70c44251815b11fa00b2027c4ef009d1c3631786110cb21c3444b8648809f013c466411b8e4616f2027c04f11da1d6c39f869907020e0c33d869f011204cc1598009080a046a39fc04d11da1db4475804d11da1db4027873f0d0213123adc8ed009a0f943ad804d11da0f943b788ea839311440e484c48edf0df434081cc8edb21341be80528e7f13041be873e87cb05cc3b641c183821142029c17300a50c8e04481d283170b9c175842080ab05cc20088e101f600b2027c8ed060e0c4c100890109de23241838267087210d4134802100aa013c02680eb0626130c25f800909fe13f41ec87af09390156217826680a7047c0e9404f91da01340b688cf00a60b3419288af03d61dbc0274053919e0c1c476816d00a60a7419184c70fe6062c262885101a20022029c8ed119e0c1c0b6832900a20d8446783070652014400488ed119e0c1c026832900aa16143f98053109a236a141c16d0989098e0d784cc80a70edc18384a306520144029828307b2002442683e5050d0156028805504c50d8646e800884c705b413181eb00460d8400440df82da100406f80f711c1233e37d88ed0402214443188cf0011240e04483cd07092386470802c9203213400444a1889623f425047a180561e823cec79d0cb123b63fd85870df613ba35ec4fd07b60f6435e47ff8bd6194432a85bd0ffe17f23fdc5eb0f8f136c32b460b8f8e182c476861886a70d4c3024769831a061c0d880588e9f03c43a742838ff61da41748282904f0b9c141473d879a0e1405383f682b70acc413412182b604e208dc11b024118c604a873c8243113443781208b5b18c438c85ac8c6718cc38c85ae906b130c3d7868c813f027c41a48e791ce16f247fc02d0f5a002247ec44b0296114247ac4e10bd523be0ae824091c70f34477476b880a046c2264115880a0454228465b87020e1c05880928b0b1fcc13282cd070111ee1cf86fa88ef0e5437d43e5886600b2116c22d0ba90a6e14d847908ee196a14dc65d08f6198a088c3e50be50136088804d0ed60c440ff824f049a236c188869111c5013647a804d059a04443f5826904ca0e7c14d858511f7195c47cc4d50cb1161610f82210b0a00b23edc7db117123d602682cd04d20e7c46648c582da2312474c43504c91dae127824d0622114446c830f038e0e2405b876a8d23087c34848e38712071426248cb822e11420ffc0b703fd23160b980e69137130420287a88b0b) (q (ReplayFast.packedGroup 6 0xb14449400f9146003a056c0ad00450c3e045830e834f069c36842278812089a082c199020909761a0825c8abb0d2c2b140d588020352276c11f1165023e276808e87270084455404b8726012a2a8c16d0ff90c261ff83088a7f12fc44d453d869a20a2297c0070f2d14a61a3889e8a3f0d043824505892e20e211ac2350691134e05b869088db05bc45b4229868a22b2105c22904150cde1e3833688b30e7c3b643b3897e20d20dfc1bf0c610cce09b884885fb06dc269423b868618d42d8823b0e310b6e30c85f5088e168a0b8c2c508d903fe1cc80ff0e1e13bc09b81710eba0b6c0fe42918aa2178203fc07f11ad09361b484c8812b12f43c482fc80ff1fec04684cb052201fc2b081ad0d4901fe3fd808d09920a4412684cb09f613fc0a8820500fe1f8424a8223015e1cf41c583a3074a0e6417f876303aa02540db855c812b0dac1d980950bca0ccc2e443b3812a0ecc19985d50b3a08242e54095812a17421d9c61d0c3217d42e785a30467116429e83b280ff1fec04684c90522093426584ff09f622643528875112e1bcc0d981b50dfa08cc16f82e5110200541b584f3054a031c03f847b06220e22148c6e905210dd627285da866706742d542d989ca180215ec7710c31093627d837509fe0f7424b824c84b713ec27f83d3091a0932118c231085210942e142318c2a109c2dd419d8092067415e409187ee02441c2420b8e2a06842ce4209867e030c02e81a1088e14cc29c86b70a3e14543ac806f0666096c005871282af075c19f80c30092069c3ef87030fba082c10485290a5e14ac2aa856b0a7e0b64118866f02ae1412254c4a902ae0032280c1b709950d5e3c98500866f0c2c1ab833710e62222223c1a1088d1c560cc819d0b3d09361858359005a02bc059824d07111b96270866c8bcf04cc01144af8c6e1b8c30288130b65102e16882c909790a6621485bc811b1fec2c3808c812b179c30c862d0bee1f7c2d2408d8ff6235c372808d07321c3c2778137095e05c40fe8899012a1cf2046c6e50ff6235c27d84ff02a208142398423011a10e421b82990e2a1a941118885015202bc39e838b074a1d8c2eb86510caa102c0db85eb0c3e17f432487df0b55102e0ea860b0c22187c2fe86490c5e09c417b81990fba00fc03c800b08151c563fd87e1052317ac2728652811b1fec46b8291011a1a9427f84fb02a2088c05787150e7b13ec277843f07091c563fd88d70522023435283a50ec607542aec5eb0caa19442fe81878aba16f2063c03b0dd90236148843b11ae1fec27f84fb0de61bf437a87e1043a21d417282df030e1a242768131018e131c0da801505461bec188808c818f13341248369018d0a4637287fb11ae13ec27f8151086a1afc37486f70032214c1d183a50446221405480af0dda016c03c84c7052101e6266807906d51bb6002831311620e22372c8d70ff615c42b086e500ea1a92372c7fb11ae15c42b080590d49061e27f84ef0eca061a36ec3a30d12200c09a84f085b7025404d8255070a0b6c1fb41718e1e0e6437a86bb0d420b2c39e871481ff0e6438784ef10060b14165873d110101d60d786f30dba05c407f86890dda01d4453418785821c5202cc5710de606b437a81f30dba1a2445d8135114e01640c3457191821a24372405980660162113c5dd0baa173411385710bb50416082884086a70d4c2f7429986160a62461c8c30ca9233e16884708aa318a431c85510b69230e23c86588d4b13fc27d879310e91516183839506ba0c9a205c54508150a6627f837509f60a641ee86a48917182c30886550c3e1924245864b0ac618ba45fc5ed0b822194300487f860e0e7c3b0437589f613fc43f8874822b1a241ba8463022922c617282b891330e6427d889711320c4c38784ff106e22c443a489989f60e6444c48b185ca0e1244cc38105ca21d427f479380521e4a046c029000a0ac40468388888f081c34b42e985d20b9422348978052009c24e418d826e063243fc2e910fd222e27f815106160a64356887f0059220600f82d10e2921963a7850311291b0e11080090adb0c4c2b6431985860e22049c6c3063202bc04945178566145a42ec14911620dc442d41c98f02072242ac6110ca21c14317485389f612ac27747a386160f543d183d309fe1234016829987aa02cc05783890532093241cc21f0fcf0bd40044449897e022c224836e8f470f5427d454b8622152a386c39f060e13cc27781ed10060b3c162865b063111162c483a503571a1c2794163822e0dba07fc1ab03e61a2407181630f46061c0b780ff029a0902056c087088a02b20b8c1ab03e60e7c34483a501c605c22b0c89903f5145e2b08516897312e43f3844e88bb1174386480581ca034406686c88eb705cc0e844af895e1d6c36647918292073238ac3810e2a0e123a2c39f0e02216c27786cd0e8a02543c883188f4b079410a82448f4706ac07181088f3305d4262476d860e0c9a0f4c1e901c605b40c3475b81360fda386c2af10990c3e0ba830f111600b2364c0ad055e114235ec087071102b60b680ad00451a06185808b02ea0c3c36481d307ae047401642f5880a05cc17a456d82ea0c3a28bc8af117d107e20f85171185152e201856c89431a2433d412982522192048c09101890146028831885330cec14c833688ef227426a865f0c0a) (ReplayFast.packedGroup 6 0x21b21f5c79103a10d3625e84b3028a059a1a5c30b0ff20e22163c1730fdd0aa61548609069a1682154c34b06a2168a153c2a9054e0b1c17f4303817a235a118c2310cba16fc215861285db0e242db838285370e0417683a306050a3e21d84c8817b02f446d424189ea0b4c342423b90be13d41568684830b04d407540bd91f202f20b1c359026310e42644129826e11c205ec65700d711141bb403d887a232a00dc62f00d6006c0bd803d00d61bdc47d406b807a006c094806b119a02ee10c81e710da0e8c121808e80d704a446486490c3e00f400d886d0de61a2409881290cb20cfc436838b078602ec0d981b5011e081405e806b0b2e15642d6406b836a06cc1e1833f017a058c2cb85590ae601ac223823a81770cfc436838b03ce090412482050176058e1e186d7017904a601e801b0fc20fac01e87e111f503860da836a807b18bc070801b02f600f202fc06d005900f602f80e10ae200f446440e1807a006c02f80e111990396192800881c305b40f684f109e61d9434486dd025a0dbc3b440c180060e9434480e10ed102f61e1829b09ed00f600d803d02f602f2056c16d080a047c056888d090200b404481d108ba07aa05ec05f007a15c447d40ad89060474446403d8036017c01e856107d500f600d805f02da0a3c25f8403080a02b432480090c3e022c19f81631176195c0728391017a00f4224872f0f420bbc112403d811605b40f58185055e00f40338388817b12fc060884b007e0abc18e83890a920edc2c9855508ee02f2072c12901ca04cc1b7416383ea195c32c848b0ca102b60f680ad02c60022056c68910c61184056428f8036017c14788fb023e000c0b681ed109e11b40e880870b121da43a38804851f006c147805e88e311c446786a2851f05b4262828f1179129e32f86690c2e10cc3324475886617ca235c2711129111e319856b0b3510f61bc81ce824b10940924429832604f4207802c85e304ac091427383ba0bc20aac20d02aa08ba08dc2f7023507ee1e188a08237144c253406d87b6088427f405f8bae07ec036861f0cb219442fe86490c96230c02f85971141017e317833f0ca214d42ac832f04ea09cc108819900bd01b621481fb00360ddc22a84450ca6194430f862f0bfa19242eb865508ea10cc308806d0b7a109c252857d0ae6046a219c47505ee2054212857a80db0bf42d5806d01ba0814454437789de0ddc278442991f6195c0fd801b118e0fae1c78575081e00b40c9c3eb02ea022c0c9440f8112014c01383db0d860fee15a817687d7125c08e850508060ad4229438f87b204f415984950d521a341fd838900fa233c0e3844e86eb01f446741fb803607ec16cc84707460e9434286cd09e10ae60ba82ef025621ec01e41fb8cae07ec47c428f8806215a0e4c2b30d7a0722137c02701120e0c1c482c30f1a01f41da81d101420c3c13782b9000e048a137c2b5023e0022103c62709aa18a20fdc01b02f71d4c1e9817b034b0f6c016417b8ea6237c27f413b8bd6175c03f83cb02760e640fd85f08277069403f405981860684223851b1059006e00d800d00b101d643b802c80b3175c2f5805900ea136c39f407580b201fc1ec83db0f8e05ec21e87a680b301d402c401b8ca217ac006861f027601fc3e383b70c5e006c32441f5835e10e4265401b8bae006c45d85fd067e07d42d5401b835e132c21184390bfa0cfc308801b0ca907d638c871f088d003e007870908d504ee0fa813b0ae213842f041f580fe0f641ed81f50ae200b4219848d10ba0dd20fac1f5040e1d342fe862f0b7a184412ec27110c9081e03f874d076e09341a184db0c6e18142e285b310421d3a0fac4db0bbd00362f5807f001a0f2c3f141a788b617c20d2c3cb0275061e0d981650f160f8c05b877a82f717b40bcc157005900ee25d875509690036328807f001a17ac01d813b0fc217c201dc5eb07b20f6c1db803b0c5e00b40da84cd06d20cf42658423043613f4239873882af086c43b403b87b60f640bc81570dea1ec401686f30fc2086c27e8145048e09140d986bb03ea0ccc07582c507660e1c01d883682af136c016874909fa125c468413b89b61b92081c36909a102f638c85b4815700b4025c21b0865003600685ea80270da400984390cfe0f8c05a80ab0ee5003603f804b0c3e0edc05e862f001a17f200dc51f0ab2159c2ad85470afe09c417b855d07160e3c277828f07d61154254870a801b195400681d7030d003608081b705fa132c30584230c92081c0cc88550c22155c2ad855f0ab209c417b855d0a56151c2848567051e0fac1c7801b001902f6025861f0c5e02f42fe40dd8e2e1f9440440bd8caa19240ab85aa809717ac3f1807f0cce187c0d3824d0a0218bc1db86670c3e0f641ed8657009600b42f9848d086609c442e84e5117d012e30581d70c92215430885bd0096155c2ad855f04e210a40d286b70a56151c07a850902f6037412e840f017a144409d810304de00920d3c3db07b20edc2dd81a7005a1234219885d05b1069e0eb86150c5a00b40d385a48c2b19242d588130716139442d86528b77193430285b3005a075c0d3c1a7091a1ca2280c4370a01093621a824c811f023c3bb430984fa0c222b5c4270cf114fe201853e85fb10e417e4563891e13ec1e583fd079e13f405b86d5084200b40a4845311b2)))) (q (q (ReplayFast.packedGroup 6 0xbd4464401f85b215b4006842d003e013c0b986ff005a02240e684cb036a08fc05c404f85b215b4006842d009e002418880a700fa02fc024802d04ee0584244803a803f0b642b6800d085a00d400381730dfe037c016847d011204ac0e681d3019a034c20e828100ca007c051825480cb080c07181b100ca032a071c1030ead00d616c856d001a10b402780090622029c01a825102ee0e24244808708360ed40a082d1059212da053c3810706022402482510011013e2b6804f0f020024043868d0d8100d616c807d001a10b420e841900121224437831102460224141878d039d006e006801b00ee15b401a830b014e00a413f833506760d6c03140a7801a00d41858241001a006c03b80350ada03e4071830b10fa029c0ac838281c70c2c2b6800d009e0dd41c08349087e1f9a01ac00d003601dc2b680f9006a053c07140f98fee0032071c8db006a003400d807706ea013a03bc6c5011d00d600680c7006a006c4368699001a01dc261831101c6002423480f9085e02f406f8417093e05141d9814b0276072c1bf81e103ca078c14980eb0366043207cc01b10da038c234807706221a64180828104cd039637186370b661c5c2ef40e380ee006c4368699001a0b2c0bf868a80ef006c34c800d07020e0c0448077005a038c341836081c70394436832504a2078c07c81cb118a11a4090407780361a641a4867b03c60f94004401b801a006c185818300ee15b41ba887d0fee056c3c380e2848305cc46e415b801a006c18580770ada1fdc43e818306ea013c071c8d5014f01f4004816904b20b0c1da883b11c2048a03bc00d0036060c18583a30d0a01dc13f833506760d6439d87f7014d01de1d1807707fa038a03bc68907460c2c01e87670a8205cc341815902d2056c03b80bc83070c2c34c83830fee0566262817302d21fe200dc00d003613041ff84010012022c2b6869902561a22064c1590209006e00d800d0192053e0a788da814f0034015802907461a24135831f098a05cc0ba868305d209ec053829a829f1e1c01e83748193003400d803591b61a6424883490fcd006e006801b0ada1fdc00d803506ea236c006804f859620740164035803615b40068241006a10bc26580bd04ee1a0c00484c501be127c1d9813b01ca021c0e58183009d02f620e8419029e127a01ac035050209441888380806b0c0400d824108d215b4006826706220c942628383003a05b40648089006a1dd401680f9003214bc05e886900f103e621880f90839099e00686830012099c26280c5093e04ec07283b3010e0dfc0e582d30bcd09062b6800d05960d24004817f82fe0bd20e0c28111fe05fe249802c8037003400d80fb87fa031c1d180e38a821fda063c00d0d321fda03bc689063e00f412c83790d3a080200dc01b007a236a00dc01b001a1a6407180c7085e01dc26183110012037c24f80e50766072c0f7884f01d5037e20d80fb01a60c8c01640c7801a038c34c801b06021d8426183110502099c00480c5093e04ec07283b306fe09044278184818b108447f80d3064502f62fe860b0381006e00680c70036003421880bd0d120c7c262803d0d0609dc062841d01f205da01ec3a30d0a1a241d28589022e00f205ec00d003610c434c80e300ee130c18880090d4e03dc136841b08e6127c01380e5028a037c0e580bd03aa0d0c0fd826903e1024614880910ba205fc2d24269833a093e31780910cb107ee2fa85f70bf6181c2e5859f07861c5a0f8c6190c3a0244314419d8c9e18b42ea85a904220672048c3c30121070631786590c961cd42d54077898a0e041c180770d05038e07184c3083e118415784f503820e12071c4c509421a7c23184f48037003400d80c787fa1fdc2a083a30d31006e006801b074a1a2418f84c502e605d4004807f11b50316344825106f2106434e849e81231acc0fd407f8b121cc200dc4310d32006c1888381070601de128808900931074437841880370a043538008801b003400d83cb00fe207c11084fb0d5a202c0f8804906ca132426684350aea0be424a83f307f211a41cd804d018a01dc1514049803600341e5807f02f6006c00683cb00fe07c427d8473103e08844058337051e01242ba849505ca0b7c22b80910bfa195c1cb839b04d21954063824f01c60a641c7857d094a135c2e04049879613ec1108575092a0b9416f8457012217f432b838b0736175c06283f909d60cf42c7854d087a0c7402485aa845708ac0a9813901b621aa05ec439036e21c2006c01b001a0f1c1a5807e801b006c05e800c881f0fac1b7889087ef05d436f4299853218421c7c57306ef18bc308865108d616f2162c1eb037a0ccc162838485330a64328429d861e002209dc0e5053a0e0a087c6290c72178438b85b481cb1a6408c810f01c90036006813a86cf06cc477409981320922147c367102e0a3a1a5c1f111f50b2e12d80890ada014c004425b804e00a41fd41f187321c3c1bb886d03e21a1416586a107ee0fcc48183670189006e00d830307aa0d2c3d1825b09910d2e00d830307aa01fc1a5838f081d10f631184d70c4d103e00d830307aa01fc1a5840f005a064c466440f80521a6c110840f112d0e3e1c788cc86970f5427d806b09fe01b443a86ad05ca0d2a215c217042a00b205fc029004e0224004817702460b0c05f408f811e) (q (ReplayFast.packedGroup 6 0x6cc10d836702ba13fc123809b0f6101de183806d00ca1ee4016821b001213fc1db83d5050e1ee412f835f0d9e0aea036c06507a602aa02ec27101e2068c02e8195112901961ed884280a7124c4224035802601b401a404f800e00b4140849b0f5900d6009803507b20034016803d89361d4201ac00d0026009c36c802c804f087c447401f85920bfa00dc49904f61062009c00d00260ff446d401380360edc0068013003e10b416c86b1006a0f341eb80270986132c17781b503aa043c26a804e804f006c01a83cd001a007c216801307ae061c05b8089004e00f423e80530ce500f60068013003e00d4013801b079a0f5c04480b7085a061c01e88d50091013e07286268093009c056403d885a001c07e841d04ee1b4c07084ca806b003400d801f085a00d401e86ff005900f6009800d003e10b400d80350092013c1f1827d00fe02fc01e8008809f00d43d7848902c21be43be83ef0f49007e00d801f0026003405b807711f5007e00d800d003e013c18883130616019400480b907c501961bd830b0622130c00683c901961a32027c013003e1f8400d800d0122013c05c802c809f003400d8013003e1f840278091005a1f84048843100ab03f40c5404f806a0244016401f8026006c00688c900ee21b410a8373005a214405382e707ea00d2009c01b001a004c21682d9006a007c37f802d011202dc02988c8803f003400d8013085a00d416c83b70d1a0a0c027847d0faa007c20d826d0f5603b40438055079a0f5c0638009056a09dc251844b0c160e2c22a80650c72181c2f0866d065e162c275406589aa02f4108860480ab01fc032802c809f004c16c88c8807b01541fb403585ce0bac20c40138036003402780350026001c0b988dd0ece0dec0658027016e014c24f80df101a0312009c0350d16004c01a804f003601f404480b70012236c01e852480fb003400d8035098a01f4004802d01a60f8c0b4830911c2036434e81cf0d12032434240d9801a00d41b9837d04760964167826281a70e643878685037e0326156838680fb002403e80490732094438781bf070d004e027801b001a004c261831106160dec06480cb004e02dc0e9805301a6127c40740cb805a04640e9807f02a210bc14087ac81931a34009c00d04820034141804f0036004c06488c9012200b404480c700120ad4251837508960134209854a81930034027801b11921ebc048c81d09260474229837d056a04a4207407d87c605a4024401380fa013c00d800d1192004c1f1804900fe1a040b44013919201f4141801b011202dc0638009056a128c1ba878d0896073423984c9067a0f5c009826d0121004e00680130a5d031e05a80b70571004e1eb83b7056a152c251838b059a081c1358013018e193425785de818f135428740bf87c61f6402440ad8d06022e17881d280fb0034027801b079a01fc3d788c900cb124c08e845307ee1fb202ac1470296106a027c01b001a00ac0c582e705d61064218804f10ce1312027c02b0052130c346837b10b1007e08b845f0899006e1a5800d003e0b6400d84bf08020ff43fb808b0d32013c1c4807d00560aac05f404f8116019434c401b803e0b64464804f003e0b64006842d00360814056847d0faa02e420d826d00fe03b407b821700aa0c2c32c8207018e1354326833f0c6d031e26a80bd8c6e1b8c2ef8605065e1c7c42040918bfa093c324404f803e0b6400d88c905b20034216804f0d1a0722027c00d00fe085c027401f801a007c0158091097e0ffc20083fd0012022c34c8389058602f403e80bf876a048c051836e817b007c04884bf001a10041ff800901160e2434c82c307fa00ac014801b0d0a0dbc3bf87770449024600f800d0122236c05cc2b309221aa2053c17307461a24342811303a1024600d801f0d1a00d426283a10011007e006801f097e0ff407c80c70116019618c8540803f006c21588db001a01942178431014e05cc0038003003e006c08f80550616070404481d109da105406c813301d60b14364405582e6003414180b9005a01540c2881c80cb006c0538173003e003403f821701722324006807f0112085c0b98205023e074403282c106661142032c1d5023e0034265819709920cf41858173000e0abc0f584ed08e601941368281082e0da406c81fb01b607c4072819d07220242032c41d0d4e03b403284d5113a171430280c90bbd02e6141826e814f236c346801f0036029c04581c700120d241ba8676814f007c00d838907060b0c15a8375076a2364050829c809f022412d80090626013a03fc0490daa1ab420d404f85060e0c1c4878d05860ad41da8009014205d41f5830e803f003407d801b001a00d400f800702e623743b3804f014e01fc217828111fe108404480d303a21a141d186a1070901fe00d800d003e05cc46e804f014e106c36a8217011201fa053c151093d01fe006801b003e05cc46e804f040a03b407b80d303a207540f688d300cb19ac30385e10192171a027c173114a045408f84f50cfa074200fc0350d1600d400f84c5038a0e0c1c483a5009e0024128820102a20534210404f80fe002201ac3130f31007e0048311098a029c0e283a5071201fc12880bc8037003400d842d05b215b400f830b0fee1bbc120804f0069007e00d82d90ada003421687f7003e121c20c827b0012) (ReplayFast.packedGroup 6 0x123c23986d9090a00d401e876103fe02b41c4838b0d121b7415f81f9007e07d4150403f8c3e17f4324803f06d613242668431032e1954317805f0b5500fe0d886eb031e108c218803f0c16195430885bd063a153c0ed4057802a003402686d9007a00b2019c015006a09b402686fd09fe003427d848f0d56014c20984c9067a02bc01986d906220a043eb8057052a12142f5864900b20e2c00dc4ef09e6006c160405f8b7a06a434b40598b5617f4104862e80af18642f282bd104a0b6a029c30b016602bc01986b4807b013400a803d0019013e179811a809b0f641ed802d002a0134006804f105501461fe843100a5013e00a800d07fa125c1ed83d907aa05340a4807f105e114c2178886809b194c00a80350e8500e60eb8104804f13cc01384ee80670e24170825105d900ae06181a11059009e3b2840c803704dc0b8401787fe006a00ac01706be1f0400a4017802e0f5435788731171005e00a8039060e009c1fe848f002e01341ec83db006600b412588e100561132026c48f07fa1de40268235050220bc20c80d5029a0fd2019c027002e0054183868f091e0ff41ec83db0b1a013c196865b00661fb200bc015060e1a3c163819302ea005c004869307f5009e0138086809b12641ab403d893613ea013c027002a00f43494027802a009c036805e803f10c42654017860e0f6424a82b30a2e0e2420188e4802b005400f806b0852022400f4015802a01dc01c85870136014400b84ff011a0814264835d0cce013200bc01f07b20f6c03a801500ee005403e8016809b17bc302864d0b66177c1198636802f00e42fe801f09f200e41ed82230136019c00a87930daa05240a18017012201441e5805700b20cf400b805101360054183809f099604240748135009a024a04fc33d002e014404d8015003e0c1c263810b01d204d4010867704ca024e053832c80b30c1c1b9858d0642130420187a880af161c18384cd0b06065c227845500560c9c195838b007e015c2f786050c2e19342d98637068a016202bc05709b6178a02bc0570b1e1644296850902fa08b2048c307080a1dac262858d005604fc067883d064d014604d8015003e07d40d78711099a02341ec83db050a014403a4015803e005403584290113020426984fa810312542ba4015802a0d741e5808d0991005601c80150102161c0ec87ff06a5005604d801f0126024404487c50f7a005204dc7cd07aa222c27d409389fe13f409e83db052d0246183801f0f3e161c04080390f2602241af84c9011a0f6c27c822302920244193832904c223ca048c8af073a0dc42c682ff089e130412982a3066604d4373408980721e4c1428081003e00e4183843b0992014427d8235092e161411188850126146405783210a7d0146183879f00720f6c27c82230292022402887f30056113a028c54b00a20022044c8af06e21634190844f098204d40c64081803e0f4c365847f0dd20f6c1e58081086e00ec0af802c810305ec00f86e907961b2c23f84fd01720f4c01c8307012205240a184b908be22bc0158327065a0cf401f8363013e026a02bc4db09d61722015c7f30102114a00fc039060e007c014802b07b20f4c27f84fb10fe0814356847305be0b943ed838107120e2c4578395015607140de81c708ae11a426280bb017a015c03bc363102d015e3f4808906be015c03b864d094e18da03bc07703be082c275858f0b2214b4284822a817b06bc0f440bb90fe11a40b5813901a2039c20388bb002a02ec1af879a8177194422b8231017618ba02bc60300ae180205dc6110c9219c42d88663086601742e140ab803e0f6401c83d30d49007e00f80ab093a069427d40b98f461f32055c01f00be02aa056c22309f202bc1c482ed000a001c12b858081571d143d3409189f613f41ed8222803f024400f87450ea61e9a053c03f013f19242d585eb00b218ba04dc5ff0b3e17dc2f9805d0b71024618383950a8a0f2c478401f803e13f410f8086803f007c1b188cd10021162044c4c9060e1fc4048832a803f052c0a883070112027c00f84c501360d7c26484cd08d2013415d81810655007e0a8814b0112027c27f83d5003e01f404dc15109fe0f5404d401f84a60c1c00a846901360d7c153804d0546007c193409f860e0e7c38684f3100220fc196409b876e0a1a044c3f7010f161c3d3407d86be04c203bc2270bb1015e2ff85fb08ea17da01cc03900ae01b61ec86d880af00e44038065005900e604d803907b2202c27d84950f4d00e602b803900ca00b40ab871c80af0194183805707b2202c03b4057810e00e404d805700da01943dc802d043601f427f84fd002a0edc1ea814504a60a1c1af82a70e46022204dc0bb03ed021e33a803880af0e541ae83cb103e08e4198403980ca0c1c2628039000605cc02b802d07b201de27d82e51105015e032803900ee0c1c26281730b0e05bc001806d0f72086c40f84ff09fa0edc1ea81450136027c02b407782ae00b41ec887880730c1c262806500ee00e404380a707b20fa427d839d0dd9029e183806500ee131401c808702ea161c019800500da1ee401682ed04360edc1ea83cb09fa051404dc08909920d7c1434089860e0224048c46900990226196832b10661cca043c157005a0f64363407780ca0c1c03b83d900120ac4405888280ef01940bc807680fb))) (q (ReplayFast.packedGroup 6 0x66c02486590d7e1194317861f068209c428f805b0abe11cc3954049804210b432884370b7a066c078804903220814109808f0bd501260108423085a194421b85bd01e2066c0248649001a18f421a86110a6614dc29c86b701ea14543e582290ca61f4c3df87250c3d01261d4828d0bd6194c10981910a0614c201dc00d00761afc023c0590c7900ee01084350c2200ec0098021085a10dc2de85eb0c5e17f412e8650807700ec01084350752182c216843710aa156c07a8376807700842168435086e187c308862f068216f42f585fd10aa194438f874e801b008421687450019004e00987008043008401d8847034e00ec423802108b60054011403b8042119c22d846f0ebe00ec25680470d7e13f427d8045099608dc0a1803902ce004400d403b8042116c23386890ebe11bc01d80110045011627e80b709f500ee02284cb0042116c233846f008e1afc027803b049a0124028c02d0072123427d40498d9a027419981b9043a091201dc047009e0084233845b08de0ccc366803b091a00b4344804909fe08840114049816e0124011404f8f1603ca024c0971076073406b8122808f008422d84670d12015c32c40458042119c344845b0006008e2f485ed09ce1902010c4ef09e2028c2648021004604bc25e83f1012a0d7c00f80150605008626580a30042102c1d383ab059208f41a680110e9a07f2020c3b90b2900ce279803309e100fe1dc855c805706b4012c1f309e207cc3668467096202643ca401f89de1f242784017879e0f4401640138d0a0eac42340118c92004401a838b075e000c0098047002e007c21b8025071600d41d78003005600fc2e888110b4900fe01a83af000601042ce85d30a521784264836b007e138c2ed4041871620242d5403f88b611fc27884b305f61a12015c5f70b9620242cf40258a02005a008c03507160ebc0018013008e005c00f8437020206ec2e785f50c36140430c81990c3a0d0c2d182bd0e32030c2ab855f0ab213242a185210a76159c1b5802b00de011403087f507ce0a2402080110a1a148c012808305ae0db200fc6bf003e186c26f8628803f1afc40c8052802f187c023838b002e007c17e88190c92184431786550aba194200fc61f008e004c01a83af00060e2c00f81630c9216ac024803f0b95012632a87d10d6e15944088110803f187c0238013006a0ebc001838b068601942d580670ba220442fb40178c3e011c0098035075e000c1c58431003e13240db804f06d6018c028801709fa13fc45a8499007202c40248173062a2372024c3af0092022c1ff827709861ed41d886850eca13c200bc221043e00b413c86d905ce0b7400b81070df60a92028c431091e1d0402883fd105602dc378406781ba16542e540658baa18b42d487070a16208a031c03500a5013e01a83af003e06dc30f80470026000c1c5804f00a7143c26f85d30bf218ec40885a6809f1b6c2ba84ff116a0f7a026c4970f65011e0098035075e000c1c583b7008e173c2fa861d0c360eec1de83bf077218a430c84fb09fe15d40b188190d7e1b6c1ee8473040a18242d186250c42188c21280650ad215bc2bf8509009e07743c74047876e004c01a83af00060e2c03184fb09fe11cc0a88205044200b416a849901e612543dd8163009a206402385530d6e1484284856500a601a4033864900d6082c29e80c3014a08bc3c783ed02aa049c139406b8bf2138c30040698c86138c33140538bba16742ea85cb00ca1732023c0690bb217742ce85d50ba6172c2e685db084a0bdc1df820b00a6159c2b4851d0ae615fc396804f00e2011c145831a80d319243e880678b4e138c2d7406585ee014a026c163067a205c0264063806a00c2009c035075e000c1c5861f0366079c3bb82d104861b141d8820504320274124815302ca018c03286470ba618ec018864308f2004c2cc857f024a183426782fd0c5620242d34065806a0ebc3bb82d103ce090c10c805880c718fc26f866080bf047c3ad405580aa00b2018c6590f9e192200ec02d079e21e200dc79309fa0bac27f401389ee137c23c8642800707b42798003003600541cf8012800707b427884f305a205b4001801d0ec6008c2a880310725007600e80a10311006e0f684f109e60b440b68831025a1d7c011801b014203340c4405381860d441f6403d807a1a1c029405b8e6e104202cc4df0cb100be00a84d90c7900a632c80150c7900161aa802f000a00a202bc4dd09be1902014c355060a1edc357400586aa0c140028029016a1b8445c40058f06018c194800507560992017c30506560aec01780050d5e209c19c405389e6118c1e0404d8552183c1a785a8807f175c31e8649071a204201ec4f109de07bc1e0403987c200541f1403385a20ec2013c00500d100660f984f0802b005400c800d0ac600d41e580ff0ff500660268015001a1d0400a8019006a1e9a00dc29f0ed1006600a800d009a13ec27f848f00ae014c02b8033002a003402684fb091e1b6427f8485007a130c188831300121a9c00d83a3004e11ec17f82a10031009e34481f90181006600a800d009a13ec24784ff00ae1214032803d06260c4400480330d4e00d42f585fd003212fc05480b3040a009c1d2805b00f206e403d84c7083a03b432a88e70072175a01ec04d09fe015c05780650066081400a800d09f6) (q (ReplayFast.packedGroup 5 0xac040804d09fd0006000838b0061000600d8001002200c2000c007003600d4000803b0ca2008c350801e8003001400d8035000e1ddc00185d709e207540004005803600d41db83c509f6020427f40018c3e001420484e90066011c32a85fd0c5e19242de88e703320cfc07887dd020a010c102820f041a1c9c02d82750002003c0774007803600c400884e9000a000c00386870b1200241c5809d012e00d4016802f098a0c340e88441006e218400680330072081432a80a10c7a194400e80270015007600d8005000600c41c580070d0e1624004802d098a0c34008809d012e00d401781d1088200dc430800d0ca213a401982050caa028431e80210017192430f85fd0c5e175c2de801d0332009407885ab0d2a18441b4853700f6141c005871a805b006c01a863d005a162401880970d0e11040e7808100b100b62c4801b000e1a1c0048035008e13f427d81c3005a15d201dc01b006f00d4023400989820022003c0070d0e162402f80970061001e00d8035023e001c277401b806e18f400d84d90cad00de00a865900361dba019c03d0ca2109c2de402f8f0a00ca004c403088600240e840298cae187c00bc02f09d20c5c01b40138cae005c009400f833e15dc2bc85150a4e1424007401d8c9217f401d801d005100ee01d85fc807b19540028656807714a43244007909a0b0c003403984420bbc27f4031835613ba003c007080a00c201bc645006a1e72018c44d08a20b9415b402d85c6114a015c4fb09fa087c3d94017802a18f400c84e7002e17aa012c38d007d008e2478720801302140044021806e002200ec3470081005e00b8221043e007200bc4ff09fa125c00b401b875a07bc343875f09dd00361fe848f1056158c3a0800d008a087c02a803905c61aa200cc74b002a236a009c65909c217ac01e88d2801b20ac3a080b7003600e2002c021086a18440028019004210dc0128013004616f42f585fd04ba18ba002c005001a1ee430f4025800a0c1402740238f860082002c02500090066006861e800b00340108435085a10dc2de86110ca2187c2d5800500ba18ba006c00d007600641d4828d004500660128019001a00c40244025804200ec21b802a803300ec010843700a606d4012803b00960064016805101e5014e010803b009600640168317103603cc1db86bf086a0dac36780488033008401d8045043a12ac27f801900a30edc024403b80a61afc02b83a900760edc27f80f30442014202bc053001a00ec1db86e90045014e0068046809f0d8c01084cd00760edc35786b900e60ca419583ab0fd5012601d8021086a10b421b84230bae16f4308865101e2) (ReplayFast.packedGroup 1 0x18659000223d2001c0010bd60054273863c800300640008013002e006c30f40018002006c0144001803600d431e800100b2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1819945 : (runProg 6 (evenMask 217) (s1819945,get4 s1819945 0) p1819945).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z141 := (m.sepC 3 (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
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
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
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
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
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
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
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
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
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
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h50 h60 h61 h64 h91 h114 h122 h123 h125 h128
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u61 (R u57 Z2915 57) 61)
  have u59 := (R u61 (R u57 Z2919 57) 61)
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3925 u50 50) u114 114)
  have u66 := (R (R Z3926 u50 50) u114 114)
  have u3 := (R (R Z3965 u50 50) u114 114)
  have u67 := (R (R Z3966 u50 50) u114 114)
  have u8 := (R (R Z4001 u50 50) u114 114)
  have u72 := (R (R Z4002 u50 50) u114 114)
  have u27 := (R (R (R Z4070 u50 50) u91 91) u114 114)
  have u124 := (R (R (R Z4150 u50 50) u60 60) u114 114)
  have good : Claims4 f s1819945 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z1530,(R u121 Z2529 121),Z4097⟩,⟨Z579,(R Z1794 u67 67),Z2835,Z579⟩,⟨Z951,(R Z2062 u72 72),(R (R Z3263 u123 123) u125 125),Z951⟩,⟨Z1298,(R Z2323 u125 125),Z3830,Z1298⟩⟩,⟨⟨(R u70 Z279 70),Z1576,(R Z2646 u123 123),Z4117⟩,⟨(R u70 Z677 70),Z1846,Z2857,(R u70 Z677 70)⟩,⟨(R Z1051 u69 69),Z2156,Z3439,(R Z1051 u69 69)⟩,⟨(R u27 Z1381 27),Z2362,Z4020,(R u27 Z1381 27)⟩⟩,⟨⟨Z424,(R Z1635 u128 128),Z2730,Z4135⟩,⟨Z755,(R u70 Z1938 70),(R u121 Z2943 121),Z755⟩,⟨(R u71 Z1142 71),Z2225,Z3619,(R u71 Z1142 71)⟩,⟨Z1462,Z2387,Z4043,Z1462⟩⟩,⟨⟨(R u27 Z493 27),Z1724,Z2787,Z4157⟩,⟨Z876,(R u71 Z1997 71),(R u61 (R u57 Z3118 57) 61),Z876⟩,⟨Z1198,Z2264,Z3735,Z1198⟩,⟨Z1508,Z2430,Z4062,Z1508⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z1536,Z2594,Z4102⟩,⟨Z622,Z1799,Z2839,Z622⟩,⟨Z998,(R u121 Z2100 121),Z3339,Z998⟩,⟨(R Z1318 u122 122),(R Z2328 u125 125),Z3868,(R Z1318 u122 122)⟩⟩,⟨⟨(R u71 Z312 71),Z1587,Z2657,Z4122⟩,⟨(R u71 Z720 71),Z1850,(R Z2885 u64 64),(R u71 Z720 71)⟩,⟨(R u70 Z1089 70),(R Z2166 u122 122),Z3563,(R u70 Z1089 70)⟩,⟨Z1392,Z2371,Z4024,Z1392⟩⟩,⟨⟨Z437,(R Z1639 u128 128),Z2745,(R (R Z4140 u50 50) u114 114)⟩,⟨(R Z789 u72 72),(R u70 Z1946 70),(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128),(R Z789 u72 72)⟩,⟨(R u71 Z1150 71),Z2232,Z3707,(R u71 Z1150 71)⟩,⟨Z1471,Z2410,Z4049,Z1471⟩⟩,⟨⟨(R (R Z526 u67 67) u91 91),(R (R Z1744 u66 66) u114 114),(R Z2800 u114 114),Z4163⟩,⟨(R (R Z896 u66 66) u114 114),(R u71 Z2003 71),Z3158,(R (R Z896 u66 66) u114 114)⟩,⟨(R Z1212 u72 72),(R u124 Z2269 124),Z3761,(R Z1212 u72 72)⟩,⟨Z1512,(R Z2458 u64 64),Z4081,Z1512⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),(R u27 Z1541 27),(R Z2619 u59 59),(R (R Z4106 u50 50) u114 114)⟩,⟨(R u70 Z661 70),Z1828,Z2844,(R u70 Z661 70)⟩,⟨Z1034,(R u121 Z2107 121),Z3372,Z1034⟩,⟨(R (R u27 (R Z1344 u25 25) 27) u59 59),Z2341,Z3879,(R (R u27 (R Z1344 u25 25) 27) u59 59)⟩⟩,⟨⟨(R u65 Z399 65),(R Z1613 u64 64),(R u124 Z2682 124),Z4126⟩,⟨(R u71 Z727 71),Z1889,Z2898,(R u71 Z727 71)⟩,⟨(R u70 Z1099 70),(R (R Z2193 u41 41) u59 59),Z3572,(R u70 Z1099 70)⟩,⟨(R u124 Z1417 124),Z2377,Z4028,(R u124 Z1417 124)⟩⟩,⟨⟨Z457,(R u65 Z1679 65),(R Z2751 u125 125),(R (R Z4147 u50 50) u114 114)⟩,⟨(R u65 Z828 65),(R u70 Z1951 70),(R (R u124 (R Z3103 u123 123) 124) u128 128),(R u65 Z828 65)⟩,⟨(R u71 Z1156 71),Z2241,Z3713,(R u71 Z1156 71)⟩,⟨(R Z1479 u125 125),Z2418,Z4053,(R Z1479 u125 125)⟩⟩,⟨⟨Z553,Z1754,(R Z2805 u114 114),Z553⟩,⟨(R u27 Z907 27),Z2019,(R (R (R Z3206 u122 122) u125 125) u128 128),(R u27 Z907 27)⟩,⟨(R u121 Z1252 121),Z2304,Z3784,(R u121 Z1252 121)⟩,⟨Z1517,Z2472,Z4089,Z1517⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z1564,(R Z2641 u123 123),Z4113⟩,⟨(R u70 Z670 70),Z1833,Z2849,(R u70 Z670 70)⟩,⟨Z1041,(R (R Z2138 u41 41) u58 58),Z3384,Z1041⟩,⟨(R u27 Z1376 27),Z2358,Z3884,(R u27 Z1376 27)⟩⟩,⟨⟨(R u65 Z411 65),Z1619,(R u124 Z2693 124),Z4131⟩,⟨Z735,(R Z1901 u69 69),(R Z2909 u128 128),Z735⟩,⟨Z1105,(R Z2220 u123 123),Z3578,Z1105⟩,⟨(R Z1422 u91 91),Z2383,Z4035,(R Z1422 u91 91)⟩⟩,⟨⟨(R Z469 u66 66),Z1687,Z2756,(R (R Z4152 u50 50) u114 114)⟩,⟨Z840,(R u7 Z1965 7),(R u61 (R u57 Z3111 57) 61),Z840⟩,⟨Z1181,(R u124 Z2257 124),Z3719,Z1181⟩,⟨Z1485,Z2422,Z4057,Z1485⟩⟩,⟨⟨Z574,Z1778,Z2811,Z574⟩,⟨Z931,Z2042,Z3257,Z931⟩,⟨Z1269,Z2311,Z3792,Z1269⟩,⟨Z1525,(R Z2486 u128 128),Z4093,Z1525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1533,(R u121 Z2531 121),Z4098⟩,⟨(R Z601 u5 5),(R Z1795 u67 67),Z2836,(R Z601 u5 5)⟩,⟨Z954,(R Z2063 u72 72),Z3319,Z954⟩,⟨Z1306,(R Z2325 u125 125),Z3854,Z1306⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R Z1581 u91 91),Z2647,Z4118⟩,⟨(R u70 Z679 70),Z1847,(R Z2880 u64 64),(R u70 Z679 70)⟩,⟨(R Z1053 u69 69),Z2158,Z3441,(R Z1053 u69 69)⟩,⟨(R u27 Z1383 27),Z2363,Z4021,(R u27 Z1383 27)⟩⟩,⟨⟨Z431,(R Z1636 u128 128),Z2733,Z4136⟩,⟨Z758,(R u70 Z1940 70),(R u121 Z2944 121),Z758⟩,⟨(R u71 Z1144 71),Z2227,Z3620,(R u71 Z1144 71)⟩,⟨Z1465,Z2388,Z4044,Z1465⟩⟩,⟨⟨(R (R Z521 u67 67) u91 91),Z1730,Z2788,Z4158⟩,⟨Z882,(R u71 Z1999 71),(R u61 (R u57 Z3122 57) 61),Z882⟩,⟨Z1200,(R u124 Z2265 124),Z3758,Z1200⟩,⟨Z1509,Z2433,Z4077,Z1509⟩⟩⟩,⟨⟨⟨Z141,Z1537,(R (R Z2615 u49 49) u59 59),Z4103⟩,⟨Z625,Z1803,Z2840,Z625⟩,⟨Z1000,(R u121 Z2102 121),Z3341,Z1000⟩,⟨(R Z1319 u122 122),Z2329,Z3874,(R Z1319 u122 122)⟩⟩,⟨⟨(R u71 Z313 71),(R Z1609 u64 64),Z2666,Z4123⟩,⟨(R u71 Z721 71),Z1880,Z2886,(R u71 Z721 71)⟩,⟨(R u70 Z1091 70),(R Z2167 u122 122),Z3564,(R u70 Z1091 70)⟩,⟨Z1412,Z2372,(R (R Z4025 u50 50) u114 114),Z1412⟩⟩,⟨⟨Z440,(R u65 Z1670 65),(R Z2747 u125 125),Z4143⟩,⟨(R Z791 u72 72),(R u70 Z1947 70),(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128),(R Z791 u72 72)⟩,⟨(R u71 Z1152 71),Z2234,Z3708,(R u71 Z1152 71)⟩,⟨(R Z1476 u125 125),Z2411,Z4050,(R Z1476 u125 125)⟩⟩,⟨⟨Z528,(R (R Z1745 u66 66) u114 114),(R Z2801 u114 114),Z4164⟩,⟨(R (R Z897 u66 66) u114 114),(R u71 Z2004 71),(R (R Z3184 u58 58) u64 64),(R (R Z897 u66 66) u114 114)⟩,⟨(R Z1214 u72 72),Z2271,Z3762,(R Z1214 u72 72)⟩,⟨Z1513,(R Z2460 u64 64),(R (R Z4083 u50 50) u114 114),Z1513⟩⟩⟩,⟨⟨⟨Z187,(R u27 Z1547 27),Z2626,Z4107⟩,⟨(R u70 Z664 70),Z1829,Z2845,(R u70 Z664 70)⟩,⟨Z1035,(R u121 Z2109 121),Z3373,Z1035⟩,⟨(R (R u27 (R Z1345 u25 25) 27) u59 59),Z2342,Z3880,(R (R u27 (R Z1345 u25 25) 27) u59 59)⟩⟩,⟨⟨(R u65 Z402 65),Z1614,Z2683,Z4127⟩,⟨(R u71 Z729 71),Z1892,(R Z2906 u128 128),(R u71 Z729 71)⟩,⟨(R u70 Z1100 70),(R (R Z2194 u41 41) u59 59),Z3574,(R u70 Z1100 70)⟩,⟨(R u124 Z1419 124),Z2378,Z4030,(R u124 Z1419 124)⟩⟩,⟨⟨Z463,(R u65 Z1682 65),(R Z2752 u125 125),(R (R Z4148 u50 50) u114 114)⟩,⟨(R u65 Z830 65),Z1952,(R (R u124 (R Z3104 u122 122) 124) u128 128),(R u65 Z830 65)⟩,⟨Z1163,Z2251,Z3715,Z1163⟩,⟨(R Z1480 u125 125),Z2419,Z4054,(R Z1480 u125 125)⟩⟩,⟨⟨Z556,Z1760,Z2806,Z556⟩,⟨(R u27 Z913 27),Z2023,(R (R (R Z3207 u122 122) u125 125) u128 128),(R u27 Z913 27)⟩,⟨(R u121 Z1260 121),Z2306,Z3787,(R u121 Z1260 121)⟩,⟨Z1520,(R Z2482 u128 128),Z4090,Z1520⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z1569,(R Z2642 u123 123),Z4114⟩,⟨(R u70 Z673 70),Z1837,Z2850,(R u70 Z673 70)⟩,⟨Z1043,(R Z2139 u41 41),Z3432,Z1043⟩,⟨(R u27 Z1377 27),Z2359,Z4015,(R u27 Z1377 27)⟩⟩,⟨⟨(R u65 Z412 65),Z1621,(R Z2696 u114 114),Z4132⟩,⟨Z739,(R u6 Z1918 6),(R Z2910 u128 128),Z739⟩,⟨(R u7 Z1116 7),(R Z2222 u123 123),Z3579,(R u7 Z1116 7)⟩,⟨Z1428,Z2384,Z4036,Z1428⟩⟩,⟨⟨(R Z472 u66 66),Z1693,Z2781,Z4153⟩,⟨Z845,(R u71 Z1988 71),(R u61 (R u57 Z3112 57) 61),Z845⟩,⟨Z1191,(R u124 Z2259 124),Z3721,Z1191⟩,⟨Z1492,Z2424,Z4058,Z1492⟩⟩,⟨⟨Z575,Z1784,Z2817,Z575⟩,⟨Z937,Z2049,(R (R (R Z3258 u123 123) u125 125) u128 128),Z937⟩,⟨(R (R Z1291 u25 25) u58 58),Z2315,Z3826,(R (R Z1291 u25 25) u58 58)⟩,⟨Z1526,(R Z2487 u128 128),Z4094,Z1526⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z1534,(R u121 Z2532 121),Z4100⟩,⟨Z612,(R Z1797 u67 67),Z2837,Z612⟩,⟨Z976,(R u121 Z2093 121),Z3320,Z976⟩,⟨Z1307,(R Z2326 u125 125),Z3861,Z1307⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R Z1585 u91 91),Z2653,Z4119⟩,⟨(R u7 Z704 7),Z1848,(R Z2881 u64 64),(R u7 Z704 7)⟩,⟨(R u6 Z1069 6),Z2161,Z3512,(R u6 Z1069 6)⟩,⟨Z1386,Z2365,Z4022,Z1386⟩⟩,⟨⟨Z433,(R Z1637 u128 128),Z2736,Z4138⟩,⟨(R Z786 u72 72),(R u70 Z1941 70),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R Z786 u72 72)⟩,⟨(R u71 Z1146 71),Z2228,Z3652,(R u71 Z1146 71)⟩,⟨Z1466,Z2394,Z4046,Z1466⟩⟩,⟨⟨(R (R Z524 u67 67) u91 91),(R (R Z1742 u66 66) u114 114),Z2793,Z4160⟩,⟨(R (R Z894 u66 66) u114 114),(R u71 Z2000 71),(R u61 (R u57 Z3123 57) 61),(R (R Z894 u66 66) u114 114)⟩,⟨Z1207,(R u124 Z2266 124),Z3759,Z1207⟩,⟨Z1510,(R Z2456 u64 64),Z4079,Z1510⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R u27 Z1539 27),(R (R Z2616 u49 49) u59 59),Z4104⟩,⟨(R Z627 u69 69),Z1820,Z2841,(R Z627 u69 69)⟩,⟨Z1002,(R u121 Z2104 121),Z3351,Z1002⟩,⟨(R Z1320 u122 122),Z2330,Z3875,(R Z1320 u122 122)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R Z1610 u64 64),(R u124 Z2678 124),Z4124⟩,⟨(R u71 Z723 71),Z1883,Z2889,(R u71 Z723 71)⟩,⟨(R u70 Z1093 70),(R Z2168 u122 122),Z3566,(R u70 Z1093 70)⟩,⟨(R u124 Z1414 124),Z2374,Z4026,(R u124 Z1414 124)⟩⟩,⟨⟨Z451,(R u65 Z1673 65),(R Z2748 u125 125),Z4145⟩,⟨(R u65 Z824 65),(R u70 Z1949 70),(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128),(R u65 Z824 65)⟩,⟨(R u71 Z1153 71),Z2236,Z3710,(R u71 Z1153 71)⟩,⟨(R Z1477 u125 125),Z2412,Z4051,(R Z1477 u125 125)⟩⟩,⟨⟨Z550,Z1746,(R Z2802 u114 114),Z4167⟩,⟨Z898,Z2005,Z3204,Z898⟩,⟨(R u121 Z1249 121),(R Z2298 u41 41),Z3763,(R u121 Z1249 121)⟩,⟨Z1514,(R Z2461 u64 64),Z4085,Z1514⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z1562,Z2627,Z4109⟩,⟨(R u70 Z667 70),Z1830,Z2846,(R u70 Z667 70)⟩,⟨Z1037,Z2112,Z3375,Z1037⟩,⟨(R (R u27 (R Z1346 u25 25) 27) u59 59),Z2356,Z3881,(R (R u27 (R Z1346 u25 25) 27) u59 59)⟩⟩,⟨⟨(R u65 Z405 65),Z1616,(R u124 Z2690 124),Z4128⟩,⟨(R u71 Z730 71),Z1895,(R Z2907 u128 128),(R u71 Z730 71)⟩,⟨(R u70 Z1102 70),(R Z2217 u123 123),Z3575,(R u70 Z1102 70)⟩,⟨(R u124 Z1420 124),Z2381,Z4031,(R u124 Z1420 124)⟩⟩,⟨⟨Z466,(R u65 Z1684 65),Z2753,(R (R Z4149 u50 50) u114 114)⟩,⟨(R u65 Z832 65),Z1958,(R u61 (R u57 Z3106 57) 61),(R u65 Z832 65)⟩,⟨Z1172,(R u124 Z2252 124),Z3716,Z1172⟩,⟨Z1481,Z2420,Z4055,Z1481⟩⟩,⟨⟨Z568,Z1763,Z2807,Z568⟩,⟨(R u27 Z916 27),Z2025,(R (R Z3209 u122 122) u125 125),(R u27 Z916 27)⟩,⟨(R u121 Z1261 121),Z2307,Z3789,(R u121 Z1261 121)⟩,⟨Z1522,(R Z2484 u128 128),Z4091,Z1522⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z1570,(R Z2644 u123 123),Z4115⟩,⟨(R u70 Z674 70),Z1839,Z2855,(R u70 Z674 70)⟩,⟨Z1045,(R (R Z2140 u41 41) u58 58),Z3434,Z1045⟩,⟨(R u27 Z1378 27),Z2360,Z4016,(R u27 Z1378 27)⟩⟩,⟨⟨Z417,Z1624,Z2700,(R (R Z4133 u50 50) u114 114)⟩,⟨Z749,(R u6 Z1920 6),(R Z2911 u128 128),Z749⟩,⟨(R u7 Z1127 7),Z2223,Z3614,(R u7 Z1127 7)⟩,⟨Z1457,Z2385,(R (R Z4041 u50 50) u114 114),Z1457⟩⟩,⟨⟨(R u27 Z484 27),Z1704,Z2782,Z4154⟩,⟨Z856,(R u71 Z1993 71),(R u61 (R u57 Z3116 57) 61),Z856⟩,⟨Z1194,(R u124 Z2261 124),Z3722,Z1194⟩,⟨Z1493,Z2425,Z4059,Z1493⟩⟩,⟨⟨Z576,Z1786,Z2833,Z576⟩,⟨(R (R Z945 u67 67) u91 91),(R Z2059 u72 72),(R (R (R Z3259 u123 123) u125 125) u128 128),(R (R Z945 u67 67) u91 91)⟩,⟨(R (R Z1292 u25 25) u58 58),Z2317,Z3828,(R (R Z1292 u25 25) u58 58)⟩,⟨Z1528,(R u121 Z2525 121),(R (R Z4095 u50 50) u114 114),Z1528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u27 Z1535 27),(R Z2537 u114 114),Z4101⟩,⟨Z616,(R Z1798 u67 67),Z2838,Z616⟩,⟨Z985,(R u121 Z2096 121),Z3335,Z985⟩,⟨(R Z1317 u122 122),(R Z2327 u125 125),Z3866,(R Z1317 u122 122)⟩⟩,⟨⟨(R u71 Z311 71),(R Z1586 u91 91),Z2654,Z4121⟩,⟨(R u71 Z714 71),Z1849,(R Z2884 u64 64),(R u71 Z714 71)⟩,⟨(R u6 Z1071 6),(R Z2164 u122 122),Z3515,(R u6 Z1071 6)⟩,⟨Z1387,Z2369,Z4023,Z1387⟩⟩,⟨⟨Z434,(R Z1638 u128 128),Z2738,Z4139⟩,⟨(R Z787 u72 72),(R u70 Z1944 70),(R u124 Z3098 124),(R Z787 u72 72)⟩,⟨(R u71 Z1148 71),Z2230,Z3656,(R u71 Z1148 71)⟩,⟨Z1468,Z2409,Z4047,Z1468⟩⟩,⟨⟨(R (R Z525 u67 67) u91 91),(R (R Z1743 u66 66) u114 114),Z2794,Z4161⟩,⟨(R (R Z895 u66 66) u114 114),(R u71 Z2002 71),(R u61 (R u57 Z3124 57) 61),(R (R Z895 u66 66) u114 114)⟩,⟨(R Z1210 u72 72),(R u124 Z2268 124),Z3760,(R Z1210 u72 72)⟩,⟨Z1511,Z2457,Z4080,Z1511⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R u27 Z1540 27),(R (R Z2618 u49 49) u59 59),Z4105⟩,⟨(R Z628 u69 69),Z1824,Z2843,(R Z628 u69 69)⟩,⟨Z1032,(R u121 Z2106 121),Z3353,Z1032⟩,⟨(R Z1321 u122 122),Z2340,Z3876,(R Z1321 u122 122)⟩⟩,⟨⟨(R u65 Z396 65),(R Z1612 u64 64),(R u124 Z2681 124),(R (R Z4125 u50 50) u114 114)⟩,⟨(R u71 Z726 71),Z1886,Z2897,(R u71 Z726 71)⟩,⟨(R u70 Z1097 70),(R (R Z2191 u41 41) u59 59),Z3569,(R u70 Z1097 70)⟩,⟨(R u124 Z1416 124),Z2376,Z4027,(R u124 Z1416 124)⟩⟩,⟨⟨Z454,(R u65 Z1676 65),(R Z2750 u125 125),Z4146⟩,⟨(R u65 Z826 65),(R u70 Z1950 70),(R u124 (R (R Z3102 u122 122) u123 123) 124),(R u65 Z826 65)⟩,⟨(R u71 Z1155 71),Z2238,Z3712,(R u71 Z1155 71)⟩,⟨(R Z1478 u125 125),Z2416,Z4052,(R Z1478 u125 125)⟩⟩,⟨⟨Z552,Z1752,(R Z2804 u114 114),Z552⟩,⟨Z902,Z2016,(R (R (R Z3205 u122 122) u125 125) u128 128),Z902⟩,⟨(R u121 Z1251 121),Z2303,Z3764,(R u121 Z1251 121)⟩,⟨Z1516,Z2470,Z4088,Z1516⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z1563,Z2639,Z4111⟩,⟨(R u70 Z668 70),Z1832,Z2847,(R u70 Z668 70)⟩,⟨Z1039,Z2117,Z3382,Z1039⟩,⟨Z1375,Z2357,Z3883,Z1375⟩⟩,⟨⟨(R u65 Z409 65),Z1618,(R u124 Z2691 124),Z4130⟩,⟨(R u71 Z732 71),(R Z1900 u69 69),Z2908,(R u71 Z732 71)⟩,⟨(R u70 Z1103 70),(R Z2219 u123 123),Z3577,(R u70 Z1103 70)⟩,⟨(R u124 Z1421 124),Z2382,Z4032,(R u124 Z1421 124)⟩⟩,⟨⟨(R Z468 u66 66),(R u65 Z1685 65),Z2755,(R (R Z4151 u50 50) u114 114)⟩,⟨(R u65 Z835 65),(R u7 Z1962 7),(R u61 (R u57 Z3110 57) 61),(R u65 Z835 65)⟩,⟨Z1178,(R u124 Z2255 124),Z3718,Z1178⟩,⟨Z1482,Z2421,(R (R Z4056 u50 50) u114 114),Z1482⟩⟩,⟨⟨Z570,Z1775,Z2808,Z570⟩,⟨Z928,Z2028,(R (R Z3236 u59 59) u64 64),Z928⟩,⟨(R Z1263 u91 91),Z2309,Z3791,(R Z1263 u91 91)⟩,⟨Z1523,(R Z2485 u128 128),Z4092,Z1523⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),Z1575,(R Z2645 u123 123),(R (R Z4116 u50 50) u114 114)⟩,⟨(R u70 Z676 70),Z1841,Z2856,(R u70 Z676 70)⟩,⟨Z1048,Z2154,Z3437,Z1048⟩,⟨(R u27 Z1380 27),Z2361,Z4019,(R u27 Z1380 27)⟩⟩,⟨⟨Z421,Z1625,Z2729,Z4134⟩,⟨Z751,(R u70 Z1935 70),(R u121 Z2942 121),Z751⟩,⟨(R u71 Z1139 71),Z2224,Z3615,(R u71 Z1139 71)⟩,⟨Z1460,Z2386,Z4042,Z1460⟩⟩,⟨⟨(R u27 Z490 27),Z1721,Z2783,Z4156⟩,⟨Z873,(R u71 Z1994 71),(R u61 (R u57 Z3117 57) 61),Z873⟩,⟨Z1196,(R u124 Z2263 124),Z3724,Z1196⟩,⟨Z1494,Z2427,Z4061,Z1494⟩⟩,⟨⟨Z578,Z1789,Z2834,Z578⟩,⟨(R (R Z950 u67 67) u91 91),(R Z2061 u72 72),(R (R (R Z3260 u123 123) u125 125) u128 128),(R (R Z950 u67 67) u91 91)⟩,⟨(R (R Z1293 u25 25) u58 58),Z2320,Z3829,(R (R Z1293 u25 25) u58 58)⟩,⟨Z1529,(R u121 Z2528 121),Z4096,Z1529⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1819945 ok1819945)
