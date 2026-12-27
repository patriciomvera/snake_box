import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (lf 548883) (lf 66524279119913) (lf 1810525) (lf 3424597)) (node (lf 18143619768341) (lf 139100906021021) (lf 15638241481) (lf 125356405981236)) (node (lf 106113677893785) (lf 14430036163) (lf 2039929) (lf 106113677893785)) (node (lf 15906218149) (lf 14430134467) (lf 3178765) (lf 15906218149))) (node (node (lf 1679517) (lf 106115288703145) (lf 6376087639) (lf 3473761)) (node (lf 50031738724379) (lf 105015844192414) (lf 8389501029) (lf 125357748158536)) (node (lf 55528894341157) (lf 1663051) (lf 1702428837122097210) (lf 55528894341157)) (node (lf 12550840499) (lf 103367511432038939215151126) (lf 3277083) (lf 12550840499))) (node (node (lf 1220629) (lf 105016045559963) (lf 55531981545509) (lf 3506547)) (node (lf 4093878299) (lf 5033730115) (lf 1657395038865129552) (lf 2064508)) (node (lf 100066833784994) (lf 7315529805) (lf 140754468700348) (lf 100066833784994)) (node (lf 93091568025198314593222676) (lf 5973401625) (lf 3522869) (lf 93091568025198314593222676))) (node (node (lf 30238247673875) (lf 35738221977645) (lf 1900742) (lf 3441021)) (node (lf 10805829787) (lf 125907571876035) (lf 111830139851395718072385586) (lf 10805829787)) (node (lf 8560118009301034107016) (lf 1712209) (lf 17249009856) (lf 8560118009301034107016)) (node (lf 855784546461073558) (lf 136354006220952) (lf 3547567) (lf 855784546461073558)))) (node (node (node (lf 1597603) (lf 66524816023577) (lf 8389369947) (lf 3359063)) (node (lf 84628054252200188107210760) (lf 139101174472877) (lf 15638012073) (lf 102266795671606)) (node (lf 1306097771362943011) (lf 44535120453701) (lf 113643491687329514818043960) (lf 1306097771362943011)) (node (lf 12886352044) (lf 6241804357) (lf 3293453) (lf 12886352044))) (node (node (lf 1687710) (lf 136901614280873) (lf 122609909481630) (lf 3391845)) (node (lf 102815008792731) (lf 1441222253865271328) (lf 8389500973) (lf 119861129461846)) (node (lf 125905692565667) (lf 120410282221763) (lf 68726792364093) (lf 125905692565667)) (node (lf 12282388643) (lf 122609976533143) (lf 3359011) (lf 12282388643))) (node (node (lf 29139004497941) (lf 102816351084699) (lf 107598382910851810972958756) (lf 3408249)) (node (lf 6241624093) (lf 13624713411) (lf 958547) (lf 6241624093)) (node (lf 1333122668064743432) (lf 13758980293) (lf 8658067577) (lf 1333122668064743432)) (node (lf 828761849185206420) (lf 8120901705) (lf 3473719) (lf 828761849185206420))) (node (node (lf 1252047979033059346) (lf 68723570810909) (lf 1908841) (lf 3383707)) (node (lf 12819095707) (lf 125357748953282) (lf 8121131109) (lf 12819095707)) (node (lf 102266125508770) (lf 114912858317001) (lf 3219847) (lf 102266125508770)) (node (lf 31339772813337) (lf 104575551798932480008470554) (lf 3162439) (lf 31339772813337)))) (node (node (node (lf 145138219417609) (lf 101717107974297) (lf 8389369885) (lf 3359067)) (node (lf 119307280507017) (lf 7084401006900703232156) (lf 136904835670185) (lf 119859250413626)) (node (lf 12013854883) (lf 99135754527527676485861384) (lf 141303956185273) (lf 12013854883)) (node (lf 3557187619) (lf 12544200349672228290580) (lf 3162391) (lf 3557187619))) (node (node (lf 1812127763) (lf 136902151184537) (lf 12987084340327049003088) (lf 3285391)) (node (lf 120409073885339) (lf 141300197728433) (lf 15906676909) (lf 136354072559706)) (node (lf 125906229469349) (lf 13893198019) (lf 114852565098911132447113276) (lf 125906229469349)) (node (lf 1482805) (lf 999917878962077846) (lf 3424553) (lf 1482805))) (node (node (lf 10182836931263069331474) (lf 846779546229620890) (lf 130307766132901) (lf 3506553)) (node (lf 14832345243) (lf 945866985711370435) (lf 974931) (lf 14832345243)) (node (lf 128104984289447) (lf 14832738501) (lf 8658067521) (lf 128104984289447)) (node (lf 1396180759429439538) (lf 5973286937) (lf 3522875) (lf 1396180759429439538))) (node (node (lf 118208171548823) (lf 106115557187765) (lf 66527500738633) (lf 136349643374616)) (node (lf 14966841503) (lf 47833655337027) (lf 1024117) (lf 14966841503)) (node (lf 11879686315) (lf 712787) (lf 3449251) (lf 11879686315)) (node (lf 66524816023607) (lf 121510733439131) (lf 3424585) (lf 66524816023607)))) (node (node (node (lf 13423018121) (lf 136902151184567) (lf 121510666272924) (lf 3318163)) (node (lf 7969822186296669536392) (lf 106115691372703) (lf 1933482) (lf 109964048269376)) (node (lf 55528894275619) (lf 7969930299079227113608) (lf 136904768684216) (lf 55528894275619)) (node (lf 3691405331) (lf 1761367) (lf 3490073) (lf 3691405331))) (node (node (lf 10403111059) (lf 1531963) (lf 12987084339227268874272) (lf 3482023)) (node (lf 837756402579759250) (lf 9445602264933595480224) (lf 139104127590573) (lf 138553766936676)) (node (lf 100616656707747) (lf 1679437) (lf 141304224522429) (lf 100616656707747)) (node (lf 93091568025198314593337380) (lf 8120901719) (lf 3391797) (lf 93091568025198314593337380))) (node (node (lf 85772108734610) (lf 68723839311931) (lf 127558718357668) (lf 3309947)) (node (lf 12684861589) (lf 5167980613) (lf 1007667) (lf 12684861589)) (node (lf 6789194545579406164104) (lf 14966989007) (lf 1056833) (lf 6789194545579406164104)) (node (lf 105015642742935) (lf 119311441666201) (lf 3375425) (lf 105015642742935))) (node (node (lf 819742003801809042) (lf 103916399665325) (lf 8121032745) (lf 119858042454056)) (node (lf 4362346521) (lf 118211393167559) (lf 958517) (lf 4362346521)) (node (lf 11879686309) (lf 6107619411) (lf 3383707) (lf 11879686309)) (node (lf 35737953542185) (lf 999920078253867162) (lf 3244363) (lf 35737953542185))))) (node (node (node (node (lf 141841429446674) (lf 66524279119897) (lf 761947) (lf 3473749)) (node (lf 18143619751945) (lf 106115557138605) (lf 15638241449) (lf 136351522422836)) (node (lf 88521290514584) (lf 14430101703) (lf 113643749955258445950943320) (lf 88521290514584)) (node (lf 15906349229) (lf 14430134419) (lf 3195149) (lf 15906349229))) (node (node (lf 1679533) (lf 106115288703129) (lf 192420910940246) (lf 3490145)) (node (lf 50031738707987) (lf 1581121) (lf 7315693645) (lf 136352864600136)) (node (lf 99517145063587) (lf 181424519471170) (lf 2072701) (lf 99517145063587)) (node (lf 12148170915) (lf 103367511405016791359471638) (lf 3178785) (lf 12148170915))) (node (node (lf 29138736029715) (lf 103916399648923) (lf 59930162274341) (lf 3539315)) (node (lf 2214830101) (lf 6644359235) (lf 974965) (lf 2214830101)) (node (lf 1384489) (lf 6241755205) (lf 139104060407996) (lf 1384489)) (node (lf 99517816152213) (lf 729161) (lf 3359031) (lf 99517816152213))) (node (node (lf 47830433718291) (lf 35738221977629) (lf 1900710) (lf 3473789)) (node (lf 10805829783) (lf 125907840311491) (lf 1728691) (lf 10805829783)) (node (lf 11611234467) (lf 5436448841) (lf 3162371) (lf 11611234467)) (node (lf 1515577) (lf 136354006106264) (lf 3178821) (lf 1515577)))) (node (node (node (lf 13020446866) (lf 66524279021593) (lf 761933) (lf 3408215)) (node (lf 84628054252200188107194376) (lf 139101174472861) (lf 136904835899593) (lf 119858981978166)) (node (lf 11208532131) (lf 99135754527527676485877828) (lf 113643749955258445145505848) (lf 11208532131)) (node (lf 1466419) (lf 5570600981) (lf 3326221) (lf 1466419))) (node (node (lf 1543675923) (lf 136901614280857) (lf 6376104017) (lf 3424613)) (node (lf 120407194837147) (lf 11806492703664571351072) (lf 13429788191944442740780) (lf 136353804124246)) (node (lf 125906229436579) (lf 13758980291) (lf 114852675792889672658419804) (lf 125906229436579)) (node (lf 12282388627) (lf 999917878962176198) (lf 3391779) (lf 12282388627))) (node (node (lf 1946361877) (lf 855787295844221098) (lf 107598678058756990325784612) (lf 3424633)) (node (lf 10805813403) (lf 14161584323) (lf 958515) (lf 10805813403)) (node (lf 10920940896786378424328) (lf 14832738507) (lf 70926889590849) (lf 10920940896786378424328)) (node (lf 846776247694688404) (lf 5973286937) (lf 3506487) (lf 846776247694688404))) (node (node (lf 87421443301523) (lf 95507501207548606221221916) (lf 8121032805) (lf 92369177608216)) (node (lf 14966579355) (lf 125358017388738) (lf 991349) (lf 14966579355)) (node (lf 4094009381) (lf 14027440332) (lf 3227907) (lf 4094009381)) (node (lf 66524279136309) (lf 104576584825608357357961242) (lf 3211591) (lf 66524279136309)))) (node (node (node (lf 145140367032329) (lf 136901614297269) (lf 139103053766861) (lf 3391835)) (node (lf 119309428007063) (lf 9298023808193998979228) (lf 1117020815994978472) (lf 136351925076026)) (node (lf 1351717) (lf 119310502125705) (lf 140754200363224) (lf 1351717)) (node (lf 3557187603) (lf 12544308438262711205908) (lf 3211543) (lf 3557187603))) (node (node (lf 10134659219) (lf 136901614182553) (lf 12986931216839938277408) (lf 3408241)) (node (lf 102815008776339) (lf 7121298999747529801888) (lf 16980484301) (lf 138553095848026)) (node (lf 125906229502117) (lf 14698537163) (lf 114852675792886373586534460) (lf 125906229502117)) (node (lf 31339638464533) (lf 999917328870719638) (lf 3457321) (lf 31339638464533))) (node (node (lf 99516071190675) (lf 855786745484361882) (lf 128108474179749) (lf 3539321)) (node (lf 10805813397) (lf 1613893) (lf 974899) (lf 10805813397)) (node (lf 128104984289445) (lf 15906480325) (lf 1056889) (lf 128104984289445)) (node (lf 11437512781245968695318) (lf 8120901657) (lf 3277117) (lf 11437512781245968695318))) (node (node (lf 118209782161559) (lf 106115557187757) (lf 66527500738601) (lf 1245208)) (node (lf 1318945) (lf 179225227747394) (lf 8389566517) (lf 1318945)) (node (lf 11611234469) (lf 745555) (lf 3482023) (lf 11611234469)) (node (lf 31339772715033) (lf 121510733373595) (lf 3457353) (lf 31339772715033)))) (node (node (node (lf 13423149193) (lf 101717107875993) (lf 138553297944732) (lf 3375457)) (node (lf 7969822190145161576584) (lf 105015911309471) (lf 15839346858) (lf 119859653066816)) (node (lf 29140078370853) (lf 8560226109437932765320) (lf 8389615707) (lf 29140078370853)) (node (lf 3959840803) (lf 52232641372183) (lf 3522841) (lf 3959840803))) (node (node (lf 12013723795) (lf 1414197357230645298) (lf 6778806339) (lf 3359091)) (node (lf 981871590655615122) (lf 9445602263833815416992) (lf 1135037413527748780) (lf 1867876)) (node (lf 11342766243) (lf 5436448843) (lf 139104127525053) (lf 11342766243)) (node (lf 93091568025198314593337364) (lf 5973401625) (lf 3424565) (lf 93091568025198314593337364))) (node (node (lf 98966248267922) (lf 33539064504365) (lf 129757741613220) (lf 3375485)) (node (lf 14832345237) (lf 6778593349) (lf 811091) (lf 14832345237)) (node (lf 8560081976655523119240) (lf 13893198023) (lf 141304224751809) (lf 8560081976655523119240)) (node (lf 855785096552530086) (lf 136903762043033) (lf 3408193) (lf 855785096552530086))) (node (node (lf 963857191877664914) (lf 103916399665309) (lf 7047028777) (lf 136350717116456)) (node (lf 1297071879269613592) (lf 13893181639) (lf 8121147479) (lf 1297071879269613592)) (node (lf 12685025453) (lf 5839151171) (lf 3178761) (lf 12685025453)) (node (lf 35737953542169) (lf 999920078253801626) (lf 3260747) (lf 35737953542169))))) (node (node (node (node (lf 1335443) (lf 35737953443865) (lf 8389369947) (lf 3490133)) (node (lf 84628054252200188107210772) (lf 106115557138589) (lf 16712016073) (lf 138550545711156)) (node (lf 105563922088092) (lf 963883583378350274) (lf 113643749955258445950943288) (lf 105563922088092)) (node (lf 106114751766697) (lf 14698569923) (lf 3244301) (lf 106114751766697))) (node (node (lf 13691617436) (lf 136902151184565) (lf 122610245099727) (lf 3514795)) (node (lf 1270046982634954770) (lf 1441222253865304120) (lf 7315693613) (lf 138551887888456)) (node (lf 125905424130211) (lf 113813212455107) (lf 70926889607277) (lf 125905424130211)) (node (lf 12148170899) (lf 119311441649815) (lf 3211553) (lf 12148170899))) (node (node (lf 1677893651) (lf 103916399583387) (lf 107598678076773038304280644) (lf 3252619)) (node (lf 4093911069) (lf 6644392003) (lf 1007733) (lf 4093911069)) (node (lf 1333122668064743460) (lf 7315497029) (lf 2105473) (lf 1333122668064743460)) (node (lf 846777897163571364) (lf 991321) (lf 3408183) (lf 846777897163571364))) (node (node (lf 47832447000599) (lf 68723839311925) (lf 15570878630) (lf 3506557)) (node (lf 14966595743) (lf 125907840344261) (lf 1720498) (lf 14966595743)) (node (lf 12550774955) (lf 663629) (lf 3187075) (lf 12550774955)) (node (lf 35737953558581) (lf 1794139) (lf 3227973) (lf 35737953558581)))) (node (node (node (lf 1122313) (lf 106115288719541) (lf 1024093) (lf 3424599)) (node (lf 88520954929301) (lf 139100905971885) (lf 136904835899561) (lf 136351656640566)) (node (lf 11476967587) (lf 99135754527523827993837576) (lf 113643749955257345633878072) (lf 11476967587)) (node (lf 3691421747) (lf 6241689621) (lf 3178773) (lf 3691421747))) (node (node (lf 1812111379) (lf 106115288604825) (lf 6376103969) (lf 3457381)) (node (lf 102814874558611) (lf 141300197744829) (lf 16980484325) (lf 1753174)) (node (lf 99517413531813) (lf 14698520779) (lf 114852675792889672658419772) (lf 99517413531813)) (node (lf 12550824099) (lf 999917878962176150) (lf 3457315) (lf 12550824099))) (node (node (lf 3556974613) (lf 855787295844221082) (lf 107598678076773038304034852) (lf 3449251)) (node (lf 10537361557) (lf 13624729795) (lf 1007735) (lf 10537361557)) (node (lf 97318121824421) (lf 15906480331) (lf 1056893) (lf 97318121824421)) (node (lf 846777897163456660) (lf 8120901657) (lf 3359035) (lf 846777897163456660))) (node (node (lf 100615582834835) (lf 95509714830349899919622172) (lf 7047258185) (lf 100065759117336)) (node (lf 12819095703) (lf 125358017413317) (lf 8121131061) (lf 12819095703)) (node (lf 7315234853) (lf 14027440328) (lf 3326211) (lf 7315234853)) (node (lf 35737953558569) (lf 104576584816600607743361050) (lf 3342663) (lf 35737953558569)))) (node (node (node (lf 110512261243017) (lf 106115288719529) (lf 139103053766813) (lf 3440987)) (node (lf 119309428007061) (lf 106115691405495) (lf 15906463915) (lf 138550948364346)) (node (lf 29139809902627) (lf 128107668906181) (lf 140754200363192) (lf 29139809902627)) (node (lf 3959873587) (lf 12544308436063285182484) (lf 3375385) (lf 3959873587))) (node (node (lf 10403094675) (lf 7084382990303170461848) (lf 12987084340327049003040) (lf 3441009)) (node (lf 120409073901723) (lf 9445602264933595545776) (lf 16980484269) (lf 1785946)) (node (lf 810742502202319010) (lf 14698504387) (lf 141304224653533) (lf 810742502202319010)) (node (lf 33538661720085) (lf 1777753) (lf 3506473) (lf 33538661720085))) (node (node (lf 99516339626131) (lf 1548349) (lf 129757943210180) (lf 3187075)) (node (lf 12684894365) (lf 5167947843) (lf 1007715) (lf 12684894365)) (node (lf 128105521160357) (lf 15906611405) (lf 8658034753) (lf 128105521160357)) (node (lf 11437512781245968695318) (lf 66526426767385) (lf 3309885) (lf 11437512781245968695318))) (node (node (lf 118209782145171) (lf 106115557187741) (lf 57731139051561) (lf 100066832859176)) (node (lf 2214830105) (lf 118210990497987) (lf 958565) (lf 2214830105)) (node (lf 12684992683) (lf 680003) (lf 3514795) (lf 12684992683)) (node (lf 66524279136297) (lf 122610245066907) (lf 3490121) (lf 66524279136297)))) (node (node (node (lf 147339658756124) (lf 136901614297257) (lf 138553297830044) (lf 3408225)) (node (lf 7969822190145161560200) (lf 105565935583390) (lf 1654954) (lf 1572928)) (node (lf 55528357437477) (lf 8560262138234951729288) (lf 8389615675) (lf 55528357437477)) (node (lf 3959840787) (lf 103367511432038939215151174) (lf 3162395) (lf 3959840787))) (node (node (lf 12013756563) (lf 11585104750433446281242) (lf 6778806307) (lf 3391859)) (node (lf 981886983952629915) (lf 1597507) (lf 1056877) (lf 138555109113976)) (node (lf 12282306727) (lf 5167996997) (lf 140754468831452) (lf 12282306727)) (node (lf 93091568007182266614972436) (lf 5973401673) (lf 3473717) (lf 93091568007182266614972436))) (node (node (lf 98966516703378) (lf 33539064504349) (lf 1062977070777794724) (lf 3391869)) (node (lf 14832607389) (lf 6778626117) (lf 811059) (lf 14832607389)) (node (lf 8560118005452542083208) (lf 14966972619) (lf 17249042680) (lf 8560118005452542083208)) (node (lf 855785096552530070) (lf 136903761928345) (lf 3440961) (lf 855785096552530070))) (node (node (lf 963870386419851410) (lf 139100906021045) (lf 66527500509225) (lf 1376296)) (node (lf 88521357631641) (lf 14430052551) (lf 8121147447) (lf 88521357631641)) (node (lf 15906250925) (lf 5839151123) (lf 3211529) (lf 15906250925)) (node (lf 66524816023605) (lf 990912328639266970) (lf 3375445) (lf 66524816023605))))) (node (node (node (node (lf 1597587) (lf 66524816023593) (lf 6241869853) (lf 3539285)) (node (lf 84628054252196339615170568) (lf 139101174472885) (lf 16712016041) (lf 1474612)) (node (lf 1335331) (lf 1646665) (lf 113643749955258445950812216) (lf 1335331)) (node (lf 11879678120) (lf 14698569875) (lf 3260685) (lf 11879678120))) (node (node (lf 1695903) (lf 101716973658265) (lf 122610245099679) (lf 3539297)) (node (lf 1270064574820999186) (lf 11806492703664571351072) (lf 8389501005) (lf 1638472)) (node (lf 99517413499043) (lf 13893214411) (lf 68727732019293) (lf 99517413499043)) (node (lf 12550856883) (lf 118211661586583) (lf 3277089) (lf 12550856883))) (node (node (lf 3556941843) (lf 105015911276699) (lf 107598678076773038304280612) (lf 3375481)) (node (lf 4093878293) (lf 13356277955) (lf 958563) (lf 4093878293)) (node (lf 10920940896786378424328) (lf 7315628109) (lf 8658067577) (lf 10920940896786378424328)) (node (lf 846777897163571348) (lf 729113) (lf 3424567) (lf 846777897163571348))) (node (node (lf 1252030384833749010) (lf 68723839311901) (lf 1622182) (lf 3539325)) (node (lf 10671579287) (lf 112163609419970) (lf 8389599349) (lf 10671579287)) (node (lf 12550758563) (lf 663625) (lf 3195139) (lf 12550758563)) (node (lf 31339772813353) (lf 104576584825608357357961290) (lf 3342661) (lf 31339772813353)))) (node (node (node (lf 40134926082057) (lf 101717107974313) (lf 761885) (lf 3490135)) (node (lf 119307280507029) (lf 139100905971869) (lf 128108474212521) (lf 1490998)) (node (lf 11476983971) (lf 99135754527527676485877768) (lf 141303956185305) (lf 11476983971)) (node (lf 3959857203) (lf 12544308438262711205956) (lf 3227925) (lf 3959857203))) (node (node (lf 3422724115) (lf 136902151184553) (lf 6241787937) (lf 3309933)) (node (lf 120407060603027) (lf 141300197744825) (lf 15906676941) (lf 125358956118106)) (node (lf 125905692598437) (lf 120410416439491) (lf 114852675792889672658288700) (lf 125905692598437)) (node (lf 12550824083) (lf 972895731106496662) (lf 3408169) (lf 12550824083))) (node (node (lf 3557007381) (lf 855787295844155546) (lf 130307766132933) (lf 3473785)) (node (lf 12684861595) (lf 14161600707) (lf 974947) (lf 12684861595)) (node (lf 128104447402149) (lf 14027432133) (lf 8658067521) (lf 128104447402149)) (node (lf 1499191) (lf 8120901705) (lf 3391803) (lf 1499191))) (node (node (lf 100615985504407) (lf 95509714830349899516968988) (lf 7047258153) (lf 119856968712216)) (node (lf 14966579351) (lf 1630279) (lf 8389566565) (lf 14966579351)) (node (lf 7315365933) (lf 1728595) (lf 3416479) (lf 7315365933)) (node (lf 35737953558553) (lf 121510733439179) (lf 3408201) (lf 35737953558553)))) (node (node (node (lf 11275534473) (lf 106115288719513) (lf 138553297944780) (lf 3162463)) (node (lf 6789122479188201341064) (lf 106115691405471) (lf 1933514) (lf 1523770)) (node (lf 55528088969251) (lf 8560262142083443769540) (lf 140754200232120) (lf 55528088969251)) (node (lf 3691405347) (lf 12544308438262711091220) (lf 3408153) (lf 3691405347))) (node (node (lf 14161191059) (lf 9150449853405299277976) (lf 12987084340326780502048) (lf 3457393)) (node (lf 120409073868947) (lf 9445602264933595545760) (lf 139104127590605) (lf 136354743648356)) (node (lf 1026915284316102818) (lf 981897982156300482) (lf 141304224653501) (lf 1026915284316102818)) (node (lf 93089501971846011145191444) (lf 729175) (lf 3375413) (lf 93089501971846011145191444))) (node (node (lf 99516339658901) (lf 35738222026805) (lf 129757943210148) (lf 3219847)) (node (lf 14832378013) (lf 6778560579) (lf 1007699) (lf 14832378013)) (node (lf 128104447385737) (lf 8707854109071898132676) (lf 8658034753) (lf 128104447385737)) (node (lf 101717107859607) (lf 136903762043081) (lf 3350935) (lf 101717107859607))) (node (node (lf 118209782210711) (lf 139101174472891) (lf 8121032777) (lf 117659019165736)) (node (lf 4362346525) (lf 13490512067) (lf 7852564533) (lf 4362346525)) (node (lf 15906218155) (lf 679955) (lf 3547567) (lf 15906218155)) (node (lf 66524279136281) (lf 999920078253867210) (lf 3162443) (lf 66524279136281)))) (node (node (node (lf 1417373) (lf 136901614297241) (lf 1826911) (lf 3440993)) (node (lf 1269787) (lf 105565935550622) (lf 1941613) (lf 119860189937736)) (node (lf 55528894308389) (lf 8560262142083443769480) (lf 8255135803) (lf 55528894308389)) (node (lf 12282405043) (lf 103366625961301253300994070) (lf 3244315) (lf 12282405043))) (node (node (lf 7748434236364146507923) (lf 1414197357163462682) (lf 1876069) (lf 3424627)) (node (lf 1286173) (lf 4765294659) (lf 893009) (lf 2031736)) (node (lf 12282290339) (lf 5436448837) (lf 140754468831420) (lf 12282290339)) (node (lf 93091568025196665124454420) (lf 8120901719) (lf 3506485) (lf 93091568025196665124454420))) (node (node (lf 1237015) (lf 68723570860085) (lf 15637995687) (lf 3416479)) (node (lf 8117414157133615939732) (lf 11953940561512800755778) (lf 679987) (lf 8117414157133615939732)) (node (lf 8560118009301034123400) (lf 14966972615) (lf 17249042624) (lf 8560118009301034123400)) (node (lf 828762948696850582) (lf 119311374549144) (lf 3522881) (lf 828762948696850582))) (node (node (lf 1253401) (lf 139100906021037) (lf 16712016101) (lf 100067638165556)) (node (lf 106113677910169) (lf 13893165251) (lf 7986667575) (lf 106113677910169)) (node (lf 12684992677) (lf 14698602707) (lf 3227913) (lf 12684992677)) (node (lf 31339638497305) (lf 999919527894007962) (lf 3391829) (lf 31339638497305))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa4a419c30308cd20c619984968cbb1974283482f892a0ff22ddc64d0b7505360a68462905b12bc24b834908a9197632e8648905703ac126461982ca092a2c4c01d0c321622414c4db0889159e2b38002904f017c17783b08bcb19142f2482584ee14fa411c015012d208617b846082230444087824a903f0bbc230409b802a0f7404d481d8a361014295465d8cbe1974296481b82ce092a40cc2f5075503861bf84e4819703840658102902f123428a46e982621dea32ac2e508a9033e129824b019e1ba22f4c6550bd1205609e81da90271a3c27f86ac902304fc0f0480f899a136428387010db10a460108023052120361db87c8901707240e280d900b1202614c806f03b9201e2a887f2900b06540e8463d8c7a138234fc2db0d3d200e1e183730f992006250852a8fff063c0dc462d871e18b422547fd831a1bd23fdc4f109420b6c295844d071d180632686008ff3069c272462b8c9a18aa2f8c64d0be100f601e80b88c970ef432547f78276118a3fac3d50a151fce13284f30a5d18de31c86368fe30d9c18547ef834213923f6c4eb08ee0f243f5c6c30ebf1e141c74747834a1392369c13109061162312c2d3071d188e24184548bef1b4c2814581803a160432a85f70645170e101875e8ae303e42ab84350ae2142a2dcc6250c4516be3a385328493138c19a86e704920ffa2bcc5790b86074a2b7c5b90ade16bc0a247e98bb60a923f2c0f90f9e1f9421a47e78a3a097c29745b38a3a16ca3f2c6090c351f8e28c82190abd1f862a983cf08ee1f742b885028fbf12fc21847dd8aa60d9c1e784308fb706340dc47d9893e14fa3ebc05f075d1f561e286c28fa701340de47218786192e1b384308b8f19342e3460f89ea047c0dc87210e1d172e27583cd009a1e9c28440958c1e18942e54093812a024c01f45718ae2192a3e7c4ff0f9d1f4630486468f5713e43d547cf80ca0e823e6c2db071d1f2e2a6852a8f930dc41c747c7870e02e23e2c2290a291f0e1b883928f231e4422347c18e06111a3dfc13f08cd1b7e09f84648bbf13a436f45778aee177a298c371081a0e4c22685308f7b0d9c2a684c08f7706540e947b98426067c0e247b78ab20d9c260465786ea0ddc37245958b8619a42ca45678cae159a3dac0f905551ece0c681d2809301240dd47b184ae0a9a3d7c1fd031e095c36c47ad8b020072369c6d30c951eae1b887a9809a0e4a2b2c47105b611122b1c5650ac51e9e328872f07251e96132854b0a5d1e8e02681ba8ea30dfc3a847a1899e130c08f879f0e42111a3cfc4d30986013408f81ff03790bae164834905d500ee01d80788e670a2c399479d8f3212dc25c86ed004a1e6e14585408f3314f429f82890dd91e5e0ff800f01151bb620a86ec8f2b0a1c0e3479385f611823c8c7030a051e3e09c81de8f1b11dc28145f38c7217ca3c5c49f08a91e2609f81de8f0f142c3c2c7250c911e0e0bf80248f0308ac28a477f87b61462306c64d0c19182633486088b23164432a85a28efb155c28346178caa185a3bdc1a104e207123bcc37908420faa2ffc5ff0cbe18723bbc4df07291dd62ee82a88ee7084c28c4771850e15022d8c64d0b611dbe29786d18da216ea226c6d10c01112622484c708991d6614a87588e6304f42314605827a1cc22b8c5710c3d15d6302852f0aea19922dbc5b70b9b15e42e6823a8edb1da42ed476b844a145a3b4c65f0b711d9e1b383108c53197c31447658ca2166631285988bb3170c33485d88ec715c4325459d8caa1672391c4910e450e5e27e854b0ec10e461c884c9072d1d8627385068ebf13b4283475b834e1d6a3aec33507f91d6e13b824c856f0a1c10682b68eb3069c0ee475789f6141a3aac64b0ae2177415245b384b214ba2b9c5730b651d4e12a82a48ea3109419983fe8e9f12e4012474d890e1d2e11785148e9314bc3a3c6490e8b197c32e474388fe11823a0c47f0a311cfe11285148e7b0f5c289473b83a21b842db4739833e139239bc19f041a07720a3c479028d1cd619a83fe8b8315dc2e0473385120092398c19f041e077a397c5750c091cb62ad85168e570e54316c62d0c72180a394c1bd0e4f181431285be8bdf17bc392c65f0bfd1c8e11485188e431bdc2de471f8be618e432745f58ab6070610c8514836f06dc26581c08b6b17d42da471d88fe144a2fac5750be91c6e256853e8e330bf423247018e0216e238bc19f0426077a38ac4ed0a111c4e0c7825f03711c461a880248e1f13d416d844a8e0b0d2c382470d88b2115c1a982e68e17059c24e47098276121c2324707869a0ff2382c34d0a79090e271824307f11c0e31487018cbe192237fc04107251bf6089845a8df702dc1fc46f98c9e111437bc5730c591bd603281d28de31bc430446f38aca17a417946f18af217f2377c45b08aa123409a46e38006048437146ed88260092375c2810db91ba624c849d0306160e1a680248ad300742b485828ac7158c00146e7866a126a372c0030dc700742b186550b011b8633485c28dbf11ac22346dd896a12cc01246db834209c412646d989da06e236bc2fd07550cbe19782d08dab027c020803e8da714ac368c5710cc11b3e16484968a1b086c04d450b8a1a130c28546cd82761192365c073075d1b2617e84608d8f04f423246c582460722355c3c5076e1aaa361c4eb0a05) (ReplayFast.packedGroup 6 0x19f4148867303fe01342c885bf0ed21cbc2ed87a908021e642a0869d04aa0aaa2c8c1bb037a095408f871b0d750a4633e84d50b221afc3cc869d03f21e6434e8257031e08e443f87990d4e183c35d871b095a0a4429e86ed02ea05fc37382e708b5164633e84d704020f1428386490ed2164434e863f0f5e1aec08984ad08ae14f422d846908020b4c3f545918cfa08041e285070c921da412d887b0c52191c26a818f0f3a1aec41f811f089606f416e82d7008e161e3d685870ac50b5633e82d503f21e6434e42d5831e0b5433987990d3a0a9e12b82a685ab19f416a86bf0f321a7412b85910d1e1cec3ff8113110218fc35d488188fe219625684568f370f74440473b831e1cea2c8c79b0d5a0edc10f85150a2e0f743538591023e11fc35d479b831e21943cd86bb0d1e1cec31f485186e21ab22c8c46904ae1ffc2de85bf0dee1cbc23f86bb05b61644445479b87b621423ccc79b0dba1e6216ac18f07ca08041e285070c921c943b485cf109621ec12d86bb0f3a1a7412b87af0376045402382d5014e08f216ac59f0b4215ac2b6840b05a922560d481ab0015224e039888e91230dfc44683b3084a00a2447c3d905fa0eba446c30300510c2e215830a91170b6c23a838f09b61c3a425c7690c520f140c7811f08e621ac42542d586ea0b541c7488985a6116a443c2db089122161eb884691070b6c1c848818916144a3cdc4150f350cee118833a84b7096c08d87fe90ff0f7442342a7809a0a9c3b6c76d037521f61b883a090f7063c12e8879809e06ea43bc00f029121d6258845a90e7003c1884871823e1122437c6dd0a7d079e0f386868d231e9c283433b87b6145a0f3c1e70bda19f436086b506e6100c19d86bf04020f1428386490e4a1da41c786910d7621bc3ff82550e3521be169884d8226209e256845a8d23047c425433b88060dcc33e818f109a1aec4328673078e07fc02687290f520cec08986030c0e107c2f9859b0d220f5c353800f010e017c23f84590e1a0e0416383b28d2319cc33e851308d2122c353800f0d22209c043486587b61c7219dc40306e6063c1e387290f52045408d85fd0e4a17842d4861d07d60f9c21880a101460b1419d86e4909b063c08f88650ce60f6c28b81e304621a74426863e90db103c2058568861308040c7830890d706f41c5c4db0716112a434c4790a09219e08a811b0cad21960ff8729809a1ca43d4486386ea0ddc2b1436388160d8a430c36707a210c23d4c3c70f51217e03983ac90bb010412b81ba86c70d8c218485b88b211540c0813490af01cc0ee430984b6046c36c41e783ce1b0421f88450bda215c35586bf0cfa1ab435a83090d0d21662ff838e90af11fc256853d0a7e11541a880dd08312156004810b0e19214e0fc82a490a3087c28b484f80be0772426c2570fd31da43f44847890a144a184c201031e0dc420185070c92191c32887250c2618242dc839d08620b0c1c78309067e178a30ac21f0a29079e2f681e70d0d000e21e80028bdb147c35a428b8a7a150414586dc83cf079c35d45e385be1bcc2f141e78d6a19f40f385ad876e1ab20f3c84503ce1ab22c8c4490802138624f853c83cf0dcc0c784030bda182c30e839d074210c421a84e103ce07e40ff806707d6185430085ad0b55019e05080a301f6164403344e1823e0dcc270843b087a16b42fe86070bc217041f583e70ffe0284051833b108d16b621e843b071e1f0c16d80470005138608f8373031e16ac2d684e10c2a1cbc2e083eb07ce1f0c31f87ff01420cec026825b0c3703ec2fdc56d0b4d17b62018373031e1c943b486110c260e3c3e1863f07ce10ec21e82db05ba013c026804700060e74304861b086a03ec19185fb0b4d000e17980030bd9212e0c787250ed2184c0de87ff087610f4027804704b6158c3d6884988160b741c745a58b4a03ea423c25b0dc918fe12b863e908b1ab421086b490871014358435986b20d7c18f40cf82ce033a420c20b001e052a41fc6bb08e619f21aec35d107b127431c816890770d7c1ae82d08eb70d641b646918ce619f435383d106ce003c18746758a3a1a5a03ec0ef00f919ae0d184e48cd3071c0e681a3026d197e32f867503de19aa32fc20503da19b232cc07503b9193628d851d0d21191612f851d09421914368852c8c6304343184645823e1c4a321c1c9038e05fc09b4641890a146231fc18f03f2047c0dc463d866a0b4231dc48b0a3118e624b817709390aae07c8205055518c60b981348a630edc29845d7852a1d6a00ec5d70039000e2eb80028adb18c42b645fb8c6217ea2b5c6450ad5163e322858e8aff19142bf45ab8c9a16aa309c65f0c79162e32f858a8c23197c30945cf8cbe173a2d4c6690b51161e33485868bc319a430845d18bc217422cdc5e10b35042631c81088a43196429044e18c8613822d6c64109c116ae31f84e08b5318ec27041098b5a04222c5c5ab0211161e2d48108803b162c00e45858b0a00722b6c5870039000e2b680028ad715ac001460f88ea183a3f5c4eb0fd518b627a862c8a6313c429845cb8406172a2b2c4f50ac91e9627987a48e9712343a548118352204204dc2330135202610b88088fcf13cc3f3439783e20e5a389c4f30e2520962ad88248dd308843744839891a146241bc1a710290a9e07c81fb054d20d606e841d0046)) (q (ReplayFast.packedGroup 6 0x21cc22187b68f47067c3d14933821604da498c4a50f5911ce2748472925f0e0c272492d90da15f237ec49f0df91046208852e9257010404b492988fe1452493c29f021e094a492c21510291bee1c386fa924704ac0e5492188f6247e0078205029517de250846b0bed1e2e29582d30f15247628e82590a59246e19a83f682d305a424e491989061b1a165c2cb09c9245e23882db0e051dde0e4803310151b5e10186d7009a1dda48ac0c903751d4e24f87530a851c0e27485030e06112a489c0b704a1198e25084450dee198c295411182220502488c4af092d243e24184ba921b09f40d0824a9217135c26283c90f99241e0038058913b227411d427b8392071406c890684f309e413d80249213068c0e481c508ae116406c8353120f060c01247ab87761eaa482c35501ba0092147c6dd051e1502481c6c11203152c34e48db8792236a0ccc13f0015065e0cc81970ad523fe07b840f08691ffe27181db03be03b403d44c7898e1ffa1bdc1c9006e202a15fc2bf06f5189e21a86270aee0c2a0bdc17b031123f60b9816891f7034405d48f9834220f247bc1c7039608a409b48f584ca14ca371c2dd05ae1b8a372c11d022e1b9241bc215052a20da479c119032206f23c2c06501091cae3c283948e2701342c346d18da21c4a2c3c4f708ea0b6c395858691e311bc0a248ef884e0eb2476c29900f5161e08f858709ba1c3a475c0f90109149e26684d70a4e1faa474c46b0a15239e1bc84210741239620687c891c7156c28a474f890e1d3a470c46703b20eca46fc21711bb01cc3ac475787721d5a32ec4ed0cb906660cc83770c25236e27582db0aca136c1ca487984fa072a403c4f10812146c297459386e610241c9411b84c2046c0dc4309861200422b4c5690b25098e27c826310f11ec60f287b08e5f121c28c45bf84ca13cc026840d078e06ec2df85bb0e5e19841c984d7100d220e1e588828b23013427c85908b0f047c23a858691b313cc458852c91af050423348d5805a02922e9c7d1074509b6136856d0ba5234e27e818d03a109ae2b685d304d516f62a485bc91a316a432348cf84ee092a466c4eb0f85192e210864a8cbb097c32e48cb871a06f2464c1bd08860e423e0c7c10a09231e21d843d0ac5164608f8591037923160c481608b0f0b6c27c870f037a136c2c348c387b608cc28b48c1887610f437246f589fe1bd22ffc5ff086922fe2318467117b121418248bb8a9a192c30f861d0c1a1d141ce84d70a5522e624885189167013c454c2dd05ae1b92453c5a90cb522861db83710f9e1bc43d44105812e039408248978ab2192a444c4b1095e0092440c28d051e0092388c53f0a7a0a3414787108f0714fc29e845701ba1e0a438c7250729219e126817504a5212e09884568fff13740dc45ab887a06442d546e382321b8a3f4c43d0322184a3d1c21303b51e5e07380788e9f04f410e815c88e711cc282472786e60faa36bc3cd009a170c38081ba8ccf0ee443e45d18ba2199a2e6c1fb0f45161e39383948adf12dc3a7425d831e09743cb442385ba128c438436584ae0a92034c0690d0d0206300860d0b721f0c040887c8617081407c82a8822b22a424c406980d2097c11c8675081a17343f340698cfa01a436081150ab61a740fc830b0cfa156c34e81f904ae1fa433e855b0d3a07e412b87ff02262202185c6bb023e18fc237856e861315fc2c241158cfa063c35f820111420f1432486470612225c3148769022a1aec41f811f109606f426a8047088e112c1a282d70b0d045636083650cfa1afc45086510b72191c32785f30c921da439283c5112e063c0348561054604542008535078a19f4100830b08460e3c169845b0c2f18c424c4423809a19cc20f836f06e20dcc356842306ce1a9c1ec86d6884710e407d85a30c2e108a185c1bd07220b0e0898888822b1b0408a85ed095a229c44c41158cfa11e41e28897095a0f14100818f1132095439986d903760ce4089804710ce045422d85a905860b4c172838f06161a9a2e5c0fb08710d96034867d0d7e228432487250ed219442dc8365078a225c18485610b96100420188990d6a14dc453c7330bf70cb424b45cb854617ea1b2c3c5112e08040c7804d116606f412a88a708f20d942e58401113122de0e8868e8133010404c463b87ba18ea2e6c18f0b9922d622b845b09160b9a368c6d10fcd22ce0ff87a291631b440dd437b86f60e72153c1fb054d22be1b8839c8c830f74320485384ae214a44fc89f07ed22b622d88ab8c62126a454c63108ad0d96433838906ca10c2453c391072a102c43348a5870e06ac27248a1840221a2203c3671141028620380a08bf710d421880fb06ca17ea451c1a909c9028605083ea914311ec439489f81d60ff244ec5cf0bb5226e24086c8913312b42a14049831e097402442a7831e0a9a44bc2010a0e1c0443d430984020c22034c0690d0d1ed612c87b48103020421a488b87a6170a1bec02b06fa0e8208ac7ff04b60454372430986121c042834069831e01a412f82390cea10343f385cd8b9a196a3cbc04f037d1cee1bb8047072516f61e2876080d301a434341e78a8214fc25c86ec80d3079c3604031806201a22c8c5bf0b321cbc2de85f30dee01341e3800f05b6222c3cb842f06210b563a183010e190a46087816883cf063c0f382d509ae) (ReplayFast.packedGroup 6 0x15a6234867d0ce60e0e43b86a6861b14041f1423f827e00c427d86ad033e1efc18183a903c2052e0788028811311a423e86df05fa1a9a018c4fb0d5a260c1c1830305fa1a9c3fe867d08fa13ec356838305fa1a9c082867313060c0c3fe867d001e262434e820907aa0bbc4c684fd09a6133428586490c9e194c2e785730be615dc044830d061e052c19f88e105361a5c11f823b006203042b448e189f6223435647fd8ffa1812044c20907aa142c3288599001e03e4044414b9206052a1c1c98309f61ab41c187bf00160e04470438380ea0e0c1d9498d89f61ab40cf898d09ca262e1c1898a931b13ec35689830606155c34e8989853200a24c1c4fb0d5a067c4c18989131a13924c7c0450dc9263603a898b87021efc005498990220ecc4c3c383130b0e040054983833e0c044c18811125e002a4c1c30300ee00a24c0c5730291205619a84968313067c107881482f3036c02c415f82be05740bc818892a3007c09b47658416003c2858765010d20ae0bc8186820b0414108819f09f61ab442b895100e604f409f878700160e0c0298893007e006c074809711220a7405ec10101791e1e27d86ad00e6134426183010702224c1d783b30d4e0ed420f80f10052224441d86b505a6100c1c787250c3a1f72082c211033e13ec26884c30d5a215c4a88073027a04fc14a829b00522244446882b0cfa1a7435a810500160e0444983af07661a9c1da883b08fa0b4c2ab84030f0e0e3a082c9510422067c42b829b111a0a5409e80730706014c44983b3007e006c05681049057078c356867d10ae081c14a869c857319f434386d30d750ad60d281a30015032e1aa855b02fa0ae415a80d7046200940bb80cb049d05f60be81868ba7085c3ac43b987720dc42e9882a92ff015c0e3497d827a077a1f6c40907d90a0e1428283004925ee1fc83f701620cb4012461984fe186242cc40305b621644754979890a238a4bbc123038909d62e7823a8177094407480ba84e709d4139802492eb12043c94973850209fc01249718e1612643758183069a12ea4b7c4a1103925b609f846292d70d7c233490382d60a92340c4ef09e61a0247dc251049603a447d48d186e213ac468875690570ee436147c18042016213dc131109611641a9827a8f1b0f243c646af870601e234fc18303020732334c057044619a218bc48506360c5c1ee80168d371b7424c4241850209fc12080250dda0cb41fd468b81e220aa0cbc4d9032d19be360851b0d690c2e147866f093e12b429d86dd096a034406d830b0342240c12881cb03c6059c08988f70d761afc33cc4d5099a13142a9846b0f810c2e18586968cdf14fc337828e86170a3c185853b0cdf22042edc34b092d0c2e28f828f12d214fc38d886f096a036c06b830b0aa61564358869b044a0aec0e6866902a61452185c51f051e25a4437853f01b602fc38d86af096a127c20084d709aa25ac345896f0d620c2c0e686690a2a145c089846909220ed434f862c8617147c26b84d5098a089411582290d3619bc33c83c708de0c2c2ee85db0c5618042e38829088e0e4c16b82dd12d925be26c84d5099a13141e2846b0cc6140c0898647039a1b840f181d092db078c26c84cd0dca00ac0e9496b89aa13340cf81cb038e044c10782130cf21ac423c83c50cc525a62098415110221ba147c28f0a79240e13e886f0a82036c0e3471992061af219bc35b059a0cda073c4890e3100e6073803892cf02c412848d591aa0fb24b2c0ed007d258e09d815c922311841af802891d70edc2108430914f0dc4453852a9193007c20e4039807202e23fec0ed00511fc623682db07861fc23e5c3c701f217fc3d44293809a07ec47540d981b20a4a3d2c01502c11d4e20687ca832f134c0cb46d789f21b5a2a5c4f30a9517de27785f68b2315342c8447583fe11d216ac47f05a915c61e985708cb307a43fe441b8356196220bc4170042106a0cbc4dd032d12f625e87528f2313dc46446d7879a1b5a2a5c54b0f4917de2a385f68cc713a43c8459188da198a23ac4750b21197628e865c8e5313e4394469189d61a42192c325122120a627a8828922f0f2448b48a189f222823dac5510f690a9e27c82a685ab226c16a464589ee1912407c4ed101d15c610485708fa713e43e947fd89fe1ff22dfc1fb0b7d23d627988f4823707e408d45ab89ee16aa211c46f08451fa627b87e8871713d41c547a989f21ea2050c51f01410d8e1e18362858b0b14001484188fa21024a4c51d129123361dc88cc8b2713c42c9475789d61d5a479c4f711e5199e27d86668e7713e439d487b89f221ea31fc4f70c7d23f608688fc8f2f00e43cb47938f2600a24b0c4870e61257e24487308b37166c303495d843e18ea4adc2770a81256612a8041038d255e206880c92ab0014095880a8fb707943ed4953835a13923d2c1fd04ca203c3d24951833e01cc10881de810319840408664813b0f6c04e494f822611a422c494d8a3a097c46c494b809a07a40dd494989e6097c2964947844207124a2c1af09c9250e02085990115250631987b6927f043409b493d84fa150a49dc167093120a63928629105124e6002810b101520a6414838e8cc713bc16d840d0cc524de3278637098123a61e9855311d10d161a2826c926b11d4007820501f20d9c21b861f0c4216c42f886370296))) (q (q (ReplayFast.packedGroup 6 0x155e274844a8aab19d4360454789e213d435c450b81e203a41fd44fd819a02e227dc4ed00d1134e36184eb0e5513463998542899b0a0c261c20d03890a6614c8718895708a44bb445f84520712229c9570d5910de2a1853d04ee15821d3c54d0aa61af2140c28100490e9613c8966870700c41e2877c86cb0e1448d4363826208840e643098062151c2508662857b068443c42b7856a072a14dc5450aaa151c34e879d0d8100c601884fd0d1d0a6648086be85271f241c783730d51098e012828312fd096e0918962847b0de421083bf073908de0ce85a884370ad42724215834a002a0f0c483024a1c320efc1a50346016a0ebc12d039903de07b80f9061106ae24184628237134426187cc817b133c261811f088d024e12f89490ba208f2044c4030f5101de08986d080b70c040054031806213ec26984c3099a1ab4343805b09c6261c09f807703be07840f18093017a06ac34e869704ae022433e821b0ce601342db81ba811300c434384fb0d5a016c4c3813f09c601dc0f08093017a1a740d5869705fa077c0f180890aaa1a9c1e4850b0ca615dc1b2409389f61ab44c5805a80ef13ec356805b130e04fc1d3846680b713ec356805b0d3a024c08d807300ee19cc446802907561094230841f0d6a11a42018570823713ec3568093075a0ebc180889502360adc0f0411b89f61ab404983af05fa1a9c1808895075a00c4343805b0d3a07f42a9813d027e223433e800b01d611f401f83cf0a160104229409380621a1c02d869d03fa154c27d86ad0a020ed408d830105fa0e9444a86a7042a19f423e850b0c921da412d813f111a117c005826303ba08dc04980b30d2e18fc0eb87ae84c70c0444a84d3098606ac074869710ba00fa12dc3b50d0e1a740fe82fd0d4e19f423e850b0ca615dc1808895074a07840d588530d2d085627d86ad02360c0444a83a500621a1c02d869d03fa154c09e81e103561a5c12b82a504ae134c266889c83570c0c0ccc29b0051046e018868700b61a742a984fb0d5a046c02f80730ce606ac1da81fd09a61344261804d0526165c2cc87250ed219441ca879f0fa6142c169894f0d75046e1da80310d0e016c34e81fd0aa613ec356811b0d76066435383d90ce6085433e883f0f3e1c04285421589121b1a0ccc3b502361aec0cc81ab8cfa04f423341998aa611c40cc411b89f61ab41d9841f076a00c4343805b0d3a07f42a984d3098610fc48c867d0356224c353847d0a16192432786510ed218dc2dc811b04c60d8c2c4862f06c611f43ee87b7081a12aa0d5c9190cfa13ec35683b500621a1c02d869d03fa154c23c850b0c9e15cc0d5889b0d4d06ae33988770cf906660188687023e0804267850b0c9218a438740bd8532223202dc55300621a1c27d86ad00b602f40cc8895060206ac33980731126085c1d783b30d4e0ed420f838308ee19f400d83670402025c28580f30ca216e421b41ab89f61ab444a8301057a069c34b855300621a1c28084d309a2130c03f8203009a0f340d5867d08f2142c32487250ed20e4c1ca879f0fa621ec12d834305a61aec089858508b2179424082df0eca0f8c3eb41ab879a00c4343804d040613ec356889506021344261813d01ce1b1c353846909061fd435d864905b621c20ccc4fb0d5a066403980770ce606ac33e813d106600a20d5c4790355066627d86ad042a19f423c81ab0ce6085c0ef819910ad06ae0188687040213ec2ab86ac817b154c018868709f61ab403a81ab042a19f41008479017a19cc2abc04d079a142c229c6490e4a114a05ec0750356085401f8893042e174c404801b012e224405e445389a2130c229405b8aa600c434384fb0d5a13442618041078a016c03a81ab042a19f410084790a16192439284538726100c02ec0e10d69016e020855309f61ab4018805b00ba01cc4498217017e1a9c23b836708a60ecc18088950f12002a229c4fb0d5a01cc2e9869700fe0f1415180310d0e1344261841f070619f4100850b0c92194439287690b720e4c12d843710da16921c1c21700e604f44be81d983b2225210ac21512f90c3614a824c847f01d400541d98602119a0ccc7870331075e089870d0d7504160c382ba806313ec08286730d5a00c411f81d703b20ade078888c83b30ea4302867d04160bf4353800f08fa0f5418089870016067c39b869d111a155c07c80eb0fea00fc4a1865083af13ec356823f130e00c420f81050ce6067c26884c303b206240eb800b00ea0ebc39b83b50d3a155c07c830d056e00a40758427007e1ad402084030bfe0e4a15bc41f084a1ad444d8403107e15c20ebc4fb0d5a08fc4c381d9031219f40188105033e0e0c02f80ef0ad21a9c014883b08ce11840eb84530c8611f433983d500821d942a285570a921a7436082b701a6040a229c4530eed15a601884fb0d5a0e0c07781050ce608fc4c381d9031219f4105802907a613ec35684d10986109441d86b511360b4c35d84030ebe23a21c1c4fb0d5a08fc4c381d9031219f40188105075e1cdc34e84610ce6155c1da820b083e11a42b8850b0c9e15cc1c183151076100c01484270d69076608284fb0d5a00c407884670052076444886b5027a08fc0cf83af08c219cc1e9867d0416107c26884c3099a11a42a9850b0c92193c39286110ae615a418a883b0806002c1c986d507d5) (ReplayFast.packedGroup 6 0x36401f48ff905e06e23c5c0b507f20ffc1a58835083a094406d8963066a059c0054713881a1c943a2878b0e251f3e47f899f086902563e7809510151eae3d58672902f19cc3e7868e8f4b08cc40b4185830a04bc3d2494b89f2252a489c4f9009e103c1c948d189ea244a0dac553036921661db8858913b0f4446840cd86fe0332412c1af1139032e06588248cd30a143344713876e1c4a1f6c37307d9259e275878c92271294489465789f2195a435c4f710d506d627781b491770ef445d48a789e2229a4b1c0b712c521661b88858926b132c4db48d18ab224d227ec56909f9134e01884d28a77059c4b840cb8a76032a334c01f0cd11c0e01888d0832f132c0cb46d780621c0a331c0310cc5197601886d68a4f00c432e45258a4a149a348c0310d211fb601887ec8fd700c43f545cd89f21732472c9ab03cd09a62798268909313d4424471389e223921e5c3cb0e250ee601883b883c300240f043ed8a360fb23c6c0310f1923ae20188ea929b063c4a649178062245a434c03110d11f8601887e084bb13e412e481989c6206206ac03101a924161c289668957068c255423d806208f21c1c4eb070502261b9808888e700c4239488b8062222a2dec0310b79170e01885c28e2b00c438a476180621d82284c0310a11141e01885068d8700c4361450580621412281c0310a0518be106862e8307060c48247a5845a1e922e5c3710f52172a4e5c04f081e23324e4c4ad08aa26f64de8456938f0e14386447588ea1aea4e2c2b102c12426095890884f704c413d845905c20ad24e1c7e7089a1eaa4e0c349115526fe095870c937b0d2447ec8fd093526ee115863a936b084c28a480b832a07bc37a471383fe1c4a2c8c59109b61fea3ffc69d136a1a1a066c19f070e0e143ff84b7101500d601a80cd00b126e61198518936f062c26f86ff038d26d62df86728a2f1a7433982a70d0d0fbe28b809707bd079e0f383ef110111d634386a70cfa11d433947998ab61e621abc357133526ce02388c09363048c40549af86aa12ea4aac1a312a9247616d86a68a9f153c48e429d81da0a72342c11300821a1225bc10b00150fbe25b84130a79058e37683ef096a058a417c04f105d229e20688a6935b12e4094845a93571bb429a813308b517ee2fd899a93330d0c4cc49a98dda0fbc31c49a7825a083a4d2c12f10e92676110812303991df6110877c84d7031c13540938a3a024a4b4c3871339238619a88e08c7b0e1431e491389461eb447981bd10c6110c1ca45f782ca17dc373800a905f011c37147d58dba1054375c6eb0a8117de0b28912874b0a1c0e281cd03460a1c2a184b30dba12d41d2805501d60cd400543a5816220bc1d2430992d20a3a0dac4a1081a0f143ea85f70612192426b87250e8a0e4c0da853281ab07ac3d940d381a603540e3481990320ad211bc863046e158a4d1c1ad04a11f1e1fb87c707f521ae314876910d6184a4d0c00500b1267e07c805092f7069c14a894984e625ea32bc391071e013c32b483f8a56252441f496580220c424b1c1af12c6259401443a583420e94012499d835e258a4b3c33512cd0a064bd86190501266e440854292f7093412580b112f526661a3844492f7059401244118dda25ea1abc32d06ad09a61348410927f05cc49f499793120772268c32d09a126564ca81330dda22624cac4ad0bf622024c9c1330dda150a4c8c335102a0d941ff80d1111101b6036800a931b015c0e6498b870e1d1a057c0af07f1260e139830d834e0c3213fc27f0dd9244e0d7891292ff24f409986ec92cf0bd41684329870a0fe41fb80b1065200924b1c0b70df609341ff80dd06961072131c22304c5232601188c892af0894321494f870a00a405a83fe8d9f0d4436782e69287138c1f88866923702d4014491988fe1214176490382ea126a480c273049d23a62128427005123861c2889f106200a240dc1ad10350916122849a912706b444948d7816a094a067c1ad019d22760d6800a9127059c1294891821e119a446c4f10d8121e634b806909e61a1a43bc371076e18b2438c1cb038a08ac02c403d89c60ff444f803c90bb1f9c343485780de00a227dc0310d2e13ec343471f8e3e21ca429c041039520fe20686948e6f1a1c0fe869c841f067c10781c485d70bac2408736907713c427586bc901300cc00547fd8442072227ec3a700d1058e0b1849a81d70fdc1fe80eb09f91a6639086988feb08940e347d782ca126a3afc2970051001e004875f000d1e762a283a70f3a1f2a10ac1c5039a069402c4007870a001a05cc66b0429001e003833501711f362ad879c8f97156434e47018d2e1c0434347c98d0e1a743e586728e331c64360479f81b603740e5478785060d8a266c19f09991df614181c6817302e41ff47778ab60cea05cc0d101d202e23b2c3650df6002a3afc0f106ba00a239bc349092d0bae17584968b6f16dc35f86d50a09024e0c780928e570ecc1d583db0f2d0d261a482c905cd1c662a7869c8e0313e403446df80b60eba342c19f03911a0603486810d091b5634781eb0d0d1a1635c84f70d091b461638304844f089c0e346c7890e235a317c19f0f2917fe2a986be8ba70e141c3800a8ba313d427586b68b6f00c435f44fd806a13f22d2c54d0d8115c601887d48ad315a427384f30d0515a635e84ed0d09)) (q (ReplayFast.packedGroup 6 0x116633184d50a550cbe23f845911ca04ac2e984e50e8e0ad423082cd065e0a061fb889f050118b61b986b481ef14fc35383670c5a150c2a287070d3a1aec2e2824709ea128c25287030802050c11480f707220e3c0208373039a1ad409686ec81ef180c39285f30c3a0c4407b84388e0f0a1c2ad853e8e07171431687070e061ad204ec6210c060e441c7843900822144079809c8e0f17ec24b89a9066a086a381c67d048e1a9c35d84f506e6100c2ac8367071e1fb442c86030e4a1afc35685f30c3a1fc4439872105de19cc20f83db0756261c44884988c5b0f0c3534587823e18b42c38047009e230237dc72f0a2708cc11782290a2600fc4e74513845208cc11781e30d6a144c363c5450d0e1a7433980f90112181c2bb82a88d431244114827a8d37273c3438697031e156c3e689790e9a11d20f7c68f0d3a19cc0f780f90f9600fc34b880b0b8e1dd2202c3990d6a211420287e48697222422d8133092e0d2c01245d9845a208a2e2c91d0d7514ee09984568a17120c42544b7890e1f12232c79f10e1113e1698390883b06542e281d088231c943b488ff071d07c60f881d087eb07ac0c68702835704f40d5435b8c26192428143538fee174a14bc2db09a5094e14b82530d450d0e35182db0d6d0ca627f88a6852f11ac14b40af870e126434d8535015d0b9e0fe82e70fe50c4e07c81ef0f0906f627681bc860b0d0c19f843085d704cc43a41298252115a173c6610ec6141a14bc4770d41094e23686b6848b113c175424389de22ea120c6f50bb21ed20d7c4f3116104d6386885b026a008c173410f821e0baa0a6c22b0c81036631984c0816b26dc28a403f819e090c05a80f11126174c067824301e202d4449803f0196036423f84e5035e090206cc0cf007e090c07880b511261b6c07280d909ca06bc0058335113e1184163845908aa216c0c1822f029a0aca06cc0cf048600fc07880b51126032c06c800b035e2524433832d0e0d036619a80cf048600fc07880cb01b1090e0678243070a0e1c1bf800b0e1610a2121c2430e1600a2121c0cf122200a4243896b0ff205020d6c851079505ee1af8460807f033c0bd803f001206b4070802901e2104445e84b6807f090c37d803f048605ec0678029016a03c400582450eb9091e35d846d0d4d043e1a98918807f05ec067803f09c60e141bf83f5048e00a40788253021e22fa123c5d3007f033c01f8247016a03c4449424782f600a201fc7ef02f6033c123847f007e00a2123c17b019e157c12384e5035e002c140842710420ca2140c1e10851091e0bd80290fde033c01fc0b5007e0906005833501b3227c06c8496807f03bc078803e82f7033c4b5817b004e138c2e983f5027e249a0bdc70b019e0d7c23087f90d8d056e3d586ac819f056c38580ce82c708c4320411186b61efa067c111019d056e0ad847f048206b40b38029016a1ffa0adc0cf048206b40b18029052e091c01480b5052e06640d6816704a205ec0ad850b0306126a0adc55f06fe0cb413c853b0a2a144c0048005060a1e6c11a870902760494189815a848f1fbc3c542418ba6246c0b183ff07f20d2c19a841d01b6258c0054163819e04440d684e5035a09040b181670a86094405886dc8223090c37d8243022213943fc824707fe002c16686c684870e1c4a2411180160e14272824705c60ffa067c111019625a41408243019e119241ac2fb062d0cbe17f832e819f033c3a182ff0015032e06587938ab61d3237dc38500150446121811105021196418824501b10f2e35386870cfa19cc1e586ba85031bec1b280cf0015090e23282430dda250c2728825035a1fe414086c7059a253a140c281048510462088462896f119c208c029021e235a140c6ed1286139425b8824848b104c4b986ed082a1b740b289cc8487090c271828109660cb42a1824507f5090e2728411048612d42a144b7929e0b8e1668460822311fc088837f12a613940d781e180b61182088c47f03c2157c4ad802708c612dc3c9847f0a2a1c741ef82e304561e9430a88350221256e0f084648d170bdc170863c88cb1a2c014432988fe145438e83df04561e94182800908ca216a182c30506521c3225bc35b08c10b8e37d83f7070a12dc4e341e188fe07844ad897f04fe12b443282e30a7218c44b8849a92b71f54171c4ad11321154172897283c311fc0f0897f05c511963688460865312dc23242e3895a21944e0845483c311fc0f087d50df6002c19484b905c505860bd816092970594444849a8b0720e42c184548e170ccc38548b9831a252a41cc459030211523ffc53b04a11a2e34580b512d2224c005468b804e1a2a3e9c23310711dfe02681be8bcf07a43e9437587ae22e2065c55b0196256a1b5c7ff0d0d00761ba8391003a179c16f434f84661dfa18ec31f063a0d3c1b549d184561dfa4e7c7cb0a2e1a5a3ffc18d0ffd0b8e22a854305c625ca3eac4150dda15bc09784568f1f01cc3c742ed86a60bb213fc7d504fd27364b887d6916322c429749b98666174c1fe49b784620f7a31dc2310c75117e098845e935703e43394707892e12ec4d7870692ff12b44bf899f88b60bac22b497187e6093a2dfc4f90d8219cc132840d0b7e1364297495d8d4e2574347427f8a7a09fc29f48c987ba12444dc468b866a253a06cc8c9135d00fe0d7868b10ce) (ReplayFast.packedGroup 6 0x1a9435c81230c9218a40744151893e094c2a386750a5a1984315876302461adc35180e9910e044c3fe40df84e20e9c12a806b01be151c07481230c9218a43a285cf029e1a9435c86b30d2a159428f84dd0475053e326852c81d31af4358864d06e603a206fc06b01af0f141e186a280a7088406f805301ae002c0d1897681af035c06f82cf029e070c272414f81ae0b3400488f9128d035e06f805300d600cc057888905da08840a780d708ce04ec00583310cce07120a7c03304421184233848702a200a407f855d0575043635e875d09a5037e1108033015e064c1a6869f01bd035e06b846081d31adc42187fb0d45037e110899d038e06840b440af8042007c142805706c612ea019c221050e00cc25986dd096a040402b8263039a267431781a1034a002c086853501be02bc074412384a61b0a06bc14f08cd01e60a982ba80670a1c110803300f206943ca81c500aa060401283550ee101e60198287044201e40e681c7133a06843b8800b06aa064c06b810d857602be0a982e280f300cc0bc877080eb19cc0fb868e80671194086848907c600cc03a8079034a24ba03cc287044201e405781c50246002c02d8381075d02be27181a30dbd01e6143822100f203b407182b302a6071427183ba80eb0a1c0cf8605041e01d43c54033815e18140c4862f006623b2057c4650a8a18e40868535050e088405781c509c60e92057c123029e174c29a86f507ee0cd424a80af00151bd6272896b034a00a40058335113d043637a810c83c306940f043ad87660eb417e83e28deb0a1c11086dd0dea01543be81c50f17139409189848efb1b7437a80550346068437846f5850e088437a410d850e088408686f5838e26740d081a50de30b8c005410d88ca14d42a28221021a138c0cf81c3074a18e642285110d7d0b8e171883c821b1b7402a8287044207142728123021a002a288c6730d1e1ab40fb8065063d1196243855b0e7d0a861108487138a1cfa121c8450d4e1aec360859504861ab2074c2b301d20a82212c5c508a50de606488d085972144356815b0de2205a0a0c751066610941bf83f701a220c431c86dd135d042e0858140853f0a4424e4251877e10d20bbc47b130102ee256853d08aa0d443c1405980b2068449780bb0d5905ce10981c6817705dc01f884500b2156c05d81a104fa151435a869d0ce60de41e08747006e100c0e387e504261a3a02cc1770176068413e8059038a071c01a825102ce002c3c5850f09ca0436167846080b305dc02c855b0176068413e82290426144408681cb006a09440b3814108c504360d0827d127e243412880e9053d016602c84ad127901660bb80bb034209f429a803f11f6119408681730016016406d877d038e1444165845480b3016401281c711ee0d44288845482ef1bd401f81768deb09f42a086f503420014437877d803e036c47b417784fa14fc2a083550dea068447d8177004a119406d810d11ed02ee0d0827d045607140e3803f00ae014c05d8173004a1df429f83550a811e2e3978741127d1df60d0827d0456071401f81c700ae014c05d810d0efa261c27240bb834209f405d477d84fa00fc35a854503421ab43be81a104fa08ac0e3805300ae00fc0e286dd127a23ec20c8351127e1e1e23f84548efb117c46486bb0d4e13d41b38858817702ec486435986b20c7237ac27d0e3513be0ca86f488a315bc228898c82fb05f415d42c38a9a13bc4b7428d923e0b0c439426d81f20f4421c41bd851a14fa063c1bd0db2031c0b7826c868b135426c880f088e1b5c0de80c702de0d12182c305071d1ca625688ac8e1f1b742a1465f88060dcc39443ed8c3e1804044431f863e1d5a1ddc19f034600ec02d870e812b1a3c35686730d3a1a5c1dd8094864707d4105868f0ce6067c13142c98a9216bc2b8402d8306037422d83510592240c0124001800200b419183ec84831a3c34b8195048110161bc840484831a7434786c10d5a19cc34b865f04811dd64b685d28edb164c1ca875d8d4a0b6c35c459b8b36022a385c18d04ae1c2a387c0ef07551c2e3b687b089ff019427f83c111cd155e35d84f7060e1d8c300862b0b8a1c2c35f84710792142438783950366013c0238557110e231c3a7c4a312611c3e27b86010c56136c3878119024206cc4318391081e26643d6470b87860c1c2e286bb048e18ac27b85f10c020d9c188870b110e1c3c25184a509b6244c4d983948e17003427b86010c56044c08f8119024219f43a7868f0e16111426d8913072a21244d9470b8b76180424f84a109461b0432b840110da150c2be825511720042384c0950d1d1c1e09e80e68cb31afc2ff84fa8b9b16ec30085cd031e1a5c01f80890d69165620684030d650c4e32c83c10b2a0c4a0afc4870a290246397813d12fa121c048815e8d0b0b6c27a86290e4a221c34283948d5321441ca4655804a15bc32a406b8d52014c03546a9845a0054244825b0d520bdc00546a989121182333c4e305a1198e029800a8aeb1034360436986aa106218fc7d10ccd0bee1b983710d51075e3c382e50da5064e14181d7004901ae11680150912096c0358821001501ae0a6822d091209ec2e88015034a01ac3ca81c70efa1b0412a82710cea00a41b482fb063e0c6c1ec82d3074e114c206857480d701ac07f88228087080c0c980430379)))) (q (q (q (ReplayFast.packedGroup 6 0x11fc30a81358f4a11fc3cd8781026a215423141b98ede06e20a5c3010e85016e10f807300b6138c3c4898680b7087c1ed885f0d96052c20d805a82970f6c36583030296217a02dc05b075220420a0c3db0fa601c40a08028845f08bc2af407186fe0f6c03888ee858f1ab429886c083c3068c0f042ad8d3a1edc35342a186da1d6c01387c6846708a4362415f8466057a14ec6c10d4e1aec1e187fa83830a741bf838106de1a1c15085450ce61d3433e83cb03fe11fc0e0870d02260a32150c98706fe1a1c35a8673011205a43008661054219bc36080d70fce127c49d869685430a741b7855b04c61d341e5429d8d0e0dfc35386b50ce605a41f68152851f19cc34e85bf089a1ea2146c6b50ce61a3c0c6865e84c711fc131426d8c2e209a131c091027712b422a886513920d2402c88aa81cf04ec07340918e860bf4246809084971a5c33987090d39061e34b818f0d0d05c60d382b3030e05c4125409589d6025435f4243802e0622115c54106d214fa04ac095030313d435d4091905a024204ac4f9012a1a1a016c2430059025604a888c82ef04c416a409588fe0252066c205001e05da04ac095045603344c381808457226c04a418986b20c741d583b1004e1aba0c0c74301ef0c0410d40cd801226fa04ac4f908fe0254109873111c603dc0c48403019a1ad207bc47f0e6219f410988e3039e25740c086b50eea1ce204ac47f012a156c07b822b1376242435381e70cfa1d0c0c086b5065e174c163821a83cf04c4285856f0a6e263204ac47f00b213240f387810e7e211404a425b891a1f12129c22512f1091e256828f0e361c4406e834a80ab01540054235897214ea09ac85b0a2a08d443f8743026a0bfc368402d895a1c6c29e80dd004a05fc01688b4812311fc4e48865095a01644b984550a860d2404888aa848712cc29e870506a21ca20dbc48b0ca9032635a85510782101205ac3990f9a1ad42ad8403076e108406483990ab611fc05a871c8193122c31d873f03820b2c3434043879a170c32487690e4a0134101846b094a010c269865d09be0de2021c04d040623cc2218043036e032445441fb84621d020e1c2310e59006620186b50d0e1004066837f090e08a40a789610032096c47483f90e561d1c02d40cd819a03da0d2c14f07bd033610980cd0e71062633e86870ce6027407b8213033e05840c1c0cd09c9058634e80f9078e1f2c422862681ef214435680590305027604e86a7090a1b2204ec6870f961a741838367078603dc11589d108d2121c23f801b0d76171427a809d0c6e130424f870281ef0f0c1b383070d0e1f2c34e80190ce6054430f861d0c4218ac30085b10be218dc0c486bb0b8a091c27a888310e620a41c7838b0cfa127c07b8113090e08a40b041898d0e1a7423f81890cfa142c1148131097223120c4c47b0982127c1464183812a07bc422418188f61ab41b887cb06ce0c1c210840311d6187c30e86210c02184431b84c10302157c360888d0f0211fc2124181893e0f9402c86970bda0f9c190849682d3100c35a414f8922053c3438169043a08cc11785130d1e19cc34e83d7009a0c4c3564169829e05a401f86410d3505a61ba8851092221140c088e30d39053e114815f0ab608a41ba86ad00b205a44228641029e07ba0b4c22906ea1ab41b8855b02d10606151815f0c8215140b487c908061ad401f869a82d319041ba8059012a053e302829d0311048e30f861d0c021d143b68959100d024601f841700b21a1c01f8417029e048c02c80910d3a1ad433981fb0d8d0246048809b84660f6c3974091807e105c0a7854502460164200884505f61f2401f841700b21a1c091809b034e08cc048409b8d1e00fc35a803f0802048c0a7854505f6204c42281690c16187435683b7074210d402f80f301361a6444b86a682d31ab4091869d047200fc200814f082e0bec39284f9101a0b4c1db89130e76184442285390a6a01640b4826103020fa404f80e9014a16842b683391092106435d801f0ddd060619e8179858216020b4c1e50e4a13e41c98769031a10443ed86bb02261234432414f807e105c0af8233029e048c02c84010f961ad41b987c882a315640a8414f824600fc20b8059108a1ad434388c30ce60224392861d029e1a9c200867302a71a743e5815186ce09b20a7c4910e79048e01f8793082d040e0c685e681a7034c081410d870a1cd2074c1671345037e018835a815f060409b405389c60dea01ec05300660884243803d095602bc07480df0fde0684374877b038e060401b87c1097503a61a6833708c1037e01e84ab1079035e360888d0a5502be243803f0ba61d1c378403d80a600cc110849f050a0a0c0c1827111120d34057803d09ca0e1c4d885d2815f151c243873f055a06241388255044214641da85450b2a02bc1eb80190542044c35d86a70d6a0b6c1b9838f0c061bdc2368886815f211436082fb029e1984306881f10260e7435640538066127c03580af1112014c141818304e20d3406b84870e7e0d3c15681891026037c23082ef0485037e243803d06a6139206bc05305060d34138818304aa01ac01980af1112127c1d380df007a035c24f854701d2043433a81510a5a03ac330836f0c021d8c1ca81230685043612985470d7a1ae43ae810d0246136c37c40e9893e094c02081510d7a) (ReplayFast.packedGroup 6 0x1a1c070866f0c5a1ad40a482250aea1a9c33983d1067a0a74169895508fe052c3c381e1095e222414180550fe900de2ba86c1029219f410c80370b8a16940d7868701c203043a041af8d8219cc0d881ff009a07043fc86970aaa061c043c25f035d00de360854d0aea1b040a480950cfa1a9c339800f07a200dc2cb8087040a1a1a043c21903fe0134043839100be18043ac86610fce1a5a102c5750d4e19cc1e880e1067a1ad201bc7250e8a0e441c78041009a135c01b8686829319f4339869d040a1a9c00783d108f60d9c06682630b8a052443940cd8aea033201bc3390a5d0016109819f000a00da125c03f0cdd07461698786839308642188361062e20d417782f713120e7c44a884e82f319cc1e0824a829316d40a440cb852a032a0b7c1d10b9215cc47840c18d6a0f6c33983b507ae0f6c20686a7067a0b4c291866f012a0d9c2e2862d05b2030420f816f0c3e198421c81530a5e14ac079821904aa127c22d84550a1e0aea0b7c67d08f6003c1b383db076a18042d885f10112164c187868700820bbc0cf821312aa05cc0e4898702260ecc490823f0d3a0b4423f82850b05030604a88610c3a1d14308852f0a5605bc1f583e7018205e219ec09506e60e3c30185f30ce6101c33e410f82a61a9a070c0e1056a078419a8301021e199a19cc25502e50a661518501053213a42358502865f1d143928629078a1a5c34381a109d211ac25082cf08b20e4c0898852864b11f4105850882e7067c0b9432189ce15243a48502806f13943218053006e2544483402d848e00b20bac7a30f7205d4148431383ee022a181c6cd130d0b9e0cf899685c71eb43a7812108910b7616d84710792136c36b8565023e048408c88630af61eb41a3834107220c44026801083d7013c0f5818d0e2a19243928769122a0e42165c4411195076e466838f0e7622ca0a8c21f0c8104fe24287e3108d029e3ba806f102a029a076c3c30b2103360a880cd0c410016109819f027e076c38b80ed00090b261ae82c882f7029c1b2833502f60b2644f8428858711fc4e44081884210242a680810585070e1ee81c284f3046413c87e8858f135c26a84c513320b743f542a1878611b416d84a510522502010c99b06ae008419682a0853f11b4252811d110d0a061b987ec814b0f5c3918017090a0bf43b9818880030dcc28d83eb000202920e9c585032e074a130c4a504c2048426385de84f3135c26d84df10d5096e2cd8392849f13dc1a2424989ea1042120c4f10e2506e627981b88467002417141b588d606d2117c0950d5106a60f2870a83331034164418f89ce0b9a078c4f510b1039604a875280e301c41d340dd89ea200a05cc1a90f1d02de27c877e8167068c11940ad84922092005c0ad001501ee059800a806f00dc0054005800a01ea04bc3cd009a134a03ec0150a1901c62a2874b0e3101be06e806f016e12c444480b908fe262c038818f007a08943a089090ba6002c39c83350d1603c414083df003601f421480e501b6025a0c7c0b700de037423f80b9095a157c12d82cb136a090206ec0dd00de02e435586bf09ce01bc25685a5016e155424f818f0a5619843b185030a0e11a423b847903c61a9c13d867c831f12b42ba40f1870a264205cc37f015623a44c840ab81720382053c8a51146002a037c4ad0b4a02dc2aa849f01e201bc05386bd0d261a0c338825f031e013446c81ff03d219ec0d5868c814f127c25680b700de029c05540fd881a1ea2055c5a50d821a5c339867d0d0e07fc026894c814f127c25680b70b4a01bc258847f00e215544448029015603f405383df06fe0384213818b13220fe438688950802044c36080950a5619842dd81990ce6040c3434199812a1a2433f866d04be1dfa053c4ad01fa02dc2d2806f07ae029c36040fd8e5e08bc38e40a78d2e15d4339868713861ab2037c0f1095a01bc35f809390fe058c2af406f81e21afc04984ad016e12c4444849f08fe01bc014807186660a7c231406f803616942aa80fd00e21b0438086970d0e204c12f821f00de24ac163409381e212b434386c1095e12c4256890f012a169405b855507ca222405f849f107e198433286010b721afc34b85750df605040af88c9076a1ab42af86a70e760a8c1b385cb0b461674053809281e31a1c25686c1016e1a5c1e280310a0212b427e84af0962243c24f85a50a4e07ac398868e816f00fc35f80dd095a09e42b483a7016e2224257849f01e206641e285750cc20b243b184790a0e19f436a88370e6d03c62b483a701e21b5405889830e6d03c605880bf01e2260c34382650d3903c612a80e9049e03c418189b900510c0e078841f080200a43a88302849f095420f824f049a125427183fd11d21004181c6ab0a0e192432386510e4a18242dc86870d1e1ab43f08265114209420ccc5750a65037625686c0819f209427240b784f2222405884ad093e033c05b889301d2095406e83f907f60dfc1998199074e1b0435580950d7e1b5428385750b5d0bfe04a8452816f2224058810d096212b43b280b70016036c1c3896284f3222405884af04f203a40d082ed8ba6139205bc7650ba60ccc1ff80d1016e0094192800a85ab137c26583c507250b3e26d84d70a560e242224251877e00c4457880d04a20afc07d86f30b450b36241803310950aee41582ba8597)) (q (ReplayFast.packedGroup 6 0x138422240518e4a20a42518656805f1afc02d86bb08d617442ff856100b209fc1e2862d0fd615c4324872500aa0e4c01784d906161a1c124882f04aa1f6433c402f8ac209fc31685ff00b21afc1e2805b0ba21aec23585710c921c941c980810082015432386e10d3a00c4028802f008e01143438673034209f40e38211116d020605f804f10de09f434340558d3a078c39b8209034209f40e3867300ae08aa028c27f0c5a1aec23583c50fd61ad402a82390062141432486530c521c943b486110aee212434880410102095429f822b01a203a4049826104f20142049c2550d0e068415e80af0552089c4d5408188d61d54282407789be0644454838e80b71584256871b12e61c1424b405988020156375853c80a315b42c285a10ad60b0446a402d8cde165429786c08037215c0ee400790ba1a5a002c66f007e1552000c67d000e0004245800508aa115c17282e1003602ec2ad802d13760164099812b132a220400b867311fa06dc02a816902c20cdc0b983d7031100b600380010916001408a401b8002001c245800508ae185c00380010916001422a82e108ae0ad409582ed029a001c0008673078e122c002845505c20b9422b8133004a04ac02a82b50d82019c2ba85a505a60254316838f0c02198429782550fea05cc2af801b07ae1c72002c0070002122c24f84ad00de024c36085a50aea18b4337867301ca226c1e386610cca1ab442286010c1a16e407e82ff102e1a1c16989b50392157a000c007090a1b2400080050d0e19f435d8007005a054434788130d3a063433e81f9023e05ba016c7cb0d3a1a1c339802d007e1a5c12b85cd0bba0aaa016c851108a05a43e44001800e1214000888505fa0f5c2ad8093027e090a000c0070cfa1aec0028687023e13dc356802d03861b042d285ad10a215d4033846f094214ac330865b0c5618042f080bd0846111c489873b0f861a0443c85ab087600fc2b586b5108a167c2fc8000805b1ab433e80050d0e19cc0ff8007090a1aec08f802d0f3217d4146402d8cfa001434381ff0d761b042d286450d2e128423783c109ee00fc3d080810d69001635d8007090a0534339802b005a1ab400283c104a6089436085470b4a019c25085750a56198430087c30082255c49c8462805b05340524005800e05340028007029a006c0f786ac8057208415a401b8ce61ab4347869d108a0bec064817900b21b02003c02d000e006c343802b07be00842a2876a8057001c33986a70cfa1a74066869d00361a1c00386730d4e00b4356867d00ee1aec44e8845000a07ba00dc67d0d4e001c339800f005a1ab41de81b103fe025442881ad009a006c34e80f904b605a42ba803f0585006e35680b50b4a0082003c02d000e204c00d802b0a8a1a9c35683bd0f9616941b38231016a1e6414586bb0d6a21140b480dd0bfa1c94304861d10fa10cc02f80f307de036c20c86dd0bb500ae04a802d000e204c347807f0d4e1ab41de867d00b61a740f6847b06ce028c03b86bb0b8a03c435a803f0d2e1c040d880a70802102c20780c10c521c9414f822f0b0a163c028802b0f7617242e386370bba12f415640c18cfa1a740f6841c814f20342fe86030e4a1b842f9861d0f761fc41cd87208147214436085750abe019c09a829c80b700b4010c8510d5a1a9c1b3805b0d8215d4033829d08fe090430e8721108a00fc03789bd0f0d001e01680070042214435686a706ce016c360857500ce0a7423f82410c3a1c84053884480cf092c33a405b816a1e6435d80f10d69008600382a3005a21440e7807f0d4e1ab41de867d0b4a11ec1b380b50f321aec2e286b5108a05a406e80cb0bfa180c39286970c1217842f9861d0bda028439387f10866019c05182f101f621f42d184cf0ac6045c43b40078f961a9c34e8367005a214410f86ad077a19f402d86c100ee1aec003840102d200fc060849f11c20ba401040c18d7611ec26086350c66155c342868680431a9c33e8543004209543438701030e07e4060407788fe04ea003c69d0cfa1a9c01686ad077a087c02d86c106ce11ec04a86bb0b8a03c440686b50c06181c01f86370be6170434b82ad0fe218fc24f82ef0d0e12643df85fb033e24fc0ba8643000e198a02dc6a706ce11ec291840d0abe24a435d85c5094220a406c403785a6209a016c03700ee00fc33781af0d3a19f4016805b0d1e07b408d81490aea1b0423f814b13a21c34343811304ca06340dc4077835e1a7433e802d00b61a3c0f68037023605242ba86c10d2e11fc0a589d10e1a01dc34341af805a046c1ed81fa8293151419d8718823700dc360854d006e15d436086a7023618b4337829c823700fc07086970d0e1f9c2ab8660806f00b4353867d0eee1f2c34e805b0d1e07b401b8169007e038434b818705861a1c38082570d760306267860e806f098c01687770f96025435383c30d76171401b838f023618b401f80e10e0100de01687770d3a1a9c35d82a10b8a19f402d868f03da11ec3e583c307b6180c39286370be6187415687f10e42128c177841f07560dbc2c3809c805b1a9c33e867307a2052401b87990ab61ad40b4802d08f60d9c35d85c501ba17bc43940378d82153406080370d1e0634339804d0cfa07cc2ba86c1035e021e34b8555010d06be06081b1006e1a3c0c684750382052c06740c18b4a) (ReplayFast.packedGroup 6 0x11ac28186490c52177c222811305a6014c02c836106ce1a9c20780130d0e1afc27485ff08d6140c32885b9005e00743248725050e018433980f5086a107c05f859900960e4c1b78851042a078c042805f0759018611181cd038a1bfc15a8851120a18b2009c6a705a61afc274846b0a0619442cc86490e4a047c08c867d05ae272c417873b0ace1ab42be801300c619cc00a806080c703d403c40598d7e11ac274808080a71afc27485ff08d6140c3248629088a016435f846b09d217fc28186490c52111416985df0ca2166432386090c9e18dc392803100a6047c08c81210cfa13043d6858506c20d9c2f4857f0d4e004c16b882f10c60e4c215842f00c61ab424482fd0636005433980798406022a031c2f3073901861ec82fd0631014e00e8687005e0a1c35f84e90bfe11ac28186490c52177c0898445087e1714030816b023a19f4110806b0ef607340e280530d2e062c15a890701b609d42f6833501d5018623584e90a061924314844505ae159421f85c50d0e0a1c16985df0226173c29182a3006216142c4857f0baa09bc03080630c260ddc372867d04421dec11d869680c7062c0cb81c5041a1a3a030c28700aa044c274846b0a0619442cc864f0c6e192439284d7072610040b4807900c219f4260801300d6083c217867306261a3a030c2870c921c9426b84e900aa0e4c200854309b210fc0a186e500c219cc33486dc80c305a420081130ca2166432386e1006201fc105803500c61ab41bf83fd069a1334347806103a9018e031831f085a021203cc2bd056e00241b28385066a24141644055822601040e68221044619f44c78672803b00bc15186bf006217fc41d86c1003a11ac25080550c9218a439287450aea035c1e28199059e116426a851d058e05ac1c981b504d5016619f808080ab1afc2358570803b01e435d86c100b2127c01782a30d7e17fc2ba80550c3e198404986490e4a029400e8481078a127c22a82d305c21fac17f836f015618b200ec6bf0d8215d41e283070952129c343801d0106186c25f8438814b11a423c84550cfa0b4c170884b05fe001c17e8303019d024e2b885bd08d211e40f1867d04f6001c41b86d480ab1d8c02a80a4803b0f14445804d040619243488725003a020e392874504d2135c48940798d7e1a9c1e785ff10761e3432785f306ce11dc017855d00b21b0403c82d3062219442dc86490e4a12a425382a3012614a421c80c50ada169c07d80830721024e2ff802f0aba0164360807905a61afc41d86a70f1a19243a283cf08ee15d4292852e80f31b0425484a7093e15d435f883b0d4e1e3432885b90c9e15cc32487450e4a0d9c1e786bb0d820a8c3f0843901e6024c2978255018a15b42d380fb08aa116c0898079108219f203cc15500f1024e20f86c109ae19d433780ad05460e4c02080c30ada169c07d804d0d0e09c41b181cb0cfa044c42040598d7620ec2ff86bf00b20f1405386a708ee024a053c6c110761afc05380a58ae216f423484790cfa1b4c39886d481270d9c040c9370a0501662ba82d30d8220ec01785ff0d7e0154330881d0a561ad426b867500de0f141c787ed0fd61c9435384790c920b9433e876112f6142c36a405585a61d8c30082ff078a259c1c885710b7a1a9c02084790cfa075c38386d4805f17fc35f869d005e20ec360805500b2024c05286bb016a15d404086610c021d8c1c78383072e0dbc34787390e6d0206360881d01ae1ad426b87eb00de020205ac0930d3a1a9c35d883b0d821afc16980b5014f19243a280a6816b1d840fe82070571029e40e86b5090201bc22a40a58bfe00bc02c80930d8220ec34e86bf053219243a2854f0aea23d42998255065d024e1e286be80b3015401785ff0d7e0f1436084a10d7612a4253849f10761a7435f857500b2020428186490e8a16cc34b899f0226152c34381a102560bb2040c69d08d211e433e884b0d0e1cdc132818f0706135c407864902261c94312845c80b315d435d86c10d3a1ad4337862d031e1a1c02c846908f2212c33e40598a060c843f5864904b2099c39286110f5a16142c9859d0bca235416082de80ab00bc41d869d0bfe1afc23b80550d76016424f80810d0e267c1e784770a06193c2b9869d022604c405240818d7e0f3c41d85030c921d14360899f022615d42a540598d7e0f3c017883b0bfe11dc281864f0c6e0c1c15640558d7e0f3c017883b0bfe11dc281864f0c6e1b0425087bc805f15842ff86bf00aa00bc3538059087e171404083090d6902062018280805f01542b0802f00b3091c35d402f8d7e11ac274802f0d2e01642f686b500aa06c434e80310bfe0f142b8840306e6192432386510fd61c942dc82d70726016c040818b09ba06540ce82370d1e16343e784e5108a261c17e87be81031afc2ff802f0d2e015402c85ed0d6a100c1e2846b06e61fac2b884e90c921c941c986470c121b8432785730c220c1c34e80310c2611040498081130e039c052c67d040e0512049c6b500621ab4422823d06fa0b141f340818d3a00c4272819f03e21a3a02dc43d033616a202cc0550ac20c2202ac02f0ac21afc34386590e6e061c34b869d04ae1afc27683830c921da40dd804700aa1aec24180ba80ab1a7434b86bf070619243b4887b0f5e18a41e284ed08d6098408c86e300a2100420587ad118e))) (q (q (ReplayFast.packedGroup 6 0xfc30485e10cc21ad442283eb005a205c04f82550619001e1ea871f0649000e00a868f0002001c35d8401012a00fc24386970df606541da80390ce6013c3cc86c1000a12842d280ed0a561a9c33083d70c021834356881310a20bfc3e1806506520b5c02280030745013e01c8001090e1bec01f869708021a7433980010f96145c15384b70abe02740d240398002121c37d8007012a1aec200814107ba1ab42e286a7101a180c2f9881f0fe100564b08000800f100400a80390d82013c0298001043a01bc425800680a700e400e404f807211fc00e4039802a1bb420a80390ade26b42e9804f0e721e1c24187f90cb1013e01c88390dd900563478015005e013c000848d0faa1b042af815f06d5013e000848d0faa012e2af84b6802b0054025801d00021a8403881770041012e01c88e4802b1a1c347818d009e19cc0258401009a01443768415007215bc1448799135a1e7441c86bf09060052028c6c1003a169401f8086809f013c00086bf0536007427d86ed082a00e42b78289135a17da027c4830faa0074241822d02c624a41a785450041012e037804b0d0e013c0f18401133e04bc37686c1003a001e4cf812f024a044c34386ef007e24a41698697030e151412f80070cc218042dd82ff016e026c339404f800219f410086be8097078c02586bf0002123428a850b0faa00f42af404b8a02012c09986ed0039012e037899e8087140400e4039848a1bb425c812906a2267c3ea82350f0605fc00085450d7e00562fb84fa8027138c491898680231afc27485ff08d6140c32885990c921c94314843f003a00bc200840b081e05a400882870a86127c00984db087600cc38784b5096619f43348323002a010c46d80390d4d010e02a838d089100e60b484d305a600e41bf8905043500e634786730d5a14442168784802b067c10681828023103c20586bf09d217fc23585030c921da434380110072012c00a84dd05961b54100895f0cf9005635f85ff08d6103c34380110072004c00a80430ce5012e274846b0a06192431482e309a6136c4318119089500e627485030c9e17cc32487250c5210fc35385c505ba134a008c687081e102c35f84e90bfe11ac281864f0be61924314804d008e0e3433982e3118e004c22584a5023e21b42be8011002a1d9c35340158072004c00e8523005e17fc35f83070096005201cc01d0026127c35f84e90bfe11ac28186490e4a10fc017804f050e00e431785430b8a01042008390809f004c35f84e90bfe11ac28186490ed21c94343804f0ce6010c101804d05aa1e42027c6870026129435f84e90bfe11ac281864f0be6192421f807f009e1a9c2e28367122e0c4408f8119002224b4028404f805e1a1c00e80130d7e00c42ff83070096013c3568851094a13a423585030c921c944e5849f0c9e014c39d87eb03b601dc221810880a710040b484d1092d013e10b83d911ba1c0403e80b901fe261c01486cb06be217a00ac687094613a423585030c921da439282a300621a3c36a818d009e0f6402980c70886047c0f580150cf9014e343806910f60056116801501322342027c6870d1e063436a84a3094a127c274846b0a0619243b4872500621ab442889cb07ea16244688041009e05a420188310a4200a403480ff0bb1013e0c684e90a06192439287eb03b6110c2c5404b8d4e00e400e80130d7e17fc291802f00be1a1c35384a5093e13a423585030c8e1b843248629054600c4025804f0896044c08f81190cfa01442008043081e2384339874f045a218c26981b300a61ecc3474053802a01b409c848902b9013e151846b094a012c02f8687093e13a428186470dc219243b4872508860b5c029804f008621b433985eb00e61ab417983b8809f1cec02c81071152244c027825d09be06fc34b8255052a206a02cc81500da08fc0ad40538d0e0354347404b80be1a1c27485030c8e182432487690e4a18a401886b502d218b404488e70e760e3c48986730d5a01dc22180730c261b542f6824e8073007400984a3094a127c35f84e90bfe11ac28186470dc21924392802f00620a1c29f85430802014c0318061008200e4316838f009624d43ca8613034217b434b404b84460abc33987970db6012c0228697115217b402d4039808213a428186490e4a0a1c2a1840100c61a3c02f86470dc218a401880390d5a20341dc805905a60bbc339863d04460ad43ca4039850e150c37684150082017c03c844b02260af415b88e90072043203cc04105a6241415a82b7038e049c0f185f70f761a5a030c6bf09d2127c14385430802018c347805f00620e441c982d505a621443168905082a1bb415a8061038e078c0ea406190122684093806080c718bc020839107260b4c1b788510c5a2414451880880a7127c143854308021afc274846b0a0619243928053033e18bc020839306de1392029c49f050e150c20086bf09d211ac28186510b72191c37086490fbe127c143854308021c9435f84e9087e107c0298673044601ac0318851108a1bfc0e681c7127e1b9c15a406387b20bf41d84053893e0a1c2a18401094a1c9402986b5135201fc20f868f0946129435f8059075a1ab202cc1f70e4a13a401888cd101a019402582d703a5014e03f841f0d7e13a41f28373108a0e3c1c9804b008a22a408389870759004e35f84e90bfe) (ReplayFast.packedGroup 6 0x1a1c025867307a6222c32487250ed200a2005c6bb08d6012c2b886490c221da431483c5008e013c34384ed006200041518523006619f4034807d00a2047c00585d711be093c201809f0ef21ab2019c6bb08d6012c2b886490e4a0f14027868700b6002c0c3804908d615c432785f30c921c9431480010072272c01986ac80b7014c024c95f0d4d011e343804b0ce6222c324872501121da4101804f0d7611ac276800b0d2e0144024895f00b500e623584ed00720b7406f8849008d016e32785f30c921c9431486bb0b8a1a9c16e8096809f1aec235868709da012c02786470dc200bc469868e802b016c0008223050e139407b801503c20ecc228808f0a8607340998024809b000412a87330db20b94426401f895a000402f802500d6007a01bc02511310036234800d02ae00dc188403f8002175c037856f008a01b43fc403d80021ccc14482b100e2018414888fd02b100a602688b90206095401e401980b6017407b889b007e006200fc02900ce007a01ec8990226100422788268043017c0398020803700f44c4801a8047008c01ec93f0932020c057403580020a54467400b80020a542eb81a7119e002c03786dd092d008636e80210001002602d84e5056a07840318301007a002418a8018805b000413b881b0002068436d8619006a00b202fc00104ee01dc387808500bd01de00082770a861c3c03b806300ce1254412875f119d01e61668000808f0b6c03c82e3008e231a045c403071e00c4210823d0c960afc2f1840b0609021e020822e802b138c00a408580de03a2041c111093901c6030849a805305943eb875f00e22402010c93b092e019c03180610ebe00a4139802080ff0dcc2b883c508061e9a03bc06f00ed01f6100867c80130024180898705a10096039806b004901ee29f853d00d61cca03cc471052d016614a8058803f007c4a5407787fa1ad2039c4150d6901c61f986b480df02c435a406d87e21ad2035c4130d69019e19986b480c70cd435a4061865a1ad202fc5d30d69016e1bf86b480b3085c0b8400788fa001a02bc48f03090156110819280a7100c06e400b82ce002a017c6d500750006000802e80a3000432c404f800216da025c0010bfd01160008436808700041f0403f80020f8a01ec00109250086412802080330eac00c83ae8077000435f403988e2135c26a856505b6245c485816d012e047c436857d06ce2592019c13d106626240ec8924805b09c40d081cb038e088409b401583be0eaa005c165002a00a419383310015008e415820d033e262415980d301c60b9a010c07b0499007614380330a850066077803a8023010c008806b044600641bf801d02020084046888e80430dfc14381cd0f2a008433580390569007600883d9044600743ca88e910310076008806b11d200ac143822307b220640e2806b00ae008449f802d0dda14d409386e70cc50066008868f00320074143801100d6088c0e2802305f2042c2334023804603fc01440238046088c035802d0a6a00aa011c011050e1a3c00c82230a8600743ca81c500ae1064011806b11360bf44998466803b154c04a83d90062138c0c582b5003a0bd428283af0c8e017c2bc402d850e04140be81bc802300b400c801080570a1c38788990cd1004628086ab00d621440218553005619243928287012a088c00886ff0f2a07340d182b5132a00e605788148023100400888990d7500b600c806b060e154c111807f0546140417d802b0d5619243928043005a06843ca809502d21bfa016c553005619442dc86470c121924308872505f6025442286b502d21ab434b80a104a100ae04a875710d219da010c56f1325006600c81f50d1d0076234802a803301ac33e401582ce059403d80a906560092005c00b004900160cf82870985000e00e80018002121c00186fb0001000e000800307ae0f740a788510aea00143e5828f00961a1a002c0010006053c2ba80050d820f7433983d710a202541da80150d76006434380fd0c0219842d28800803300040a78575000a1b0442886ad012a1694250852b0cc218043068393008202cc4b0803d102e21142e98815043500560008003029e1b0401086a10d0d000e00180010f26000400186c1000a15d400a848d00421a1c01e884a802b1b0435386bb0b4a03b2001c095076a000434e87cb00061a1c01c82290c3a1d1400a83df00321b0400285750b6614bc34b8255034200fc22f86b50c5a048a00cc0010032027200ac0030072187c30080010d0e08a43e58095076a0f6c00a8045014605a4149815f03ce1712001c02d07b6013c2ee861f0d5a1f2c34e86a70002121c1b388eb0d6a000c01f83530d2e05ec12b868f03ca0a92027c6a7012a0ed400086010aae008436082c3007e12b40b481d1052500b63e5869d0d4e00041ef802d0c3e18742ab8745012216fa01cc6870f961a9c01c83db0d5a011435a81690c950116000803f090e0d4c2728233056900e634386a70ce60f7c0708038805b000401689610d1d00e60b48152805b19cc026869d01f21f2c04a81a90d2e00fc0b4810e8043153401683b50a4606ac01c83df0042028a01cc68f031a148c2ba80670a9a12341a78673009a07a402886b5051a164c089860108ae198424f80d6805b0ed4279852307ae0f74033857510a21ab433989c3051e056c34b85fd0c02)) (q (ReplayFast.packedGroup 4 0x9400e40098002002c01580110ce600a435d868f003e19f40fa804b08e6191c370802100121a5c27786ac80570f1435d868f003e19f40fa804b08e619442dc86490e4a18a423581810016000415185c50d4e0a7c1b380070ce600ac2008829072210e425180c30c3500a635d868f003e19f40fa804b08e61924392864708d6060400580310002014c03f86a700221a3c304867309fe1ab402086e1001a000401682bd0ebe042c419401f8d7611ac000800b0096007c1e285710c921c9400e800104420a1c200802500e601ac0968055038a010415a8391120e00442e2401f80160004110868f0d7611ac0c0804b00620f141b984030ae201fc3f586470082171437087950022068403a800d900a1a5a005c00b001a007c028803f003e003402881a7006a18c4025868700fa13b433e88690c921c94000827708f2002c1e28373080602243f5867305a6016422d81010add007e00681ab00150036017800b0d0e13b402584ad001a19f40288869003e011432484010e4a0f141b9838f05a609b2006c029001612b4343868f031a00bc276804b000208b41e285070c92193c3b485f30066003402b804d006d0036256800100f6007c1e286a713920d9c006803d1132009436789a4806713b428386490e4a0dcc201838f05a6188a014c00b0d1e) (q (ReplayFast.packedGroup 3 0x1e0068095078a012c00d867d08f2140c32885b90c921c9400480010016001c00886a70002088c1438899080200943ee82eb0266107c16981cd002a021a003c009001a006c33e868f03ea02541e2804b08f2002c339801700321ab4021806507720bbc00386a709020c740138974800f11e4281864f0ae60d9c007800705a6020437e8146801b006c025800900160004143867d08f2025403f8041078a140c32885b906e61a3c0fa86470c121b843248725087e00c404586ad00261fbc006401b801201e400540098002002c143804b0d76060423580090c5e0014020807f003a08340cf801b004500760008287134e) (ReplayFast.packedGroup 1 0x300760004025800b050e002404a801b0cfa11e4003862f000a0104099807f006d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2176902 : (runProg 6 (evenMask 217) (s2176902,get4 s2176902 0) p2176902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1110 := (m.sepC 22 (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h23 h48 h55 h56 h106 h112 h122 h123 h125 h127
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u8 := (R u23 (R u7 Z286 7) 23)
  have u3 := (R u23 (R u7 Z293 7) 23)
  have u15 := (R u23 (R u7 Z295 7) 23)
  have u39 := (R u23 (R u7 Z297 7) 23)
  have u87 := (R u23 Z1110 23)
  have u24 := (R u55 (R u23 (R u7 Z1120 7) 23) 55)
  have u21 := (R u55 (R u23 (R u7 Z1126 7) 23) 55)
  have u19 := (R u55 (R u23 (R u7 Z1129 7) 23) 55)
  have u31 := (R u55 (R u23 (R u7 Z1130 7) 23) 55)
  have u119 := (R u55 Z2806 55)
  have u53 := (R u56 (R u55 (R u23 Z2810 23) 55) 56)
  have u51 := (R u56 (R u55 (R u23 Z2813 23) 55) 56)
  have u63 := (R u56 (R u55 (R u23 Z2815 23) 55) 56)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3937 u63 63) u127 127)
  have u66 := (R (R Z3938 u63 63) u127 127)
  have u67 := (R (R Z3978 u63 63) u127 127)
  have u72 := (R (R Z4014 u63 63) u127 127)
  have u42 := (R (R (R Z4122 u63 63) u106 106) u127 127)
  have u115 := (R (R (R Z4157 u51 51) u63 63) u127 127)
  have u117 := (R (R (R Z4161 u53 53) u63 63) u127 127)
  have u113 := (R u121 (R u117 (R u115 Z2525 115) 117) 121)
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨(R u1 Z16 1),Z1390,Z2329,Z3710⟩,⟨Z528,Z1517,(R u115 Z2676 115),Z4056⟩,⟨Z777,(R u115 Z1786 115),Z3052,Z777⟩,⟨(R u70 Z1102 70),(R u121 Z2104 121),Z3372,(R u70 Z1102 70)⟩⟩,⟨⟨(R u70 Z278 70),Z1412,(R u48 Z2383 48),Z3761⟩,⟨Z590,(R (R Z1586 u87 87) u127 127),(R u56 Z2764 56),Z4106⟩,⟨Z863,Z1852,(R (R Z3129 u53 53) u63 63),Z863⟩,⟨(R u121 Z1249 121),Z2193,Z3446,(R u121 Z1249 121)⟩⟩,⟨⟨Z421,Z1457,Z2551,Z3840⟩,⟨(R u6 Z641 6),(R u1 Z1647 1),(R u56 (R Z2885 u24 24) 56),(R (R Z4167 u63 63) u127 127)⟩,⟨(R (R Z945 u67 67) u87 87),(R u6 Z1921 6),(R (R Z3207 u122 122) u125 125),(R (R Z945 u67 67) u87 87)⟩,⟨Z1295,(R u48 Z2230 48),Z3570,Z1295⟩⟩,⟨⟨Z477,Z1492,(R (R (R u115 (R Z2641 u113 113) 115) u119 119) u123 123),Z3876⟩,⟨(R u71 Z714 71),Z1722,(R u57 Z2929 57),(R u71 Z714 71)⟩,⟨Z1003,Z2011,(R (R (R Z3315 u112 112) u120 120) u127 127),Z1003⟩,⟨(R Z1374 u123 123),(R (R Z2272 u106 106) u112 112),Z3620,(R Z1374 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1394,(R u42 Z2335 42),Z3716⟩,⟨Z552,Z1522,(R u115 Z2683 115),Z4063⟩,⟨(R (R Z814 u19 19) u21 21),Z1800,Z3076,(R (R Z814 u19 19) u21 21)⟩,⟨(R (R (R Z1213 u72 72) u87 87) u120 120),(R u42 Z2122 42),Z3378,(R (R (R Z1213 u72 72) u87 87) u120 120)⟩⟩,⟨⟨(R (R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72) u87 87),Z1416,(R (R Z2433 u112 112) u127 127),Z3776⟩,⟨Z609,(R (R Z1612 u24 24) u31 31),(R u56 Z2768 56),Z4123⟩,⟨Z878,Z1883,Z3178,Z878⟩,⟨(R u121 Z1257 121),Z2214,Z3477,(R u121 Z1257 121)⟩⟩,⟨⟨Z433,Z1471,Z2564,Z3859⟩,⟨(R u6 Z653 6),(R u65 Z1673 65),(R u57 Z2917 57),(R u6 Z653 6)⟩,⟨(R (R Z976 u19 19) u24 24),(R u70 Z1938 70),(R u48 Z3276 48),(R (R Z976 u19 19) u24 24)⟩,⟨(R Z1319 u122 122),(R u42 Z2237 42),Z3577,(R Z1319 u122 122)⟩⟩,⟨⟨(R (R Z500 u3 3) u15 15),Z1500,Z2647,Z3881⟩,⟨(R u71 Z726 71),(R (R Z1743 u66 66) u106 106),(R u57 Z2948 57),(R u71 Z726 71)⟩,⟨(R (R Z1051 u69 69) u87 87),Z2038,Z3320,(R (R Z1051 u69 69) u87 87)⟩,⟨Z1378,Z2298,Z3642,Z1378⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z1404,(R u42 Z2348 42),Z3733⟩,⟨Z562,Z1528,Z2693,Z4081⟩,⟨(R u65 Z832 65),Z1825,Z3096,(R u65 Z832 65)⟩,⟨(R u57 Z1225 57),(R u42 Z2139 42),Z3422,(R u57 Z1225 57)⟩⟩,⟨⟨(R u1 Z379 1),Z1420,(R u48 Z2456 48),Z3823⟩,⟨Z616,Z1628,(R u117 Z2786 117),Z4137⟩,⟨Z886,(R u117 Z1890 117),Z3183,Z886⟩,⟨Z1269,(R Z2221 u123 123),Z3510,Z1269⟩⟩,⟨⟨(R Z442 u2 2),(R Z1479 u125 125),Z2580,Z3863⟩,⟨(R u70 Z668 70),(R Z1687 u113 113),(R u57 Z2921 57),(R u70 Z668 70)⟩,⟨Z984,(R u70 Z1949 70),(R u48 Z3280 48),Z984⟩,⟨(R (R Z1344 u19 19) u31 31),(R u48 Z2241 48),Z3596,(R (R Z1344 u19 19) u31 31)⟩⟩,⟨⟨Z507,Z1508,Z2661,Z4029⟩,⟨(R u71 Z732 71),Z1748,(R u57 (R u42 Z2952 42) 57),(R u71 Z732 71)⟩,⟨(R u70 Z1086 70),(R u57 (R u42 Z2067 42) 57),Z3333,(R u70 Z1086 70)⟩,⟨Z1382,Z2309,Z3654,Z1382⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z1408,(R (R Z2377 u106 106) u112 112),Z3756⟩,⟨Z577,Z1566,(R (R (R u117 (R Z2748 u113 113) 117) u119 119) u125 125),Z4090⟩,⟨Z854,Z1847,(R (R Z3102 u122 122) u123 123),Z854⟩,⟨(R u57 Z1232 57),Z2170,Z3437,(R u57 Z1232 57)⟩⟩,⟨⟨(R u65 Z405 65),Z1428,(R u48 Z2461 48),Z3830⟩,⟨(R Z627 u69 69),Z1637,Z2797,Z4151⟩,⟨Z926,Z1905,Z3200,Z926⟩,⟨Z1291,(R u42 Z2226 42),Z3564,Z1291⟩⟩,⟨⟨(R (R Z469 u66 66) u106 106),Z1485,(R (R Z2591 u113 113) u122 122),Z3871⟩,⟨(R u70 Z676 70),(R u42 Z1704 42),(R u57 Z2925 57),(R u70 Z676 70)⟩,⟨Z998,(R u71 Z1993 71),(R u56 (R u48 Z3284 48) 56),Z998⟩,⟨Z1365,Z2258,Z3614,Z1365⟩⟩,⟨⟨(R Z521 u67 67),Z1512,(R u56 Z2665 56),Z4039⟩,⟨(R u48 Z758 48),Z1777,(R u57 (R u42 Z2956 42) 57),(R u48 Z758 48)⟩,⟨(R u70 Z1095 70),(R u57 Z2076 57),Z3341,(R u70 Z1095 70)⟩,⟨Z1386,(R Z2325 u125 125),Z3665,Z1386⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z1391,(R u48 (R u42 Z2330 42) 48),Z3712⟩,⟨Z538,Z1518,(R u115 Z2677 115),Z4060⟩,⟨(R (R Z787 u72 72) u112 112),(R u115 Z1789 115),Z3073,(R (R Z787 u72 72) u112 112)⟩,⟨(R u70 Z1103 70),(R u121 Z2106 121),Z3373,(R u70 Z1103 70)⟩⟩,⟨⟨(R u70 Z279 70),Z1413,(R (R (R Z2408 u15 15) u39 39) u63 63),Z3762⟩,⟨Z599,Z1587,(R u56 Z2765 56),Z4110⟩,⟨Z873,(R (R (R Z1875 u5 5) u39 39) u53 53),Z3158,Z873⟩,⟨(R u121 Z1251 121),Z2194,Z3469,(R u121 Z1251 121)⟩⟩,⟨⟨Z424,Z1460,Z2560,Z3841⟩,⟨(R u6 Z644 6),(R u1 Z1656 1),(R u57 Z2914 57),(R u6 Z644 6)⟩,⟨Z951,(R u6 Z1923 6),(R (R Z3209 u122 122) u125 125),Z951⟩,⟨Z1303,(R u48 (R u42 Z2234 42) 48),Z3572,Z1303⟩⟩,⟨⟨Z478,Z1493,(R (R (R u115 (R Z2642 u113 113) 115) u119 119) u123 123),Z3877⟩,⟨(R u71 Z717 71),Z1725,(R u121 Z2944 121),(R u71 Z717 71)⟩,⟨(R u117 Z1037 117),(R u48 Z2022 48),Z3317,(R u117 Z1037 117)⟩,⟨Z1375,(R (R Z2275 u106 106) u112 112),Z3632,Z1375⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z1395,(R u48 (R u42 Z2340 42) 48),Z3718⟩,⟨Z553,Z1523,Z2687,Z4068⟩,⟨(R u65 Z821 65),Z1820,Z3077,(R u65 Z821 65)⟩,⟨Z1216,(R u42 Z2126 42),Z3380,Z1216⟩⟩,⟨⟨(R u1 Z370 1),Z1417,(R u48 Z2437 48),Z3778⟩,⟨Z610,(R Z1613 u24 24),(R Z2778 u53 53),Z4129⟩,⟨Z880,(R u117 Z1884 117),Z3179,Z880⟩,⟨(R u121 Z1258 121),(R Z2217 u123 123),Z3479,(R u121 Z1258 121)⟩⟩,⟨⟨(R u42 Z434 42),(R Z1476 u125 125),Z2565,Z3860⟩,⟨(R u70 Z661 70),(R u65 Z1675 65),(R u57 Z2918 57),(R u70 Z661 70)⟩,⟨(R Z977 u24 24),(R u70 Z1940 70),Z3277,(R Z977 u24 24)⟩,⟨(R Z1320 u122 122),(R u42 Z2238 42),Z3578,(R Z1320 u122 122)⟩⟩,⟨⟨Z501,Z1502,(R u56 Z2658 56),Z4015⟩,⟨(R u71 Z727 71),(R (R Z1744 u66 66) u106 106),(R u57 (R u42 Z2949 42) 57),(R u71 Z727 71)⟩,⟨(R u6 Z1074 6),(R (R (R Z2061 u72 72) u112 112) u120 120),Z3321,(R u6 Z1074 6)⟩,⟨Z1379,Z2299,Z3644,Z1379⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z1405,Z2363,Z3735⟩,⟨Z563,Z1533,(R Z2699 u120 120),Z4087⟩,⟨Z845,Z1834,(R (R Z3099 u122 122) u123 123),Z845⟩,⟨(R u57 Z1226 57),(R u42 Z2140 42),Z3424,(R u57 Z1226 57)⟩⟩,⟨⟨(R u65 Z396 65),Z1421,(R u48 Z2457 48),Z3827⟩,⟨Z618,Z1634,(R u117 Z2787 117),Z4138⟩,⟨Z889,(R u117 Z1892 117),Z3184,Z889⟩,⟨Z1283,(R Z2222 u123 123),Z3512,Z1283⟩⟩,⟨⟨Z450,(R Z1480 u125 125),Z2583,Z3864⟩,⟨(R u70 Z670 70),Z1693,(R u57 Z2922 57),(R u70 Z670 70)⟩,⟨Z990,(R u70 Z1950 70),(R u56 (R u48 Z3281 48) 56),Z990⟩,⟨(R Z1345 u31 31),(R u48 Z2242 48),Z3602,(R Z1345 u31 31)⟩⟩,⟨⟨Z510,Z1509,Z2662,(R (R Z4031 u63 63) u127 127)⟩,⟨Z739,(R (R (R Z1769 u3 3) u39 39) u51 51),(R u57 Z2953 57),Z739⟩,⟨(R u70 Z1089 70),(R u57 (R u42 Z2070 42) 57),Z3335,(R u70 Z1089 70)⟩,⟨Z1383,Z2311,Z3656,Z1383⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z1409,(R (R Z2378 u106 106) u112 112),Z3758⟩,⟨Z578,Z1572,(R (R u117 (R Z2751 u113 113) 117) u125 125),Z4093⟩,⟨Z856,Z1848,(R u57 Z3111 57),Z856⟩,⟨(R u57 Z1234 57),Z2188,Z3439,(R u57 Z1234 57)⟩⟩,⟨⟨(R u65 Z408 65),(R (R Z1450 u21 21) u31 31),(R u57 Z2496 57),Z3833⟩,⟨(R Z628 u69 69),Z1639,(R Z2805 u120 120),(R (R Z4152 u63 63) u127 127)⟩,⟨(R u115 Z928 115),(R u6 Z1909 6),Z3204,(R u115 Z928 115)⟩,⟨Z1292,(R u42 Z2227 42),Z3566,Z1292⟩⟩,⟨⟨(R (R Z471 u66 66) u106 106),Z1486,(R (R Z2592 u113 113) u122 122),Z3873⟩,⟨(R u70 Z677 70),(R u42 Z1707 42),(R u57 Z2926 57),(R u70 Z677 70)⟩,⟨Z1000,(R u71 Z1997 71),Z3303,Z1000⟩,⟨(R Z1370 u123 123),Z2259,Z3615,(R Z1370 u123 123)⟩⟩,⟨⟨(R Z522 u67 67),Z1513,(R u56 Z2666 56),Z4045⟩,⟨(R (R Z760 u8 8) u15 15),(R u115 Z1778 115),(R u57 Z3002 57),(R (R Z760 u8 8) u15 15)⟩,⟨(R u70 Z1097 70),(R u57 Z2078 57),Z3351,(R u70 Z1097 70)⟩,⟨Z1387,(R Z2326 u125 125),Z3666,Z1387⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1392,(R u48 Z2332 48),Z3713⟩,⟨Z550,Z1519,(R u115 Z2681 115),Z4061⟩,⟨(R (R Z789 u72 72) u112 112),(R Z1794 u67 67),Z3074,(R (R Z789 u72 72) u112 112)⟩,⟨Z1200,(R u121 Z2107 121),Z3375,Z1200⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1414,Z2419,Z3763⟩,⟨(R (R Z601 u5 5) u15 15),(R (R Z1609 u24 24) u31 31),(R u56 Z2766 56),Z4111⟩,⟨Z875,Z1879,Z3160,Z875⟩,⟨(R u121 Z1252 121),Z2205,Z3470,(R u121 Z1252 121)⟩⟩,⟨⟨(R u42 Z425 42),Z1462,Z2562,Z3854⟩,⟨(R u6 Z647 6),(R u1 Z1659 1),(R u57 Z2915 57),(R u6 Z647 6)⟩,⟨(R (R Z973 u19 19) u24 24),(R u6 Z1924 6),Z3264,(R (R Z973 u19 19) u24 24)⟩,⟨(R Z1317 u122 122),(R u48 (R u42 Z2235 42) 48),Z3574,(R Z1317 u122 122)⟩⟩,⟨⟨Z484,Z1494,(R (R u115 (R Z2644 u113 113) 115) u123 123),Z3878⟩,⟨(R u71 Z721 71),Z1731,(R (R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123) u125 125),(R u71 Z721 71)⟩,⟨(R u117 Z1039 117),(R u56 (R u48 Z2025 48) 56),Z3318,(R u117 Z1039 117)⟩,⟨Z1376,Z2276,Z3635,Z1376⟩⟩⟩,⟨⟨⟨Z141,Z1402,(R u48 (R u42 Z2341 42) 48),Z3719⟩,⟨Z554,Z1525,Z2688,Z4074⟩,⟨(R u65 Z824 65),Z1823,Z3078,(R u65 Z824 65)⟩,⟨(R u57 Z1220 57),(R u42 Z2135 42),Z3412,(R u57 Z1220 57)⟩⟩,⟨⟨(R u1 Z373 1),Z1418,(R u48 Z2439 48),Z3780⟩,⟨Z612,Z1617,(R u117 Z2784 117),(R (R Z4131 u63 63) u127 127)⟩,⟨Z882,(R u117 Z1886 117),Z3180,Z882⟩,⟨(R u121 Z1260 121),(R Z2219 u123 123),Z3483,(R u121 Z1260 121)⟩⟩,⟨⟨(R u42 Z437 42),(R Z1477 u125 125),Z2567,Z3861⟩,⟨(R u70 Z664 70),(R u65 Z1679 65),(R u57 Z2919 57),(R u70 Z664 70)⟩,⟨Z978,(R u70 Z1941 70),(R u56 (R u48 Z3278 48) 56),Z978⟩,⟨(R Z1321 u122 122),(R u42 Z2239 42),Z3589,(R Z1321 u122 122)⟩⟩,⟨⟨Z503,Z1505,(R u56 Z2659 56),Z4017⟩,⟨(R u71 Z729 71),(R (R Z1745 u66 66) u106 106),(R u57 Z2950 57),(R u71 Z729 71)⟩,⟨(R u6 Z1076 6),(R (R (R Z2062 u72 72) u112 112) u120 120),Z3327,(R u6 Z1076 6)⟩,⟨Z1380,Z2301,Z3651,Z1380⟩⟩⟩,⟨⟨⟨Z187,Z1406,Z2365,Z3737⟩,⟨Z569,Z1561,(R u117 Z2736 117),Z4088⟩,⟨Z847,Z1839,(R (R Z3100 u122 122) u123 123),Z847⟩,⟨(R u57 Z1229 57),(R u42 Z2141 42),Z3432,(R u57 Z1229 57)⟩⟩,⟨⟨(R u65 Z399 65),Z1422,(R u48 Z2458 48),Z3828⟩,⟨Z622,Z1635,(R u117 Z2788 117),(R (R Z4139 u63 63) u127 127)⟩,⟨(R Z892 u66 66),(R u117 Z1895 117),Z3198,(R Z892 u66 66)⟩,⟨Z1286,Z2223,Z3514,Z1286⟩⟩,⟨⟨Z453,Z1481,(R (R Z2588 u113 113) u122 122),Z3866⟩,⟨(R u70 Z673 70),(R u42 Z1698 42),(R u57 Z2923 57),(R u70 Z673 70)⟩,⟨Z992,(R u70 Z1951 70),(R u56 Z3282 56),Z992⟩,⟨(R Z1346 u19 19),Z2243,Z3603,(R Z1346 u19 19)⟩⟩,⟨⟨Z516,Z1510,Z2663,Z4033⟩,⟨(R u48 Z752 48),Z1774,(R u57 (R u42 Z2954 42) 57),(R u48 Z752 48)⟩,⟨(R u70 Z1091 70),(R u57 (R u42 Z2072 42) 57),Z3337,(R u70 Z1091 70)⟩,⟨Z1384,Z2315,Z3658,Z1384⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z1410,(R (R Z2381 u106 106) u112 112),Z3759⟩,⟨Z579,(R (R Z1584 u87 87) u127 127),(R (R (R u117 (R Z2752 u113 113) 117) u119 119) u125 125),(R (R Z4101 u63 63) u127 127)⟩,⟨Z858,Z1849,(R u57 Z3112 57),Z858⟩,⟨(R u57 Z1235 57),Z2191,Z3441,(R u57 Z1235 57)⟩⟩,⟨⟨(R u65 Z411 65),(R Z1451 u31 31),(R u57 Z2497 57),Z3835⟩,⟨(R Z630 u69 69),Z1640,(R u56 (R u55 Z2861 55) 56),Z4165⟩,⟨(R u115 Z933 115),(R u6 Z1912 6),(R (R Z3205 u122 122) u125 125),(R u115 Z933 115)⟩,⟨Z1293,(R u48 Z2228 48),Z3568,Z1293⟩⟩,⟨⟨(R (R Z472 u66 66) u106 106),Z1487,(R Z2593 u122 122),Z3874⟩,⟨(R u70 Z679 70),(R u42 Z1710 42),(R u57 Z2927 57),(R u70 Z679 70)⟩,⟨Z1001,(R u71 Z1999 71),(R (R (R Z3311 u112 112) u120 120) u127 127),Z1001⟩,⟨(R Z1371 u123 123),Z2269,Z3616,(R Z1371 u123 123)⟩⟩,⟨⟨(R Z526 u67 67),Z1514,Z2667,(R (R Z4047 u63 63) u127 127)⟩,⟨Z766,(R u115 Z1780 115),(R u57 Z3003 57),Z766⟩,⟨(R u70 Z1099 70),(R u57 Z2080 57),Z3352,(R u70 Z1099 70)⟩,⟨Z1388,(R Z2327 u125 125),Z3707,Z1388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z1393,(R u48 Z2333 48),Z3715⟩,⟨Z551,Z1520,(R u115 Z2682 115),(R (R Z4062 u63 63) u127 127)⟩,⟨Z792,Z1799,Z3075,Z792⟩,⟨(R (R (R Z1212 u72 72) u87 87) u120 120),(R u121 Z2109 121),Z3376,(R (R (R Z1212 u72 72) u87 87) u120 120)⟩⟩,⟨⟨(R u71 Z312 71),Z1415,Z2421,Z3764⟩,⟨(R (R Z602 u5 5) u15 15),(R Z1610 u31 31),(R u56 Z2767 56),(R (R Z4112 u63 63) u127 127)⟩,⟨Z876,(R u117 Z1881 117),Z3166,Z876⟩,⟨(R u121 Z1255 121),Z2211,Z3472,(R u121 Z1255 121)⟩⟩,⟨⟨(R u42 Z431 42),Z1466,Z2563,Z3858⟩,⟨(R u6 Z650 6),(R u65 Z1670 65),(R u57 Z2916 57),(R u6 Z650 6)⟩,⟨(R Z975 u19 19),(R u6 Z1925 6),(R u56 Z3275 56),(R Z975 u19 19)⟩,⟨(R Z1318 u122 122),(R u48 (R u42 Z2236 42) 48),Z3575,(R Z1318 u122 122)⟩⟩,⟨⟨(R (R Z495 u3 3) u15 15),Z1497,(R (R (R u115 (R Z2646 u113 113) 115) u119 119) u123 123),Z3879⟩,⟨(R u71 Z723 71),(R (R Z1741 u66 66) u106 106),(R u57 Z2947 57),(R u71 Z723 71)⟩,⟨(R u117 Z1048 117),(R u56 (R u48 Z2028 48) 56),Z3319,(R u117 Z1048 117)⟩,⟨Z1377,Z2297,Z3641,Z1377⟩⟩⟩,⟨⟨⟨Z161,Z1403,(R u48 (R u42 Z2342 42) 48),Z3722⟩,⟨Z557,Z1526,Z2689,(R (R Z4076 u63 63) u127 127)⟩,⟨(R u65 Z830 65),Z1824,Z3095,(R u65 Z830 65)⟩,⟨(R u57 Z1223 57),(R u42 Z2138 42),Z3415,(R u57 Z1223 57)⟩⟩,⟨⟨(R u1 Z376 1),Z1419,(R u48 Z2450 48),Z3816⟩,⟨Z613,Z1620,(R u117 Z2785 117),Z4133⟩,⟨Z884,Z1889,Z3181,Z884⟩,⟨(R u121 Z1261 121),(R Z2220 u123 123),Z3509,(R u121 Z1261 121)⟩⟩,⟨⟨(R u42 Z440 42),(R Z1478 u125 125),Z2579,Z3862⟩,⟨(R u70 Z667 70),(R u65 Z1681 65),(R u57 Z2920 57),(R u70 Z667 70)⟩,⟨Z981,(R u70 Z1944 70),(R u56 Z3279 56),Z981⟩,⟨Z1322,(R u48 Z2240 48),Z3591,Z1322⟩⟩,⟨⟨Z506,Z1507,(R u56 Z2660 56),Z4023⟩,⟨(R u71 Z730 71),Z1746,(R u57 Z2951 57),(R u71 Z730 71)⟩,⟨(R u6 Z1077 6),Z2064,Z3331,(R u6 Z1077 6)⟩,⟨Z1381,Z2307,Z3653,Z1381⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z1407,(R (R Z2376 u106 106) u112 112),Z3750⟩,⟨Z574,Z1563,(R (R (R u117 (R Z2747 u113 113) 117) u119 119) u125 125),(R (R Z4089 u63 63) u127 127)⟩,⟨Z849,Z1846,(R (R Z3101 u122 122) u123 123),Z849⟩,⟨(R u57 Z1231 57),(R u42 Z2143 42),Z3433,(R u57 Z1231 57)⟩⟩,⟨⟨(R u65 Z403 65),Z1427,(R u48 Z2460 48),Z3829⟩,⟨Z625,Z1636,Z2796,Z4150⟩,⟨(R Z894 u66 66),(R Z1900 u69 69),Z3199,(R Z894 u66 66)⟩,⟨Z1290,(R u48 (R u42 Z2224 42) 48),Z3563,Z1290⟩⟩,⟨⟨Z459,Z1482,(R (R Z2589 u113 113) u122 122),Z3868⟩,⟨(R u70 Z674 70),(R u42 Z1701 42),(R u57 Z2924 57),(R u70 Z674 70)⟩,⟨Z993,Z1952,(R u48 Z3283 48),Z993⟩,⟨Z1356,Z2257,Z3613,Z1356⟩⟩,⟨⟨Z519,Z1511,(R u56 Z2664 56),Z4038⟩,⟨(R u48 Z755 48),(R u115 Z1775 115),(R u57 Z2955 57),(R u48 Z755 48)⟩,⟨(R u70 Z1093 70),(R u57 (R u42 Z2074 42) 57),Z3339,(R u70 Z1093 70)⟩,⟨Z1385,(R Z2323 u125 125),Z3661,Z1385⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z1411,Z2382,Z3760⟩,⟨Z580,(R (R Z1585 u87 87) u127 127),Z2753,Z4104⟩,⟨Z860,Z1850,(R u57 Z3124 57),Z860⟩,⟨(R u121 Z1246 121),Z2192,Z3445,(R u121 Z1246 121)⟩⟩,⟨⟨Z417,(R (R Z1454 u21 21) u31 31),Z2541,Z3837⟩,⟨Z633,(R u1 Z1644 1),(R u56 (R u55 Z2862 55) 56),(R (R Z4166 u63 63) u127 127)⟩,⟨(R u115 Z939 115),(R u6 Z1918 6),(R (R Z3206 u122 122) u125 125),(R u115 Z939 115)⟩,⟨Z1294,(R u48 Z2229 48),Z3569,Z1294⟩⟩,⟨⟨Z474,Z1488,(R u115 Z2630 115),Z3875⟩,⟨Z682,(R Z1716 u2 2),(R u57 Z2928 57),Z682⟩,⟨Z1002,(R u71 Z2002 71),(R (R (R Z3314 u112 112) u120 120) u127 127),Z1002⟩,⟨(R Z1372 u123 123),(R (R Z2271 u106 106) u112 112),Z3619,(R Z1372 u123 123)⟩⟩,⟨⟨Z527,Z1516,(R u115 Z2675 115),Z4048⟩,⟨Z771,(R u115 Z1784 115),(R u57 Z3015 57),Z771⟩,⟨(R u70 Z1100 70),(R u121 Z2102 121),Z3353,(R u70 Z1100 70)⟩,⟨Z1389,(R Z2328 u125 125),Z3708,Z1389⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
