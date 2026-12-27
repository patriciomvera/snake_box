import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2466244 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 141303956054201) (lf 155653) (lf 155653)) (node (lf 8412490009117514285188) (lf 3482023) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1441185969646010400) (lf 138553498501216) (lf 1441185969646010400) (lf 1441185969646010400)) (lf 51133398294605)) (node (node (lf 647215) (lf 3219847) (lf 647215) (lf 647215)) (node (lf 7315234859) (lf 16107217008) (lf 7315234859) (lf 7315234859)) (lf 99135164195684672269221896) (lf 140202699612375)) (node (node (lf 84022336846697872777953286) (lf 3162407) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 33538930286613) (lf 15033573472) (lf 33538930286613) (lf 33538930286613)) (lf 16040714443) (lf 7449927779)) (node (node (lf 2080595991) (lf 3342667) (lf 2080595991) (lf 2080595991)) (node (lf 11584825526706189451290) (lf 119858981978166) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 122609976533143) (lf 130307900350669))) (node (node (node (lf 1597587) (lf 1794235) (lf 1597587) (lf 1597587)) (node (lf 783718705347707014) (lf 3375485) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 111063963566275) (lf 139653681234026) (lf 111063963566275) (lf 111063963566275)) (lf 123709890977949)) (node (node (lf 663569) (lf 3178765) (lf 663569) (lf 663569)) (node (lf 1433647) (lf 12080701492) (lf 1433647) (lf 1433647)) (lf 58829979639883) (lf 53332287299617)) (node (node (lf 48930482233365) (lf 3244337) (lf 48930482233365) (lf 48930482233365)) (node (lf 34638307680295) (lf 12080021528) (lf 34638307680295) (lf 34638307680295)) (lf 123709085556937) (lf 6912811049)) (node (node (lf 1318945) (lf 3408215) (lf 1318945) (lf 1318945)) (node (lf 8389107765) (lf 128655343566906) (lf 8389107765) (lf 8389107765)) (lf 66526426882073) (lf 62129856897103))) (node (node (node (lf 581639) (lf 1153060608667254972) (lf 581639) (lf 581639)) (node (lf 101716168335497) (lf 1089543) (lf 101716168335497) (lf 101716168335497)) (lf 117111747322053) (lf 9298167940976811278492)) (node (node (lf 10134659219) (lf 3227925) (lf 10134659219) (lf 10134659219)) (node (lf 12819226795) (lf 15301927012) (lf 12819226795) (lf 12819226795)) (lf 6241787981) (lf 123709622460577)) (node (node (lf 102814874558611) (lf 3359035) (lf 102814874558611) (lf 102814874558611)) (node (lf 3825655833) (lf 100066832859176) (lf 3825655833) (lf 3825655833)) (lf 6107586579) (lf 59930565173291)) (node (node (lf 6644080675) (lf 3342685) (lf 6644080675) (lf 6644080675)) (node (lf 4228341815) (lf 117661971955796) (lf 4228341815) (lf 4228341815)) (lf 136904298930391) (lf 140203907735727))) (node (node (node (lf 630829) (lf 141304359002353) (lf 630829) (lf 630829)) (node (lf 58827831894059) (lf 13422862408) (lf 58827831894059) (lf 58827831894059)) (lf 56630687883331) (lf 69825364451407)) (node (node (lf 83418980840616371454885892) (lf 3195163) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 132503030833321) (lf 11275477032) (lf 132503030833321) (lf 132503030833321)) (lf 5436465227) (lf 106993846205060452603936802)) (node (node (lf 10805813403) (lf 3490115) (lf 10805813403) (lf 10805813403)) (node (lf 136901614297257) (lf 109963242962996) (lf 136901614297257) (lf 136901614297257)) (lf 119311307415701) (lf 59930565189677)) (node (node (lf 55528894341157) (lf 3408231) (lf 55528894341157) (lf 55528894341157)) (node (lf 105015911309487) (lf 136353804124246) (lf 105015911309487) (lf 105015911309487)) (lf 52232909905995) (lf 141303419347153)))) (node (node (node (node (lf 548871) (lf 16711876792) (lf 548871) (lf 548871)) (node (lf 30239724216359) (lf 3506547) (lf 30239724216359) (lf 30239724216359)) (node (lf 1597507) (lf 131956697071716) (lf 1597507) (lf 1597507)) (lf 68725718605853)) (node (node (lf 1695889) (lf 3293443) (lf 1695889) (lf 1695889)) (node (lf 4094009381) (lf 16912523388) (lf 4094009381) (lf 4094009381)) (lf 114912455598217) (lf 140202699579599)) (node (node (lf 118208171532435) (lf 3375401) (lf 118208171532435) (lf 118208171532435)) (node (lf 11363446580124630417428) (lf 1187942) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 8781650092566125297862) (lf 61029808365639)) (node (node (lf 6375596055) (lf 3244369) (lf 6375596055) (lf 6375596055)) (node (lf 1548349) (lf 128655075131446) (lf 1548349) (lf 1548349)) (lf 999917878962077846) (lf 132507057823917))) (node (node (node (lf 73733) (lf 208915598770268) (lf 73733) (lf 73733)) (node (lf 26940786663461) (lf 3473789) (lf 26940786663461) (lf 26940786663461)) (node (lf 55531042021443) (lf 138555109113976) (lf 55531042021443) (lf 55531042021443)) (lf 139103053766861)) (node (node (lf 1712273) (lf 3293453) (lf 1712273) (lf 1712273)) (node (lf 7449485359) (lf 12483354682) (lf 7449485359) (lf 7449485359)) (lf 12175328519692063703115) (lf 12986944728738332016672)) (node (node (lf 84628054252196339615170568) (lf 3375413) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 11437260579666835849238) (lf 14227767320) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 8265082710607389065360) (lf 8121000009)) (node (node (lf 6509830175) (lf 3539287) (lf 6509830175) (lf 6509830175)) (node (lf 68723570810909) (lf 139650460008506) (lf 68723570810909) (lf 68723570810909)) (lf 66526426865737) (lf 69826438324327))) (node (node (node (lf 1630343) (lf 210015244632126) (lf 1630343) (lf 1630343)) (node (lf 101716705222793) (lf 1187973) (lf 101716705222793) (lf 101716705222793)) (lf 7822338331541218279556) (lf 53332690034775)) (node (node (lf 1220629) (lf 3162391) (lf 1220629) (lf 1220629)) (node (lf 16040583343) (lf 15704580202) (lf 16040583343) (lf 16040583343)) (lf 7315628109) (lf 9445746397716005126304)) (node (node (lf 1286173) (lf 3522875) (lf 1286173) (lf 1286173)) (node (lf 3825639465) (lf 117659019165736) (lf 3825639465) (lf 3825639465)) (lf 48933972369429) (lf 13355938164705535475754)) (node (node (lf 6644129827) (lf 3342687) (lf 6644129827) (lf 6644129827)) (node (lf 4228309039) (lf 14227914836) (lf 4228309039) (lf 4228309039)) (lf 136903762026697) (lf 1144046262788145326))) (node (node (node (lf 1679505) (lf 141304358904033) (lf 1679505) (lf 1679505)) (node (lf 96218878664867) (lf 14362386518) (lf 96218878664867) (lf 96218878664867)) (lf 118210990497987) (lf 105784551419033653416149022)) (node (node (lf 117110136348821) (lf 3522845) (lf 117110136348821) (lf 117110136348821)) (node (lf 3691421747) (lf 12215001142) (lf 3691421747) (lf 3691421747)) (lf 5302214727) (lf 59930162520101)) (node (node (lf 10805813397) (lf 3227973) (lf 10805813397) (lf 10805813397)) (node (lf 136351858475176) (lf 123157382692916) (lf 136351858475176) (lf 136351858475176)) (lf 118761551593620) (lf 62129722662957)) (node (node (lf 88255274414894044227608580) (lf 3359083) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 140200551833759) (lf 125358956118106) (lf 140200551833759) (lf 140200551833759)) (lf 12765570287955625001034) (lf 1153054011731837104)))) (node (node (node (node (lf 9518817198302440767492) (lf 2072811) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 56628540203047) (lf 3408249) (lf 56628540203047) (lf 56628540203047)) (node (lf 6644342851) (lf 15704342630) (lf 6644342851) (lf 6644342851)) (lf 68725987057741)) (node (node (lf 1433759) (lf 3449251) (lf 1433759) (lf 1433759)) (node (lf 11611234469) (lf 1187847) (lf 11611234469) (lf 11611234469)) (lf 936859236700815496) (lf 9371954918370892693662)) (node (node (lf 963857191810515078) (lf 3162411) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 101716973625493) (lf 16107315312) (lf 101716973625493) (lf 101716973625493)) (lf 62128917192783) (lf 8121016421)) (node (node (lf 10805829783) (lf 3227987) (lf 10805829783) (lf 10805829783)) (node (lf 8389107771) (lf 139650191573046) (lf 8389107771) (lf 8389107771)) (lf 48934106603593) (lf 139104127590573))) (node (node (node (lf 1122437) (lf 1711436585126035516) (lf 1122437) (lf 1122437)) (node (lf 26940786647049) (lf 3383707) (lf 26940786647049) (lf 26940786647049)) (lf 97926090784102505085681668) (lf 123709890928797)) (node (node (lf 3422724115) (lf 3244303) (lf 3422724115) (lf 3422724115)) (node (lf 4228243495) (lf 14228185172) (lf 4228243495) (lf 4228243495)) (lf 1053962173398221003) (lf 141302345490653)) (node (node (lf 50029725442067) (lf 3506485) (lf 50029725442067) (lf 50029725442067)) (node (lf 101167352037526) (lf 15301640216) (lf 101167352037526) (lf 101167352037526)) (lf 5839167571) (lf 8121098281)) (node (node (lf 6509830169) (lf 3359067) (lf 6509830169) (lf 6509830169)) (node (lf 139100906021045) (lf 123158724870216) (lf 139100906021045) (lf 139100906021045)) (lf 53332287234073) (lf 69826438324271))) (node (node (node (lf 79791760605864921497911300) (lf 1720444884026638398) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 828755251310133384) (lf 11275378728) (lf 828755251310133384) (lf 828755251310133384)) (lf 1630279) (lf 53332690001999)) (node (node (lf 46731190509587) (lf 3326231) (lf 46731190509587) (lf 46731190509587)) (node (lf 7583703087) (lf 16644104312) (lf 7583703087) (lf 7583703087)) (lf 14027432133) (lf 7181475939)) (node (node (lf 6241361947) (lf 3408193) (lf 6241361947) (lf 6241361947)) (node (lf 66524279119913) (lf 11275124776) (lf 66524279119913) (lf 66524279119913)) (lf 48933972254741) (lf 1071986469458493610)) (node (node (lf 93469629776035) (lf 3490145) (lf 93469629776035) (lf 93469629776035)) (node (lf 8523341855) (lf 138552693194836) (lf 8523341855) (lf 8523341855)) (lf 1117015867454570696) (lf 62129856946225))) (node (node (node (lf 918828892453732484) (lf 141303956250849) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 837765199746654370) (lf 15033475168) (lf 837765199746654370) (lf 837765199746654370)) (lf 963883583311200390) (lf 140202833862875)) (node (node (lf 17044108140563) (lf 3211553) (lf 17044108140563) (lf 17044108140563)) (node (lf 3959873587) (lf 13422960712) (lf 3959873587) (lf 3959873587)) (lf 7449731143) (lf 59930162274341)) (node (node (lf 14832345237) (lf 3227975) (lf 14832345237) (lf 14832345237)) (node (lf 33539064487963) (lf 131953475846196) (lf 33539064487963) (lf 33539064487963)) (lf 52232775720983) (lf 68726792429613)) (node (node (lf 99517413499043) (lf 3506539) (lf 99517413499043) (lf 99517413499043)) (node (lf 1144019321196232862) (lf 136354072559706) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 12765570287405265141786) (lf 1153054011597390000)))) (node (node (node (node (lf 1204359) (lf 2089179) (lf 1204359) (lf 1204359)) (node (lf 96218610196643) (lf 3506553) (lf 96218610196643) (lf 96218610196643)) (node (lf 97322144410151951708749891) (lf 17046683750) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 105180088500219139439820828)) (node (node (lf 1187857) (lf 3383707) (lf 1187857) (lf 1187857)) (node (lf 12684992677) (lf 1105944) (lf 12684992677) (lf 12684992677)) (lf 1663051) (lf 53332690051153)) (node (node (lf 18143619768329) (lf 3309867) (lf 18143619768329) (lf 18143619768329)) (node (lf 101167217803412) (lf 16912621692) (lf 101167217803412) (lf 101167217803412)) (lf 101553901283135817486237712) (lf 7584145481)) (node (node (lf 12819095703) (lf 3473749) (lf 12819095703) (lf 12819095703)) (node (lf 68723570860077) (lf 119859250413626) (lf 68723570860077) (lf 68723570860077)) (lf 66526963769431) (lf 62129856929895))) (node (node (node (lf 1105927) (lf 16980484317) (lf 1105927) (lf 1105927)) (node (lf 89462576903014139050622984) (lf 3506559) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 117111478853827) (lf 139103053717661)) (node (node (lf 5570224147) (lf 3391763) (lf 5570224147) (lf 5570224147)) (node (lf 11879702695) (lf 14630838362) (lf 11879702695) (lf 11879702695)) (lf 5167996997) (lf 141302345490593)) (node (node (lf 10404224882845128286226) (lf 3424567) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 3825655861) (lf 16643981336) (lf 3825655861) (lf 3825655861)) (lf 6107619411) (lf 1925227)) (node (node (lf 123156108132496) (lf 3539291) (lf 123156108132496) (lf 123156108132496)) (node (lf 1135011022429913260) (lf 131954818023496) (lf 1135011022429913260) (lf 1135011022429913260)) (lf 123709622509781) (lf 140203907735787))) (node (node (node (lf 368657) (lf 141304358756543) (lf 368657) (lf 368657)) (node (lf 32438747504683) (lf 12214902838) (lf 32438747504683) (lf 32438747504683)) (lf 56630151028807) (lf 69825498701855)) (node (node (lf 46732801155093) (lf 3473689) (lf 46732801155093) (lf 46732801155093)) (node (lf 7583703081) (lf 17046757502) (lf 7583703081) (lf 7583703081)) (lf 15906480325) (lf 6913024067)) (node (node (lf 4093878293) (lf 3522881) (lf 4093878293) (lf 4093878293)) (node (lf 8120639513) (lf 138549740404776) (lf 8120639513) (lf 8120639513)) (lf 12544200348022960848916) (lf 62129722712141)) (node (node (lf 55528894275619) (lf 3342691) (lf 55528894275619) (lf 55528894275619)) (node (lf 69823216705583) (lf 125358687682646) (lf 69823216705583) (lf 69823216705583)) (lf 52233044189211) (lf 7583965233))) (node (node (node (lf 385031) (lf 1157564758855909600) (lf 385031) (lf 385031)) (node (lf 1417261) (lf 1089638) (lf 1417261) (lf 1417261)) (lf 40136939708425) (lf 123710025162911)) (node (node (lf 47830836387863) (lf 3178789) (lf 47830836387863) (lf 47830836387863)) (node (lf 3959840787) (lf 14362484822) (lf 3959840787) (lf 3959840787)) (lf 14966989007) (lf 15839568036)) (node (node (lf 2214846491) (lf 3539273) (lf 2214846491) (lf 2214846491)) (node (lf 32439015923739) (lf 102266795671606) (lf 32439015923739) (lf 32439015923739)) (lf 12617996333166656798742) (lf 139104396091627)) (node (node (lf 125905692598437) (lf 3285391) (lf 125905692598437) (lf 125905692598437)) (node (lf 4228325409) (lf 15033221216) (lf 4228325409) (lf 4228325409)) (lf 53332555817045) (lf 203416228479026))))) (node (node (node (node (node (lf 286725) (lf 17181909208) (lf 286725) (lf 286725)) (node (lf 8412526040113556504708) (lf 3359091) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1441185969645944864) (lf 139653010145376) (lf 1441185969645944864) (lf 1441185969645944864)) (lf 68725718605909)) (node (node (lf 9961593105864873607174) (lf 3227907) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 3288703013) (lf 16643981317) (lf 3288703013) (lf 3288703013)) (lf 114912455614661) (lf 122610245099679)) (node (node (lf 84023517438318590189256710) (lf 3211559) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 33538661720085) (lf 15301640209) (lf 33538661720085) (lf 33538661720085)) (lf 14966972615) (lf 6913024039)) (node (node (lf 4228112411) (lf 3490125) (lf 4228112411) (lf 4228112411)) (node (lf 11584834533905444192282) (lf 123157516910646) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 122060287959238) (lf 130307900350637))) (node (node (node (lf 1597603) (lf 1144052859522465978) (lf 1597603) (lf 1597603)) (node (lf 819747502366670982) (lf 3391869) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1613893) (lf 136355548954736) (lf 1613893) (lf 1613893)) (lf 121510733455565)) (node (node (lf 1187977) (lf 3195149) (lf 1187977) (lf 1187977)) (node (lf 3288719403) (lf 12214255623) (lf 3288719403) (lf 3288719403)) (lf 58829979607107) (lf 12986944728738600517712)) (node (node (lf 48932092846101) (lf 3309873) (lf 48932092846101) (lf 48932092846101)) (node (lf 11437260579666835947558) (lf 12214255640) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 132505178579145) (lf 8121098341)) (node (node (lf 2214846493) (lf 3424599) (lf 2214846493) (lf 2214846493)) (node (lf 8389107757) (lf 131953878499386) (lf 8389107757) (lf 8389107757)) (lf 53332287332425) (lf 62129856897071))) (node (node (node (lf 1122439) (lf 2089087) (lf 1122439) (lf 1122439)) (node (lf 101716705222821) (lf 139269) (lf 101716705222821) (lf 101716705222821)) (lf 125907840344261) (lf 9298154428528259072156)) (node (node (lf 10403094675) (lf 3277077) (lf 10403094675) (lf 10403094675)) (node (lf 16040452267) (lf 835591) (lf 16040452267) (lf 16040452267)) (lf 7315529805) (lf 9445746397716005191888)) (node (node (lf 120407060603027) (lf 3391803) (lf 120407060603027) (lf 120407060603027)) (node (lf 8120639543) (lf 102265856147496) (lf 8120639543) (lf 8120639543)) (lf 102157552558725185994768402) (lf 59930564976683)) (node (node (lf 2886000675) (lf 3162463) (lf 2886000675) (lf 2886000675)) (node (lf 4228341807) (lf 119860995244116) (lf 4228341807) (lf 4228341807)) (lf 136903762043081) (lf 1144046262788374734))) (node (node (node (lf 9887797121271134814212) (lf 141304359002337) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 58827831861283) (lf 14227767301) (lf 58827831861283) (lf 58827831861283)) (lf 56630687948871) (lf 69825364451359)) (node (node (lf 99516339626131) (lf 3244315) (lf 99516339626131) (lf 99516339626131)) (node (lf 797232803100295312) (lf 12080021521) (lf 797232803100295312) (lf 797232803100295312)) (lf 5436465223) (lf 1876069)) (node (node (lf 10537361557) (lf 3539267) (lf 10537361557) (lf 10537361557)) (node (lf 136901614280873) (lf 116560312827956) (lf 136901614280873) (lf 136901614280873)) (lf 121510330671253) (lf 68726792478797)) (node (node (lf 88253503491431971867082756) (lf 3424615) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 105015911309471) (lf 138552827412566) (lf 105015911309471) (lf 105015911309471)) (lf 52232909905947) (lf 141303419347121)))) (node (node (node (node (lf 286739) (lf 140754200232120) (lf 286739) (lf 286739)) (node (lf 56628003282983) (lf 3539315) (lf 56628003282983) (lf 56628003282983)) (node (lf 4765294659) (lf 136354743648356) (lf 4765294659) (lf 4765294659)) (lf 53332555767885)) (node (node (lf 1302663) (lf 3326211) (lf 1302663) (lf 1302663)) (node (lf 7315234853) (lf 17046683653) (lf 7315234853) (lf 7315234853)) (lf 119310502109321) (lf 140202699579551)) (node (node (lf 118209782145171) (lf 3408169) (lf 118209782145171) (lf 118209782145171)) (node (lf 11363464594523139899412) (lf 15704342545) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 1712209) (lf 61029808365607)) (node (node (lf 6375858207) (lf 3260753) (lf 6375858207) (lf 6375858207)) (node (lf 4094124085) (lf 131953610063926) (lf 4094124085) (lf 4094124085)) (lf 122060220711062) (lf 139104396091597))) (node (node (node (lf 172037) (lf 208915598770236) (lf 172037) (lf 172037)) (node (lf 26940786663433) (lf 3506557) (lf 26940786663433) (lf 26940786663433)) (node (lf 46734412161093) (lf 139654620758136) (lf 46734412161093) (lf 46734412161093)) (lf 139103053766813)) (node (node (lf 1204243) (lf 3326221) (lf 1204243) (lf 1204243)) (node (lf 3154468903) (lf 13422362631) (lf 3154468903) (lf 3154468903)) (lf 120410416455883) (lf 12986944727638820388896)) (node (node (lf 84628054252200188107210760) (lf 3391797) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 11437260579116744491030) (lf 14362001432) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 8855378520966094717072) (lf 8120999977)) (node (node (lf 2214830105) (lf 3178841) (lf 2214830105) (lf 2214830105)) (node (lf 95509714816837451367415836) (lf 116561655005256) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 48933972287513) (lf 61030076833871))) (node (node (node (lf 1122313) (lf 210015244501054) (lf 1122313) (lf 1122313)) (node (lf 6789194545579406164104) (lf 196613) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 8412634141899923931268) (lf 53332690034767)) (node (node (lf 15944596496403) (lf 3211543) (lf 15944596496403) (lf 15944596496403)) (node (lf 8781505959783715651750) (lf 16107044871) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 100344827939109294114947140) (lf 9445746397715736690848)) (node (node (lf 2214830107) (lf 3178813) (lf 2214830107) (lf 2214830107)) (node (lf 3825639449) (lf 119858042454056) (lf 3825639449) (lf 3825639449)) (lf 51132995624981) (lf 13355929156955920744490)) (node (node (lf 11208532131) (lf 3375457) (lf 11208532131) (lf 11208532131)) (node (lf 4228309023) (lf 128657088397396) (lf 4228309023) (lf 4228309023)) (lf 136904298930377) (lf 1144045712696787118))) (node (node (node (lf 1417373) (lf 141304224751857) (lf 1417373) (lf 1417373)) (node (lf 102815948431523) (lf 14630469637) (lf 102815948431523) (lf 102815948431523)) (lf 118211393167559) (lf 105785658228184424664121374)) (node (node (lf 810733704834072708) (lf 3408159) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 3959857203) (lf 12482723857) (lf 3959857203) (lf 3959857203)) (lf 6375989323) (lf 7315693637)) (node (node (lf 12684894365) (lf 3293509) (lf 12684894365) (lf 12684894365)) (node (lf 136351858458792) (lf 125356405981236) (lf 136351858458792) (lf 136351858458792)) (lf 120960574849172) (lf 68727060930637)) (node (node (lf 95119098552483) (lf 3391851) (lf 95119098552483) (lf 95119098552483)) (node (lf 860289795624386718) (lf 14630568026) (lf 860289795624386718) (lf 860289795624386718)) (lf 12765570287955625000986) (lf 1085498367919390896)))) (node (node (node (node (lf 1204357) (lf 2072795) (lf 1204357) (lf 1204357)) (node (lf 88858040197222780681601030) (lf 3424633) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5033746499) (lf 16107044966) (lf 5033746499) (lf 5033746499)) (lf 68725987057693)) (node (node (lf 1695903) (lf 3482023) (lf 1695903) (lf 1695903)) (node (lf 11879686309) (lf 1105937) (lf 11879686309) (lf 11879686309)) (lf 972888033719779464) (lf 9371950412022486253726)) (node (node (lf 18143619768341) (lf 3195179) (lf 18143619768341) (lf 18143619768341)) (node (lf 103915996881045) (lf 16643981329) (lf 103915996881045) (lf 103915996881045)) (lf 53331750395977) (lf 6913040457)) (node (node (lf 14966595743) (lf 3375445) (lf 14966595743) (lf 14966595743)) (node (lf 33539064504365) (lf 109963645616186) (lf 33539064504365) (lf 33539064504365)) (lf 66526426882133) (lf 9298240007368015970476))) (node (node (node (lf 1220741) (lf 1711436585126035516) (lf 1220741) (lf 1220741)) (node (lf 3288670245) (lf 3408255) (lf 3288670245) (lf 3288670245)) (lf 97926681079912863791333380) (lf 139103322218701)) (node (node (lf 5570207763) (lf 3260687) (lf 5570207763) (lf 5570207763)) (node (lf 7449468967) (lf 14362001415) (lf 7449468967) (lf 7449468967)) (lf 1053962173263995074) (lf 123710025179345)) (node (node (lf 50031738724379) (lf 3522869) (lf 50031738724379) (lf 50031738724379)) (node (lf 855785096552431766) (lf 835608) (lf 855785096552431766) (lf 855785096552431766)) (lf 6107603027) (lf 7583899689)) (node (node (lf 87046200935750735069642768) (lf 3391835) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 139100905971885) (lf 125357748158536) (lf 139100905971885) (lf 139100905971885)) (lf 66526963769369) (lf 69826438291535))) (node (node (node (lf 756683911430455428) (lf 17249067231) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 828759099802173576) (lf 12080021509) (lf 828759099802173576) (lf 828759099802173576)) (lf 47833655337027) (lf 69825498701911)) (node (node (lf 46732801122323) (lf 3375385) (lf 46732801122323) (lf 46732801122323)) (node (lf 3288703017) (lf 16912449543) (lf 3288703017) (lf 3288703017)) (lf 14832771277) (lf 6778806339)) (node (node (lf 2214830101) (lf 3440961) (lf 2214830101) (lf 2214830101)) (node (lf 66524279119897) (lf 128654135607336) (lf 66524279119897) (lf 66524279119897)) (lf 12544200349672429731908) (lf 1941613)) (node (node (lf 1351717) (lf 3514795) (lf 1351717) (lf 1351717)) (node (lf 34638576148527) (lf 139652204838996) (lf 34638576148527) (lf 34638576148527)) (lf 1794139) (lf 62129856716849))) (node (node (node (lf 253969) (lf 1157564759124410608) (lf 253969) (lf 253969)) (node (lf 1053937981860438178) (lf 15301640197) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1646665) (lf 123710025195679)) (node (node (lf 30238247673875) (lf 3244321) (lf 30238247673875) (lf 30238247673875)) (node (lf 3691405347) (lf 14227767313) (lf 3691405347) (lf 3691405347)) (lf 7449862223) (lf 13134568224772871192612)) (node (node (lf 14832607389) (lf 3342663) (lf 14832607389) (lf 14832607389)) (node (lf 33539064422427) (lf 136351522422836) (lf 33539064422427) (lf 33539064422427)) (lf 12617996333166656897094) (lf 110016382146554406048989228)) (node (node (lf 125905692565667) (lf 3195245) (lf 125905692565667) (lf 125905692565667)) (node (lf 1144019320927797406) (lf 138553095848026) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 14967087323) (lf 811091)))) (node (node (node (node (lf 1335431) (lf 2089147) (lf 1335431) (lf 1335431)) (node (lf 100616656707747) (lf 3539321) (lf 100616656707747) (lf 100616656707747)) (node (lf 13356277955) (lf 131957099724906) (lf 13356277955) (lf 13356277955)) (lf 123709890978005)) (node (node (lf 139273) (lf 3178761) (lf 139273) (lf 139273)) (node (lf 15906218149) (lf 11274616839) (lf 15906218149) (lf 15906218149)) (lf 50033081294923) (lf 53332690051105)) (node (node (lf 31338296188951) (lf 3457325) (lf 31338296188951) (lf 31338296188951)) (node (lf 103366241058964) (lf 17046683665) (lf 103366241058964) (lf 103366241058964)) (lf 123709085573321) (lf 7584145449)) (node (node (lf 14966579351) (lf 3490133) (lf 14966579351) (lf 14966579351)) (node (lf 68723570860061) (lf 123157785346106) (lf 68723570860061) (lf 68723570860061)) (lf 53332287348761) (lf 69826572574827))) (node (node (node (lf 73735) (lf 16980484285) (lf 73735) (lf 73735)) (node (lf 97318121824421) (lf 3539327) (lf 97318121824421) (lf 97318121824421)) (lf 125907571876035) (lf 9298167940976811344076)) (node (node (lf 3422773267) (lf 3490067) (lf 3422773267) (lf 3422773267)) (node (lf 12819243183) (lf 15033171975) (lf 12819243183) (lf 12819243183)) (lf 6241755211) (lf 123709890961617)) (node (node (lf 10404368998033204142098) (lf 3473719) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 31339772813337) (lf 16912449560) (lf 31339772813337) (lf 31339772813337)) (lf 5839151171) (lf 61030211084363)) (node (node (lf 1335331) (lf 3178845) (lf 1335331) (lf 1335331)) (node (lf 1135011022429913244) (lf 136352864600136) (lf 1135011022429913244) (lf 1135011022429913244)) (lf 119311441764553) (lf 132507192090831))) (node (node (node (lf 630801) (lf 17114587327) (lf 630801) (lf 630801)) (node (lf 58827026571307) (lf 12482723845) (lf 58827026571307) (lf 58827026571307)) (lf 56630687899719) (lf 52232909938767)) (node (node (lf 46732801187861) (lf 3490073) (lf 46732801187861) (lf 46732801187861)) (node (lf 91882494582086001678942224) (lf 196625) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 15906611405) (lf 6913024035)) (node (node (lf 6241361941) (lf 3547567) (lf 6241361941) (lf 6241361941)) (node (lf 66524279021593) (lf 139649252048936) (lf 66524279021593) (lf 66524279021593)) (lf 12544200349672429617172) (lf 62129722712109)) (node (node (lf 29140078370853) (lf 3375461) (lf 29140078370853) (lf 29140078370853)) (node (lf 69823216705567) (lf 14362132566) (lf 69823216705567) (lf 69823216705567)) (lf 51133398278219) (lf 13577312605488510795824))) (node (node (node (lf 647175) (lf 3162371) (lf 647175) (lf 647175)) (node (lf 3288703019) (lf 15704342533) (lf 3288703019) (lf 3288703019)) (lf 48933703852101) (lf 140202833862863)) (node (node (lf 47832447000599) (lf 3195173) (lf 47832447000599) (lf 47832447000599)) (node (lf 92484965266054652776169490) (lf 14630469649) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 16040730831) (lf 15369535652)) (node (node (lf 2214846487) (lf 3162443) (lf 2214846487) (lf 2214846487)) (node (lf 11584834534455804051498) (lf 109963377180726) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 12617996332616565440534) (lf 132507057873101)) (node (node (lf 125906229469349) (lf 3309935) (lf 125906229469349) (lf 125906229469349)) (node (lf 4228259873) (lf 128657893703776) (lf 4228259873) (lf 4228259873)) (lf 53332555817037) (lf 2039929))))) (node (node (node (node (node (lf 155655) (lf 17181909176) (lf 155655) (lf 155655)) (node (lf 1368103) (lf 3391859) (lf 1368103) (lf 1368103)) (node (lf 1441185969377509408) (lf 15301656676) (lf 1441185969377509408) (lf 1441185969377509408)) (lf 51133398294557)) (node (node (lf 1302673) (lf 3252619) (lf 1302673) (lf 1302673)) (node (lf 4094042157) (lf 16644087928) (lf 4094042157) (lf 4094042157)) (lf 110514274869385) (lf 140202699612367)) (node (node (lf 84023517546408279781031942) (lf 3227943) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11363464596172608782372) (lf 15302008932) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 16040714439) (lf 7449927751)) (node (node (lf 6375596059) (lf 3178833) (lf 6375596059) (lf 6375596059)) (node (lf 12819341499) (lf 125356540198966) (lf 12819341499) (lf 12819341499)) (lf 122060287959190) (lf 139104396091621))) (node (node (node (lf 873787397950718084) (lf 2072701) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 819750800901554310) (lf 3416479) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 46734143692867) (lf 138554572243056) (lf 46734143692867) (lf 46734143692867)) (lf 139103053766869)) (node (node (lf 1319057) (lf 3244301) (lf 1319057) (lf 1319057)) (node (lf 3288719399) (lf 12214919222) (lf 3288719399) (lf 3288719399)) (lf 12175256455500821782594) (lf 12986944728738600517664)) (node (node (lf 84626873552489231146975240) (lf 3162419) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 11437260579666835947542) (lf 12482723864) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 132506252353741) (lf 7584129097)) (node (node (lf 2214846489) (lf 3473751) (lf 2214846489) (lf 2214846489)) (node (lf 8389107741) (lf 136351925076026) (lf 8389107741) (lf 8389107741)) (lf 66526963769429) (lf 69826572574799))) (node (node (node (lf 1237127) (lf 69826438225983) (lf 1237127) (lf 1237127)) (node (lf 97318121808009) (lf 1187845) (lf 97318121808009) (lf 97318121808009)) (lf 125908377215173) (lf 9298167940976408625308)) (node (node (lf 10403111059) (lf 3293461) (lf 10403111059) (lf 10403111059)) (node (lf 12819226791) (lf 1106022) (lf 12819226791) (lf 12819226791)) (lf 6241755205) (lf 8302034753247350751392)) (node (node (lf 837756402579759250) (lf 3440955) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 31339772715033) (lf 109962437656616) (lf 31339772715033) (lf 31339772715033)) (lf 1744981) (lf 61030076801067)) (node (node (lf 3422871587) (lf 3277151) (lf 3422871587) (lf 3422871587)) (node (lf 4228341791) (lf 123159530176596) (lf 4228341791) (lf 4228341791)) (lf 123709622493385) (lf 1144046262788374702))) (node (node (node (lf 1286289) (lf 141304358969585) (lf 1286289) (lf 1286289)) (node (lf 10994520702001000833058) (lf 14228168788) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 98531217785703672605851654) (lf 69825364418639)) (node (node (lf 117108525670547) (lf 3277083) (lf 117108525670547) (lf 117108525670547)) (node (lf 1080961229026328720) (lf 12080783412) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 6376005711) (lf 7315693667)) (node (node (lf 12684861595) (lf 3178821) (lf 12684861595) (lf 12684861595)) (node (lf 101717040857256) (lf 117659824472116) (lf 101717040857256) (lf 101717040857256)) (lf 120960776315076) (lf 68726792478765)) (node (node (lf 88255274378863047984037892) (lf 3457383) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 140200551866551) (lf 139652339056726) (lf 140200551866551) (lf 140200551866551)) (lf 52232909840411) (lf 132507057660081)))) (node (node (node (node (lf 548883) (lf 140754200232120) (lf 548883) (lf 548883)) (node (lf 56628540153895) (lf 3252619) (lf 56628540153895) (lf 56628540153895)) (node (lf 5033730115) (lf 138553766936676) (lf 5033730115) (lf 5033730115)) (lf 68725987057749)) (node (node (lf 1433735) (lf 3350935) (lf 1433735) (lf 1433735)) (node (lf 7315365933) (lf 17046741118) (lf 7315365933) (lf 7315365933)) (lf 972891882211819716) (lf 8265145767599913156766)) (node (node (lf 118209782210711) (lf 3424553) (lf 118209782210711) (lf 118209782210711)) (node (lf 11363464596172608667668) (lf 15704662122) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 53331750412365) (lf 13208364209366475784230)) (node (node (lf 86441664369572614550798358) (lf 3342673) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4094124077) (lf 136351656640566) (lf 4094124077) (lf 4094124077)) (lf 1777753) (lf 139104396091565))) (node (node (node (lf 303109) (lf 208915598639164) (lf 303109) (lf 303109)) (node (lf 3288670247) (lf 3539325) (lf 3288670247) (lf 3288670247)) (node (lf 55531042054213) (lf 139654889193596) (lf 55531042054213) (lf 55531042054213)) (lf 123709890928845)) (node (node (lf 1543675923) (lf 3162383) (lf 1543675923) (lf 1543675923)) (node (lf 4228243499) (lf 13422878792) (lf 4228243499) (lf 4228243499)) (lf 981897982156300482) (lf 123710025212121)) (node (node (lf 84628054252200188107194376) (lf 3424565) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 104465954168998) (lf 14630469656) (lf 104465954168998) (lf 104465954168998)) (lf 8855446076609906966672) (lf 6778593321)) (node (node (lf 53328528777241) (lf 3227993) (lf 53328528777241) (lf 53328528777241)) (node (lf 103916399665325) (lf 117661166649416) (lf 103916399665325) (lf 103916399665325)) (lf 66526426865689) (lf 61030076833839))) (node (node (node (lf 40134926082057) (lf 1720444884026638398) (lf 40134926082057) (lf 40134926082057)) (node (lf 828759099802173604) (lf 1089560) (lf 828759099802173604) (lf 828759099802173604)) (lf 8412670172895966150788) (lf 69825498701915)) (node (node (lf 29138736029715) (lf 3227927) (lf 29138736029715) (lf 29138736029715)) (node (lf 1450033) (lf 16107233392) (lf 1450033) (lf 1450033)) (lf 13758980293) (lf 9445746396616225063072)) (node (node (lf 1946378261) (lf 3350935) (lf 1946378261) (lf 1946378261)) (node (lf 8120639541) (lf 123156577386536) (lf 8120639541) (lf 8120639541)) (lf 51133264076869) (lf 13355938164155175485482)) (node (node (lf 11476967587) (lf 3408225) (lf 11476967587) (lf 11476967587)) (node (lf 8523341879) (lf 131955623329876) (lf 8523341879) (lf 8523341879)) (lf 1008925627905638600) (lf 1974385))) (node (node (node (lf 1679517) (lf 141304224751841) (lf 1679517) (lf 1679517)) (node (lf 102816082649251) (lf 14630821978) (lf 102816082649251) (lf 102816082649251)) (lf 118211393151171) (lf 123710025195735)) (node (node (lf 954848892909928580) (lf 3522847) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 3557187619) (lf 12483436602) (lf 3557187619) (lf 3557187619)) (lf 7449731147) (lf 7315693605)) (node (node (lf 14832378013) (lf 3342661) (lf 14832378013) (lf 14832378013)) (node (lf 1531963) (lf 12080431156) (lf 1531963) (lf 1531963)) (lf 990910679573102740) (lf 68727060930605)) (node (node (lf 99517145063587) (lf 3441003) (lf 99517145063587) (lf 99517145063587)) (node (lf 1144019321196298414) (lf 128657491050586) (lf 1144019321196298414) (lf 1144019321196298414)) (lf 12765570287955624935450) (lf 9445818464107209818288)))) (node (node (node (node (lf 1335429) (lf 2072763) (lf 1335429) (lf 1335429)) (node (lf 88859811084653856798556166) (lf 3449251) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6644359235) (lf 16643981414) (lf 6644359235) (lf 6644359235)) (lf 68725718556749)) (node (node (lf 1695919) (lf 3514795) (lf 1695919) (lf 1695919)) (node (lf 12685025453) (lf 1187975) (lf 12685025453) (lf 12685025453)) (lf 972891882211819656) (lf 1843297)) (node (node (lf 31337759301653) (lf 3244331) (lf 31337759301653) (lf 31337759301653)) (node (lf 103366442524836) (lf 16644186232) (lf 103366442524836) (lf 103366442524836)) (lf 62128917192781) (lf 6913040425)) (node (node (lf 10671579287) (lf 3391829) (lf 10671579287) (lf 10671579287)) (node (lf 33539064504349) (lf 116560715481146) (lf 33539064504349) (lf 33539064504349)) (lf 48934106603545) (lf 9298226494919463764140))) (node (node (node (lf 1351813) (lf 17249050861) (lf 1351813) (lf 1351813)) (node (lf 2751766537) (lf 3441023) (lf 2751766537) (lf 2751766537)) (lf 97926681115943859833552900) (lf 139103322218653)) (node (node (lf 1812127763) (lf 3293455) (lf 1812127763) (lf 1812127763)) (node (lf 7449600047) (lf 14362402902) (lf 7449600047) (lf 7449600047)) (lf 1679437) (lf 141302345490649)) (node (node (lf 50031738740763) (lf 3359031) (lf 50031738740763) (lf 50031738740763)) (node (lf 104465886920854) (lf 15704342552) (lf 104465886920854) (lf 104465886920854)) (lf 5704933443) (lf 8120770601)) (node (node (lf 123705863954589) (lf 3440987) (lf 123705863954589) (lf 123705863954589)) (node (lf 139100905971869) (lf 13422608456) (lf 139100905971869) (lf 139100905971869)) (lf 66526426767385) (lf 69826438291503))) (node (node (node (lf 900799099506311300) (lf 17249067199) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 828759099802157192) (lf 12080685108) (lf 828759099802157192) (lf 828759099802157192)) (lf 56629748359235) (lf 53332690001951)) (node (node (lf 29139004497941) (lf 3408153) (lf 29139004497941) (lf 29139004497941)) (node (lf 62125695672361) (lf 16912539772) (lf 62125695672361) (lf 62125695672361)) (lf 15906513101) (lf 6778806307)) (node (node (lf 4093911069) (lf 3473729) (lf 4093911069) (lf 4093911069)) (node (lf 3825541145) (lf 131952670539816) (lf 3825541145) (lf 3825541145)) (lf 12544200349672429731860) (lf 62129722712165)) (node (node (lf 29139809902627) (lf 3539297) (lf 29139809902627) (lf 29139809902627)) (node (lf 34638576148511) (lf 119861129461846) (lf 34638576148511) (lf 34638576148511)) (lf 52233044189267) (lf 7584194641))) (node (node (node (lf 385041) (lf 1157564759124410592) (lf 385041) (lf 385041)) (node (lf 1053944578930204834) (lf 15301910628) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 44535120453701) (lf 123710025162959)) (node (node (lf 47830433718291) (lf 3277089) (lf 47830433718291) (lf 47830433718291)) (node (lf 3691405331) (lf 14228267092) (lf 3691405331) (lf 3691405331)) (lf 14027448523) (lf 130307497435301)) (node (node (lf 8117414157133615939732) (lf 3424585) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 34638576115739) (lf 138550545711156) (lf 34638576115739) (lf 34638576115739)) (lf 12617996333166656897046) (lf 110016824881924623227781164)) (node (node (lf 125906229436579) (lf 3309933) (lf 125906229436579) (lf 125906229436579)) (node (lf 4228358193) (lf 139652607492186) (lf 4228358193) (lf 4228358193)) (lf 999920078253801626) (lf 811059)))) (node (node (node (node (lf 1597575) (lf 1925339) (lf 1597575) (lf 1597575)) (node (lf 100617059377319) (lf 3187075) (lf 100617059377319) (lf 100617059377319)) (node (lf 13624713411) (lf 136355146301546) (lf 13624713411) (lf 13624713411)) (lf 123709890977997)) (node (node (lf 270353) (lf 3211529) (lf 270353) (lf 270353)) (node (lf 15906349229) (lf 11275395112) (lf 15906349229) (lf 15906349229)) (lf 58829979623499) (lf 53332690018337)) (node (node (lf 48930482233367) (lf 3178801) (lf 48930482233367) (lf 48930482233367)) (node (lf 846777897163456660) (lf 17046839422) (lf 846777897163456660) (lf 846777897163456660)) (lf 132505178595529) (lf 8121016393)) (node (node (lf 14966841503) (lf 3539285) (lf 14966841503) (lf 14966841503)) (node (lf 4094074925) (lf 125356808634426) (lf 4094074925) (lf 4094074925)) (lf 66526426882121) (lf 62129856929839))) (node (node (node (lf 188423) (lf 141304224653533) (lf 188423) (lf 188423)) (node (lf 101716168335525) (lf 57349) (lf 101716168335525) (lf 101716168335525)) (lf 117111747289283) (lf 8265136760400524181660)) (node (node (lf 5570256915) (lf 3178773) (lf 5570256915) (lf 5570256915)) (node (lf 16040468655) (lf 15033491552) (lf 16040468655) (lf 16040468655)) (lf 7315497035) (lf 141302345474265)) (node (node (lf 10404369013426366930962) (lf 3506487) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 66524279136309) (lf 17046683672) (lf 66524279136309) (lf 66524279136309)) (lf 5839151123) (lf 61030211084331)) (node (node (lf 2617548835) (lf 3195229) (lf 2617548835) (lf 2617548835)) (node (lf 1135011022429847708) (lf 138551887888456) (lf 1135011022429847708) (lf 1135011022429847708)) (lf 136903762043093) (lf 132507192090799))) (node (node (node (lf 368669) (lf 1153061708313116862) (lf 368669) (lf 368669)) (node (lf 58827831877675) (lf 12483338298) (lf 58827831877675) (lf 58827831877675)) (lf 47834057990211) (lf 69825364451415)) (node (node (lf 83417800140907063963435012) (lf 3522841) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 132503030849709) (lf 1187864) (lf 132503030849709) (lf 132503030849709)) (lf 8707854109071898132676) (lf 7181459523)) (node (node (lf 6241624093) (lf 3391811) (lf 6241624093) (lf 6241624093)) (node (lf 101717107974313) (lf 100067638165556) (lf 101717107974313) (lf 101717107974313)) (lf 121510599237829) (lf 68726792478821)) (node (node (lf 55528357437477) (lf 3424613) (lf 55528357437477) (lf 55528357437477)) (node (lf 69823216672815) (lf 128657222615126) (lf 69823216672815) (lf 69823216672815)) (lf 51133398278171) (lf 141303419363565))) (node (node (node (lf 385055) (lf 3187075) (lf 385055) (lf 385055)) (node (lf 3020251173) (lf 15704563818) (lf 3020251173) (lf 3020251173)) (lf 5436416069) (lf 140202833862815)) (node (node (lf 47832446984211) (lf 3227941) (lf 47832446984211) (lf 47832446984211)) (node (lf 1482805) (lf 14630920282) (lf 1482805) (lf 1482805)) (lf 13893198023) (lf 129757741613220)) (node (node (lf 4228128799) (lf 3195211) (lf 4228128799) (lf 4228128799)) (node (lf 11584834534455804051482) (lf 116560447045686) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 122610110881943) (lf 132507057873069)) (node (node (lf 125906229502117) (lf 3342703) (lf 125906229502117) (lf 125906229502117)) (node (lf 4094042145) (lf 131956428636256) (lf 4094042145) (lf 4094042145)) (lf 68725987057755) (lf 8120901689))))) (node (node (node (node (node (lf 286727) (lf 140754200232120) (lf 286727) (lf 286727)) (node (lf 56627600613411) (lf 3424627) (lf 56627600613411) (lf 56627600613411)) (node (lf 1441184869865881632) (lf 128658162139236) (lf 1441184869865881632) (lf 1441184869865881632)) (lf 68725718605901)) (node (node (lf 1433745) (lf 3260675) (lf 1433745) (lf 1433745)) (node (lf 7315267629) (lf 16912449541) (lf 7315267629) (lf 7315267629)) (lf 119311039013061) (lf 140202699612319)) (node (node (lf 100615985488019) (lf 3309863) (lf 100615985488019) (lf 100615985488019)) (node (lf 11363464596172608782356) (lf 835601) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 16040845519) (lf 7449927719)) (node (node (lf 4228112407) (lf 3211601) (lf 4228112407) (lf 4228112407)) (node (lf 855787295844155546) (lf 12214648886) (lf 855787295844155546) (lf 855787295844155546)) (lf 118761685827734) (lf 132507057823949))) (node (node (node (lf 1089541) (lf 68726792364093) (lf 1089541) (lf 1089541)) (node (lf 1384489) (lf 3441021) (lf 1384489) (lf 1384489)) (node (lf 46734412128323) (lf 139654083887216) (lf 46734412128323) (lf 46734412128323)) (lf 121510733455517)) (node (node (lf 1450129) (lf 3260685) (lf 1450129) (lf 1450129)) (node (lf 4228259887) (lf 12482723847) (lf 4228259887) (lf 4228259887)) (lf 12175328513094859710530) (lf 12986944728738600452128)) (node (node (lf 84628054252200188107210772) (lf 3277107) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 11437233557518980268054) (lf 13422362648) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 132506252353737) (lf 7584129065)) (node (node (lf 53328528793625) (lf 3490135) (lf 53328528793625) (lf 53328528793625)) (node (lf 68723570810925) (lf 138550948364346) (lf 68723570810925) (lf 68723570810925)) (lf 53332287332377) (lf 69826572574767))) (node (node (node (lf 1368199) (lf 210015244632158) (lf 1368199) (lf 1368199)) (node (lf 101716168319113) (lf 1089553) (lf 101716168319113) (lf 101716168319113)) (lf 125908377247941) (lf 1826911)) (node (node (lf 84672462880915) (lf 3326229) (lf 84672462880915) (lf 84672462880915)) (node (lf 16040452263) (lf 15704342535) (lf 16040452263) (lf 16040452263)) (lf 7315497029) (lf 9445746397716005191840)) (node (node (lf 981871590655615122) (lf 3506491) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 66524279136281) (lf 116559507521576) (lf 66524279136281) (lf 66524279136281)) (lf 51133264076883) (lf 13355938164705535475786)) (node (node (lf 3422904355) (lf 3318163) (lf 3422904355) (lf 3422904355)) (node (lf 8523341883) (lf 125358553464916) (lf 8523341883) (lf 8523341883)) (lf 136904298930389) (lf 1080995317913600174))) (node (node (node (lf 1417361) (lf 141304358969569) (lf 1417361) (lf 1417361)) (node (lf 10994736874783114616866) (lf 14362001413) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 98531217821735768159698950) (lf 69825364418591)) (node (node (lf 117110136283283) (lf 3490077) (lf 117110136283283) (lf 117110136283283)) (node (lf 1080961228892078224) (lf 12214255633) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 7449747535) (lf 59930162520133)) (node (node (lf 14832345243) (lf 3195205) (lf 14832345243) (lf 14832345243)) (node (lf 136351858475188) (lf 119858847760436) (lf 136351858475188) (lf 136351858475188)) (lf 120960776315028) (lf 68727060930661)) (node (node (lf 88255274414894044026257412) (lf 3228009) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 140200551833775) (lf 123159932829786) (lf 140200551833775) (lf 140200551833775)) (lf 50033349713947) (lf 1153054011731837136)))) (node (node (node (node (lf 548899) (lf 2089213) (lf 548899) (lf 548899)) (node (lf 56628540137507) (lf 3375481) (lf 56628540137507) (lf 56628540137507)) (node (lf 5570601027) (lf 139653278580836) (lf 5570601027) (lf 5570601027)) (lf 53332555767837)) (node (node (lf 1695879) (lf 3416479) (lf 1695879) (lf 1695879)) (node (lf 90673421238059478307651620) (lf 139271) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 7969930299079227113608) (lf 9371954918371161129118)) (node (node (lf 819742003734659206) (lf 3457321) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 103916265447573) (lf 16107044881) (lf 103916265447573) (lf 103916265447573)) (lf 53331750412361) (lf 7584145509)) (node (node (lf 10805829787) (lf 3162451) (lf 10805829787) (lf 10805829787)) (node (lf 4094124061) (lf 138550679928886) (lf 4094124061) (lf 4094124061)) (lf 53332287348821) (lf 139104127590605))) (node (node (node (lf 565253) (lf 1711436585126035516) (lf 565253) (lf 565253)) (node (lf 3825541159) (lf 3359103) (lf 3825541159) (lf 3825541159)) (lf 55531042086981) (lf 139103322218709)) (node (node (lf 1812111379) (lf 3211535) (lf 1812111379) (lf 1812111379)) (node (lf 7449468971) (lf 14227767303) (lf 7449468971) (lf 7449468971)) (lf 1053955576194228418) (lf 123710025212113)) (node (node (lf 1269787) (lf 3473717) (lf 1269787) (lf 1269787)) (node (lf 104465954168982) (lf 15033171992) (lf 104465954168982) (lf 104465954168982)) (lf 8855446076609772716176) (lf 8121098313)) (node (node (lf 6509830173) (lf 3277145) (lf 6509830173) (lf 6509830173)) (node (lf 103916399665309) (lf 119860189937736) (lf 103916399665309) (lf 103916399665309)) (lf 66526963769417) (lf 69826438324303))) (node (node (node (lf 79791760533807327459983364) (lf 1720444884026638398) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 792726454291169416) (lf 11274616837) (lf 792726454291169416) (lf 792726454291169416)) (lf 8412670172896167501956) (lf 53332690034719)) (node (node (lf 46730922074131) (lf 3277079) (lf 46730922074131) (lf 46730922074131)) (node (lf 3288719401) (lf 16643981319) (lf 3288719401) (lf 3288719401)) (lf 15906480331) (lf 6913040483)) (node (node (lf 4093878299) (lf 3375425) (lf 4093878299) (lf 4093878299)) (node (lf 31339638497305) (lf 125355600674856) (lf 31339638497305) (lf 31339638497305)) (lf 51133264076821) (lf 15906726091)) (node (node (lf 11476983971) (lf 3440993) (lf 11476983971) (lf 11476983971)) (node (lf 8523341871) (lf 136353669906516) (lf 8523341871) (lf 8523341871)) (lf 1117012018962530504) (lf 62129856946257))) (node (node (node (lf 1679533) (lf 141304224686305) (lf 1679533) (lf 1679533)) (node (lf 129204361715875) (lf 15033171973) (lf 129204361715875) (lf 129204361715875)) (lf 927851487757353094) (lf 123710025195727)) (node (node (lf 1237015) (lf 3178785) (lf 1237015) (lf 1237015)) (node (lf 3557187603) (lf 13422362641) (lf 3557187603) (lf 3557187603)) (lf 6375989319) (lf 6778560549)) (node (node (lf 12684861589) (lf 3162439) (lf 12684861589) (lf 12684861589)) (node (lf 34638710399003) (lf 128654940913716) (lf 34638710399003) (lf 34638710399003)) (lf 1761367) (lf 68726792429645)) (node (node (lf 125905424130211) (lf 3457387) (lf 125905424130211) (lf 125905424130211)) (node (lf 1144019321196298398) (lf 131956025983066) (lf 1144019321196298398) (lf 1144019321196298398)) (lf 12765561280206010400794) (lf 1153054011731607728)))) (node (node (node (node (lf 1597573) (lf 2089195) (lf 1597573) (lf 1597573)) (node (lf 88859811120685952352403462) (lf 3473785) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6644392003) (lf 16912449638) (lf 6644392003) (lf 6644392003)) (lf 68725718556701)) (node (node (lf 927837191354318982) (lf 3547567) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 15906250925) (lf 196615) (lf 15906250925) (lf 15906250925)) (lf 972891882211803272) (lf 53332690051161)) (node (node (lf 48929945346069) (lf 3260715) (lf 48929945346069) (lf 48929945346069)) (node (lf 103366442524820) (lf 16912449553) (lf 103366442524820) (lf 103366442524820)) (lf 62128917192777) (lf 8121098343)) (node (node (lf 14966579355) (lf 3424597) (lf 14966579355) (lf 14966579355)) (node (lf 68723570860085) (lf 117660227125306) (lf 68723570860085) (lf 68723570860085)) (lf 53332287348809) (lf 1957999))) (node (node (node (lf 1613957) (lf 17249050845) (lf 1613957) (lf 1613957)) (node (lf 3288670217) (lf 3473791) (lf 3288670217) (lf 3288670217)) (lf 97926681115943860034904068) (lf 139103053717709)) (node (node (lf 3422740499) (lf 3326223) (lf 3422740499) (lf 3422740499)) (node (lf 11879702699) (lf 14630469639) (lf 11879702699) (lf 11879702699)) (lf 5436448843) (lf 141302345490641)) (node (node (lf 50031738707987) (lf 3408183) (lf 50031738707987) (lf 50031738707987)) (node (lf 1515577) (lf 16107044888) (lf 1515577) (lf 1515577)) (lf 5704933395) (lf 13282196226605524254760)) (node (node (lf 88521290514576) (lf 3490139) (lf 88521290514576) (lf 88521290514576)) (node (lf 851282596235411612) (lf 128656283091016) (lf 851282596235411612) (lf 851282596235411612)) (lf 103971162662587912732344344) (lf 110620845065368920025317422))) (node (node (node (lf 237585) (lf 141304358887647) (lf 237585) (lf 237585)) (node (lf 1400875) (lf 12214255621) (lf 1400875) (lf 1400875)) (lf 47834058006599) (lf 69825498701903)) (node (node (lf 46731190542357) (lf 3424537) (lf 46731190542357) (lf 46731190542357)) (node (lf 7583703085) (lf 17046683655) (lf 7583703085) (lf 7583703085)) (lf 14832738501) (lf 7181492323)) (node (node (lf 6241394717) (lf 3506497) (lf 6241394717) (lf 6241394717)) (node (lf 8120639529) (lf 136350717116456) (lf 8120639529) (lf 8120639529)) (lf 12544182333624451366932) (lf 68727060930667)) (node (node (lf 29140078338083) (lf 3309923) (lf 29140078338083) (lf 29140078338083)) (node (lf 69823216705591) (lf 123159664394326) (lf 69823216705591) (lf 69823216705591)) (lf 52233044189259) (lf 7584194609))) (node (node (node (lf 647185) (lf 1157564759124345056) (lf 647185) (lf 647185)) (node (lf 1053944579064422562) (lf 835589) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 4899528773) (lf 140202833862871)) (node (node (lf 30238650343447) (lf 3293473) (lf 30238650343447) (lf 30238650343447)) (node (lf 3959840803) (lf 14362001425) (lf 3959840803) (lf 3959840803)) (lf 14027448519) (lf 15839568068)) (node (node (lf 1302559) (lf 3457353) (lf 1302559) (lf 1302559)) (node (lf 34638576050203) (lf 139650057355316) (lf 34638576050203) (lf 34638576050203)) (lf 12617969311018801217558) (lf 132507057873125)) (node (node (lf 99517413531813) (lf 3342701) (lf 99517413531813) (lf 99517413531813)) (node (lf 4228358177) (lf 125359358771296) (lf 4228358177) (lf 4228358177)) (lf 1810525) (lf 679987)))) (node (node (node (node (lf 1335443) (lf 1925307) (lf 1335443) (lf 1335443)) (node (lf 100617059360931) (lf 3219847) (lf 100617059360931) (lf 100617059360931)) (node (lf 13624729795) (lf 138554169589866) (lf 13624729795) (lf 13624729795)) (lf 139103322218715)) (node (node (lf 401425) (lf 3326217) (lf 401425) (lf 401425)) (node (lf 8707709976289488486564) (lf 12080021511) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 58829174300739) (lf 53332555800609)) (node (node (lf 48932092846103) (lf 3211569) (lf 48932092846103) (lf 48932092846103)) (node (lf 1499191) (lf 11274616856) (lf 1499191) (lf 1499191)) (lf 132506252353743) (lf 8121016361)) (node (node (lf 8191210140627843104918) (lf 3359063) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4094074909) (lf 12483084346) (lf 4094074909) (lf 4094074909)) (lf 48934106505241) (lf 69826572574823))) (node (node (node (lf 319495) (lf 141304224653501) (lf 319495) (lf 319495)) (node (lf 92919941079177) (lf 1105925) (lf 92919941079177) (lf 92919941079177)) (lf 125908377182403) (lf 9298167940976811344028)) (node (node (lf 82814444134824463330082835) (lf 3195157) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11745452199) (lf 15301640199) (lf 11745452199) (lf 11745452199)) (lf 5436448837) (lf 141302345474257)) (node (node (lf 87421711769747) (lf 3522871) (lf 87421711769747) (lf 87421711769747)) (node (lf 3825655849) (lf 98967321215016) (lf 3825655849) (lf 3825655849)) (lf 6107586627) (lf 59930565173323)) (node (node (lf 2885984291) (lf 3277149) (lf 2885984291) (lf 2885984291)) (node (lf 1564735) (lf 139651399532616) (lf 1564735) (lf 1564735)) (lf 123709622509769) (lf 140203907735759))) (node (node (node (lf 630813) (lf 141304359002361) (lf 630813) (lf 630813)) (node (lf 32438747488291) (lf 13422362629) (lf 32438747488291) (lf 32438747488291)) (lf 56630151012419) (lf 52232909938719)) (node (node (lf 83418980732527781374738436) (lf 3162395) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 132503030849705) (lf 11274616849) (lf 132503030849705) (lf 132503030849705)) (lf 1695823) (lf 7181459491)) (node (node (lf 85837127663781805736280084) (lf 3457347) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 136901614297269) (lf 102266661453876) (lf 136901614297269) (lf 136901614297269)) (lf 121510599237781) (lf 59930565189709)) (node (node (lf 55528894308389) (lf 3359079) (lf 55528894308389) (lf 55528894308389)) (node (lf 69823216672799) (lf 131955757547606) (lf 69823216672799) (lf 69823216672799)) (lf 51133398212635) (lf 132507192107217))) (node (node (node (lf 647199) (lf 3195139) (lf 647199) (lf 647199)) (node (lf 4094009387) (lf 16107044869) (lf 4094009387) (lf 4094009387)) (lf 5436416009) (lf 122610245099727)) (node (node (lf 47832447049751) (lf 3309861) (lf 47832447049751) (lf 47832447049751)) (node (lf 33538661834773) (lf 15033171985) (lf 33538661834773) (lf 33538661834773)) (lf 14966972619) (lf 129757741613220)) (node (node (lf 6375612447) (lf 3244363) (lf 6375612447) (lf 6375612447)) (node (lf 11584834534455803985946) (lf 117659958689846) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 119311441649815) (lf 139104127639781)) (node (node (lf 6641602578041397330052) (lf 3457393) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1441185969646010416) (lf 136354475212896) (lf 1441185969646010416) (lf 1441185969646010416)) (lf 53332555816989) (lf 206716306915384))))))
set_option maxRecDepth 524288 in
private def p2466244 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x16344044d0b9abe299c08f811d0b1a03bc016802b1a960f34545886710c629dc5378a870b4e298c64f868114d617f46858a4f19a6294c1d0830d1b6f36ac4164d4b8b1a00b40158d4b1516218c53b8a871a16293c6698d6794a60e842008d890619352e6b38a5305d2352c537886d10e22a1c6998a7e9a9700b401585a714c6327c3238d4a9acf29dc51f8a45004e36c40298a4f108616341068d671b6629bc43b85b10b4e297c53188090e2a29cc2228569092e0c446dac7e10dfd36ce6868871145e29fc44c82d9129e10126d8c58d19a536be3c28dad888a1bda6bfc78b1afd36ae622892c998f331c52d4d8f8c1a363c69b4da9988a265a6d3c337100936962e38da39a6e298a6d0c6531095367e07d8a5701de00b4015858d0b42166c2b8811f150629bc401886d10e2367c5438a7f077e349c52983a1065e0c341b0892b149e223c16c8951080d367e436887110ce2a1c53f8a8b109628bc44c894f1ab3100420283a105b235645294d9d908e366e66689ca9b3300b40158029025a0c346cbcd8311a9365616280969b27156c28b89970d56364644889ce9b1f266c4168895145531b66368a2e9b1b25442004d8b86be201a6c4cd8312a1361e46d889514321ffa6c2c6570d52139e27388469b0728944954d6f8bfa35ba6c0ccab14d619b42c24d7f8f1a01c26beca191af7274c46d4d798b7a334a6bbc46f083615926bac7110e3e29cc61f8a4e9ae7111437d4d719a1a29da6b7c82114d535b63d4870c9acf218c436886b151629bc53f85b10b4e297c5318ca9193e11443238a7710961e7c51a88911272278c19187f50e19356e2c687fb0b5a16d46ab8d5b10ea298c6b38a5e9ad711042b24d69926a28c44a74d678b0a1ac453b8565088a1c445394d659122284a6b1c91d11bf287446f48598b1a21642c24d5b8b1a16b42d985b514c629bc6ad8a5e9ac3284c50a89528907163452285ad0b6616d45318a6f14be18bc2b285671952161424186790d9a05a40db4d5f8b1a200a6aec899145e33ec4254d5b90de18bc53f8565088a1c8c5394d5999a6293a6abc5ad0b66298c67c8a6e90c7218c42f8a6f0b662a0a6aac84b09e621226a9c81314d535463268d4f810604ec45788e1943e23826a6c5c9101134760fd8d1d14ed352e1848d499a8224a26a3cccf109535162b984f1108d350e507865d1a832264517884a9a7f0d8469ec239149d34ee1b0832e9a730c4c37e4d33805a00ac1d0830d125224ac699892c9a6b219c545887114fe34d469b8a630b8e202269bc02f005634a269ac993132a265c699c899111e22445178951144e21241ff87d1105534c64368d2f86be2012696c1fb0df134ae22380709a5314c42ab4d2786be0cba692c3911059348e3fc89291462280a68dcd1b14ed10f621e85649a431e440384d1f8c1a156a68ec70f14e5346e38b8a7e9a33284468bca25144534562fe888f144620b2689c5bd101134462de88069a1f0d7c4044cab805e00ac6554d0d90e221243cf8a7e9a171c6c3908a7f14be34264328d078b86200a682cc5b1251340e2e08d0190ce200a67fc64d109533f60d88a6f109616e467dc6470b0933e62dc86770b0933de38f8a4e99df290c51e87ff141e2264517884b109213cc6774ce1805e00ac5078a111132223c51789950aae298c2dc85850c8e19dc6704cf5926a2264679ca0f0ffd33c64578cef8f6a020a499c8971265339e673899499db1e143f84ceb861233a64958ce7911e339650887fe99c7333c3ff4ce190962a2a66fc35d0661337644a899a99b70c2466cc99b19af274c4984cd5944a2652669c363101133464248ccf941e33365188a2e999707ec18a49df93be283a664c5fd1059331e40a8a86998b171c4014217877e0cd2001ca43000628f404182171162330e506890499830e2c1bd4cbf86f6250644c8940997b0cd45228a3f07c60f8404b4cbb85d632e6016802b061132de2288ca8996b111424b4cb38b92200a658c9a3142a28d24b8ca0d12e132be36b87f8995b14e432d84630ae532ae2998556995316ec2c34c8b991624aa653c35f0661329643888029947239448bc9f9122d328617583970609277e51889de993f16f42c24c9d85d228bc51a8899112224a44a78939060e10040898324993725ec50e896499331bec37c84d90f1201c264bc6fb0df213642244c958da21d743a34c938da21d74629874719232884647ca3113d132363878bfc991728945084c8981fe03f46264c87965e321606c8b6893cb28044f24c8381921552640c55318ff108c37b4c7d860e31ee06c8b2e98f303241844c7198e22ff2627cc4f17f131de07d832498eb08341914c7398da267a638cbf70e1e2fe2637c88f12560c1a636c899132531ae494830698bf00440f08c5e8c5318a40384c69915e319e03188819102228a632c79917f1318e43d801098c3004462fc06310f628744504c5d941e316e518893498b322b450e898498af0f5c4244c558ece314e1d0882a98a310b45d84c4f8e222fda626c20f0422312e008808310fe287c4574c49915e020a623c829188b22445134c4397fa1c5c5fc4c4186861ffa61fc445187b07ec37d4c3b96da1c5c5b84c3997921c5c5e64c3781d201c456e834115d130d62cc859d176130ce6178c31981630543878c22985f30bc6028717181130be38887231825) (ReplayFast.packedGroup 6 0x361c09681a10362224a4edc00315060d64241802b005222145458d87025a06c453788691a3522160018a8306b2294c4ed8a57090603bc0158029000228f43ff8a19112a236c096817b020a233444288b1198e29da273c4e509cd331e67783bf14870cbc1ae8cf6912729bc3ff8cf914c619dc017802b0052284450b888f112626544bb8cfd198d276e4ed80031506120c07780f7148534763c58070938728744e14a43868e299c017802b00521ffc5088a171432223c4498895132a25dc46d812d034206c45378a43151619dc67c8cc714c633f62df855b14be17dc2c586c908a2142c2404a43805200ac1a387ff1432225446d812d036229bc508888f132a283c44c8a2f126a299c1e68ce119fa1fdc5318cab14853436017802b1a3d276e00180f7090603bc541834714ce00bc01580290ffe283c5088a191132223c44a8935145e265446d812d036229bc4ed85b90b7e298c52f855719561fdc5218a8b10d21cbc53f4a43948628f41e6884910960c8c2798669056622de4e4888d8106223445b49db805200ac54183470ffe286444a88db025a06c45378a11111e26545078899145e299c6638a8b079a276a663ccf91b02298a4edc1b114de360467e8a629123213c20287d30d51000e07789db01f6295c00183370906046c4488804921f0e5c1be489191220d2c529490b8a2e1aa2448ccbd1a4e0efc19b8355149e29dc4488a6f10ce171c5458a631a1a31b469b4891877e2244543886b10be29fc5458da10e3228bc52f88990b92264c6d14891877e291451f80271122296c1c88d8f14c6172402a8a5f121622645178da11516219438c8a7e9217253c20182cd0e2609540fd8a7291230efc1f28a8b0ca636845178899139635bc352400393b603ec52b80ef090603e40018803005a00ac44881b114de171c5318d2f14a634dc4cd88951262236618683a111b122466978a531b32224446cc38b198d0fee29c86490bd5000e52b802d0052000c537886d10e2219c5438a7f151623641fd8a531a4e329c1af8d0f077e08142e38a631a6a34dc1c483fd132a0c54447890b0472347452743fb805a00ac01483a1061a34cc49583bf07f6223c485832f066a0d841028d3c91b321b4543802b005204b446a888f132a22445298da51a1d22461d08d988007295c0018801036200a4015812d11ae22444a988d3113228bc19783bf08023684545885f07ca2a1c1c88a5a800706c400143f5877e0cba001c029005604b446c8893121e235c44889cf11a622645178a57005a343c5298d9907422a1c435885f14fe2a2c329884b0d52211c1df83cf07ea14443cf832f000634fa4edca67090603bc4ed811b1b4e0d041a58d5914ae294c1df8d269ab332f42e08a6f0b7a298c2e18a5f1aba2a2c19b834106960d5452b8a53149e329c6ac8a769abb00bc015885f10ca2a1c53f860d1b25356e4ca8a2513993566017802b0e3229fc4358a870c1a156c4c98995132e22644478891145e273451388490d5620b441487970a160e243a987eb04760c5265ec3371011276e5338483197a276a6a9c7f70aad32f62de8a630b8232f453749db93b6200a65ec02f005600a40d8812d11aa223c4ca855b0c1a17e46a98a8693b7299c24180ef13b632f42e085bd100229bc53183bf005e00ac01481b1025a235444789950ab61834543885f15160f341978a56997b299c24180ef005e00ac0148cbd1516219c42f8a6f150e06c409688d511ae223c4488995139e356464f8d1f14c5356632386810d4a17f45354cbd93b6061c1df8a6701de290c0008a3d079a0f3c52b81051a4e0cbc466833514a60d844428205149e22c465e49db94ce120c077802f005600a44ed85c10b7a170c5378a6314be06c409688d511ae23644478891112626544e789770ab61834543886b14fe145c35484810c8e11442c549db890600ac01489db1516219c42f886514de2a1c53f81b1025a235c44889531ab1276e533848301de276c5318d5b14de36044c98899145e35c26adc02b005206c40968d5d11a5276e533848301de28fc0158029193e161c323850313b6356c09681b114de1ac46bb4d67883611ba6adcd4111a5276e323802f005a00ac0148a77109628bc44c88d313b604b40d88a6f10da21c43588a8714fe15942228a730d9e1d9c3794483823a367c2414d578f0e01c242cc8470f2e1fba241c859150603bc5338d57151616cc53785b514be16b4531858d1ace356c2418a8701de355c54585b50b5a298c08f811d0b1a297c2c2864714ee212c5178899129e10041d08d7514a5359e53380ef148a28fc1df83cd14ae32a42c283350a0619e453b8097043a33da6adcd5b1505342e3bb87ea90b321646af4cbd9ace020a486c7b3108d218e50a890c90b3342c52b8a67023e0474077802d0056000451e8859077e061c693810514a6233444288b1197a2a2c433886314de2a1c2d383a114c60c3464f892d0d0222445358a27199132f61df8d2714a616345218a3d079e0f1c0418a5b09be32f4197820506c2293c6b3cd67113228bc67d88470f6629da6b3c02d005600a4484892904720fd41864859805a00ac6d98a8b10b2218c6938d67150d36ce6de8a4f14ee36e4529802d005636cc53785a714c6327c323884b145e2264494830d07422a1c435871b14fd36f62c68dbb86c220226dcc35f1a97)) (q (ReplayFast.packedGroup 6 0x214348861b0d2517ce2f986811d4e2c6458e86ad0c8e17dc7308b151d6a2c4444c85bb1d871cbc57848999d6a2c44391889916093b063cf88469d6b02a40538eb4913302a40538ec1113228bc42387970fde39e2760c0a9014e028c51088290ea61fc4588872f1d7f32d45784ebd87423ada75dc085152a03040874eb9945a24cc18245f38d02022404285f29d6f33bc4164eb58fe21fbc3a987971d6720a4758ccef108d3abe58085b315b917ce35885f30d1d3ab6352882d1d57345c4e64ea78d5a022404286250c5e1a3a340c6ad0cee3a9c588806500d21a043208eab162a1cbc57886771d4e1ab403280690d0219047558b150152028c2dd8497088a30ba755c85f1cc13aa617483049d4f019403486770d02190405480a710c23a9c3f84a138b66284a753c06500d219dc34086410f0a2c146fa806500d219dc340864110c21ab4730c5bd10051ab603480651cc21ab433b86810c791ab603480650d5a17cc31e4ea595c22b94751c1fb04a93a8605480a70fde20f43f54e9f8f961faa74ece9316293a6e3918b049d331e5c4234e978e362b8274ac70f16093a4e38b8b089d23170c4044e8f8b4e395a746c24f15ba074c745c0d906113a262d18e6f8a2e1a8a356c6ad0d6239bc4018b149d0f0f346708e8586463a0e51a8939942a24e2740ca1513c539fe51c8cdd0aa539f638f8ae099db33b45824e7b8b5a0364673cce70aa939e65888e758f3e2c22737cb1d15ea39bc323881515da0f1c4258e75145d39de06485589ceb22645078e7395ba39c62d683590ffd39be730806900ca191433686429cdb217c4024e6b934e274c49e4e69934228945024e6786be2b926b8cd7113293996298845b085a398e2b98c730aa53986044808500d201942f98643101e1a4a72fc35915b936463f887851bd1284e1ac81b10ffe1a946c88a129cbb0e244164895912a38ca72dc85f1005396607d81b10aea267e4cf889913961a9272bc1b10d49395606c8adc9ca7125c5784e51910a283a727c0c901b20c5c5724e4d8dee2c12725c0fb0ae939264c980fb1132267c2ba4e3b9c760c1a723c42d0aa539161df8d2715d1390e3cb87ea9c8314c42a94e3f8c921a8a71ec64910322bf271dc885125138e63cd88469c6f38945884e3586c62012719c5310aa938c63cc8b089c5f15cc2288490921706c44854e2d902a204c5768afd1c570f1c67f4e2990d61fc2713ca3b12b3100444bc89712b138963878b089c47194c4234e219b5220c270fc0fb15b938761788324988b31144ee4e1b86be0c5270cc0a701460d8412a4e178b86385657887131611384e29d887c9c2303ec707c3c10649383629a853718c124d649a8a3111a5382e3ae882a9c132a445228099019e035c6304e07901e1f2a702c2f10ff111e62bb8479025121fe50f887e98d331a40414e0388a215da700c2890506101a6ffc2e90649347e3d48d1e9bfb0d8c12a4dfb81aa0c1a694c0d91a5137e61c584009bef0d34175838b0609228645080629beb379c58a4df387420d346f8c82d1a321ffa623cc47142537be6ec8b149bdb14c46f5c0d90aa937a65828de78e222c226f2c3530ffd378e211849098c73764578487d90fa318a6f0c899133e377e5848ddd88b615ca6edc75d1051376638e8b089baf0e844164dd581b20c1a4fdc0830f6e22d44e389fa92f7097413185eb0bd204cc09b84a3093a3182426c3c710990eee50e897a87730eec03583b89ba7135426886f69ba31c6c60a4dcf89ae11226e6cbf70b822f626e5cdc9176217045d64dc98b86172c5eb4dc78e421c6c38a8c090a4e2eca6cfcd9f1b8e2d143938bb29b8f1ccc3928b4e9b8b02940548af9160217043654dc397b21c3c5ed4dc19b822d545a2871916a137066e087330e42304a6e0cbb90e362ed26dfc721161136f6033806901521e543f84d9f9b3e30226dcca610e4229e26d9c34f1b4b01340964da397ca16f45e94d9f97721cb45aa4d939b1e2ed43968b509b1f1c4c38a8b449b0f203c4098c2b1b0319345f846298c5618a24f4c831144222644f48a030e8e17843fc4d778f7e14743f74d758fe20af43f34d71911e35be4e686a492ef28044bb4d5d888a35663a986f69a7f19243524d3d87ae368269aca7b0eba29ca699ccd51421347e1e688489a3b000c5254d1b840a0cc267ec899133e15ca67bc82919df33345104ceb8ca633861e6884a9487194c6d0892b996215ca46dca15134522566398572910b28c44cf448398da211a001c00315060d6444280fb14ae000c541848301de290c44a8a8a91b30ed41d98d1c912b00b401580290ffe284450c888f112a24ac4ca8a2311b634dc0968a63034206c45378ceb19c223645294ceb948a28fc1f483e507ce296c04b867b101e205c42a8a8714f60e44416882b0bee1d5c364851f14fd290e0018a83090600b401587ff1422223c49588d9148629da670ca45147e009c197835d149e014c39887350e5629fc52f8a730b8a149c65a4a43890622140018a830ffe294c07d8a57141e226451780ef14860efc42588490cba1ea4535881d14f52216077848300062a0c533888506a600b401580290ffe284450c888f112a24ac46d830d061204b41fb87f7036233845374cc7805a00ac1748cea93b707ec449c7770df122160018a8306b2299c24180ef005600a44ed88851516) (ReplayFast.packedGroup 6 0x3a84584853108b61c4c58280a9014e1fc43f787530eee1e5c58686d7100a09fc51289a10aee03ec3908ae906c22b8213fc995144627ac50285530aaa20c43a487f9085610940e3827f1c113a567298b090ade02a40518a9501121af44388b111e162bc474a8497092a10ec2384f0b9d422c22784c5c919693c1e3b3842d1e0b20a4781cda90aa5265e50a89969e03166c72b49dd942a277277fc71316093a8638c8b1091af285446b4e538aba204c7298ea1162a2be403280690b7a17043224efd879a3be2729c55d1dfa186c58085f315f2394c56e8eff10322c7277fcae91dfe0f5c7774eff8b0a03bc58c8ae903620d044108aed07220bc42008d6906493bf62f98ea1162a394c5748b190152029403280690bee1914365887110ce2c4458e83cd1cf2212477aca33144a288c77a4ef985d2375c19c8eec9ca72be47508b150aba17dc77c861b0b822bd456e8b191ca63bee6878ae49ca702a405183a101b20d2c6eb8a27142a265c49683070fee15542ac85ab0846394a77ccaf91d422c542f9806500d219142de8c9f0b06042c4048b0900ca292454a808906be0d840758ae10ad2359c65a8715160925d650a89749d433a8472f8efb1df21ffa77dc55d15ba16cc2d68b010c362bd277ccb190bee28445128a230aba34947774ef79422289451188291de71d4c3f84d0b9a162c12778c81d16193bbe4108aec9c87390c4244eed944e24e41924ea19026157249fc95b127d318e2df8c629ceb2c24388871d160a2bc42dd87c691631f4c202455d8aba22c2737c0a901462a540448495092e10e42384779999e211a31ec0a9014e1e5c3d487ed0ef22c322aec55d0c7a200a71bcb090f522c32482c5971cdd18f6482886b162218f44f1ce25160924162f980a90aba029403280690c821b2c31e8905116322c458a4905960a21c471b48b19bd218f62ae85f30152029403280690c7a190432186cb1d42157431e806500d219043218afd16323bc42f985f711623bbc58a47c78e3a1f1a458c0a9014a1b2c438858308a22c447798aed11623b3c77648b1962239d45108a31145e2c44548809916121e7c424884703160f3c3308083116228344828eed0f3e28a450089ef144e28544f187570dae35b43a481c30e36084a73aca21146228bc1e68e749de70f1c6928a21146228bc73ace7510913bc62f980a90aba029403280690c7a190436586431de23a8658e886710d23a82778cafd15f217cc054855d014a0194034863d0c821b2c32e8ef1162a21c45888ef7144228c4517884b1c720f1c7794ef78be602a42ae80a500ca01a431e86410d963bc458a887116222c642fb8ef59a4a3b3c779ceed15d93bc603280690c7a15743218eef996a318a776c81f16193b0e7748b089d432c447618b148f8f32d4578463d8f8e3a8431e8e9c9dab1cbc58a4ec39d8632d605480a3196938a6228857293ff28044ff463d9b8a2c442ae806500d2200c41e886d0c7a1bdc584844519af1c6457847c799ae20443e34d339a66154a66bc55d0be602a4052806500d21e145848dc5162a378466b863c9bc321bc3654dc58f0a02a40538e2899af1c7437b844515e115762f9855d0d2a1af46f08af91b8a16fc76a499b9336335c1834eeb878e2122750cea116213ba63cf845b1dcb24ac4234e9981f60d0472583cd1cd60c926f0ce99162a01a4032855d0b8e190c2e58af115ba2bd457e85390d7a16342fb8ee5163a19746f08ae51a5e2ba407d83411c960f344d389d3127a0c941788ee7902a2bb26f0c0d91c6637844c94ee58aba3a6458a806900ca171c40786429d33157435e806500d23a643218d9196123644771c71716213b861928c8906453b7e45880829d331574676c5c518c5157657e806500d218f43208b010b1a17dc2ae8b150b9216f45788af90a7219246768edf0b1a2c2422d8573134e274c51c8ea11d322c7276fc6490a722c4428b86a3139e28544d18dde99db1724578885f19da2c4476ec5c915e21c645844ced8152029c584871319d915762ae8e2f901e2c726c8c0a9014e36422aecadd0aba2c042c685f70c9a38bc2dd8af11cae27444e98a390c9a211c3cb8ea11db138be580864d0ff62b742c68af90ba214e47178a15139e3b72717c0a90146268c7174edd8c9a395a76dc7970fd93b663978b109daf366c3524ed59bde2bc2769c9d313a13b460428a9501ce043a767c75710513b363ff8b149d97074c37d4ec999221d22447c43f0ded1f1e04480870f8d1ab63a987ea8d0309540fd8b048be71a0442985f28d1b1a940d88adc8be717cc340888f162a1ab404480851006171c40c868c9d8f14e47254e1f9c3e0c9275fc7530df13ad61cb882c911f223c44cce931621223e34086470bee223c358886516022c545098adc911f226434086ad0bee3afc574888f162a200c40285c906c22bc46dfcdbf15c1223e58c80a9014e3ad43dc8b090fe236f43a988291446223c5088ec70e3a2bc2763c0a90146111424b858d1cbe1ffa75fc5f70d5a17cc57c86811132191c05480a71d8e2c543f787b916320d0c05480a701461fc46de87531052288c4478a110ffe16342ce8ebe9d8f2c24401858d0b92171c56e8af1160203ec0d8845b0d4a15e4762c88513953ad605480a70fdd3a9e4478a23105122662f986ad01120214312862f0d191a062f986ad0112))) (q (q (ReplayFast.packedGroup 6 0x92031c94d00c500464a6801091a32534468489f929a227a463c94d118d020e4e380829113271c44448f7938e23da462c9c71189229e4fc88a6911727e4445488793f2221a4c5c9f9131523ae50688ea9107283444149a7941a279a4c8ca0d135923f650688fc919b283446648c1941a23024c7ca1f13e5260e50f89bc92fb287c4be4913943e244a47dca1f11f522fe50f88be8a8728742a148b9943a22e2488ca1d1221240650e8900919328744644925942a24924b1ca251e4d239e51288e6817f289405f4961944a26ca4a1ca251285246e518891a92b728c44d8418d92b606320afc95b02bd25264ad894891bb256c46e44cb93a6132a45dc9d3117522ce4e988b29157274c455495f93a626da4aec9d3134d23a650088e8851f280414747f994161fe2493ca090ff1249650387f89237280c3fc46e193b21b82476c9d70dc1150e4c7854291d726442a144cb9306132a20cc963083123a64af841891cf257420c48bb92c2106217dc92705f522e649282fa851f246c147418d91da063245ac8eb0319057e474815e9167239c0af40bf917202fa455c8bb017d020e45a8082914f22cc04140639156018a452c8a500c5222e45380628023222c008488991120042443c8870021220e44180109f771c5c38f8b5503f61c746b98bb8993b0cec64e4c89807a3222626c03f189930de0198c3690f700b443d48d98f0a2362737c5c91cdd36f60538dbc9adb1b5c6b64fb98e623742663c33d198d040e01e810285b7027c16d41b3813a06ca06fc02b01bd038601580e083cf00b40f341e3805a078a0f4c02d03d1079601681e4820b00f40824101807a040210ac03f0429084e01f821288cf0104233446580821192219c02f086510c60178430886b00bc21a404f8052013a28cc0a10a3101460148050886f00bc21b40dd805603726b3c0491acd373e01b8dce88e30124238446f809211ba297c0a90a5d14a605485288a5b02a4296452b815214aa075c03301d503b601980ec85c7029c17142e7814e0b9a0dbc0a5036d06e605281b880a7010c029405580860152087c045021d04460228110889300dc22442e5814e0b92111c0470445089602382248443011c110444d806e1132225c0370895113e01b844e840700d41014201806a08020ffc03503fd3c462668f109e673cd4799487b8d9e1b6436d801103ca21ec50e88f89f6f1e0437c4caf83620d2c2004a05944a28146574fb58fd213ec3f84fb38e322eaa7d8c33b18ed3ebe6cd86a893df28044f74a2394461ffa7d6cd650ffd3eae6718e229f530c14496ca1512593e9e32e8bc293d728944f54f9b97561c645e448af97561c745e448a39f3e1ebc04188af143e228c7cd87650ec6018a7d2c4430dfd288e5118a109f4714e45e04fa1819a049a3bdc77b0efa01c2456c8ad01053e7e3098f9d875220b27cdc82b10520ea41d3861100c53e6615a82b306453e5e32c884a9f2b03541d483069f27056c18348a980c6271c4544f918cba3e3e29c85729f1b1d5c4154f8b8bfa2f0a7c4c2cd04a93e1e68b89a09f0b11442c14f839c7233bc767487f90fe00424b5c9c712d522060318881123d25a650689689f030a9c15283229eff03241834f7d8fee392a7bdc98712cf287c4b34f798bfa20a27bbc0fb1651288e5128a2310553dd626787929017170c4054f738c9a3dc63d4884698b331640414f6f88d2161a7b6c5b302553dae21d86f69ed311a42c14f6791a604aa7b2cd7d02553d8e2fb8ece9ec31c3c5e64f5f979a1c3c5e34f5d978216845944f5b8cea160a7acc71d17553d5e29c8bc29eab28d44234f538876124a7a8c4430ded355e3c48d5692df28744b743ef85e20f5c1be43ed87de02441f64f4f944e273c309882d02aa1a927a6c3df1e97199c4254f4981f6167c2bb4f47969a2ff46018b9b05b20f1c1ff4f458c7218dc0384f438c6618d40384f418c9a284a123c247092d3cfe32886a909c615ca79ec06d00de0eda79dc19d07e13ce62c78e409e6f0c6418a816f01d93cd640c882117513cce5fa8f3190362e62797c3911741325e64b8f2d806e1bea795c33f1e530bc41e083229e4f28143fc4f2583de1be2791c80506c63c866c98c0517661c845a74d95808e365278fc2df0f821fba78ec033006e15a2723c5a30a66391a6cbcd97060d3c6e17582e916f13c662de85669dff3bfc5844f178e262eb278ac713175539a636786d1182138167028e691c9522b650e88ac9e271c4c5f54f11883a12ba787cbf10b922eba786c03302de35fa722c7f91cd215ca46cca7511b22daa704c033006e15aa4e8c083020222cc4fc88ce93470bac182499587ca0cd213fc55d102609fa346c1131c6509fe2ae827f0c362c047298b090bee1a342c685c915ba2bc422d8b1910322c7432981b10d4a273c4e689d1142a28944e989a3144628e42bc8dd71b4233840778e4515c91a364ca8b110d1a2c74517c86510051a364ca8b110bee1574729827f0c362c047048b090ade39bc5788597163202a405386531e1a1fac3cb8e23145e28c44e5868c9e1b1d4c3bb8b0d0f5233dc7114e098ade38245824edd8ea620a2704cb090e2638224cac27f1ca615bc4ca8e949d4317dc6924e9596121c64704ce6f15e1265676e827f9632394c58485f30152029403280690bee2bd43228e950d9616342e58add15e2) (ReplayFast.packedGroup 6 0x2d4261acfe3207e399451a8d651a922ffc1a887ff0e6230d46d78bfc9a9328d46b28d4906a216643ff4d499a921b5c60a5051887e108281fc2eb207e2d345ab8b4b0b3214e472289631466211c3828b50a07f0bac81f89630a722f9c5f8859906a21ffc5078ccd12df211c408896f17d940fe5088a33207e0d443ff8599209b1c7c5fc503fa07e211a274cfe309d230345b58c0f17b22fa41758539209a28d44928811209f301c36b8c04a09b211c408904b980e1ea4602504987b60f64634504796ae1c445a8503f9a9240e63d48c14a06320445f6501390222d4a6a4c811183913a67f184e917ca2d246a48b64a0171ea45ed44e989d22fd45a58d4916cd3ffe06f8887118525be3d48bea89d313a44b78b7516b23524616496f92de2da44bfc59b164125be29c82eb12de166c8058d49167925be1758c0310222fec36889631466211c3d48bf889d314e48188fff077e13a45ba8c2d05d6368451a89250d9e305a274c3bf0a7225bc5bb8b3f14a62a7c5718da1207e28d45198a371472236c49289611da615cc17b82f92072220c4bf90470bd21a8c2f584e9096e04cc4529013094d411e5298a9f2072220c57185ff0bf62294809903ca07311845b6501383ba0e34169825d202525be1df853905d625bc4b18a33109640365ad8fed8e2a30624b7d00d0da240d40ef86d50da60efc29c8da1146a28e44b7892d11b63b4c2ff85fb0ae615d481980411a3a3fb436890389fff14e47ff8b77167e294c54f8ae316ea40fc1e38da1146a28e451d88db124a3b4c44b857505e203bc5ae832f066e2c8407c81b10d523cfc2008405071a0b3c45686a509820574450504581de0cba821c84720831ea45b6503f8da240f64088b6ea07704dc6304fff8a720bac7ff900a92df1b5436986cf0a7228d451988db12c215cc2ba85eb0bd2347409b896e9fff0bac29c8fff0d9e40ec60b4fed869e03d47f689a2a0771b446a49034a073204459a50379182229281ac811184140ce050809d0d5140c66018b4d1a922da2817c337100d40b606c8b24a0572fdc5ec864917d12bf657e801d0032006c4d850299da615cc813c4650d4540963958b50a0470b6450e44e3886600444b64465882a138c2aa855301a611d425f8464a043203c5f9501f8d9e2db280ec0d9163d406e1758962a033256c647897b0e91405e7f58138a02b220c47150138ec20a3a4b9c6cf0daa25ca4b7c72d12e51196219896512de21f436d8464a023257451c8e64a01f233476f500b96b6402c4b1900d8d9e2d42805ca331cc940262d38b2aa00f16542c78b2ea00b2b34801c963146540061758fff8ff224cc51f4973808213a4232801112e53ff61758cd51b06258c18489a30da61b5406d80d3072621f44508ffb8c163fe621785529fef302c38a8c149feb129c441897e9fe72d9c3248b649fe32f145e1864917813fbe3678bea9fdb0e4c6304d49878e352451f4feb91c231227f4c357069a2cfa7f3c7ff141e33347324a3f871628fa7f1cfe31fca2f9c32e8bd69fcb19343298bd49fc7300c5f2864917e9361e6c38bfe9fc30bc41914fdf8ad2106c2c34fdd97fe17f45f84fdb8d121a2c00e4fd989f2140c24a4fd787820e441ff4fd58a2a14446344fd381f615e27e8cb890eba2e127e7cb4d0b5e2d127e6cc030bfa2fd27e5cd5700e23f2622386fc9f8f0b0c16381d09f8b012402285869f872cdc5998fc18e322c9a7dfc59f1c953ef60d886a69e5b2fec2fe8bec95ab399456a4f2796a62fec59a81b106aa1002732c3c710953196610875d181d2b663cc874695ab33845bc4ab19562306c3ae8c0895a300d47964acd87ae212a564cb9f170e0bc41eb837a8d2302443484ac5806a00cc18c4ac18336044255ecabd158216bc2da8b2e95832ec42d98b26957b2ffc59c85b117752a2654c8a88957331945fd4ab5956a2d041a08b1e956b0d5419f8b2295631d5c3b38c06955b2fdc2d98b3095532fdc2fe8be8953b2cb407d8b8095332a645eb85a1165d285650a8a9d10512a962b481710ac92a86085832e953b20ac1cb8b690bfa2d9a54cc5990b662caa54ac9b10bfa2802549ceb510521d9c5b54a8997fe2f842cd8b38943f073450f4a7d83be3282536c319062e0a641004a15942a20a251fc2eb0692077c1824a3187820cfc1ff4a2583620d542034a1f852207fa50ec2f107820cfc10683231ad20ffa50acb9b0bfa2e62506c5911cc900965408024941729a45064a0994ca282a503ca591411280e5448a06940329c450149f9950a28024f9ca8d13f1279e53e89f293b329844f349d794aa27624e9ca4d13ad271e53c89d2937b29d44e349b794a226f24d9ca5d136d26c653689b2935b29244d8494d948e26b2021c031008500e65208038812f009c4a640538062014a02ac03100a9013e04d804e80a3026c028404f8076013a028c03b00a1007600e80968037006c04b40198032025a012cacd0049283655a802494172ac40124a09954a0092503cad50049280e55e802494032b4401249f995b200924f9cac90049279e556802493b32a8401249d7953200924e9cac50049271e5608024937b2a7401249b7955200924d9cab9004926c654a8024935b2a4c012408d811a0092045c08b004901260248024808f011c01240438086009201cc0390049253651f8024811f023c0124045808a)) (q (ReplayFast.packedGroup 6 0x14cc5ad8b1b15ae2a2c1758971181e2cf42d3834f01b2336c6f58fe703a6267432388dd1006170c5df804d025203bc37d8c970836162a7f3c5f90a660bac2d38cdb1bd607540ed899319aa256c48d89cd0bd617a43518133026e105c25b8c6092e30bac0ef90b716790e4e1758ff708ea404c1c9835112e2193432c8657178629ac55b8afb17e616943ff8a11141e33546c18ccd2062312476f8fe712c641cc85c85530aaa10440698883038237da85cc60f0c16319a839c3511fdf0bac8394fe797862adc53585350a6e220c0ea8df692e3404c1a889710b4a3f9a4b8d01308cf1c7c5e4439387262f445f9864d08ce212c85c8b3a88cf17e42998a35132e37ac59d439385d615bc8458e650c9a196432b8bc314d62adc57d8bf11fde40c46248edf115a259c4668971165a169c1a780d9217a0e4c85b8deb03b6264c4cc899d123625dc4998307072a228440185c3175e0134215851309021c8420a8466872703641a785a705d61a6c307860b11420e4c0ed830d125224c448d8cdd1af6155c6d98411086542f632c864d05d614d429b90bd156e29ac43f81d511c22bec175856f0b4e0d3c06c8309100624a449885c3128233746bd8baf0ab636cc026842b035a04a4633813b020a0e4c1f7503187b221243d89030a17b2bec55b8a6b0d2e1a6c2a5860f0c1642ec85e8b2ca17707540ed8e0c9fdf42ec3268b2d03be0bac1a780d9061224a47f7891aa177193417590bf21762cb2862cd05147d42ee0ef85a7069e0364184893119ba156c21690baa1872fac860c70f17dd42fe34b869b0a962cb40ef90bd869e0c244988d7b1b6642ee6838baea17317e429982eb069e03646f58993133a256c49985eb06de0c1a85bc34f19b7036466d8deaa16b14d429b887ca1673a2459b508b9476225c51a892d2115415e28b85b10d45404e5ac8b4b0c9a2d1c2999057202537ae2d38deaa1630e2c4258a3b112e32bc58f505785d6415a856c64701de327a832d0a312c6411e2a088829fef419423a8ff7169e39848234ff7a0ca11d48568e611fed42be5838ac318d142b639590ab8e3e3012852c735176541f65128b3ca0cb419484a907d20ca42943268b4b21532fc4853c71f17d54296832909ea1471b74850c53f12c541f6832907d213f30ac84ecb5b21371c7c60c509987160c1a84bc1d31bed42565a69093a09a2ffa83ed06508ea41f4848cb591852423e38f8c16a0fb41f4846cb3f210b2dcc841c71f16d941f683e9083210a2d5a845c3c707160d24844c3ff0466268a842cb15150a4214843c7211775421622285bb0aca3d143c886f6a1071c7c38b871d16aa36bc5a250818a261a8a83ec3c7109628d451d892d112e41f283fc1d30df141f61c58c1516a20d346fb907b84660ffa83cc6fb0dee0a6c0ff50778f0a1f9a6e9cdd30a5141d616c83fea0e70e4c838c1db060941967308474a0c70b64512497f8a8214fc09a8c4a89d3306c28b8bb688eb3f8c27486e312fe11d45e88bf318022dd45698a8717c630b42fc82eb1cca40a62c78531146a28e44cb88db2052249282cc3510ffd33f667e8a0ea0233b4c35144759fc611d46018be517a62fd45bb858f0bf214c417588111842306436b8963123626844e689930aea1a942aa811316793c9e4a289b512f60dea23acfe308ea2f045ea8b650a660bac408906317b930d63cf8d9d1d1111d63718fe3102230d45b78b6316d22d9c298858f0bf2399451a8a331472265c46d89611da615542a985730aea17a42f586a30d4a02b4205849d026611d4089843301ba231c4b64c3590223f8c1758c351e4e14c42c790649e4f2f0c5e48bcb0a72415261ac2eb10223f8c7938539186a4192793c2eb17862fb42989058986b0bac4088fe30a7230d482a83c7071636848348f26986b3f8c80885390dc615cc2ba8d1d00820bac5e485f9186a3992837d06f178a16445d8506f8b1e165c5d550279962211a61aca351472265c4928ed3204d25fe61a897f18022dd45f18c2d20db0f1c1c58b3b20d736846579069912e28ea4bfcfe312fe2f945fa8b771abe0bac29c8c191022308436b8e4508b632cc5df4d499c0a2cf24bfcfe31a922cfc5b48b6716ca25fc29c83c71b4228d451c8a3b11b63b4c44b85730aea2b8c54f8a53100620142e4833716422d840d880f908ae1a9420284010bfe17ec14282cf18d135267f182eb1a922f9c5eb853920cf2044832cbfb20aa2fe26a4cd5f1a91414e16c834907fd35267f190531a9228ec44b83c7071632bc5955063a0aa2f6a829c2eb0a8a414c5a583c706920e2c6d08a35146628ec4968943112e4186183837d195e10040a580af02f2417e09d80df1182238a82ec3d70649416682a8beaa0a70bac29c905320b1416e19c8306a0b320445a9905796a2415636b87a912c628cc42350538a720bac2a283c706920e2c6d08a35146628ec49688db124a250c44b89a3060e15cc2ba837d195e00b40ea80ad008210540998ffea07f11143bf86f6a017204460d4c3589d23f8c61a8c0116ea30a45f18b59185a0d442cc8fe6986b30d459f8b7320161cc45b8500b8f0a1bdc222873516c130d661a8c2b17ca402c5fa5035888a2efa805c53905d62d6c1a88c030b321ffc5088963206a1b5c60c4c35986a2f845a4871f17b53526423881120162f7261acfe3207e30d44088b530dae) (q (ReplayFast.packedGroup 6 0x451c577514b8ffe28446c18307019215ac222873515dd452640e8c1ca28f11142b2514593463fbc8a1c1d518c1450629e80b50ae944fe21f8564a27b0bac7f78307111602bc472813aa0e733a4839512583ba44946018b5b226b44d489dc34f167944d63068eb5144e24b41758397060e44ce06c8b3ca24b07741e39125169a44cc7fe82eb072e44d44258c7d146944d61758397030a0df44a28c7d925a31f2899cb4d0ba644d47fe8aff14de0bac1cb91392266212289cc7b517f144d65a685d3157629bc57f8349226944de1758a27144224b4492894106fa0dec0e4874504ce01740ed813b01a60c2a89ac2eb072e44b46aa9133946a28cc4968d17128642dc7f78eb506fa185489788df114144b61758397114e22b4472912d1d6a20ac30a8617114232fe7f78281197e24a2896c2eb144e28844968941225e0df2892c5d305d60e5c3068eb5144e28844968941199a0df41bd884910960abc32c865721ca44942c6912d15be2a6c45388e5205e44ba896c58d144e174c1cb902f055e24b417589a31fde0c1c89781d50a92239449289170e8a099a892c60d1d6a2884666884b0cae1964424839705d625041bd82af06fa28ac7698a27125a265c2e98d0d2256449456f8a9b114e3124472813b01b60c2c2aa81bf221544964cb912b1096195c32c8849055e24b42e982eb224a0d3c56d8a97225944c606d830aa25b229c62488e5225944964cb912b1096196442482af125a0bac4d190b71fde0c1c0ea80d92249439632b86590c1a3ad45138d6521ca2d5c87690e2a1cb174c87285a50b4e2ce2897c2eb216e0c1c069813aa1cb183475a8a27125a265c17583971a1a43941a88acf16263124470912b225b04ec06d830b0aaa0754885512b8a6e034c2aa50e58c1a3ad451389971a1a28ac7698a21199a359449682eb072e438c4d190b71fde0c1c5678b1303aa034c8724d458cca3512894c4f10ae524ae332892b1219449e175901d060d449656d8a9721c9448e1a89121869e2ce2872c4271fcf195c8724427915a109c62441dd83ba3f9c4098b74a237446c5b5511f8da22dba88ec0d70259446e38a8b6ca2332dc43cf8b6ca22f1c845b6511583622c82889c5a5115a312485c91132216339a889c0d7019e109e450842710fd444636a86d310fd443e32990c89fcf07747f38813180143ee3d48bfa93930d241c583c705d624a44988d831282333466e895106fa0dec424884b08020ffc0c282af09e6052c16988ad1892223447788a111c227240d9813b0cd203642ca853d1c6613142ab4fe785d63f9c87d8b59185a2cec1a783c721ed443685c8deb221714d429b887ea21303bc2e18584a20f02d4082510588461bea881c8ad18923b7c44188a12172109a880c1cf04e143fe441818111c604ea67dc93714660c9442580ef19f543f61818df6a1f7204c0ee50f98efe1be287bc38b219d43d62988be4a1e70f045c850f1933638ca877c735177d43b61a98b1e91db0abc63443038b4a1ffc5078ccd1096195c32c88491422360c85b894319aa075401682eb21da250c66a81db03aa077c01682eb0c1642e485d88a91892258c3d887b5055e23b4208837b0606155a876d0eb21da14d42a9841112c543b6443888311ca3b7c09d82af070543ae29b80d319cd109e29a84270aa5403e1928f99201e040a874c5a51671439e59c8adb152e1ffc508894306fa11d41bd50e589ce1a8a871c5a50ffd438647188e51106245c86fd0d304cd43763938c12a1b704ec6518266a1b31b445ee50d7885a156a86ac5c3092d434e29a90d18dba2492867c0d9195e43366c48306a1970d2c58f50c98a6215d2863c38b0352100285fc0fb163d42f62988924a16f0bac1ca908581b60c1a7f3c1dd1fce204c848506d803a00640235067860e05341be50618e9212f43a6505f91c2244c1338381208702bc09d503d8f52305a1c9ca111436360c4a1889707253fde2338b4687270bac1e3838b07253fd64968d65060e1ffc064858d0acd3f9e0ee8813185a2f44730906d17c51da651d88971466250c51a892d05d60f1c1c5906088eb0abc6a74393860e0df41ff8caf080202bc0a582cf01be230476f4379815e417a16ac7271799077623a8ff707262ddc59f8b75210a2da45b182d516c62da45b385f90a6619340ee8b6b06f22da45b3864d208640f21bcca351472265c76985530846200c37b85c30f0a2d847448b7085ab169c59041dd8c9a2b8c54f8a531fce399417c82f70bf214cc51a8a33146e28e44cb89611da6154c2f585e90d4610a4217842d06f204cc1b884e110fa2614450851903ba1da416a828e9fcf193454f8a531cca17e42998a35146628e44cb892512c23b4c2a986d30daa1b442f585e90d4610bc09b84e11fe90e4e1c98fe7212941368268b4ca0631ec44244fe79fee0e4c5e28be70a662d346008c0305d63ff47f38b2f01b2357c8188929123620448338bfaa06314cc175881117f640c42aa89931236419e36b8bf8a0630bac18383950cc6198430085d915fe29bc55d82eb0612076c633881118922fec1ec82610f620e0c4249013929228ea7fec34f165d3f9e60082eb20cd25c64088bfa87273fdc23a839315162b5c58d8b5b17a62fd429985f912e230ac1a885a50ffe284466a8d830aa63f9c6078df71d97108c7654fe783be3ff24b8cbd30bf2) (ReplayFast.packedGroup 6 0x3fd44998a2d14363ad43ff85f721dd3fd65e983970e56303c175830701923fd475a8a271aca40d43ff4ff5872e0bac18380c91fde2f4c3958c0f20ce2c6c54585f70c223fd42b3856b114a25142c6844511820df43ff8bbf227a02bc50c818102f2037c6bd804d025545be89288eb16b6300c17581dd072e3ff4615916f144e24b48bac30714fa303c0648bd322f217248ba5179a2f615a28b7cbd316b63ff461585d3072e3ad47cf882b0c221d4c8b7892f125224c44bb88851af645e43b88c0f0dee45ee2229174a2f32f4c58d8ad71516319c4528969167a45c42c68da30b922efc026917b0786103e8bb8c4908ae45e42b986eb081e10d28bdc18702fa04aa8bcc50f08ae12028bbc18b0ca231228b8c5f722e245d65df91738e4230628b8d1471fdb3fb4607516f8bee2c6c56b8a8b05d6268c7f7830703aa22a406489191e32159c2b58be50b1a17242118b3d177e033402691450a76114c8b79171070225144ba88db09021a642b95171830644f28b7c2ad04ce3e843a188bb124d3ff65e982eb072e1cac6078ffd144e24b46b283070ffe032481ac58d0b5e40d42b44ffd8e56303c5e98eb50bee3ff44998a1b0ffe43be2c685af228e2efa7fec39717a61cac60782eb060e03242b5844521dd23ae89285d303ba23ac5a683c71ffa353e57f8a6f15760bac1cb916b144e28844968941199a0c1c1be8849109635540a680af227206146a7516d91c204ea8b5c2eb072e3ad441584c9197e34440a8815b06fa457e183914b925a2512688c619111626fa475d1250ba60bac0ee8397078e23ac5a38adf149e452c19b8d11109628d4519892d11b6345c4a18eb51f3e20ac1be837b0c220a04452888b118223f4472915f16ae201c2c685bd0b922d245a29141027606042bc845b16a1457e1a9915ea2c3006c4db515f8502458406f830b037e457a8b0c00b015e0c2c8afc6ed03c9344619b8653169243b46888b56a297293c56f82eb072e419c8a5884b146a28cc4968d171286268c1838eb506fa0dec13e81bf015e184445288a9111623f448c88e503ca04ec705807d04cd452e8338a9b15be0bac1cb86590cae452c5138a21125a2504666830706fa0dec42480af08e9452e3298b490cae19648338a9b149e2b7c1cb8eb51056184434b88ed0ffe39845ab48ed85d628445078d83128633344d1837b10920a2c47648eb869223aa6ccc0af01bd245e00d89f891d745ac2e982eb072e419c7b68d97144e28844968941199a32e44d18fef060e0df41bd8da11092212c0ea80af055e196409d88e311ca230448b80df04ce1ea43a2892511d6002458391649b2f419c17583971d6a20ac2fb8611197e365c4258a35146628e446b892d12863b4c65c89a3060e0df41bd81d5019202bc2b3858d2066319c45288a9227a261c460891900fa01fc0c0817901be099c3ab916e9b2f3ad434d86970ca6191c2fb82eb072e36648a5809b15ee3c6464f8adb019203bc6cb812aa2973ad434d86970cb20e5c4158cbf0c22419c17591611116001401e803b11ca04ec54b837d0256235c4a2506785d60e5c8334f6d8ba60bac1cb8f6d2296289c510892d1aca25046668cb913463fbc183837d06f63684424884b03aa02bc15786590276238c47288c1122e037c1338745124a23ac0049165162645462d98de4a297174c17583971d6a20ac2fb8611197e452c8a8884b146a28cc51c88d7125a24e44a18ed31972268c183837d06f6319c45288a903aa02bc89e89871182246403e807f030205e406f8267064a1d5c5c685b322dd454675a915f0d2e2a0c663ccc714ad3db62e982eb072e0c7c8a88a271442235c4968941199a32e44d18fef060e0df41bd8da11092212c0ea80af055e196409d88e311ca2304466891701be04141338745124a23ac0049165013a026c7b68b12a2a3174c17583971d6a20ac2fb8611197e452c8b6884b146a28cc51c88d7125a250c7698cb913460c1c53e837d06f6319c450888b03aa0324057913d130e2444461807d00fe06040bc80df04ce1d5c8b785b322a145be354812b009a14628b6ceb5072e1a5c34d915f1b333664525515f9d6a1a5c8af91610ffe2b3a8b5c34922d5419e7cf8a27144224b44a09066a2d72abc5798a630ba60bac594916722ca45a63b4884aa2cf3e7c6d58f94a2cb195c32c82eb072e45845138a21125a2504666830706fa0dec4249163819a11d28b0c6570cb20bac1cb8eb51056184465f8c67115231244fa9161109228d4519892d128644f41be516185d60e5c3d882af0f4e0dec3b98945125a29f265fc2eb197d40de81b80de88cf119c5e7515f85d60e5c5088a0f1a2e360c4a18ccd1d6a3e7c1be884b0c22196489e515d94563b4c35250818c224202467ca9b149e2b7c1ec83db05d60e5c58f85b30ffe28445078a191a2e360c4a18ccd1af63ad47cf882b13460c1c308828b019a233c633888b114222a44238c4911ca24444fa88a30f4a04ec3b9838103b2099a622cc451055456e056853d0ae940e681c8c1ca2b3143c354515781923c62883c5bd16553e863a08266805300ac01480030251233e1ec83d707b60bac32b86530d36229c6248d9911ca233c6338281070204ec8838fa0a2ab16cc5995153888a1bfa8a8c58d179e302c8a7c569088a2af28a5c2eb072e2c4c579872b1606452c2c685af229b))))) (q (q (q (ReplayFast.packedGroup 6 0x3fbc63350438a8a01e40ee886b2086448451a8a33147624b444b9163234b0f1c829c38b20a5458e4a182eb17de2b2c53f83c707160d2420083ff060e268c1be837b1fde06bc16780af03aa453e06f88bd122221f48518266a243410c1e3884b21db193459650e59c562fba821c1dd00f2410c84aca3b112e46a2821c34f10d60f1c175884b109235543268659156e2bec5f7838b2352423c3d38953114e24b44728dfb060e033409d4fcf8a8a174c1e3881323422cec42586591aaa212458b8ad30ba60bac1a7838b2352423c4a98951125a250c6fd830722c60dea7b6c5c9228d233e2de8f190aca43f4075841b0bea01b440e846789fa12ba03cc46716ae01e489088ce9b031114476c7770ded233e5ff839705d623b41e38bcf1b02183475a8a21128233341be837b1092233c42548ed96262b3c5418bff16ae0e5c1758f6d17e23f7481a8eb507b60f645138a21145624b44ad8ccd1da632841838fef14fa07546058b390192453a233d09508ce0d4487648cf855e4392233c079072e46c44678a35146624b46b28d1719421ffc41581d30dda1d4c2338b471f9e454c5a7446780f246c42338079119e28cc68b8eb50bfa4692467c079235e233c5a585fd1d6a289c6b29042919f2a6c5278adf0ba6233c4258d550cb223b48a88b1e91db419c1cb8a111a2e3ad4415861111d946be03c91b1235e119a8d8c60d21c6346475a51af80f2399432691a5a14e3db61e390670a8a0f1c7b6407980f24252845d0ef06f901e603c91a521162d5a8d6c91104cd46762ff919ca35730743688c0aa3530f1c8d3c38b195d469603c8a351aca45448d1cb1f0e3e2cca8d0c3490ed137466e88b5680f301e484a519f841a2fe28cec1330bd501e603c8e64a337229c47a51998d5213043525197843e0cb28cac71f182543f60b180c301d501e603c8d871851423e175838b195e0df47c9c94312a101e6847864d00f20e4e4098b4a80f33e4c1a985b30ffe195c32c864d00f215144098ab715f60e4a7c9cf93211f423c5ac4f938c9a3e4c58f50598e0e0c8a7c9c71f10262faa1cac2eb0729357e1068c1280f301e484a447585d60c1c1be837b01a6061423a48eb8f3e2fe203cc0791cca193455b8afb16962f0c5f883c721f901e66af80791cc90e561ca8f9280f301e44098b5880f31a5c32b865911d60d3c03c8af3155e2f3c1c990589afb13246334079869e1a5c34d80d900f2026c589812d1afa416203cc5d300f246364098c2891d723ac59450e79226099a475cb3915b61a5c32b85d306a223ac82c8a111b0632ec85c90e7152e43f2873ca97231d01e632b865921ce0f6403c50fd86a2169482c8a111b0643f26afcd5f1cca0bac8c68b57168e0d4c2d28de501b228446c19098a3271c5c5a8518d8cae19641a7918d15e62abc5e785b3072637926fdc2eb072a37ea8c6c34f230f0f1c181c2eb21ed01e606c85a7069e195c32c82eb1bca439c50880791b060c0c18451138142027404d86ab025a43a646b89cea1cf03642d3834f05d637944758a11143233546c18d7b19760c240ea9113007a00ec0944d5f9abe2c7a839c79f16a1357e732846721d20f1c4248d5f0cae19642e982eb16720d44875838b21cd357e59c83510ffe322c85b48eb86a241ca0eec8eb03ba2ddc5b491871abe463451d5191873220ac140837aa31b225c590918d1009463e1ed83d91891463619b918a9abf23ac0ee8b771abe2d8c8c38b691cca194c7308b64a0bb0bc482e518b878e45e28c4c5b30ffd461e475908ca30b212c1ec83db105a20a43518fe70732460e2618c68a3030dec1bf82f9027545fe5b0871d16d945f6519917b9a2e34926afcb3f1abe0d545905083a1062cfa6afcb69078e357c5168897164245e61c891718362100289acae50032007400d89d6a12720745b74d5f96d231f63068d2491d707744758c7d1abd3ff608986a49abf2d6c89d8b5b21262f4c7e68eb514563b4c6018ffd185645c459e81b11abe1a92849d135180531f647581dd18fa424a891cd171d6931f663e8337100a448c63e4f8b8c1a3e2a63ec8eb03ba31f4849cb4d16960f1c81a5043969a1ffc2d98b1e98fb23ac17581dd072e410c5f383c718fa24a44998941199a28b41be884b0bb23ad263ec3c7212631f45e282eb072e268c7f7830703aa032450a8a21199a212c8b8ce611fc528565f38aff14de2aec175839706da285475a84c90bee18244528f191fc62f5c4258539146a28cc492894306fa04dc44186d917f131f65f382eb072e180c75a8c7d144d410e47581dd078e40d48538bf1206a2bec55b8a6b20ce410c2a28b2d22ca212c5198d171b2d103e63388a512d2103a8a7d167019a45c42c6914ea2eb11142b451718c9a3f9c3518c4918ce21fc25b853f0bd145be3ff91258b662cb2821c2eb072e0f1c81a8a6b156e2bec5e1860d1d6a28844a08ccd06f621244258d55055e196489650358bfa193475a8ff599de212a6c0c60d1d6a289c5108d65199a438c6c0884a951f129c4c08063151e0042475c8eb16b644ec89288eb17a62d6c58d8a8b1806174c17581dd072e45bc8338ff5185640d44948931126625046bd8a2d06fa0dec75a882b0502184444588e521de2cf48b8858d0b922efc026812b0252069c82150ef830202d409d50359fea30ac175839722e93fd65e9872b181e) (ReplayFast.packedGroup 6 0x155a207c5c50c36451a0eec40f16ee2cfc5b481dd20fa445c323864d0ca62d9c5b291c9223634928e4c5f70c1a2d8c467c5bd119e160a88dca2d112e471c5905117878e2da459f884b2236445c5b051c786aa462a88dca331a2e34943068b630bee3db488d51c58c221dac41451c18c2646ce1cd882c886b10d44b488a4a2d3273c7a79081114144f61cc913b8eda20aa346c8db132e1a348645139946a28e47fec99711b63b4c7198ffd21914486145882a83bb103c0ee8b7520fa21ac84dd09b16e1439617c837ca1372cfc38d8b6ca11f0d540d88404a11b08347f0507d881e42327f6d119108d25de1e39170881f077403c916916b644ec207492f8e323062207cb5b1fda2d6c84d8c2b072e300c83e892f125224c44998d8312ee22146bd8a2d12a23ad47cf882b0bee18345e98f6d177e47042078b3c83e707cc37c440f8bee300c3068bd31eda2efc308839716b62c6c56b8a8b009a423c6d19179144a0f0c1e282d3081d423e2fb8c030c1a2f4c7b68bbf21ca03240d88db2a0fb2d6c1cb82eb236632840e98c031ae62efc8e0913916b6426c6158ca103a60e5c1758d73177e151458d8ad71516300c83e8da3167a192432a86511f2a06c484786110a263ad475586aaa11f448489e8c490786423a83ecca1072e0bac18380c916b6300c8728eb5145a225c119907ca3871ccc61351399942074c6b98bbf104a300c43b87cd227247062d88b3ca2732d6c84d8c2b1942074c1cb82eb060e35cc5df85451fde1b8c58d8ad71516300c89c8da3167a3e5406681b123421844454914513ea14ec22985731c8a268436e8d170ee620aa8d0d15d1d6944e6064839716b62c6c56b8a8b1806439475a914f145628b4289850f1da6225c89c86a520fa319c0d482cf189145a603c81dd185a45a48d08c02a36747045e951a196b621ac61391a10e4e303a8d0cb5b10d6309c16c838b236646845e98b5b07160bac8e0d113167941f683e8b5aa37f06c406f51a196b621ac61382d9071646848d9cd8312a241f28d0cb5b234246ca8dec89713a946ce1a4838b20fe268a8d0c38b05d62d6c1a48307019221ac613883d0ad611143998bbea33714cc2a9516980f2427a8b3c453237144e60d7815b0d4944de1198a24a0f711146a74f47819215aa6a7c5bb0ac931e60568102942b074c63c43798c4a159a03cc2eb03ba01e41bc8abb14de2bfc5a68f4718020e5c1e38349142a2f146a7884b1aaa212489c913720f6289c5108a2d125a250444b90b706fa10040c2915fa33606ca83dca6f15fe0d241cb8abb1d6a20ac3018753139228fc650907f17ed353e1a4839705d628d45198a3b125a345c4a18897216e3ad41be84010c0618540bc913c942b0d241e383970a8a28546a785d31fc6432c75a8a27145a24b444b907b194128562a28349078e0e5c57f8a6f05d6212c51a8a33125a345c1838ca11fde45ac06481d50ba62852475c8eb109144de1cb82eb069e444c4948933128228b41be8eb5030a180c896513191ca246437c81d30616034c2a5813b124a01f47d0c1c91f41432e17585f70bb23c641be80c922bd42c649683069e8f2d3457f8abb05d60db44358bfd078e0e2c1a48f4712a625444a7892d128633347f789a306fa0dec42587699aaa21240ea8185055e31243cd90e686f30de43b48fcf968e0f1c858476986f23f3c03c83c7206a2d2c3b4884b1b42191c5a48b1f0b7a160c1a59179119e25442fb91228ed315148658768a0e741cc4244d979a2e24da1bccfcf072e0bac1bc83c7206a365c89b860d1d6a28844a08ccd06fa212c6aa8849030a44c289bcb291b2f0e5c1759167069e40d46cb9168a2632a5c56d82eb144225041bd82af06fa289c49691b30106229c624891911ca44dc29b910b0276075489851678c1a444c8b2cdab1d69365e1a78d9705d6459c81a8a63155e4592889c34f1ba9419e6d583069b2f2bcc30680d90b4e444a1bccfcf072e01e417585452342193432c83c7237a0d248338d97144e28844968941060e0de41be51bd8c9a15141a78d97069e46ee516889722f146862a283c7206a468442551b98a7615ca8dbcd1719f546d640e8bdca36700ac016830a919f327c78c80c1119d46be46d857aa30f17f48a7ceb51d561a8a897c5fd1d6943962fb85669fab02847ea50af94ee42ba858cb1f06070d2c181500b96a21c3c5a74fcf9f9e2d64805864d0725402e7e783c721613f3e03c81dd1f9e402c5e883c706920c0c59d50e18a6215ca821cc0d0e1e305a805c2eb10d6410c80583c707160d2416c83ff12a625444a7892d1286333418389a31fde0df442588491aaa05340ea81850c9a1e9c3cd8ab715f6417c624500b85d62f345f78acb14fe2c3c872864d0a6617e41e3838b1466250c4b0837b12f6402a821c5d32086453c51a8a331476250c44b91a5125a0bac5e68acb14fe0f1c1c58349218e0ffc18389a306fa0dec7f782cf015e0754870912ea29f174c1758b371cca19641e3838b06920b6442483ff0f4e1e6c4a98951125a250c7f7830713460df41bd80af029a075486d5043869e410c84a834f078e21243cf83031791410e8c38bcc9f9f0bac2a28fcf20862b4c5438bf30c9a0f1c1c58349109628d45198a3b125a250c44b89a3060e3fbc1bd837d23520ffc0ea8133026e0b3c8a7516392b6272a890c34f1bf6)) (q (ReplayFast.packedGroup 6 0x497666c8552a4b710bc2148c60a4b31d4c3b386fd14e9495e48d8a20a4ab163c2988e4b18e637aa929c017002a004c07d8325127a25747258539102626c28ded1bd080149463298ad4a49f1dc41d18832a49b16e42b347818f061e04038524b87120c6a924c46108c6312a923c3b3076a01c2922c721177d490e49f87f8a48314cc91fc5f91bd541f6298859520f948f63908b5aa4772494513882aa47314c42ca80d91336155a91bc527092948d620d8470a46714e449252318b3619447e9522f8e2a2d6a916c7970fd148ae38d8c26a4531c3c61352278b2a37b2637cc6f126d48963878c18a4470e4481142ab8556070c1324eed879a0ba47768c52a4430e940d58406a43f0c9490483cb115948763fa83048327064c0db521b897210c2500cb010036006450052198daa0bb44924c5f83b2317a90bc3a70ee220aa90ac6d505da258a909c35f065948360208c67241948461cb8603241f0c1c66c8554a41b13bc905c18b1891482619282b1064d481e29d84530aed481606682ef060d34ae2b3856902e634aa901c4411a9d480600d801d008947fe330890ca3fb03242b351fb806600dc2b651f98b0e140c6b351f78b6a167c5f051f58e5a2c9a8b5c661108d44c632e8bd8a1cf14cc2f550738a0e1f2a20ac73517790e4e0ee8393197e2d541e3841520e6293c56f839705d628d4519892d1a2e250c75a882b227a0dec1be86030c2a185c3a98767111622a48988b4e991716b406c8de519160c1a20aca9b149e2b7c34a916b16ae10548738a3320e547260df827d04cd10565a38a9b149e2b7c1cb82eb109628d4519892d11b6345c4a18eb5105644f41bd837d0bee05443b587671a22222c45488a50bba04dc46188ff124a07240f2888319420c2c20a80c90ed23c6408a81230af22d228b5ca4f15be1a54839839705d628d4519892d1a2e250c75a882b227a0dec1be876b0ece054444588a91a22230c47f85dd124a07240f2830506160d4c3b451278f4a3b9622b8ee4a19707040f250658b2614c42ba8e510ffd3ee683f8304997f0e4c0ee8fb920ca32fc1e383492195439e1cb82eb1a2e250c75a882b227a449c1be876b21a3054468850cba2d6434486591f521ce253c8e450e79d6a185c89e8615115224641cb882b0eae180c1758941199a439c1bd91e5000e099a865d1f522d6432a8fac2eb1972360c4a891c8a2d71c6c58350df83a63afa865c6952196434651688972391432e1cb8eb522d619748938aaf21962aca7f7c0c101d532fe8328acb14fe2c3c1e38fef0b8e2cdc5e6834f197d3fbe5878a7f159643441a48cbf872e0bac65f8a27144224b44a08ccd19420c1c7f7837b06fa21246aa81d501a606141578edf0106220c48c90de997f0e5c1758eb51056185430b8cbf1152319c4fa91f50ee629f44948941199a0dec1be88491aaa06141578c48a3eb0bac844892d21a60c1c0699144a113251451a9088a1a343441a78b36a1a32f345878a7f15960e5c175869523ea289c510892d1282333465083071fde0dec1be88491aaa075406480af030a0abc76f8083110647bc48c8bef04ce178c86851f5979a2c3c53f83971d6a45ac32e90cb17bd47ce09591cd91ba26a28c9c733175541968e69064a25b1b644925065872e0bac34a8acb14fe2c3c1e3884b146a28cc68b89431d6a20ac8c8837b06fa0d240a884c9115227d4452892d072e0bac53e8ca1060e1dcc0ea80af0e82220c83290d31a21449e3318661072e0bac75a913d0bb2181c304837d18ce25246248a3b23c9439e1cb82eb128233341be91e51aaa0614896508986f61cf4424505f8c0e1824824501d9442256c2f449c9929228b23b4c1370266037a1c9c1dd23261da45ac8b55139240742e08b490cba0e4a817ccdd124d4076323886d15362b7c1758813078e0e2c8178b4b0cc2198c32e8b4923e62d1c299901d1252360c4a08ccd123625441bd91e5109207241ff8c490f360b5c873501d8716449a4e4c2eb078e0e2c4258a35125a27242e38b1f168e37561a58dd4939321b4817838b078e0bac4258a35125a0c1c06491d9203a2d1a3b4d19305d6077484489c915a62c5c61283c707160d243b449c985d627248f685c70b82204c82f8bc116560e2c1a491c91b12444a8e4c3c7239147ce436862f23b2327c36380c102d203aa82fc2eb0cce199432e8ab715f60f1c1c583492392254c4a8894f125a250c66689a3060e3fbc1be91e5109207540a68c490f36417a4e4c2eb0d2a2b2c53f8b0f071647b42e385c1166e2f345ef91130cba27228f8c41b089547be30d8566916f22dc33451cd869247328f6c86d100542261e3838b0692212c51a8a3b125a225c84451eb908e38e43cf8c10a3d3172c40151939f722d548c98b56a3cf19e433a906c8ed31da48e451e587b21e9c4244d218f1e34828f1c1690d99476e01a80370df917ce2f991daa3c300cc01b8a650c5e15b22f9c0a5015217cc36651df8da2246a8eec53305d6034c09b88aaa3b7029405486caa3b318bc2b351d7808200f42bb51d590262bea8e9c063131947462f885e9026e04cc3008c60a39f229c62489c50cd214cc633842b0c02154a8e6c3c72392472e834884aa22f1cd45dc4fb99f72445a3b4c95312a2253c4968943199a3fbc4d1837d0ed20dea8e4c38b20e9446e51f8be8a22f4654611507d81b2) (ReplayFast.packedGroup 6 0x4c0e019803507620c6a980c9d325ff03ec194528fa51e27e2940c017002a004c9408a59078226cc1e6881b15194a069419280a5fb165472552838496295419b8ac4a503092c52a8033002e00540098035250224e449f895314364bac542831906360d8c1c489b713a610041ff82d903622a046dc8a70a503005c00a80132502254c6b2928313f24bae5268017002a004c73892eaa5072964191824b2506295297dc60310594be64a88d17251a20b2940ca590646092c52a8033006a0c6c1c49280a5ef14cc3018554a50700cc00b8015002600d418c83632505092e1258a4ca0e30e7483852f5873a0c14979c28307fd4a0694083fea5e3183475a52ef8c1a375a976c8fd03c94bae78e8a08a5d32544973cd171bad4b962d487fea5c70b241f952e18bee1b1a96fc3a1079a0ba419c8a3514764b764968939112e0c14191822925b53fd6301865d1fea375a96dc3a107fd4a2e1748339079603fc192514383b6450a842c39f21094a061668205006200d4116824f14a135863ff8d610801433e33284570ae537e619c83c11bf138263cd8848806f00dc0189280849729641258013002e005419c82e9219e27e49458a0323063822969c42911054a2e0098017002a296419c90cf13f2092c2fb92d325154b564258d55116d4a2e1748017002a004c645928a8497005c00a8013219e27e452c83390496299406c85ad25aa26c42998ce6a5ab004c00a801714b20ce417490cf13f2092c53291831026280a8c1c3a11915092e1258a71002e005400980370066460c4d8861b0ad5460e8c192d194b20f345468013002e0054956c3c12543206c4d951e18dae249a8c1d2a123c2460c54651e18a8a092c5388017002a004c86789f914b20ce46708a35193a35941d087ff140616348f052a1849629c400b80150026460c546865d2542282a8c1c24b14e2296400b80150026203c5018ef901de03ec67c8a0a8497005c00a8013219e27e452c82fd06ce0ba419c8031006a16cc0d88de5141e286c62d889723060c8c2028205059a092a8c1c013002a005c8c18a0325aa29628c1c017002a004c86789f90b6629646f28a1b112e28647698a111b06345c0d8869505d20ce41d08f95060a32bc70083c907964a340d885b3148e29040138a1310661aac2729182a19f29641748339002e005400992ad14e24b445019177219e28228bbc3a101b2183496550cf94b2433c1e583c90026005400b92d114060e849568a7106723c7495a858d0b9229a45309177144e4a346eb52d98ca245628bbc0fb05d2291c5208027125a24e446d9205060a0c9c90381bd10fe45dc62484571fa5433e0098015002e4b4450183a1255a29c40d88a5905d20ce486784011412254c95a893918ee29a2968c013002e00549688a0b25b24ab453892b514ca0c0c96652d994b2005c00a801325ab0f0496652d387164b32968d2ad14e229641748017002a004c2cd92d114124a244d885390c923a644078a8ca5a3296407d859b03620ba419c8a47004e0364298812711aa234c66a8d8318b622146f68307064a482486485770c16183c1ce920ca55b29641748339002e005400992d314d203ec96a886d255a03642ca92d11c76266c18384790c8e17dc49889d91af6172c09392d783421b1a23cc5310b2a036423c52d594b24b4c53480fb05d20ce400b80150026280c1d092d50b1a171c2e58a6514c203642988479a4720c1c4948931110a35ec23c52d58026005400b8a03074229649698a6905d20ce401b803325aa17dc4cd85691411266e06c8595133637b296ac3a114b24b4c53480fb05d20ce401b80330ada299406c85951c760c1c32389291262316c6bd8325024e0f340d08a8d10ce1b1a969c5c11e3a299406c8a5905d20ce496883071b06200c4338a8d079a33ea968c017002a004c1d0838b259f280c966c81513654b2e183892d2593289c6eb50d78b56435a963c5c123d94b162d58a4ca58704a449a8326a583419c41552bf8e5626da95ec7af11590f7e1ef83250312212a95dc0af02714a369468a70a2770e9c89d52b987be03dc1924e518ffe39442bb5289806e00cc9444db9806e00c49408db8a56f164c3ff52b58b7a3c72959c6cf1c89494e52e83d705e2194c929424b84964a0a958c017002a004c2e085cb14d2274c53092af885a48e2956c017002a004c50485c723c14aae30a8828894b103425252a99a32438a929c59b24a54a9e4078a02a4e749cc49e52118a664842952c5a71499382650485f71c114a8e22d8f48a423036490852a18b723c7294fc72114c14a7648d8a0ea5371c3c53a50c7878a431a94cc3db1f2d4a5e1a98c8a898312fc2608e40a52b05740ac8e32a5271e9432b8846a24f199489352918c922412947c71714f14a0e94189b6a4b300dc01a925887bb0f747cc8848a51b005c00a80130bee1834945ce0914114a26312856aa50f0f3419146e79a2e20a466a89630dce154a942c20918914a0e1068a78a503149c24b527fa16a23e40f1527d8da61b5443e525f802e0054009887124bd49ee38a89b6a4f30b6451852778b9636e293ac92724e725747a452718e32009271dc5310b2a036471d8e4aa4df165474c526d8a6237747628e88a4d7163c0d88d711bd949a636b8e44a4cf0e843558eab1065499648292639d4e2732930c2b518d1497e012870f14f1))) (q (q (ReplayFast.packedGroup 6 0x1e0600987809a57004c695506d802641b27e5c0131f950236009808c8117004c045404580260112047c013011d011e00980469f8b004c7e24049802601227a2c0131e89355e0098d569e87004c7a1477b80261dea79bc0131e6d35fe0098d7e8c53004c3144c9980263262038c01300e14a9606c81b1004e29d4096910d113a0142950c65d108d4a7e26684aca5370a54172528f9f5a254a946c6d712490a461488270a513338c566520b89ca482a8b2c5311d313c7632986a290670e844194c5f885e10a462f4a718aee13bc2ba4a4983421b2201bc013008e011417482eb140e26544d9402783b20bb4184401781f6049a00ac2b1065d004e78e80270b1a005c00a8013254a29c44e392c513b200dc5244f1d8026005400b80271412163478e4a79a2ca3282013c02714f14a0e32e8e38a4f71f7c3644ad190da47a253ac39d03c20c324fcc45b13af14e43248572804f2b4453a8017002a004c01389d724f60d844fc527b95a229d400b8015002649ea93bc0f924ed4a0609a83c5031949de32f90c8845704ac1158404a4b306ac06b815ea3b70ea406a830c9b8f19944864a658a7229926dcc7a91091346e16687ea958b03bc68d49f98e2227e2532c65d0ae929660d8812693af004c00a801714b2005c00a801323b629c44eb8a0314bb21b440249d7a3b629c400a8013002e275c4388dc693af476c5388017002a004c4eb89d90b9620324ebcdb914ba29948ed8a71002a004c00b8ac513ae0e845688a75085a203495887f713a647ee06c8557133a265c4998a27061a1bb46294a8d8c1a2a328edc8050026005400b91db140621ac00b8013002a371a8edc0150026005c56289d714ba29946dc860d1bae289c4cb89d3151b45dc534c7f71bd5297600b801500262b144eb91db256a29a44e98a5d151a201492c8a710362194c8fd886b14064a3492fc6a51d56375a92ccad124be29d28fdc017002a004c01291db14ba2a3440289d3256a29a434a81b10ca621dc94489b124b21a9435485f70a2e47ec2e489d8a4b314e401389cf1396236c666857524960fd607783f494bb005c009801523b6274c56289d724b229747368a0294bb29c495a8a69002e0054009928d14ba3ad49504a5d836228ac7698a5d0d4949662e38867100d494e1e88c68a497197442551db802e004c00a8a58a2e314e4324857494b329644fc4dc79492271a6dcc0150026005c19b8ac513ae0d2c4e94a858c1a3902540c5cb0925297600b80150026192440c89b0949329240124a5995a229d438889c694ab14c42bb4a4995a24a6a523c6d90db6220a520c17d02fe212a46cc1b70d950ac61628220854b0ffc415824b9a2e254201ac35d063100c61588030806707140de830480630a941ff4027949200cc00b8015002600d41258a552506009c2c68a4113f2291c540803114ea0c6c1c491db0ea623645118a028063005c00a8013148227e49688a59004e163494187ff141e286c62d8897150a0ffc20082cd14ba27646dc8a691b8e00c410293009b8f005c00a801314824afc4fc4db9804e005c00a80130b7e274c0d88a709aa30bd429b8962806300c401a824e950b092c52a8033006a492a530c6ab09ca146252ec013002a005c520872913f129460568c60949b10946304a47802e0054009928f1483005c00980150496295401980350632274c1b189b7004e0c6c9418a59149a2a345288a030762290453492531b7129061258a55006600d418d8013002a005c5288a030762297452c82f1079a0c644e98363136e0e24013858d2506291c52092b50b82170c5328a7114c206c4026897712a625444a788d71272250c666812b025a3f841ef837d1aaa212c07980d704123542528ca59079a005c009801504962954019803513a60c6c1c4802725062a1450585c114a229c2542ca85002e004c00a824b14aa00cc01a831906c626dc01386531b7349dc5384a8594b20f3400b8013002a092c52a8033006a274c18d8389004e16349418ce1146a28ec46d8897080206c453885c10b8e29a453280fb2191293652c8017002a004c9568017002600541258a55006600d44e9831b0712009c9418a4d141617044078a71140629460d892f90801293600b8013002a271c1258a55006600d418c8363136e009c5268a710b964a7a526c017002600544e38a5904962954019803506320d8c4db820d2506274c07d83291272254c18d838922e1009e0098015002e092c52a8a5925020bc44d9930314064a0c0198035260a2a341e6802714e20c6c9468389105a28b444b840103622932013c013002a005c1258a5514b24a0417889b32606280c019803506320c6c1c48027004a294492c882a94a329649828a8d079a4a0c1258a55144e28b46b2889725d60ffc54282d906c62942013c24b14aa00cc01a831b07120c6452c9305151a0f340098015002e4a0417889b32606280c9418027105a289c5108a2d1aca333444b92eb10961004542864703420d8c4388ad10d9626dc6e389c6804f092c52a8033006a0c6c1c483190026005400b8027150a0d8c6dc89b6804f004c00a80170496295452c928105e226cc9818a030bee47ec53286150c2e4c1454683cd2506291c520802725d628445078a1b1a2e333444b882b10923554425840107fe0aa40bf828718d14c160098015002e296494082f12541) (ReplayFast.packedGroup 6 0x14c456e85951b222c640438085011204f430b86030c2a2bf444c8b1510ce21c458e8b1119ae2ba47498ae504560e44777422b879a0d0407d8a91013229141158d1710561d4c3b3876d160a319c6968ae105b20ffc4a9894f1272236c64083291bda4a12115c3cd068203ec46a893712a22684519832907fe392c2bb8a71109200c416b879f04553a4e1a080d907420ba4637935499af2c2444c8b1510e22c4474b83611012172c66b4681814e028c19b835506962b845728b090e1e1a0244ccadd06b22262115c09915222914450921f05e622a44838c67241a312419481a50456085244cc89918c62b742ca87ff141e22146668531163a37b47498c6315ba16546c88b190ffe28446c1813d0c2a185c04c8087010a29140448c670746288c9b1877105162c14584871f15c234b489a8ef181b20c326f6c0f90cce15d244cc869113135162799128990322146668d44831b07d418d413d9902318c2988add0b2a364458c8099148a37b4588887110d22c5458e83591ce2339c5088a0f1436033c06b8cd51a2e33342a9882d10523494263828d1116319c472813d031a3a4e5848a910132371c6248e53879e1ed4424418d81f2199c52083d1031937b656e8e531bda2c744338e639ce22c526f6cded15e2318c2988add0b2a02a40518e93162a09fc2e59333092e125421184511cc537b604280870112320457e8c630a622b742ca8d9116323c1c5828ef11052289c4cb85531bda108c57286fb03f61ccc5704ef18eae3bc2729cc630a622b742ca8d911632284466a8d170aa620a421187530ece3932640cadd1b222c647298b1d10d2219c5888b150e4639c41ac8b051422345c41487531901394e05285d30aba02a4631856f0112021442186930d8a19746c88b190a622b742ca8e53160a3bd458a85cb10e22bc47838b109deb2a4404c8a451ce20d648e74e539b222c6456e8c630b2a02942e9855d015215bc044808510861a4c362865d0a62394c58a88731ce228449a48cd5161a154c3bb8c7e9ca7318c2988add0b2a172c4388af11d862c42631cd91163202a40528087010a022457c8e5318c62c542e0933b0d8a219c43886470cda2c745888afd0c062c243cf8ef5108d4d9e51a8a33132e345c9b2c55310524d6e2118d58a6af0364930cdd71bd336a497b4c6398c637a28e7cce71422283c66a8ccd0aa6211c21491109d4b180c8cd4c6395ba318c9ad85ad1ca62be46c88b19152202a40528099010e021452280891d4a16fc36286470cee19b458e8afd0c0614cc3ff8ce71422283c06b8cd51a2e2584666855325f620a487385e9108e212c25c92609d4b2bc456e8c6326b6021404380891d4a4d9457e8819163a364458c85ad0ffe28646bd8a0f199a284468b8cd50d2a2a4404c8a45104220745768b0d1a4a0e441e38eeb0f621ebc30b8a2310961d949ab91cea6cb364458c8c818a66180c2d687ff142233546405261851a060c276926098c70e2456e85ad1ca62be46c88b190152029404380850112397c3ff8a111a2e4bec57e866d18c61b129b0c4490ded3a9656e875326c20e2475253638ea636445118b189d4b16b46c88b19014e028c7528a22988f311c3ff5361a6b61d4c56e85ad1b222c6404380850112288c3ff839114222bb468b88290c064d7e4108afca6bb0e44415535b95ba0cdc1a9835b15ca332c570535987460ffa9abc18902fe049c09580c901b201345728ae103f60c6a9a8c79b1dd536466c8886d26a22c529aac3cd18ed3bfe16c84069b233bfc6c88b149dff17cc2e58af11dfe2bc46e28f0aa6a7377c578535190de2262998c0a9014a1b14336933115f1354e18c80c11e6d322e1a98c8b01b2354a0d3c1a70d494d3e14383fea69b18942ae534b834a10024efc9df0ffd3a9619b835306b63a92751cea315c14d2629986031422283c68b8961199a20a42f4873b108d4d1e6928aeca3a7474c28c5345930e14629a1c087010a02243068603160219c457e4f058eae3c129a0c24b08014cfe0d88ed6a67b183476749e393c62c4299dc5c10be54ce64b1893718ed4cde29c900324954cd644382faa6634cc458453338152029432386530d8a2c02998c56f0152028c044871d15e24cbe24a9235092d4cb61c88b78a6570d8440253298eaa1d1a993ca3b112e0ffa00ac0150661373e0b88dcf004203b2992c3c105e228c4991cf9306f54c6e18c831502de4c6a990c315263f0eb41d78070a63b0c6418a86f90df605bc26c931b853a01c21cdc829105a1dac1cd88a0a6330d8c02953178b9a014c248531592be28e2989c5bd0ac94c4626d817300e1411e29f9046a22325842f490e7109613b40c180af029a0ad44538edf18922394441911102724c3e17b8962a02f17c42f4818302a2405a986c8410ad61bd418d530b8a4e1714361450fa1021a8c352850f02aa31a2984cae90036006400e8a06a60b4c1441693078d361a5c6b05305944e28b46b288970ffe1a7420053039092355452082a918914c065258adb11514be66a882f311054bae03189f70ee54b46374921c93a72b7400d801d0032274a959c2e925654b16174833906454afe0d7860f0d494ad65b0871916e14ac63cc8b6ea55b42341918325041a03ec599508d97b642345cb524785ae31a28dcc40b2371004e0099246a3cf004c8f3520180264802690c0131a41)) (q (ReplayFast.packedGroup 6 0xd845748e9d07423bbe1e68c9d19c13b6600f806916022c740448087010a3a5c3e38b151daa44d405380a31012094c2de822515f20cbc1df8da114663a9e68b88291d863a9c5764ed58be62c1405380a31bf91f1e0348b01010e021404487c7226a2b742d98de51422345c7bc8afd1d863bba486c65712191f1e2f98b0516121f1c0348b0115ba16cc2f98b051d2e07ec76a856106320c6c19b838914453b562f98b05187a3a5a768ca271aca454275dcebb10a639826fec1fb1bf93b0e1cb882a9d773c640608c9e9d4f01a45808087010a02242fe935e9d2f2b8474b8b089d3b09fc0348b010c8e194c57c8f191d76327a74dc3cd25893a5e2f98b050e3e1c8458a8f0915e13a569af8aec9c4b16648b84e1d84360cb26fac3c11c3936f623192308f73100420382a705b517ce3dc85f31c5d1ee67128b110be62c746fa88650be62c7437180a9014e1fbc3dc8dbc9cdf007c0e58f369ccf0ba41934e1785d23ec26f3c02101d518f675b88488be717cc31e8de715f1385630688288c7b38542b78df51cde01a45808add0362194c2f98e171bea399c57a879700d22c0405480a716121e7c31e8b1116321fac306875324c61a92733c58d00d22c04043808501122c243d4863d161a2c6440f881d15da2bf440483c7206a399a746c287051a101a73ac4c909861aaa739c28505b5398e32b91589c2f37d42f980691602379c57c86530dc6019c58487150e1e1c4c5708b1115e20d8470c8e6f142a2bd4101858f1c6a21ac56e8b190362183476b8e229bcf1b8c0338e171bce2c54584871515c20d8470c8a150405385e6fa835f1c2e202272fc34b1519387e2fc86a49b23163c8874975946a236c864463d8f3e2c44435863c91230b3c45645f38be62b8438a8b088be72ba405480a70146021c7128b1112ea1e5c6f38b150fde1fac4358753163217cc4484d0b84a628541124c378bfa33dc4f145f3879a17cc5138c52942b029c05182550396094a4f1c64d19c125d66fa8ae9079a212457483cd014e028c0438a350be62246572836304aa094c0f682248be724e4496827f014e028c19c82e9258a17cc448820515ea2be41278a151e31224619c82e91c3d17ce49c892d014e028c19c82e9258a0814746455d9d162b7209ec6a90fb2101208cc3cd1352236c44b89cf146a2242052c8db146a33aa034c13d15ea17cc0348af1014a2c544388f0913c5029609e8af500d22bc42e2855d014a02a43628119011202149988e750d250466054813d15ea01a457885c50146125c2f98869162204f457a806915e2111474d406980d2046458e406980d22c5472f8d911632342c5768391027a1a5404c8a45078e25d47318af892eb04f457a8d0b15da01a458a8e5f0aba02a405285b90d8a191c56e8e650b6a338a340c157080104660348b150be621a476c40699b222c646858aed072217cc2ae813d15ea02a405285c710ce21c43628b1d1622191c1e38e7315f24c4c78c84230d022ba456682f1146a28ec49c8975112e01a47eb8add064a1004077811d0232161c22887d9090101a65748087010a019c0448069186e0ce489a46819a162bb42f98867163a0f1c052855d015204f457a85c70d8a191c4388b111b222c641c88e9715ba2b8434082d923960ffa739cd0b15da17cc4338b1d078e02942ae80a9027a2bd42e386c50c8e21c45888d9116320e444258a3b112e3a5474b8ae105b239cc1ff4e97827a2bd42e38dba9d2b342c57685f310ce2c741e380a50aba02a409e8af50b8e1b143238d911632212c51a8939125a0224042856f0d2647bc0648391010e2ba41788e9520b644d274acae900ce01a461b935515b9398e2ce8d6114461ffc56e81ab1422283c50d8d17199a225c692924b07fe13241438d109a1717cc6858b1d10d2219c7314d0b8be6376458a88711622342c739c68115b9342e09e8af51bb22c542e385f310e22c4474a80a50aba02a409e8af51bb22c542e386c50c8e364458c8d0b08e6021c04280891e3203244238a35146624b468b8e7315d23a5c71b91349d2f157409e8af51e324c4c2e380891da2359c2c34e73827a2bd42f988711622171c6c88b19103e2c343ab8c531df538de1d08e3185d20c1a685cd0b161a17cc71b8b1d10d238c45884e379c6e342e3cb8e730be621c458a80a9014e1ca46854e798a7219746ee4e738be62c4473c8b1d10ce3b52731ced9162933b6304860718cd17ce09e8af50be6171c6768b148abb04f457a861b0ab939364258187830e15d26f1cea71341377e1d28cd78c2e20b2631c6150856154a44cc343065121661689246827b2b7444c8e6310b22c7409e85f318c614c456e85951b222c6405480a504fe172c3648af10c8e4d0c66b89a11bbd335e298859519aa345c2a98829084610b43a98e4c8dcf1b9c21948999422216458e813d0152029444c86c91032157244ccd1710b22c746c88b192686206c9a34859827a02a405380a511322c4466b86c90c8e216463180a9014a04f466b86c90c8e17cc2988add0b2a28d44cb88db1aca15d42b984511bc6172c9a94de38a622b742ca856f0a8a02a40518b150b9e1ffc08a8de30aad335e09e827f11322c446c88b1919ae39cc58a4cd78bee02a40538ef691333a74631813d0be614c456e85950152029413f85cb0d922bc43238ec2845703bc693413d98c6) (q (ReplayFast.packedGroup 6 0x21408c913515d20ce458a806916022bd42d287ff14222c24570438595ba17cc5828ae9070a074c37d8423151a02240438085023244d45728af11e122bd419c8069160203640d8855d0b862be429880fb0aae049c534c8dd133915762f98b0515d20e140e986f900ca2c6441a8802870b01a458085f3160a019458c8089010e02145728af11e122bd42ae838514d115760448087010a046489a85f3160a2b945788f0915ea0ba419c892d0ab929a65468069160217cc5828089010e021408c913515ca2bc47848af505d20ce44e78add01b206c45348cdb0d4a23542988647024e442457c4a8d80d22c042f98b0515ca3564578406580ca1d4c5488af50be62c1437c81d315ba02240438085023244d41d0806916020d2c06c830d19b22a32685c4230dfd2c3605380a3010e342a534cd8319aa02240438085023244d40348b0114d23a2a584ce5501312a465728af10be636b45824a45888a15aa04ccd8319aa02240438085023244d40348b011522026452285570ab61fdc305860f21760c2208ccb091daa2b8408c8b0d1d520cfc5744b09962a17cc5828b091c5e34b473e4e2f9c9e3b8a6e2c2f114092c761eb8fe096230e24064831682332c3408c8a351aca3b345848b0d1d522ba476a8ae1023228d449c89970be62c1438d8b1d1622108c72786f6963b17cc5828ae515e23c2457a806916021c6c1068b111c9e37147d88b1910ca183458e85530fee4a1a08cc119163238b60348b01101e38b458e411982322c5458685f3160a2b9457880650ffe1d4c50886f70846111474a8af49bdf183479c43858bf238f208cc38515d22c342f98b0515ca2bc47848af51c862be42988add02322c646f78e4920b504662f98b0515ca2bc47848af515d22c340348b011b8a2c4471780fb0362194c08c8d909c872b94578838515d201a45808087010a02242e188031c86204c42f8afd13c62c72721c5f3160a2b9457880a90146170c24b838515d2108c4018f0915ea2c3403480a7163201943a98e9512a23bd458e8877079a390a586cae515e217cc582806916022c3458a8d599e123aec57a4385870a16345868d0f16292c360348eae870b17cc5828ae515e2443c22283851ab22c621c2c5f3160a2b9457884450dee17cc5828ae515e211149a68d4f15f201a45808e4f070a2c445868ea71c5d35666ac8064a21f443c58c80650ea62bd40348b011d522c542f98b050dee108c74a8a1121c53a560348b010c1a021c042808919aa345c2a98d250a663a52887cea9162a2bd40348b010be62c1404380850112443c4098afd0bf21ffc5088cd50aa6108c37d86f703f6393c57087311621443e0438085011214cc71e4ea98be62c145728af100d22c047848ed506be2bd44028ae11d222be456e81b11d52273c4ea899711b6225c82d8b191b8a217c5888b1d05b236441fa908ea0b717cc582806916020194306875318fe3ce2785c01f03ea3cda754c0691602021c04280891bde1a9430685f9163238f64098afc9bdf01a458086531c7a2c726ecc3a11b7f0ce47544ae59bde2c640348b0115ca021404380890bfa2bf46ec8b151e16393c7d88865014e02a43f5881d0f952b966df8ae5146536fe6ec8b151e16393c7d88865163a029c05487eb0f2e01a45808087010a0224775884715da19349af4ae59bb22c546f78b191a2e375c5728ed51b7d40d6064855a9ffb17f46924def8be62c147858dc51bdd3ec605480a70fe13eb632685fd0d453bee182830d05de037a77bc0cd061138f60348e3d16013a9e3298e38870b17cc58287530efe0e12751c5791d3b32c46d04e97803e03aa727c5f3160a1d4c3c2838580ca2c6213fc5a51f59019e5138ffd1455019613f8af500d22c047518e9d144e359403290e31629019674e8a2711b6235c4cb8ea300d22c0474b827f15ea1834412806700ca3bdc574835f1c9e2be4298858f0aaa032418b83bd00d22c041c2881b1a4e3a9c58e4e4f95d20d7c76a8ae100d22c0403380651d222b7457885a703620134096812b1c9e03bc1de83851a4d3bde0348b011d463a745108ccd145a225c043808501123bd458e89e315fa2084576839112ee2b7277ac0691602206c57683c122f22b72751ce97066e17cc58280a701463bd458a83571d453bd676a8ae106aa2b7274bc087010a022489a8e971db30d2c56e4ea781de364274bcea704fe2bd40348b011d2e3aee2d38adc9d4f265c5138e9d84fe2bd40348e1516013a5e74b8aed0112021c042913504fe2bd456e80d925ee4d7a74bc089010e021489a827f15ea01a4580860d072e0bac4188a27125a39541834c478b4a18346234a15872e4b024d6c0d906760c1a3e3c39124f109fe0348b010be62c143e38b151e122bc474b8add0b62022404380851daa44d413f8b091d763c6457c845b0ad610fc77a8b1d0ca63a7450a89ad1db203bc2bc8ea713413bd62f98b050f8e2c5413f8ebb1d2e3c6457c8b091e122bc422d806916022b742d88089010e021476a913500d22c0404380850112206440d881715fa2bb477b8b0c9d7701a458085f3160a1f1c58a8f0915e23a5c56e85b10112021c0428ed5226a09fc584806501d63bd475d88191036205c57c8afd15da2c3422d8ef78a72192417592689deb2c7474b87c7162a3b540328add01d6030476c8e9d8112021c0428ed5226a) (ReplayFast.packedGroup 6 0x1b3c691505f96fe42345a44ced87220f1c692935d08020ffc30386092622319c98147a59422283c68b8ccd23ca33b482f87a522d5417e1ed913d20be22b41cd4ced941e33348f28a111a2e44f44258d550cc622b46248ced07354ea60fa86f8a74f1c5c5ef426f84de006a9d2c71717b54e8e24e8c689f9334847e453a186d20c529cfc6d11c161d74764539d83de35ca9a7c45b1c8927ee4248d5513f54c46146934ea5e70a2497950ab999e3baa812d02521562d3a812c711204901960329310a633019498c531b80ca4c6a990c06526414c5e0329316a63b019498e401380ca004a8f3c06523cd34860328d208f0301943c04d2b80ca34aa7e5c0651f95006e032801a8033019400c401d80ca00727edc0651fb53d160328f449aaf01946ab4f4380ca3d0a3bdc0650ef53c360328f0c9aff01946bf462980ca18a264cc0651931014e032805280ab019402a407180ca01c294ec531253a4ada9cdc0650c4e188c0385399901e204c5fa53978696481248bc065003a245a1b3c87f18ce0bb41b3539580ca3d143c9539380ca07ec69686fb09b24c6a9c8c71718314e3e1e68c26a33f467c5c1538d90e2341a9c5d24b0b42338a98fc065263d4e2614c938782e60ef29c2d18b04964d728d6cc41078246b293dc7dd24f54586032801d22c14e0e03280130f0a3d429c0c35916654dfe2c2937d8182043a9bdc5670ad61714225537980ca18b43188070a6ef165c6ee53758e4e2d0a9b9c5a716494dc63878b9ca6df1c7c5a1536d80ca006c00c801d13654dae38b8bea858322fc4654271858209c29b4c065088a451c37b86fb154a136c14d807089fb13f420f84aca6c7042c19a535f83de3f1a9aac02102214d4e36387e10d894d360b481b6a6931d5c5b753478c0620a29a1c71116d54cee2358582a6671c3c5b553318a4e1b12994c39125f54a169428b6aa5f3240447c52d987460b5c1ff51ad9436225c5078c5b1422250c68b839105e234949ae913d1fc20df41bd84c902a21d5c4508031038646b295dc5ef0bd2061495d52b185ba1fb2942c71116d90426084808a9e3b18343298a0d0b1e14c451a8a331472265c46d8d171da639047198573105220b478e842f02b2118c3b891d2a4ef4cbc124c0650492014a934c24b1a49498e178924992c633ea923ca3318ad0cae1eb82f1065548c60ee8b5ea43f20a46778ce0a43702ec09c52118e4a2d82905ceeb19de4d72900c5c10b0547461eb91cf92c628cc42851cb9d62376a8bbd17716d9460e8208b76a203154c8808558a08341045b751778e2a2cfa8acd35d225333bc732510f8e262d82884cccd12b6212c42385e9056a13b44fd51018b2a037285dc2f120b53b6676c8b6aa0e32d7c1788b5c9c7f163c71f4ed59daa2daa707c3391c1d41b6367860d0ece14c482dd25710513ec65d18b9d0e1e2e7a7d0c33906922d027c5c06b0c893d1e5d1876717393c2606c8a149deb2d745908b5f1ddb0d041e091789dcf1c4c3878bb89dc72dc45b6871916c13b665b88ed58e1e2db2766c0650032480275dcbc91d5f2db45fc8e5f16653aa67b08bc89d4f2dc49588b6c9cfb39f474acae5182539f638a870f16a939566468bf69c9f3e2c5e2860317cd38ee71d8c051c933024721c719176538ee71d8e3d98261c4c5dc4e3b8e1e38be3928bb49c5b169c0d88d711bd5386610e832c94b303641a58a589b2b303465a8c169ab3172c2464c6f98de31da65fc713177932d63878c249917019400d801d0032280a62fc71516b11136249849509a2113258cc30316752c565da872518252c3615d825296131c545a44b05858e0212580c10d0b092be62ae8b2a810b01940424af59f1620a2572c72716a111963f9846492e7089c572439390860e4a03cc2fd00f11f161a093548f870ba44b9463f8f8602543e2463b8c7601b431f4af18a664742576c7f525f12ba62d68c8a95cb210c65f4ae1805a317a56ec04124911a362ca868c87270bf41c94079908601e2548c2eb24212a361ac9182938f0ce47764973867638ea2f9c6d1265115761a59176882f165c96c43858b2a49da1b3c34920e10a4620b8972846b028490541cd8b72476208cc40d243502a61408fa0814f0afc88040a3839a0a4204cc0650036006400e89c681133c1c5bd408780ca3652042c01b20d901a65e88c2d1b222f8a032c089010e021408c91351db201942f98b0515ca2bc404c8b151e122bd40448087010a046489a8add01b201a449480a30619019603280a71631028e0448087010a046489a838b15da019440a8b18813302240438085023244d40348065163202646fb8ee68133019458c80a7125101a605185f3160a2b9457881d30df6111457a842300d202a458a40698112021c0428119226a01a458081d31c322b7457085a70362036404c88d5046a04b2054c5f3160a2b9457881d30df6111457a80691602019458c85a50ffe283c053cccd1c59028e05380a315e9029e0448087010a046489a8ae906720e1458a80a90b1a1ffc5088d8305d2019458c8ae515e217cc5828445269a1bec0e98f470611028e08c838506ce2b740448087010a44d45748339162a02a42c687ff1422360c17485f3160a029c05180d91d16074c37d82550846026457040a9870a17cc5828ae515e232d405480a3092e108c2ae811906ce2c322aec089010e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3cbc3ab8d25174554a68348eeaaa4f03ec82e552597f253145cd54cf9742307c5fd8b53238e2cd28fbd4cf23ee16845d65523878e2e4aa90c84b2a3f530c3d49512aa3b140c237551ba69a1b1aa8ccba307262dc2062c0c500894d269a48b70aa2f5054a7550f3a1e62ea2a8acba7173618345ca5513878e2e7aa04d409185554465d48c2d28e24d7287ad0f517a52b365668846a9633baca588b9aaa1f0f1ca86cb9b0ca62e5aa85c35d062954261bd9507830604eaa4fcbdb1c962cca7aecf5d17c22f3c2ca8b389ebb527c7ae55059dfe2d42133c38106fa0ab413355039972294a82fcb9716fe0f0482f550196f637745c354ff97922f045e29377175553f68198afea9f72f5c3068bc0a86350c45af54f987822e2aa7bc3c116f953d616c8b4ea9e70bc45c654f1842203f456e54ef81820112536c36914d953b63068bf89d533aa45e34acda9d61e7c5c58acd174553ae5cf8acd170d53a610c81d0a9cf2f8c5e88b751a522ceaa72c7671d85538e3888c16a9c307dc18a54df970a1c3c5c554dd879a2de2a6dc397070153662c380c11f89535e5f18c171bba2ef2a6ac3c1171d41c678d9070a9a72f745fd94c31b4153461eb8b7ca99f2cac2ce8b26a99b2ffc59c85a7179d532e5d38c17183e2e3c3d48c56a9930f1c5ce54c7878e2e9aa62c7a91dd5530e1e38ba0a98352744168ddb1e5d52fe5d38c0116ea469c59d54bd9dea2da2a5dd4bb0f3e1e6c60854bb98261ea460d54b997ba194c5fd50d9a1b22f62a5bcdb9282952d65f18b75171e385c59d54b397121d5c5c554b19c462e5aa57cba51d6a2dcaa56cc0317a62ddc7168b3ca957188403854a98e322f7aa52cbcb294a2f4aa53cb711d9e2dbaa52cdb91791528e5cb80fb164952865ca8bd307262d8aa4fc5ad0b262caaa4ecd2517394f8616493e0a9370bc494e5499a63e0c6aa4bd225184d52565c283471661524e6dc8098845300cc1145441974a30746148c2328822dcaa48cbbf0e3a3062a47c73d06f551dea10853128ed5236416860d17963e345e6548b984e2d6c38d8c18a9132e7c5a194878e362e8a9fac2eb27e950be5d28c2b285e2d5aa42c59d0b262eaaa3cd47917a51336266841d0891520e5d28c1d18462dcc175875727e952065cf879f174551fe6b3858aa8fb2e9c616839316e951ee5cb839316c951e65df859117c951de3ab8bdca8eb354c19854738052292aa38cc210eae309aa37cb9328db2e7ca35c721168551a65d58bc90e322f32a33c2eb07160df2a32cb93173e518e38c8ba2a8c307745d44cbb9976296aa2fcbd317522ddc59e8c2b05d62a32a2ec7a910a1516e2dc858508db160c766810b08da0122a1fd43f1cc940f681e8c1ea8b3006401254578b462f5aa2acc0f177e1c94613414581860512a29cab1105551466078bbf289f1c4c60c544d976e16a45e5544b80da01bc1de544987422daa806d00d181d511e38c8c24a88b308ca21cc150e322eeaa20c7571d8550fe83491c6a8772ac4a1d8c0ca87b09b40e8543b983e1d546125439981e1c8c6135437978e50d65e48715168d50ce425884928261e7ca0a5431974a2e5494b8b24a85f25cc5b9542d87d20f9c00d542b83ba3ec2a14cb9f284f1c3c5d1414582c60512487c2eb121d50965fc8b9f16da469c599542397462dc45fe8303166d50865e6853117bd507e5e586d71791467e8cf8b4ca83b2e5c2988b94a01340245e35411977a5044612541b86c60c52a0ccc0d18be305aa0bcc2d17c6194c6005407a80e2f62a0acbf90ca62f6a912d225181d504e6138bdf0ca62ff2a08c719182d503e5df940d925e309a827ce69209d502e5f28c031bde2f4aa04cbe10ca62ffaa03c65317ed40263068bf6a00f40248038b290b362f12804cbd720122f02a02c719170d500e24384d108915006626832287ab305c3018bea87a70f4c1ea8c4893e7006c4f94ce98ad61594064858d19d20c1a9ffce410aa614cc5ea53fd8a7219242cc8572a7f70be448d53f98eae1d1a9fbc1ef192d40ee099903aa7eb0e5c76189c906f94fce46f8138a7e316ec99d53ef83620e8462a87b8a7db087419a53eb87ce0fa400e53e98ad22a940754fdb803a11b47ed53e78b5a16a45934af1884a2bc29f2c3a108014f8e0d88c02a7c30aec3f649f3803200744f9511d835644729efc10b0b154f763f787e7052e0b8a9edc8fd1149346668c92faa7b3355c3f553d782d606da505c01d0032006c50553d5815a04129e9c73116a134561c891791a2a25429e8c05309293da6766810b043e3da402242e584a6094414982e4a79f0d7470c53cd80e24f2e2238564a793345c7bc53c79a3234929e2c1fd26361bf27edcfdb0b154f0e2358588a7831ef416f87ea9b3b367435353bf8a62391295ec7b125794be62d68de494a3180c2f74229874200c41ff830525ea08a410a92f903c91c2e1e6870b0db229426bec3a112a6289c51a92db0802314c6eb82872606055c6be52e18742254c51384011bae06849704ee19272249436c8ee0a77b0ffc6c48304a7770d8402953b98b7a160a9dbc5c91b754ed61ae931aa7670d641a18b22a7630d6459a41938d9a064c36153af8b9228ba528c3a106720ba44248a35146628ec49689391a2e225c19183251bae314c97a83070066056c2648a50a75b0b6484753ab92ee41a44f1508d947e) (ReplayFast.packedGroup 6 0x2cec5ba94c706055976b2e8b3aad6f2f7c5e6899b166d54f6a9e8b9cad6b52ec3cc8c20ad67186c2e38564ad632d349118b82a8b3006ca2c56af885a2efab56c719177d5aae387965eac9f0064b275229a452303ab2fcb551716597c49b8f2aa6e34dc45d156a992724ab2b53cd691e555a96329943ead473a0c194527585e249d2b50c95d124d5a7e2c8859f16515a76a0391289487116c521569b8e422d32b4cd4d30f5252c2b4bcc07299236e2b4acbd1172a2f2c5e38bd32d161d7490556938e422d4aa68d4d117295a465f287a917b95a3e5db87a9177d5a368258c0ead172f2c3d48bd2ad132ef4b43c72116b15a165d58721168d57b617b95ecad070f041814ae181b62b8285ed0bd17c15a066098b8b1e562d52b3fcc1117123cac5a9567d97ba31dc59a567b97f606c459a567983f600d2b3bc343171159d61ac8b2082cb0a640b28070ace744d46fb936cace3032467350db87fe1004151817921b5328e651813aacdf2e0c5be8b5d1bd62c8a80fd01f16d559b61e09308acd707dca85566987162dc2b33cb9f0e3a2e4ab32c6d72c2d598e7678c1095b31b5c56c4f47905220b41c88f46acc3304c60295390ece20a2b2fd4212ca62e2ab2ecbd117c6489c5ba5655acaa3052b2dcbc929da57e2b2ccb952b2e3f845be56578a7a195462656559e562e32b29c2f112c529f61a88a7caca32f442c98be2ac9f006c00e89bcac9b11844415553aaa6307ab25c2cd2c210fae04980950f7e0fac42e5009a982545480495530eba4d72b24c04d05b5358e09d8d6305b5591600c801d2c89591e65094bcab5301acad45645ac7e280aaf8cbbd2b6257c2b21c6a52c7959065f194fb1a4a2e5ab1fcd25136558f66928b9a95c3034c570563b946a58e649c87c4ac6f389c6dc489f913e25b2b1ac5b30b5a2f12b19cb690b662c82b18cb5f06a62c92b17c3cf1fa958b61a68b6cac5730042d98b3aac5345545fc5627978e58962d68b30ac470cf46ff56218c2220a2a98cc252a622e9ab0fc16902d60c5ab0ecb251a4a2ceab0dc70f17bd586629b80dca7f742d49fd887cac2f0bac48d5615926e0c8a500c01d1401584e48882aaac230e2c1a683feac1f2e5c1758b64ac1b2e6c1758b68ac172eb43298bb0ac132bfc45b56078142027435556059cca2d7ab01c6110ede20a2706c55b0aa6036c706560185d233eaa70c3ad29c157fe0198212abfb485c45055fb97363ad45b455f99a4a2e7aaf8cd251725261e4c395f0abef289c6be95f5879e494aaf9c3e307c2245aaf8cc490a3206a435355ef8b662b6aaf6c2f915b957ae04e809f080957a60ee8b9ca2c300648b055e78a461372af2c9850a31578e3b895e1874620aaaefc6570cb231246338613074a20b2340ca1b112e284468b83a50d0220b29acc2d326b1335e1d48cd6a4a7377c92952958c2e4a5441655dd90de21020c7c18f02c206daaedc5270b7e1b0aaecc2e912c5575e155874cabab186c98553e7a7ce2ca42da8baaa78b01bc9e255d3972616a45ca55d1a76a512ca8555cf86ae0d6458f55cd973e1ea45d055cb9dd62e52ae4ceeb16bd571e4f78a36ab8b185c30a88a0ab8703d456e55c18f3e2e1aadfc54714094dbe9b78b9eab5303a4ad455bb831256eaadec39705d60deaaddc17f025556e60d58c68ab6f212c423955d0f3e556aadad4bb109155beab78c2aab6356c45de55b39f0e375aad8cbab0c1a2ec2ad7cb610e422cfaad6cbbd08b62f8aad5c7bf10b952e66668d41282a36e4a5c4cf799ee2122ad4d39b0ad5569e68b8f8c922f006448b54ab8c3a52aaad2c1fd29313e2e0378f8aab472c2c5638a7b1afa307aad0c3a116e5567e1e390f2ab3b30aca998ba4ab372f1428b8baaab331c6c5a65597968e08345be55959bae2dbaac9cb511832556c95654d5a9aa2e9aac8c049008a1622ac7cb55184a30245d18b71166e077c1a78a78ab1b2e4c5a28bb51e562deaac5cc0122522e6a958c7c1256156265da85a91791561e5de8b590e5a3032ac2cb830c1a2df2aa9d55317f5560e5db872d16a55606ac08bad0b562caaac0c5910b2a2c9aabfcbb3178e16ac5985569908e1ea4ab4557d86ba0c5aabdcc1f17f62cd45b78f2f298632baa3ccccd110a54845df8be5183243d4a3c8ddcaaf30f045ce55778c1a44a2a90d521108d55d65b181df168d55ce5b78bcb17f6296459a5571909655a471c955caadf0f345c6556d99c22e12ab5c5311bb955a66708b88a4ab2dc45fe8bdf179a54dc5c59255166d559e5c48bdd0f862cd2ab2cb510f522d4aab1d4bb108d55861e68b88a45f48bc607555f983249169228b5a9d931d5c7648f8caabb4e3c5c5555b879a2e1aa9bd537179955661d08f8caaaf06c4599555598363bfc5a955538c1a2f2aaa8c01b043e50f2aa7cb0917b550f6a1e801aaa9b2ed42ce8bdaaa972e745a18715173d4dd69ba8b9c8d230254348554998be3032aa1d5431859551e1c98b6aaa8b2e24608902316a5550e5d48c19184e2d6c9118b90aa8330145a88a3f16d954fe7958d971a4954f65a79223170954ee38c8bb0a8af0f045c3506fa0de2eb4a2b8bc0aa7353b45e454fba9f62f8aa9bcc250c1a2ff2a76d4ed182d54d666a8e40a25344a469255339a4a33bc77555318f3e3baa795c20d1e5554be41683911bae2d7aa96c39107422d7aa95c82d1052)) (q (ReplayFast.packedGroup 6 0x96612c940baa725bc212cc16504b22e9c5e88c0d185a2f8ca0b8b750d9e49fe2988f8b9cca406c519425982ca1f342e98f8b04b220227c5cba917a6303c87a8b7705d618346eb86cf24ad096611f860d2db61b3c322921916bd08fe5ca8bc717825bd41c886530c2618448ac8771203d059611f82fd02ca2e7c53b8ac3182e2f2460c8c052a72544cafc8a27145228844ee899713de33346d08bdb101220742c685c301da413c6088bb523762ccc2fa875d085a0d5424c874b0de6154c12e826324fd059612c88090b862074a288165058b32fc6064165a012288466696972d2a5b2430696eb2a6503b607683170632512c0b242598ba63e2c5d38a8715a62c5c5e88c0d185a2f8ca0b94c70d9e163c2988e65146a28cc51c899711b624944a18ed31ff601a42b982f105ee0be495f80ef08c2118c5c78d27194e221c44182c511ca22941f890ef071a05dc1bf82591dbd3e2e7c5860d21172074b4a501f94c62bcc031898d1152248c45088df17a653ec3298e651476225c51c8ed31466250c51a88db078e163480f84732d4a2ca411381b10d52100c28c808105b5407ea7d95b129fe116c3fb908b0af13e2e3e696f5101216342e68473103a413ca608a27144228ac4cb88db199a3b4c686969918ca502c56b8ba9181e2f9487a8b3d20b610bc21481b105ee0be44418f3f0d56262428c4ca3857a1f2a076c0c302c603b211fcf8b2c124e1c2fb85d3194608fc6008abb15fe2fdc5e28b9b1806562cb1e86cf07220f1ca9984f3144e28843da89971282407cb0682f117060d7c404858d1905407e1be8925030a14c445b4ca38bee305cafc8a27132e5bc45e48eaf0bee328c40483372375328e7c593870bee20042e191bb166651841a08b86847f08fc2fb96ef0b0a20240778ca3173a407cb858b5ea03f0d8cb694ca3847e5bbc40483370b0a03bc2fb85d32a920774b80970b06c22ddc80f8ca2aa9308fcb778809066e161407785f706c60d7c40e95492982289c5108939199a5be438a96c4adf32d6c82e8b40addf08fc2e196d9047e170c2fb96ef221f5b6cb83910eaddf08fc2e196ef2d8f5b1c60756efac123e2c9c3823f1002170ca3085f7078e5bbc606949d170a2cc4b7e8a2caddf08fc2e18cbf047e170c2fb9533103a5bae389968e99071fdc6418316a8c30c5c0b880ed00424f7c0858aa108de329c162809307e13c5678a8bc6a4335bd452d8aeb172e2ea45d3941d173a163c3298f1d2a5e211c6d08a270f6a0f444cb88db243244ac56e8572847f1f34b04823f0bee5bd4b4e880906be0d840ee946124625bfc5cb569dadea5bbc80396f8847f17dcb7a88010b9a5a7452d8aeb172e2ea45d38b9d164a194c78e926b15aa08fcb02569d8b9a17dcb7a969d047e5b6c36786458c8a30b459e8b7705d61572322c47105d62be4b75447196ca5bcc5ba423f9f164e1c18b831502e203b4322801f0042030426b84d30402329c693823f058a12441f8809308e15c362ae8b3cae17174cb80970d2e155c3e72f8b24ae1b5c0419b81dd06c25b6c3678ca3185a2e448798ef8ae035c045ca56f5adea2e52b83d707172a5c2e5d38b252a5e5c266d48e5eae0f5c04b838b19985a531c58c570785d61574b82c713164d5bae5f194172dd349ac59d4af9aa5e289c492853115f158262fb8805066e58248ddcb9f182e30645fc9513166646ecafc56098bee1f3440296e91a0e15bc2e996092db35b245ce5609adb20cdcb758c011576300c5c1958b165e58f4a9982f109e6289c3da893925725822b75d6d9066e5bac1b196db0d9e5c0465190f32e072cf41818b7699470f1c651964796760c0c5ba4ca3878e41c4a978391144e2884516892d124a33344a088970a6e36e494c884906f60df477a96470f6a472485b8ca2ae032f445e98b2916c654bc12591a8add75bac6c78c0cadd7363c5a7949d2dd62e12b76cbd117a653dc5a38b292cb235a48e356d986be0d84af4d5e91b1e5b62b74d6f12e025ba4b7656eb9b2e3caab74d0072dd15a76b7a96f12dd61634b4e570186be0d840ee946124622e5c5ca8b9b2dff2c94329926aaddb296c5758b97172a2ea45d38b9d16f25bb45cd56e9ade25bfc6008bf72dd22f12b7fd6f12df35bacb4e96f4add730b46078b9121ea5baab4ed69d171e2f8ca0b916596760bc48b2569dad3a0f1cb7c91291a4a194c5168b2b2dfb225cb7dc34122f15be652b8ae716fe3c7492856f78d9e10b4b6b56f597a22f4c5e096f38ca644a2b77ca5b15d65bbc5cb56f1973e305c60c941522515ba65eb8b832c7a1b3c29896e8addf2ea45d38b9d16f25bb678e8ceaadd7349436796e985e2495ab52cbd117a62d1c5e096a516515b9e26d84d30fe15b96b4d8bb0adc72e5c5e08bd706062caab5bcb5517462dc4b34834905d65adaa11d42317995b861c58c9cadbf2f34aae9422adbb2efc3968b5aadb72e745b58c0f178e2fdc59883c706055b660ee8b9eadaf40bc2a956d5973a5b4e38a8b42ada32fdc38a8b4cad9f0bc4106833f1d0d5b3616c93bcad972fe460c8bdb28663644115c3bf045540063678ba328422d548008b70ad931c4c5c956c78e262efab62d697181d551e3928bbea45f5b0c9b89547245d5b0ea8c8c26aa8f1c3caa34e499dce3922b60cc250f3e30b2b5fcc090f3e303ab5ecba717a230b4b5dcc012d73) (ReplayFast.packedGroup 6 0x191640c96ff03ba5bf443b953d26565aac83896d90c1a54bc3228a27145a1fcc4cb88971bd652f2b7fcb95173654545cb8ba92dfe2d7ab80d26b16495bf640c96b102c95bee5138a21199a5a6487a928d18415ac6803953d2d565ac4b79d60d2db15ac630696b10c8a1ddc3f986f70846364ab6cc39114de2aec57f8b692d96300ab58c60d2a5e191451086d7199a534c61056ab965e2cac59e860d2de554f65e28bc117a62d8ca9bcb29078e4b868d490691b4149de38d8b42a003585c5104f179faa1aaa781d5370c1a5ac26c9cf032a5d2c56a7b8b7d16520d045e28bc116fa2ca48bc832b9ad238420b2c16506562c542e08c0d182e329465a4b158656305c6068165162a32d46068c17197e1df643885cb0efa203258ac32b182e30340b288671006172c65f432b9032364c7d8832b180a303cb5f920b103a2ac2195c32b02ca364c58a8c130ece3c5c4338c192df6482a58ac32b02ca17046c98b1510ce3d84b6c870f184e53e48008b36a45f0bc419c96fca0032c3c5658a7f2dda2dc46698e438e2a2d5258ac32b1e2e0592195cd9302ca49dc58a8c0518122f6419585cb1c850cae2988c05173a0e446c98c09160629cc0b285d32002219c60796bf299221249059533146a28cc3b5876d0c2e250c44588a911ca246419596d917090cae49c82f107de24941bd90ef0152084419550019b2630246028165101a400440c922ea0030cdc5ce8b852a7a0bc4abc836316622dac63b893925c12c566c98fb11b26400458a90011b263b9a800c1650b96364c8008c1317b62ccc3b383911056289c510892d127233347088b872d56219c60c8eeb2df72074a5d56ed87220bacb7756ab901a362c1b095409c230bc41a08e10a00305942e58d932d56400443396d9901248be1b0835f245d40066c9880d1b160d843879000ad57364cb5596b99b862f7ab55c6cf02ca172c93b8d931006219cb5c8cd32d555b162e58808ad7314c48388925144e4d743b38c27166e2e2c7498b70a4ef364c754527388a2142c2464d9382ca21c46c98f178b82200a6c9c1652d7221c478b83611b262e745a1872d23d22e4a6c9d6b91e2e0d7c1c8836102ca5b646c98a73157e2c0c5988bd916d62d3c29882eb222624a448d904f102e303ca6496ee9b27059443888032d723c5c1b081650b96364a78bc1652d725b6478b8b9d283a49cc5bc527596861cb45c95273972e2e7c59292731726172c93b52738b2a10b422d87211e922d0c4d0836319aa34a45af4f1782ca5ae4b6c83371e2e30145c38bdb07820bc4298927318ee2cca939c93712c620747344f1782ca5ae4b6c8f17170a0f04178833717b214c49398b310b2a03ec63b8937127a258c4ae904f0aee205c22d877d176549ce2e58bb31662116c9398c769e2f0594b5c96c524ea3c5c93bc8190ef949d6b6c86cf066e28bc3be92752e091df643885270d961b0c0b694ab036e024c04892770fe21fbc3be87caad8b0594b5c96d90d2a5b142e597050d9e0cdc40c9275a4ea0f1cb76907106c6363ab76c5310d9e258c49b8c770e262deab6ccca50b963c5293ad0f5177e2f9459e8b9108b649d2b65c3c72ddd5ae60b2887110093c5678a8bc8a1a34644868837cacc35b645cf4eff984a30045d38b3b07160bac19b81b1060603641e08307171e360c1b089511dfe2d62b23ca2d112e3bb2b0dd6b117f958267d98bccaa7f53dcb7d8b7caa2f2e7c5e4960917f14cce7e08b36a5334ccc5b8416590320592724c2f124863caa0b2c1651c92443c6389299174e2f4461694c72c8e0d8ca0c529998e24dc48f2922f06c25b7c38796daa3cb0cdc1af83632a7e5bb2724c1651c9231c2886c877100939267248165182e2f24602953918265984513899711b628846668a2b1da6545c5b68b9f05d60e5c4968c19160e2b0c53b929923ca2ccc2d380d91fce0c2c62481e103b24432a8bcc132a2e20242e18e2eaa2f3064b659516a1171c3c6074e4982ca39248459219996a3032724c1651012170c724508b82ca48a47af900721161834b5f8bd91662501c89c8e22a117586c387865314fe2c3c78e881d2ac505960b2910f211630045378abb15fe2f145cd8c03078e0e4490c8b692c1a5bbc597521986c65b42887c3372a7246ea845c16521162e9c5e88c0d185a531cb23836318bd422e90c81652d72422c306952f144e265c8878b771cbe2cf2887c60d2a5e28b444b8337221e1614077970b16be462c59056b9866e0d7c1b192312daa54fe30696b9172254fc5ad56b98c1a34945138a2d1272225c8c58b231e562c7a918d6ed172948660b283370f9a502c90c8c0114de2aec57f8bf7178a2e6c6018bd70d9e0f1c298923116d25834b4ec9251af948c61af8b832d2e2cba90cd219174e2f446068c2d17c6505c36785311cca28d4519892520360bc45ba835f171d4866b5c908b0c1a5a740ee921924615a761b0969cad730cdc1af83632d3a545430696ec82cb0594b7596b8adfb35f4b78c9391c1d5bbe1a580d9216342c46be56eb8ade2fe45fb88092d8b1c4c6e556b982ca300c6008bf9103a5a646779008ad2f0bc44b189370f8909663898bb082cb059412c8b9f182e2f24b04cb6d05d6562e2ae8b32aa930ce467d425982ca09645d38bd12d7230b2a30c2eb2e193be60778ef884b309640b2908b1012443e30685c3221d))) (q (q (ReplayFast.packedGroup 6 0x5994a354f8982ca02d474880552de6206440e970f0c1a49a460c9513166646ecafc839103620d545168b51112e3e22934c165016a3a4402a96f310322074b87860d2e524e4cb979269299d5cbe306972eae675994b97967f1ad2533ab98cb352e5f1ea4a99572982ca02d474896f310322efc9c9923cae1f2e545e48bc516522f4c5e5968b07220f1c77581b12c6e28ec1aa8897168e3e2620181fb1f115bceb948819103a5184abd96bb174d55eea8b957b17365bcc597557ba8c21834a978a27144228b44cb8ccd112e55ec3d495c92a665c3aa30cb77185a2ea4a308c02a8f351e4612572d8e322e4ab95cdd5165d5ca65e88b9517922f145b18b29072206c41a5881917a620741e3963717955c9eb428bc8ae4b07eca854e138a7a384a98ec1f526395c8e38d8b46ae435ab460c570789ae1bdab82c81d183d568ea9c8b331d6a36a491342b1965e0ac459a4c6f81b20cec63755938f5228145198848a8df1c6c5ac5421a44e2cf2889cbdb17be1df638d8b48899b2c7c59b871b16650ac63299054816b059405a82b1174e305c5f184cd103230b43be96c11dd628d449c9421171e0d7c8898808a843384459d477d982e1df49e2cbbd2cca5a1a266c2b1182e2f445d380b516ea0bac1c584cd167637544948ccd278a54c461653c590ce200c889c5cb282113361588ba716ea0e2c1758bd117c614c460b80b510e213349958b591676444c40e8929183e1b5c48d44cd85622dd45f18bd1182e206440e8b8f06722e9c1c585312b462cea158c0b502ca0ac4a37942106be34bc40480ed0b961af42fa84cd103a4f147ba86f6a843059405a82b1103251bca108b9f172a2e5ca0e8ba916f220741e68ba30f3e21245198d171bbe27ac51a8e81154e2bac52d952b174218543ab8f8d140a1b5c3a483a305ea0bcc45488a1123221f415584611ad950860b280b505622064a37881d2841544638d8b40a8435c6cb8e94211c075c74a8894bb1dd6482c51a875329660bc46968e02aa232e44610951105e25c12a37c81910e21df4b32946f24a734bcb32955f156a48b449c905f24a62e1c1789592accb07ec1b1931ca4a72ad4929922d12723844ac694778e422d02916c3c70722254c5138a3507fe4d7442482cd0ea648b2929cb270e422c7a158c16505622064b839477164a296c5758b9f172a2a9c5d48b5f17460d2c1d08d29144e28d46be8dd72276371c1e7861524a534a606c8595132e24b46948ecb061951de40c82b1103a51da9adc2eb17a64d6c59e547787225c6cb8e97192cca5086a1090f528ee5ad4905566585d65c74b3294bb1dd628d4519892d140a375459a571f9646292c54b8adb067235f449c89250e164b12b8ccb7116ee3a9cb8c8b6eae3b30646088c1329765c62b32d51118425994510571b97922f4c5e68bcb2d165c663ab920a8c8b0d846e042b1816a21c440c877d05624cac4028337103a5c1c3228b9f14ee2b0c5838bc916da3064b658b32ae0f2f045cb8a6715ee2acc5b28be52d962caa322c64528d62e4a322d6850a620e4432295af2b470bac6ea8929125a246c36b8c212986568a322cb21167a0bac1e386448563206483896f505622e7c53b8ac3160e2f245b68c19170e0e441e096ef16655bd68388bc1172e299c57b8ab316fe2d945f2839107825bbc59556ed96465b2e1e396eca51b0ce41a08b20856321c44028337103a41c41588b9517522d7c5bc8e9316490ac61c882b1251a295c5738aa317222d74b658b22a51b0f0429886451c2224dc6c18a051baa2dba322cb21167a292c54b8adb166a4a346be42b194c62bcc5578bd316c62df4a7b8b2901f648ba05ac645174e2f445f18531103230b4a0b80b52dea2e3a05ac645180220646168ba7282e399451a88db00d203bc05a816506be349c6538f0b27260ac2b7ac2f124de2cea87fd479182d37f61e081b101f60d04708893d127235ec4a9812b275a10140258b59059a37f205ac64517a22f8c2988c1718022b4c5438ba702ca1b8c2e98b7505d620646169417298e399451a8a332052236c49289430c1e01a436c86db28ce02d487f569996760e2c17585310b1e06c406c834b0606375487883c5078624a44988d83110a3b4c4a88f3f080e312416b90b8a8f31c645de46458c8a502e40c940aa0df2e1c7088b32a03f41bc5e28bc117a62eac1c883c70ca65a64521947914661fdc51089cb12865bd48e090812322407a542c60d150a34945bf8a272e0e24e43bb8f2b2e2f34b45a44a858c1a34945139707132e1ddc63f8a84ae2b281451957138bea133437b535b81b20d2c91c935b14295c4638c8bb6ae17173451757058dae495ab26cbb1262f1c645fe4e039272249436b967e8c8b059440c86452e0a380c5cd9515172e50745d4858f103a4c5a701c16510321914b8290072e160d7c4048f0b103a4e4c7018bfb002a29bc55d8aff17ae300c36b87a92a4a03bc298920b2a6628d451989630eca1d8c30b88db05ee0be4452964d0aed380e7859393103a00540778e02a62f4d9cb4c4e038c1a5aac80381b11a4a289c5108a2b2df6265c46d8ccd1da61fdc2a996990d56108c5f2850b1c064c5ab85c16510321914b8296ab2e162f5c6018b830a625a5c36b970d903a2feab85c81d0c1a3494b83ca212df63334178969917215c165e28b95162a5a94b7ec35f2725) (ReplayFast.packedGroup 6 0x1a542e98b192a7a2bdc5f28a6715662f8c89483c70716185430b8e65146a28cc49689251a2e250c29b85350a9646441bd830b114a06fc441553d8a620bacb8d8397123624a47c594ed9baa2cf26bac8710a4e35d28c2cdd51661434616f87e896330bac5798a6317a62f441c59129078e456473284c91466345c4a190d095f35da457c881316322f6c5e48b9f2b46305a8a7c81d1741364e7358e169633206417e8b1910265bfa58cc6d7236a206458c881305fa453c36786470fea0bf4b4c96ab1b265b6258cc8190d9e204c17e914f05fa5b6cb588b18a29f54f45ca4d938fe60bf42c7860d2a5e364c8a78a27005e265c46d84650ae51f0e59d8b8f07161f0a57cd7690c8e2be45618bf9179229dc5ed8b9f0b1e14c417588191832406c4928927139a28cc5138cdd2ec2204ca769185182d5dd659e8e4b17215c0600c801d2e01276600c801d00362762bb9c71516815dc619c976f86962c8ab4ccc01150e2c5c5f18c2515a65a62b80c01b14113ffe19c8dbf060e07647ff4ef38f322f2a57cd76915f23bcc4098ba69de75da47798af910325c02bb6cb7b2e571c4c5c2571b97c649fc616570190262c6658c8c00adf70e2c1758dd5147e2c7a779caf910262f4257ccaf9172e2e5441296fa95f33bcc40c8af9103a5c6a26ac4d50a593bce4128ef3172e2e54b7dd5151736191cb804ef3903a3bcaa7dc82529f644a45f24af985d6209417e8af89de70bac41282fd1de65becb5890089de7191c4328a2f0b1a0bac41282fd1de62be6b9594fb15f22f5ab95c39105d614c448d975b12525caa779c805066e0bac5e0976b155e298c5e28af307222ca458a81b1265646847798b470c2618449029144aed714ec2308e449de72f141c889311b0624b47698951144e1aa42038c530a160b347795769816a30548a48813016a30a440e80b5179e2e941758be10a62249451a891b144230545678b131506307440c8c2b072e20ac66b8db91b8e1d943b19048aecf1c043ed57659142229443e88fd01a60c1c185834903c95d8e1e29466a2931b5c8a4576181b6183c2aa575f97fe2f84298975b231944462999110addf0e84b7748a38f62228abaec84328550e6e89e839aa867210ca194f69821a3da2637c2e918dd5ad634a807894a314cc528559f8f9a5ad2a00c32501fe03f4a005185a0664612952c34b25494446015911088eb13cc23a450fa066143a9f7c34b27dd48be1e6922eaae3210cab8470b807e1c2a981c09f2605119602084649487165c52151ad868646b2936c5a324d924ae231892aa4df14c4937497385fa25ca52cc5a714b138fe2fc8e3e942b0bac50a4e0f85d2383a928c36d24a155ae2c8956aa9b70baca6d539589b64e524fcc59713f135662938d58a53f0db4acf51f78ff647da252c4b90949373e2b18dce853b107494f4065853a0192badc2eb0c1a495c75a5759813a027c20346558caa06a60d486a4aeaf2e94baac71717455d4e1e787b5109d5d4660c974f8e22303aba6c6531ee15d2e16d8402a5cf4b9c5085749815e099aba3d2572a5d02d640980b4ae8b548c5d88b6106062c9aba1cbb116c246a45934ee79dce2ecaba0c38b1b7d404e1e38eeb2026519ab9fd6ad184d20fe41f8fa50025527ea4f8b86ae7b2f045948e1116f95cde5f28ba9167a43d45c882f124863842b98c5c319a55c661e39422ae270f1cb1b56f997b63b9c5ec56ddadba303ab78d6d117f114a63f88fb50a515b8e59996c38e1e2cc2b5dd6e316c9560e8d38d691c2d532e1839489ac2e24a2916d61712523752887cb8516821cb45bd50f7ab06301a7bbcb7d16ba2e0c87b8b229e13237c09d40ed9eee2f0205ac0b501da170440c880310121614438833701de3c241af8363103a550ca5d94891dd628d449c905d2df22e2c38d8b869e1302d407685c110120cdc40188711032443c1b0881d28fa3c24b61922d24ee2e7a916c3932e313c265bb8ba905d63c22887c0b501da17042c280ef100621c44048819103a0cdc8878ba7182e2dd461694c716762e3cb709530a21f41c4784910f16be2e8c5bc8ba10eae271a887d4bb1dd65c649058a352de252ca784cbd316ee2ea459e94711e1105963908bbc81db48b4b9b80ed245a5aec1af816510ca20748878ba7185a532c7419712a21f059405a80ed245a200440e88650b0a03bcb5d836306be0cdcb98910f01d95cc6918973117522e845bc8b43079a0834b518db8ae635ce4b988bfb2e5e3a0ca9257318c1a5cc4b79cd250496462a918d231178948b6b5d80b51006170c916881901da0d8cb79910ea45b02d440185c301da5aec1b1922d2e775a2460b522d82ca5aec076835f016a200c2e1881d103249a41b18337221e5ce4b9d972f127248b2b9dd73924621834b99573998062cf48798b9116b65a9c8bc4eff97a23bfc5ba56bb903a03b419b881928c2545c5d396bb17a1545ea3095172af62e545e28b2917960e441e381b12c6d5cde40c8876ae6b18342d3973116495186a308bd29eeb1bdc7ba8420ade75bcc390871916a95bce5dc871b168903b6b7980b502ca3a440768c17177a4e4cb435713982e59947c4cb8f1e562d62076c165016a3a44b798819103a3e245cd8bf918062fec3d49533241617dc3a980ed2e255cbe5fc96652e532e0c7958b4c9f13059405a8e912de63e24934cb93173e)) (q (ReplayFast.packedGroup 6 0x5994aa1468590e234bc59e85950d0914de58c8537180a02d43388c190c8e45643ae8a9296331a4440980b50ce2191c58c8be517c62f648ac875d23692c6658c881d209d2c6605a86471632352490c8e651466345c1c8881d28a5352605a867124512c6658c80b50ce219bc339864710e234bc94f97370a62212c2548a3526122e3c46d91592ad61d4c6ba8b7a9633204c05a86730cde5c043388bd30c8e2f44b4a8f5f22b221c43de875321a235d4b42469196da1a4405a867116ee19cc337913505422d945b6864716c614c45718a532c0a28d4590859511b624942b98ded2bd912a61789004847f08fc5ff84a9174a30545f08bcf1032502458c84c123192c665f09409179e2ffc781918c962b07ec98e822584aa094415c82249583421c5ab4a85ab322ff2348c6d721251a166a48b9088e31c845d5423f847e204ca05423f8d0a1b5c8a7868509521a4440c8471102602d43238877047e2c5469786d72e1a1fd42608c2d171e49bc59d44c18b1e1b6c36c86cf0fe60e44306882d144e28ac4cb88db1da637bc69b8e332ad6475c86486a3015a130427146918d9e02d432388190d223cec2388813047e2b0458a8a8506be484c98e939304412c56a7d8be2950b1b3c56086d70fea1fcc58a8d2d150a300c5c196cf16992a1694f858f150a2a1c58b8ad3185a2e3c5ac8e6512560cfc7708a34962b1d4c3bb8c1f22b23082560cc0d181e55dc5fb447196c6204c2384685816a191c254868517f22f245ed8b9f16da14c440c869118323cec7328a351466236c6c880ef1a4e594c5c34685816a12a43428b5f15820d7c5cb8b951736163ca0e8813174e545440c869117523cec69380ef1cba3642560cb79172e2e545cd858f283a02d432388132a2a3964592468589522c5474e868516322b045b28d2f208b204c43b4ac1816a1a143488f3b208a07749098d270442007c56050458d0a02d43488f3b0c8e0d848228d2701de488c6018e65146a236c404858d2191488e07785310c8e163c2ba88db146a39947818813185941163488f3b06c2191c5bb8b692c0a28d446d90451b212c662548b1510261a1458c80b48d0b204c342514990be34ba7c5c71b167d37f6598877d170931f6590877d9c961a1e7358e108d0b02d434386851d3a191c63e877d16ea322c61283e7279e51ba3bec0b50c8e3a74342868718fa37f45b28a0b17be0f9c9e7877c9bfb02d434386850c8e37f47818a0117fa0f9c9e795989cbb2684641ccd51a2e258c72e8c829e07163c30685311a4a289c515899711b624947698d371bde38cc8eb91b905f20bdc95f86a510fa06c445e80dc9bfb14c45298ae316d244d41c8860d0b1e0a844169747144e28ac17c82f711b63b4c2b9865515b931f663e8b75171e30045f1858f184a2cec6fe8d9498fb3e2cb2f8f0318fa2dfc9118b4898fb586c2c78c7d22913e2e7c58bd716fe5904516889722cb3bb45954f8b8a623e2c669858d18fa2e0cac291499646349480fc1b122b931f629882f11c0a246c5978a2118f93e2e5b490710c1a5d1a74ec0b51032204c3488f3b0c8e11c458c8d2701de066c76684f90a0e3e2c5f18c01185a531c74e80689f17349c909835f29f614c407788090b1a15d46a989a10396345c110935d04761ab258cc647200e2c645f18c2d22ca2e3a58cd0072d5653ec2988e0517225614894447196ee2da45ba860d08e12c562548b631032204c11f4af9844207ec6a9423f97a208fc43b8d2f162908fe5e285d3047e2f1c57c87771a5a5a9257cc7cd17a22f1457c835f1012407cb52970f03f6122cae886fe95f32c545e8423f8f9a2f445e98bc50ba61b8c11f91e5101112a60a19769095219c45d28bcf17c214c460a864722923e2c61544a9828630548a48143174a5d7c5e74143aed22be42548143173e1b5c8a74a93903a304235cc6d70d71050e40987f50ce219bc33986950c8e174c58c814314ee2c1c04c8c19182e0a84a89912922b2212c30a86171466345c4a191912b7a22a448c80a88287174c32386950ce22c6436b81430d722074a618bdd176e212c3e1ccb12ad51ae640e8c2082871b3c2e986470d2a19c458c82fd07721fd43f9866f0ce6172c93f935b1cca0e4c51a8a33125a345c4a187c30d721ac435b8a9302860e2c6ea8b3a82870e5c9ae87530dee1be422192350876074c0fc81ef092a0c2c03880430192050c0ba4a938db61b6436787f505fa3034a648b03157e29cc6048a93072e335c8c886152ec91f0e49685cb05fa203419b8361253e54f43e196f517c51f0e3e183971a525c7aa9ecc0d072e46129adcbe5185a303c1c5935aa4ff1b5c36782fd24fe54f4ad187530eee456460f55a38b9621c440685271aea1fc437c801b0526090c0ff553d8d9e30345818abf14e65b2c59853bf8e164a1a93fc9f3181e30843bb8d7489535da457c86710c8e12a45e48bdb173e49fc60c45379026305a254d76915f219c433786730c8e14dc5cb941d26da2ea45ca85d310260a845758a5b154e2e9ca9e8b9308b61644ab593bf1256268446d82ed05de335451a8c6310963dc41e8888d1892260443f84a9084a239aa9ecba70742172ca9e8ba326e21e7c4238a3510122c9419b8d28aa7b172c5d382fd10e235d43a9880d18a6289c5108925199a41c4a9083610eee5b5229bc8132ed22be4338864705d6) (q (ReplayFast.packedGroup 6 0x208405a8647047e545c409953907de385440e8f8917f230645a88b33173e50fc60b4f89a3760cdc918926926e62b5451a8a33147224e468b8ed31f125cd48045269985a19fc8f2ce8315a946ee0298e9124d25a24b8791bb156a5ce28ddcad52e6628d430689392e5d38568dd8e150b86202419b92312be247949b9d739175147968dd8337246257c456a953f146a24e47c491e526e557c66168c011676169ca9f4e15a376514456a8a3512723854404858d2a7e5344b4a9658aa7f2b5451a893914723b4c5198d17201319fc7c486838c1a1a0cb0e4e15a3760cdc918945115aa28d449c867f14723b4c5198d171c2a3e26b948b9a9c2b4794877860d164a1a0e0d896428cff3e245d343efaa720fbca8b8813047e208405a86830cfe191c66983630b1a170c02a8b1528a22b5470a8a331a2e4024abd95f09c2b2b5451d88971c2a2f145948bd12a7e2e5270ac055162a2b545198d172be255ecb2d8e152d4a2e0a70acad514723b4c5198d171c2955ee60b8713181954e6a8b823f104202d4341867f06be58242be8808a3772d44599953906aa46eaa8bc82110262074b5e957b2a2e2ca41a58b62adeb5dcc5c356e58fe21f9c15e82e2ad375a6c5fc56df8e26303aad7d5af16d95b663908b60ad331834b4c56cf96da363c5b556b18eba2dba7b7cfc5021e3dbab56c60d16ba5a6459156ab999a568ab4ecc1718022cec5c78c1f03620d04b4e56a599c228cc51c8d171da6096470ac60d1c2a1a8c35287530a1606c49e089d2ad3b0f34b1b5699ae12375ab40c86b2655568eab4955b109551861d08c9ca1df43bc5d585a7164d43be2d185b11651411617496ee9dff2e3c58ccdd716b90fbe11f83ef0b864114401413d8b4e06c409e452d892a124c268852c961b5a045d143ef9b822084586823f1dfe170c6698b19016a191c7488803066e0fbc43b5015879a0c9258ccba921e62f4cb818c0287df41c45668a35125a0fbc3eccb9b178a2cbc5b4838b1ba90fbe5668a3b112e28e47698a33128628d4b6f85d310221f641f795a28fb353445948b63234e2e521f7c92d20e20fbc2d38b2516422cd41c590550a920c1a1f7c3ef163253f446b9473127241c40d891990d5214443ec83c723523ddc2028a9f257221623ecc8d728e62a9c3ec8b5e87df235ca39893920e22c945908a9716462cd41e3838b07de3f8470792bf21a6415487780bd041e405277fc813104202d43238b0d00aa38ec43b965f100a518419b8eff2b6e28d45198a3b125a345c44b952f297a545486fcca121be314ab4acb2906822df2b2fc36316295906ba28b92ac5f37fc5b14b0d847e204c43b8d071619586e0d8838b2e255826b048ca6961b370411f8b0d0b8636ea586c361047e208405a86830cfe36ec2be8055161958260438d26961b57b410e8b0d066557b604282e4ab47544c5998b6d06062e7a549c5a71525202e1b0880aab332fecb3d84e90d5138661f08e18ab0b304438a8b52aaef2e145c5872516f537fe19c8dfeaaab07e437f553d8d52366c7b852c381b24b0aa7dc62b0c5234840fc86f8a9e33adcadb4047808a011c19854b387420f344248c9d165108fe3fd8821047d3a167428848a8df40bc6f5425984b22fdaa0dc2e920514f169e28c16a81754445c553c5a8de30924bac9751ee14efe4cb9226a6b707eca0d52d3932e24942a982f505e64b4a952c8651c6949fe721923524a72b946025235a452390e6048e43182548a63878ae0a44759ecaaa4ae195c2301290cc2f5110547366028ae11811225629888949a171d4c68551b58f0e3d427afcf5f17912a165428bf8a31b01ac8a7c1fd1931424eb728bf8a10f1c845d850618e422dea802d3210f0e3e927afd72317993cee1329060932b0214766899526113b861b288049d5f380c7ea4e9da5de30b272ec3a120c5380e1e482d10809352623e86a2913f014444f843292ab0ba419c93bf0d091f661a581b10d521f642038405073a0e7c1e8962e8d330e84203895112aa345c4ff88330d321f6a58cc60f035b06b43524a598b1e29648e690c895c31c6c5a74a93932e235c49692a48d73289c4cb8eae8d230ce449c88db25164b1419294f10ae51a1617483cd06725a72338cae1060919be174905a8a6f02d433886470a6e2e5c5cf8b5f283a2e545d4866f17461e7c4238a3511b655ac5c9868506be5b12342c647172e2e8c3cf8847146a236c339cb7925fa2c92337c0b50ce619bc35c92688ce702d43378b9f173a4dc435c96c88a6f02d433886910a6e204c3428c170ce62074b8e467390261a1405a86711832191c60b91590ea619cc337809910e235d49294685816a191c3428a930dae2c647328a351466236c68b8e0306be5b1472e8d492ad646d272ec35f2d8a1fcc5e08bcd17565a7c7744e0395261b5c58c80b50ce21b5c3f9881d1c06307a58cc0b50ce219bc43886b9103a494c60f4a938d0a02d43238a931cca28d451988db1a2e2c641af96c52c123524ab58be317be0e447c691b49a932ee45de83911f1a20745db4b19952602d432386851cca28d449c973d16322f8c5bf91591e561d4cb8b4b19903a14c47328a331a2e12a45c794b326b92a4e05a86710cde21c435c925327891ae643885cb0a4e203498c932e8d0b02d433886b9016a19c45e990f517ca191c3428c2715260d7cb6296ac9527) (ReplayFast.packedGroup 6 0x3bda8b9c8a5208e3442115c22b0b9234ae2228aa484572efc115935b22e62d6a115c22b01d201ac695422b967a2efc074806d0b1a171c2de8c03036260ec5c8967906be2d6c18b983906aa0134009931f17ea3f8c6168ba90bfa1a944e789d511ae225c095822b22f160eec1d8b3d0a8a368c07d83410b8e300c0d8858d177e174cc1c836316b6013409588d318b638447995839ab5203a418c86f5307160ee2e38c030a8a368c2de858d167a03a40368bf51fc614e422e8e59185a17dc009930d10020c5ac1ccdad3072306291ed65f247960e65df8d2d2479121e6e986f7012a0af424387e69ba71bdc7da87f1090f121c6e94f178a662fd2483c0b506c62ddc5e9836117220ba459e833717ea14cc78b8c0323da30b41d08dd51252241c48d4f1797a614cc4818802920f334c1b08b91066e200c3f98b7705d22f4c59e80d91206300c4368c2d0742180c965490396ee0ba459e8bd315ae2a2c34a81b10aba17e492085a7185a52b466d899d19aa21ac3278933112e273461390851c06380478b445d8d2a15bc5fa8fe308b9194634a856f102a20847998c2d1fc614e422ec5fd1cb1085610a8903120e21fc041853b0ca211742b9583795aa33bca9758358a8a02d2974c3a105b24ba41ff52dd87420f346eb8d7d25ba28b2c19c34b0742180c4cd583186960f343e2982f927235f2c16cba5142a2dcac15d59f183160a60be817b0649609e51a8d65256d5abe5e996af181d5fcebf98bceb04b07f437c5459803a5162bf2cecd010a5f92c11cd2d15c5608650892b6ac2b2814b0a515f82f2052c8af581f964a26b45af581d8c4252acc0dc1f9193160663b187651149279e00e80190036279ac0bc74106f5605638b8b32a5571dac955581383661012c08cbcb0b262f72c07c39116bd603694b8b32b0172f5c5c18bfb165e2fdc1788e110da2490abe2d7c5267960264a19466ac5f58bc5be5635ac6a2ca42d28b2eb00f515ca1255c59ace1bda89ecba30e5e2e4a804c019201119c666a8d830ce2154a1cdd13d2b8a0e6ac02cbc516c6469c59458038e3e2d1ac00c13b07014fae1f493eb008f006402357ff83f61bfabfec1fb107e542abfdc34116712956020803d14aa2acabfccba107822e22abcd57917095fde397873116895fd60d88b26afe72eec2168c0a98a32f146288bf6afe32e542d28b9aafdf425c5b657ed97360f045c157eb993207e403857e9abd62164633838d07fd5f9e1c68c66afcb44d466f916093a300f44e857e38e2e2e7abf0ce7116655f7e3888bd8afbb2f243888bc69e071b5c78157db97f21c745d857d98e3a2eb2bebcb1f0efa2d02beac6d11c095e46bc88b9aafa7585c50757d1ab362f32be7cbc51c662f5abd0d7a1122d5f363888de5166107ae16e821903d60932be5c76716e153d66048bf716622d3ca7a8a24af934da461957c787ce4fb2a29c1f50df932463a38c9128a55f163ab8a2913de2b62252c485049d046608c8c9b09495f0e26284bf0d4512460298490af832dbc5b88f8d16e95efe15b80a2af7b1c5c60b57bb9c26258a8d6cc13173e46b45c3576b8db25daaa83d50707015ee63fb837caf6f5e9c38e871f0eee34b45a257b5856e1faa96cd13d04964b62bcdc7172f355ece38b8c1aaf630b840fb8254af5f1c4c60357ad8e3a2d82bd3c7112f4d5e76bcc979caf4b5e94bd457ab8e223042bd4cc052f4f1c745d957a58e221ca45da57a38e26302abd0c71101315e7e3888c0ca35b29dc58391ad182d5e76609979b8e3a2ee2bccc7170e5e2ed2bcbc71918295e566008ba7234e2dd2bc9d3b30ffd5e467948b82af1f3074605875d18515e36394872b16895e2e5c1978716d15e260d7840086570f0419593acaf035e04612578785d20e84833578586922c7ab88d711182119163228808acdb2194a0855178742545a833d06710654db6b36936cae5b5cb45cf5583974e2e3c1e09582aa7754ec5fc57838b92334abc0cb3717162ff45ef8ba32eff0cac776577d9d8a1aa2ac1cba718022e3c59d8b752b062f8abbdc72117255de61928d6927c95506aa08b9eaeef32cc6e057738b9214b2bb7cc9720f207fc03784488ce72e5c5ca941d0ce55db63a986f728755cceb998b6aaed324e46ff4eb79d6e211abafc9a10ae55d161e68b8eae733a6c5ba5737905a1d9ca2446b38d661adc401573597ca2ddc5c88e17167950865e9942117c95cce5e3972923095cbe600858f17c5571e3a395c71091402600e801b20115ca65b582e917095c7e3898098ad1f4a34bb752b388b64aca0a1d68f176902d693881430cda208405a571b8b823292b8bc9ad2c115c36b868098ad174b8cb4583f2ae271c6c5a9570f8dae1d22a88d511170d5c3638d8024a0070ba480157098a624bf2b81c79f1d095c064258cef10555bfe1e68fd0858b0b1460b4295852a1fc2b5ec0ed138d5a96bb68b86ad170aec3f7568985c23ed2b2dc9d9013214de3909160828749c43fd8821028614dab21c0552cbe37024d6c2e91359582659996c3166d019603286f8abe31c64613553f94821002a9cc6fb05361bdaa6fd4df170d545e174833925954dce0fe831aa4e3206411f4ee79dce2ed2934d68b179148c653d8ac7161631a28ddca73157e2c0c6345009809201142c54f8996ea2e3c1748b75171e2cec70ac33b1d150fbe9388098847f))))) (q (q (q (ReplayFast.packedGroup 6 0x1b2c0b6c16d036d61262828494b08f3a4498c90d48f5712843d5874694a32bec40c8b1a8dcf345c66a853325f620a42a9828d02b2131c450888b00c6230c4b689f714a21b9c06e82ff308e61244b146e7801a02c43734a5199aa14cc2a984c712c210b42128773308e037405880af12c61cfc528584799aa154c263912b308e21f2c55c00d015e294487384eb094d62a63298649172220645c058a79e3215a42238640a023404451c58a58bfa17e45c7883d16f9628e5c38b910f3e193442358a18b8e47bac4fcb2316ba2df42ca80d925ee02d45c0589d98ca2064c3f4ceb8b3633aac4dc26106f55f9e1c797e6b13330b43268bf2a03f2cc480f949cb123624459d4d9b97ca2dfcb948d9b19c1117629c845cb12f366c4f1589597062cbc7088b9ab12362445c758939f9a30b2c45cbd717c617f45ea4cebb11633aac48cc2d282e622c670588f91a6623666689e2b11728d449c88db1efb3df43e24f6797ea2e04596976906823d9ac05c3cd2e013d9e2c68f0f17ea2f545968b4b153a01346a081b11ecd4eae5be8b2917a62e549d58bc29123602c5cd44c3946a28cc51c8a3b132e345c76988971a1a377c41486a50d56581c20284c31d1a193432b865911422adc4488b4ab1132cec5c78bd1185a2fcc0d885a70c9a3b5c4f1588797061df45cd5883972e2e545bc8b990bf23962928c1b10efa2e445c092510bf23b5aa6ecbd70a622f1287ad0f510323d5a996d32d171d4a7e5be8bc117a603b45e18a65196221227abcf57307e2f02879d0f3253e53727e8cfd1171d31966328c2cb0ff2fa45f9875d17d961d654e8bd4b0e34bdc2ab8bbd085a3032c36c60319ed60de29296e4aed30f345c04f57b07e3d5ab94cb2b1cae2f5aa5fd29f1fc14fbe0d88b28a5330e4441750e997062e445c78b232de62de2866c3af070d29a6534812ca13319dc3614fdfa3f2359c049937c9dff0ba48664e63985a5b0442348cf87424b02440cce1079a11febb48a34820b41c40828647193e03bc23f952f0bee3c6446780c9110242b4634cb830c9a2e02440d87d1a0a61b223fca27253228b2082c5bd213203242b385f7306d03ae6168c0116762e3c5ba8ba7215a46a2060c5bd0182159c2b484d70896008420d8fdf021e066c2c140c18b7a041432393b9193e03049f480eb083601b422541058b7a202419b883d18d204144948ccd08fe30b46008b3b171e2dd40d883cd30e2100223fc105125a289c4988ed31af624a4666883d0b7a202419b8c69019222046018bbf167a16c40d8847e910303242de8809066e089c77f956d242e33846298dd714ae2b9c5918b830ede184c44093ee820b20f42de8809066e39840648c69297e3bfc43b87cd00aa089c2b781050742300459d8b8f03620ba41e68309080a074c166824f040a4a1c49c8a3530e10416bac8307061a0ba4b9482ef03c22a8c5bd8b23170606c42d88caf0f720f441e7891d119222b40828e6321d2049a77fcb6116422da45ae81b10b62338451a8a3911ae3b4c23fc12d08fe1aa2634c0c912a6253c4968ccd297e31a46708b5c98d303244a9892d297e255c769894f199a254468b987505d25ca44258aa314ae2b9c5c78b7b16462e0c77f921707a20f3c0d885b11f3e18447318c68b0eb03244a9892d297e253c666830730e30e846708b8ea97f2ddc5c88e371859426683894bf12a642b44968b5d21322de2a5fcad5146a24b4c3694c7297d61b683894bd07420c1a856c94f199a254c49c8ad5215a405272ac5870b06066cc36483d8b7a20241b08e611caa20f422291f9106e3c64c35d87126f95556a5d9881146a28ec94cc939112e61f241ece6126263d1441e9554a19b0e2c8668df89cab16f4669880906c2398442f833710da61acc418c9f0c8e204440a987f292e2b54b049299147228ec0648113022e3b4c44b85671f6217dcc0386a51ca94a665668a3b112e3ec4c0392992c122b3451a892d20e261d2c3dd87b170561f6838987cb10b066c9be588381de16f4669880906c20cdc730886d10be61ac408881530ff41c4c2994bb30fe620677594dd109161fe51a8a3b1272225cc3ed877202a61ee5ae8b2323522de2c29cc0316ee2e445d490f31c1e35a4c29587796d261dc5c15879aaba2dc46ff8b8ab0ef0f346ff587586964262c39d069234d47e62de91f9193d61c6049819b30df359c9dc586da6fa043c2b380210c6e112ac35c86b1cc161a62b493e901820084a8ecc9f2a3a161ac33c0fb0b3645c2919d23317e961965e9853330c702d45fa5861a266155aa27d44f181d617e06c85ab0aad61761d0838b185a20545d4585b90ee3982c2cc5c723d9615e0fe8070b0ab1df45c85853a34e2cf2882c92d132e0d2c5e989ad1baa03645c887f7061a074c05a8bf52482300c2e5985316b6077c60791ed185a180c8828558b0a7172c6dd44599b660b4c06a8c6688ab115422c8c4a835b17fc0d658519c9e2fcc60085f917a1613e8778bb10b562cbac26cb6b17d22fdc29985f91c594f0e33a93c2b09721f41cf88a0b09349f436e8772b08f48541768773308b1b7c4b150b1874242c2adcc3ff08020b3cadc4f5180e234847a8584397a22f8c5f985f91a7d45768ae8f78b0835f7c5ed583bb07e60ec2aa583f8a6614c45ea583d9c9e20b2c1dce4f0bf22fcac1cc2cf0786423a77bc35305de) (ReplayFast.packedGroup 6 0x7400d801900860d8caf64049909241a496d4047808e42348b04047809227cc00d8019003a14dc0128047261202643cf89d3009227cc1e689bd1416113400e801b003203ec70b893d1272257451a8a6518ae26c441089b2808f0d840234049809228049b085cb1f894d860248d011401423600d8019003a14dcb8650278e36026245ac135034a0f1432f80f9301222d2774c2eb0a7204dc07a80cd240a22ac4984ca785d642324ecca650cba409a1f7c5390cba3ba2024c3ef13b21a5429b801b003a006402480430a5a329c40c8afd0036007400c83ef13b2172450485f913a626f450586490a72113476680851cb238b49b04ca78036006400e8537004a27cc04c879f137a1a544f983ef13b2282c329844d108e28d44cb88db194e5a744e98e4b26115a764de8a0b0a6e006c00e80190092010c29897731411329e7668085194e44d434a85370036007400c8049008614b44e985c9141202d49208afca6c3281c6539134a69f273c4cb9240937b26f42e18fc593b20fbe00d801d003214dc1f749bd803a006400d8fc48d671acc4014537803a006c00c85372d3a26f229bc01b003a006402480430a6e276491b8a01269e4c245059361275e27cc67589d2a6c34d3c9848a0b0036007400c8049008614dc4ec923714021134504853113a602944f9881915fa17e492e49bd8a6e276400d801d0032012402192371d9a170c05a8589145e1a3a052c0fb014a364229bc9d30036007400c8099137a5a74505853726c227cc9a79309089a007400d80192e0a280c4098afd0a7219743be92ccae0b4d844f989bd269e4c2400e801b0032253404b803919d6280443885c7101a0d8c89a956985d260c2675c65319d54d8600e801b00324a9c40c8afd0032006c00e89bd2d3a282c29c934f2612113451785c714022a544e9925d8c9239624dec01d0036006492e971f13794976239809924ba44d4b328536a4bb006c00e8019016a2bf450482fd24ba17dc3018a0310d61e1440a88411e7a4d8292ec01b003a006450480b515fa14cc9a793090132113492e8a030f0a55a41748c7f2dad497600d801d0032282405a8afd0a664d3c9848099089a0e84b8286d7192e279c0e988ed1b7e108c92e5705a69e4c241749591923628846eb534fab224d3cb2dc87119894d3e00c801b003a5644b4e8a0b1d9a02146539135089a2804b2d8817103200dc9d789e715fa02644ec86d70a7219249a7565b93a628040d8801900360074ac8969d14163b340428ca7226a0d2c4f9965b14060cd440a83f0ad3b16f47e2565b866a0efc6d0906927c956464e98ecd010a329c89a801d00360064504959110d621c464596991401564602383612b22282c683801b003a45847668085194e2764396976f2c9d564600d801d00322824ac8804706c2274c7668085194e44d44f9801b003a00645048099016a2bf432e965b0a620364226801b003a00640248043112a116c4ec92371c5a2802b2dc0b515fa006c00e80191412012402185f91402596c91bc5cb246d56467668085194e44d44e9834b089a007400d80191032206c01b8afd013226cc2998a910716280c6ea8929123655a636b94599022279a023c01d0036011aa0cc3cd06720ba485846b38d6e1252226c58d0036007400c80490086026422689170e221c7438b9418889b02642c6801b003a00640248043089a009438787192c9e27642968493092a111450489d30b2a282c3599590889b163400d801d003201240218ecd28b22764ab4844d195251644ec858d0036007400c8049008612542938a011416166c4e95569a8b227642c6801b003a00640248043092a149c50084931d9a111451780b514121a3c2c78589141551662c6880313a621c42d88a00a8335164b2789d90926125422285271412169450049b7803a006c00c8043010a1ffc19b8357069a02644db91350e2209440fd964e9e7717143179146893714ec36e8962817302e4075c0b518026144c4440b9a832334c05c8c0131222cec0d88b8f068230b41e68b17150e2dd4075880305d20db443b87cd10120d941138c17093624e4b9c8dff041e08440778c9f0c8e5c1460f903d2d3a55a436b8cfb073a0e7c51d89eb112e101416d891d123e244479d8c66ae0b23b49b491f88937305c5c783cd146a36e440f8c1e8173305c60686cf171e2dd419c8c0116766244075836d2e0a083c108882105d20ce461683cd162e2b4c5438bf33132278c67d8963110232744b080b9208e03dc1ce839f11c63b7c45281390bf6126c2f65705971e300461683cd2e7224e451a89e31b725c145f9541998026244a0c85bd26d25ceac66c56909ae3c62075cb8f16ea0ba407558918d2a2f8c59d859b3121632e6bf80e9039963266b29792b18f0d0c87158c597a6183461655b196c2151434a8b273182206442f8baf177a56c492098c39b52375ac60cbbf16c2151459380b5175e14cc2fc98bf8c9a38b2c5ec0d70aa944468888846b1770e2497d58b3b1762fa45f598b30e263a445d758bb86da3ccc40a881f2cca2fb45a598bb316b62d45f758bb96962fcc596971b17d62f9c390835503622ebc2e193691a1e2f0cc2897690b4e62e62618db8b16f2d2cc5ac71b17d562ce388871517e20d8c5a558b18fee0d4c18358af97222f945e98b3d175216543be532fa65e024c7ec98ad8d86)) (q (ReplayFast.packedGroup 6 0x2fa2710d2f70c06388292fcc2b17c227645f8408f970217e45c1408d955a52543ff408b8116023c0468018a3c752fc6cb935ca10b2f3c3018bf08b9f1b2436385270b9d405632e8bf29e3716e42c144c5898a0df41bd81510392138c00888831bba229412e86e091ef477c78d91e306723d5c42190f31e3624943fc8963128a28d4499893f134221448428cb9191640543398f9907160df44d18dd5030207845968adb11ee2cd479392bd0c02228247bcf1b12660e2c6ea86950e7223da8f1c6cf166649bc40890d8a3bf3d5c42190f31e362a8c5738a57170a2df45918b792dde0d2c06c838b171e0c1c408892923be559a8b0cf5710863f8c80381b91e362b5451a89250d9e0262837d06f173d45766148eb7185544d66eb824b1cb9446e5f78bdf16e22cdc5fe8c250b3619240d885fd24bd423640c8bef100a217c0d8943b22ba3092763c5a11d8d40de1af81b891b3426467c86770c62043446c50278aca159c220901781d201c2804c5c5228d3f665028a108a1f32242874fc590d219dc42e4ef388de359c01093e882db149c0b64ecda3c6064a72cd61f036d05b633b8e5921321b2c048816c9cb3149c40d85bf0cee0fac2c286cb032200626fec7851a593506299905a99db492c6588a6499bf07640058027060a056481b4cdb8e7e17a2645c03d007e399c5514c89908e0ad44254afd8b321a92576d40516f52b765c8932d21e64c9cc404a959a9a11146599319092e1afc7b64a0b8b421ffa504c3a105fa17042e38b7f16fa02d4c4f8b81132e289c97d4a0796a60d845c44a038fa2101a47bc94928ce04d41bd89a3216e225c8e4891911ee06cc2004a018e1e2faa4f9c2e10fe1279e1f4801893670bf41c5830513665becaba49d3a2362d2a4dbc713170d26ce8c28bc693633bcc5e641b997b237f45ce4175837205d226cc4d90ac926562168b26929b356c2aa49179a82272a296c35f062d10462cd8e5886672f0c5e68b7d01da1e7c4ec4099966630645ed8bc9170e02945fc40979666304c5fc890b1769010e0218e88810b3f6429640439ab6391a01cc7671ef100de0d885b10d5500963b283a71055007630a87631051006600c809880375f0c2a9401980324584012871f122d006604c80430666281c10b89f3003a006c00c8037004a245c22687ff1436225c5088d8325ea250c17e881915fa089c01c80970a7202144ca89b32ce60e2ca338963060e02bc43d4097940e009448b8043089a1ffc50d88970036007400c841114120ccc10b89f31d9a282c67c8a0113a606c48d393e5259d02165078c5b0086009448b8333258a0844b1188851422360c68b821713e6007400d8019006e281c40c8afd089a253404b8039251632b44568c8913ce428ca2c8a02808702640128917089a26dc50d8897141e316c54a93091362593c89a81fb140e006c00e801908222824199821713e611344a68043012e3b34042824f059a274c20281b1034a280467c8a0b01f62b741088328952b089cbf24a07844e009448b801d003600641a1834d2fca281a338c1d9208e258a208c21713e6006c00e801910322bf42088603254d104610b89f310322bf42998025122e0ccc113844d003a006c00c894d012e00e47668085152a2bb4503899513665f9466f834d006e0e2c67387ff01b6284450d8cd51b0625844b18671112e154cb3992f50bd210440e084b92ec92bb600d8cdb042e27cc0128917068611343ff8a111a2e203cb224a95842e27cc00d801d00324a9c10b89f310322bf42998025122e113400e801b0032253404b8039136e284466a8d1712c24bdc2a98ddf2c7e3494414882d132a0a3426388a1114a237c1dd92bb081a13ac57684a70e7e258a199c21713e6206457e8025122e113400e801b003233b464589b71422345c1998a090c06206cb1f4333804a245c6768c8b042e27cc1998a0b1032006c00e80191d9a33e45008a952012274c3238a1299db20541df8ecd010a0cd49b64333842e27cc00e801b00324a9c10b89f310322bf429c83bf044e009448b844d003a006c00c80391d9a02144db8a111a2e360c66d89b326da0e449ae833319be5f9419b9673006e274c1458963240a21ec04c4cdb842e206c4f949e7929a025c6eb80370742314c3048607060a0a2c4504217803a006c00c8ecd010a409c10b49bb93761324450861905163bc2209c5390cba405c2b98413094d085e00e801b003200e404b894d004a245c66d8d651f8a322c4de8843044e085cbf283f2937b0d346be4217804a245c7e28c8b137a02643da8cdb141e33346aa884b1436225c62d8a111286345c10b844d003a006c00c894d012e00e496693090686279c4d982f1072233b41ef840106fa22dc56e915e93cf423440f89e695bb221462d8c7701f61fdc17a82f315ba15da966cfc51916336c6b2801d003600644a6809700723b340428333066e0d746be9134a11b336c5078ccd2926007400d80191d9a0214813c3bf079a0cd45034fc5803a006c00c8fc5078e4b327e2ccdb141e333404c8db928b1336e0128917089a26da10bc025122e11344db8cdb141e333400e801b00323b340428ce11096085c5034cdb8c8e194c8048a0a937b009448b844d19a226da4d8c0252f4114de2fc853319b5011e4ae8574804b006c00c801d0a6e0094023902722c1011e02391350a6e) (q (ReplayFast.packedGroup 6 0x2e7c5cd8b99172619249594c7d96ca2da47f98c7cb0632de4c0f8b94a23f447c5b551619eae3f8cc6c9161315d56765f58713175d49be937959d178d041e5d482eb16ed011608380449f9f2cfc7e78b429e2f3c5c5e9545d97122fec4f18beca8070f5ca2e513186c60c5a6e9cbdb0cba2faa121d13117d107fe435880303fe374c3c286f910d6201412184869c0f2e545e08b7d283e38120ffcdd30f0a1be414986f710d6171cc188805048607fcb7280232805374e3c2886b10221fc43f487971c0e02443e082c9058e204c37b86f90846074c40a9831100a200c19b858d1ba65c6c2e386bb1eae500c42080210712044419a90f320e2636418289291262333462d894112363374b9a941f0aa6155c42880d9165a2c942ec9466b1b32ddc5908b6716be2d945ae98d78cba1df2703c78510d63ed43f488111c0d612e16382b90fd1121e6e984870df15fa668b8961105a17ac1c4812f070d57765a9875d169d423e0138a7530960c324cac99516513f3632e8e6492132d545a1935116a5227631795dc8cab0f1c7159069211d08260d883411f99013e19f83c105b2272c484894f1c7e195428885152fd22274624804f041208e24a3c383128e17ba808d0111cc96356715864d0bf24042c69cb651fe6194c40c8b76b1a303ec1a28e4b1cd64172936c64924d9633e40488050b8221da042c0850b054c5698a85eab16717044035545aa8a2e82c44c64d1869614e51a9432b09b2d0c5a586492fad121e243829305c560c66fe878510d6200c8c687911ba6121c171479190de3d0cb7288410a4a004a025c04b0259038e071808a8cfb1e44c12467b8cf619f2c04c5d91cc55ff673181b10bae1aa2bf2c58d0b96219c2e08bab17a60fbc5e057d1978a02d45e18bc91d225f4459481b10c9a54f2b1dd63b10915a0658a88090df6122c02a51bd8c921df27e6d1bd1cc519f633e80188147028c3a8494792be251a3f1d3b7177e513c99588712d0215141b088091b4616f42c693b700aa0d2c7e682550fc61be27e6cc03036230b41d093b7177e5f9430986111f995f96601882d144e28ac4968ed30d4a5f947f14fcd980606c461683a116362b5c5458fcd2fca24c46c1892d1da625445138417195e101c15388211752431c76188ad1d1a2282bf2c1d319423cd2072cba901ca2d6c40197bf177e0bf40ee8871238503965d48dbb17225ff437b86f9088e10fc0e981f903de01c404580e50ace17dc31c8c2d2fca29e2bfed7bf177e1ddca0657e586762cf2bdfc5c926d15e863bb948a88bb2fd42cd845c81c304ac09680ad01c15dce3f387e90a3e0a74bdf87508f771eec3de8018aedf48ac60c501da03a20a2bb2c5cb10ed5ce659b8b8b17be03ec2ca8cecae3f2d9c5bb8b5d16ca2d8c32e8603243d5c3654e89c717015c1617892431fc15bbe29c853317c639845e8569d98561c4460c56738e5a2ec2801d00319c152560ce8018a117613c68390069de30e8477843f1812602541f84a598bf22fd211fd08b047e2f4c9db8b91107a2f945688b3d01f62054c29423fa1162ddc5688c030a8a52541b0890717222cf42e18be501f608fc52c54958a8a02d4748908b15a23f8ca4a508b86c62014845978317a5422e43683631d221514845823f847e3f8a845c3631d222f94298854510d6309c40a8c19315e5ff484554958a8a02d45688bf5180617e42a29494ac9f20044834b11939e27344cb8d1730e22c4497d56459d1e2c82b1fce9100a9240e5fa8c27167a14cc1a59241120633545c889cd06c2398c74895b08087304c5da8043180958d65dc8e471811587e6588e78abdb1e7c95055a998e62e0aaced84d166135c606c81b11ae2156aac3cbaf2ae72fac97ec71917dd31ce5b48bd7165e489c63992fca95b2d9c5f38e2d165952565fa8533295951be3458018a0f32c8c59990791669385636b8e14a3c32e2c6098c1b20f30ba48f04f7596e22c845b48e6316c131ee63d8deb1f853ace6018c271cc7145c01b4c7b98f61552475c3cd199a23aa70ac2e928dd21563268eb28e9f189c05a46f58b8e4f342b3913f0aff039404544ff85d2385227ece63182d12c65e98bc517865f447d6441d906a107440c80b510e9107641a84cf0ea6614425884fd0966024c04a84ff0042008c20e8221002a0cb40778111077e21542c188750b1a170c2bf907928a2561c4148a271442265c46b8ccd1d7636e4ab9457f899e4c6c14d80710f2a1bd42bf8021096656a411f457f8dee1d4c1af931d03f6559c00a81fd1a1e16346978111011617042e185bd0afe02d4210883509321d3c2678f7510ca208c98f83170192424caf6959d16b62d1c5ac9495169557b65df8baf177a52545d5559d816a208cc598721182e2f24abacde9268d525632685332929421e8438bf8aacf0d7c00a80910332088490954cda63a0c6400a94ef1aa610fc37d4a4d8a6616ac97b855318c6035c0678a4c861f03241878d4b0aa952fe3da83d9109152562fe901d1ef1524e40e84fd0ea1428636c90a0a8b310e42465405ab3a30a29f4cb370b422f7a8fbd1f717c22ce42cf8bbaa79b4de49e653e78cf216140c886c4a6db1be437b81fd088e01c29b0c0e90c62159a993cb370b5a2f32984d63529994b3e9f38b39179e16ac5dd52cd905230b2953c64d17894a2e5d8864d177d49be6078bf70c9a) (ReplayFast.packedGroup 6 0x2f246088c190a2e06c432685f90f363672129c3611d224cac42f81ff2e7e0d8407b821b01162a841df88111b76163409e883d03fe02d4a5d884914723b4c1298bef166e2f3432681b11c3d094e1b08e91107a02d412982e58e322eba129c8111b7616341b08e91027a4b1c41e81ff0c9a5664be887190bf2395c593413d83fe4b1c2b78bfd17f204f46dd87191b9504f6963883d01ee08149d5881517062da4174928d0fb23414bc840f7907a02d49638815027a4eac07b907117f21f645e28be7125214cc48d86d712e104f60ff83611d22015412982e50576465c9b1808a81ef205441e81ff016a4eac66c813d01164ef407b8b8b17022c8c5ae8b7b314a490429bcd5b1cc504f69d58cd9107a4b1c0f790f9027a325a07bd3ab251a205466c883d03fe02d496380ab277a204427480f703a6325a07bd07101ee2fbc59b853716e103dec27907127d6254c07b89291262337493783c1300e3c9c36b8c6b123503de83892af1d1603da9f5c997125a49bc95783c1060603de07b8b6089ff07fc05a984f108652ec8799881284628d44cb892d09fd4ef69d58cd9258e204409ec1ff107a341c42f90f328464acc05a8e91066e170c838955509d256d40778a391476161476988970c8e509482a813d1f9d4eaeb2f83632c7d336641e969503fe02d49638b6319b2210c9599468a7471c64ad853998a6617e4c5f883d03fe240e42f8902a567341c42f823e89d307fcb3d8bfb166a2fb45b785a70a6617e49208e2d19aa19344e68c210d56217c68384e8a54f2cd45f6924116dd48fe5998beb17f248fc5b640f7a0e23a2c5af8b5d0782145c0d88b670bf24a9c355864f01ee4a044ea52af96462c84ba08b24a54f145c838950303623a2c6358ae3153e2d7c5ae8b6716de17e43558209139e27344ea838d071e265c4b088970aa61014701842b24a2216493ac64b0bd13c9e6c1895107165d6486389311af651cc66e8929128224b48d39423277a10041bd8a97165a3f3c59a82d105ae06bc13185f91e4e192c21344ffa4de590428b98d5165a2d9c27f8b80a4df2e645ca8b2524822d7a928c4a1274548e66038b6b173a2cc45fb961b181d47d659285b11735477e1758926a2c32c7c216985ea23f50b49f550f787825c12878d2a7178540de5f585331791400e5d7853317553fce5a58533168d3f3e5948533165939562c185871caa066c9be85689eef14e4774cbaf11ee2d2a54ecb7f0a722e0247bc72117d522465f2853917e921aea688bd2898b2f645cb8b651692329c5ed42b1972e14e47f941ff83fe21ac4078813102a20444028803066e163415885bd0b8e3f8c262932b1c6a23dc83890f311223a6454e8b891dd22e0254ecfe31d3243cc47b8ad520e228d451d8939112e61f4b3e8a9d1dd31b4499b4e99a1e62e5c5eb8b2b16ca2dfcc398ce0898b204c407886b10060ac42de85c71fc617242c68805102a07fc3fd84c506be23dc74c954f0a723ba4c438b2e9dd314e47b38ee930993d9e5d4985516793ba629c90f31dd22dec5218b869dd33ba459289e31962619a774c53931a247d274ccfe31ece2f9a47bcbd9037214e45f44891902220544079399181e2f946108ba9167a2e4429c97d4898b21ac40182b10b8e17240ff8815101e57a2158c86b03fe0ac4791886b100613142e082b110222054409880f03fe2244b6e926f11ee59cc5a648f79f9e1cb4b7d4891900616344028337265641c4448926f11ee2ca45968b35165e265429986d10bf25b5a47bd0f31eee23dc6358cd90a662f9c1818b9899b32f145ca838b275531ae5b3853316c523de93788f716ce2da45af911f0c9a12a247bd07111ee0e2c63592b30da224a4666945c98d7249448d8953125246a43ec48f797362e645d0864d0da2400a448cb7717523c5c1c58cd8898b0ac44358805066e205440781ff112213145bb8be5020e2cf45e996af30ba48e2262c89110263d5c158886b100617342c68805066e204440a880f03fe1314995907131b223dc74c8bc1172e436406c838b123631aa74ccf571dd2197474c91de9dd32fb45c08ee9173123de40a881316522cc45958b2d0cba23da262c2b103fe131459891f5163d3ba677480fb126e24f44b1895d0da229945f44ee987ae31da262c1ff102a0ac44098f57112240dc40890f7098a2ecc5b08bab0da25222262c1ff102a21ac40283371006163415888131eae224481b916114e62afc5818b6b178e2f64a648be904860bac06c838b136643c491c8ee9125210944a08885098a246a8b0c1ff102a21ac40283370562224481b872d167e61841c592aea06f49d45ce4891856221ac0ff8f22856321ac401858d100a204440a8813101e07fc2e191e91eae3f8c8b0835f1c6a40dcc57943701322244928954f164a2c8c17882b0a4a33d5cc4192512a9d458643591e91006170c4028337102a204c40781ff22c2637c9cc8b77181e300c0838b3d16b6636c5e95161a3d2200c2e1858d26564582c70d2411655637e42181dd10863f8c5af8b95172e2e6c5cc8b250bf249aac6ec09301221f2ac6dc1df0a6d5b760ff880f2db95beeb208baaa9135224b7d586196860bac59f52af963e2d1c5a492af167d5cce1e38b98818f031c04552b3a23e5ccc3688b351baa2f2a7bbd0711eee2de266ccb7717a65abca768cd930c13fce5af8b97173a)))) (q (q (ReplayFast.packedGroup 6 0x5ddc58f8603144e03641d08997125a0c34c6dcecb0ab1636629998d5903e2e62c5fce912d8a401c7f1985126ce211a876c7771ebd42ce5938b2f21da42cabd0c8172f4162ce59e8c2d17a6180c41483a1220a289a023cf5717e62e3c5e894b516762f8c49e80fb0b2a197402358af81b216ac97b586d96ce4464c368b62b1535efcc2f580f98a6271c1d08a2101de5c0466686471092327cc075745ae8a30b29c7d46916b9411653f8acb161e30946138b71166e2e2c9c790451799613e877984f17895e2e5b48b2f01b25e2a419c8331ef22d9ac52c1a1080d624660081b11675621e5b38a15173154062cd925ca93f527ca8085751bba03ec59346f58c621bd2c41c3c11a2961f66128bfd17462cdca7c8d1517dd61ce5cd8b83165e1df45eb486b902e21aac2fc7771b8161765e88bc3172a2ca468a8bc4b0ab19741e68b7eaeef2d645a3934716955dd660b8b8717920f546e9921eac875ce46134d9bb0a23d5c7f190072b6e5dd46cd486b903e21ac3bf87772c860d7c68785c72219590eb2188771c6a5dda32acc13173e2fac5a88b3317f20b6432a56438b8e2a54b21582fa496417ab40c1fb2d0143b68768b2e90d71dfc40e87770ea621aaaa1ce911b8121aeb32886b100a21dcb628dc090d70cdc1af90f32a8619fcc17984d10d6180ca118bee90d7565c435584d87aa2f22c17c82919ee289c5168939112e2c343cf8b9f170e1f1c5a8580f8f3e374a33fcc170cfe3a0c70f5739979a5ce45f757d5a6ba5452be8d8c518055e46b608c16af0b18346f5574197f2454459951f5a3ea2e4ab8cc71b27262d5ab81d3270ffd21ae5ca8bcd17a621ac5be8bc905e25c0aa74c1ef29d133f6298859319fa4ada072c0e516ed5bee9c88c26adbb14c42c98c80ad1f18541d08a1b112e28446c18d652bee22b474688ef137606ca699c5930a6234cc95b53c38b7e4f0ab26c7f70b4a1552a09c56f0d2a1924b269412ad071b6c492567da32a2d520aac15502ba2bf2b39c71318111f0e32e87c32495593640c8beea35f46bc51a48558bfa2152111c1cb04455906bf48a32ac7f60bc9624c618bd617a40a6840d18c1586e7418c749b6f36dc1824fa99afa0e847d451579bae50642fb9156ac03219cc5955e9907a616a141c81917de2ee47bc8a27132e57a4404881917de3de451389972bd228b444b892d0bfa2b2c53f8227066e0d8459b8b8b248206c41d082e9179a4f942038305240a4da41e4828305b6304c604892110f60764823905aabd3172459b9241179948f640c8bbf18320154b6f8819247a3062ad8d0fb17f1566605a85c7194a365287dd0fb180555566ca80b5102640f43d48a77160e2b0caaa8bf90b8e628443880c9265620345c3836328324102aaac8192d1a204c81e875d0f5202d4aaa8bdb0b7a35e44049041066e0d846298b872ab6345cb005555902640f440c968d0f52194c3ae915910422e7aa98cceb1665365640980b52876555419b836306c23b64a6f82e92a62628406488cf1b2954c640988192aaa0d84a6f83631db2582405a943b30b65344b5c80fb2a61555605a88090b9238eaa98c9c72a61553e1e683a12e0154c640c9496a9a362446005489a51a2c8c1a58b5ca8d30f345bb545d970662a45bf4eb998a60e84b478eb8a86f309cb8c8ba2876f3824a69429982de0a6418983b69c971aa47628e4aa85b1c3c5f454238e362d2a9f5c1ff1b814ef63e68dc0a73317e4c4452dd85d20d2496e5363966e4d3e3998b1ea54f1ccc59f521197a62fd459e8253269e3aca8f0c733169943e67279260a0f3265c97b4f6f967a3a746d48dea9e4f43bc6f58553132a2cc2745c3a116c5387ea988c169c2b25448d24d5ba2323baa682cd052f0a2c82682c34b06aa2cfa66cc46f09ee024cc564c97b0a22d9c5b18f7516ea603c75592fa98f72cec6008deb17a131ae6128b3b1802398c5de44e989d22fea52ccb3b171e2dd46008bd12d062e9a481c3a11bae289c4cb892d1b7e59ba29bc71b17f913fe5b8921116d513a69538bca84a729645e9423d968e1c6c5e440f781ee094c408823c84a7008c0108e910b8611a41b085830b0e066c7b7423d907a07fca3481ff107a4b1c05a9665027a08f429992fd200508f641e92c7309e07fc05a9665027a08f427492b504a62cb42fc8c7a84a7490412944e983fe20f496380b52cca593409e423d83fe20f496380b52cca04f427486d7044e1b8c4c9899d191e24cc11e8bfd165e29bc57f8be715722da41a584ff03a61be43a98d212e1e1d1c13e81bf03ca23f40a4849d114913fe5b48e8b102a583211ec83d258e07fc05a9665027a08f4129c2e517dd08f666a89cd19ba599441e81ff016a4b1c2fc8f75047a2cdc59390791d124cac3268902847b07fcb328cd5139a4b1c2fc8f7519ba20f405a939926564784731880f318104f65998beb18262f245fc9037176a48fc2fc853681ef20f40ff80b5258e04f412993ab102203dc5998beb18262f2481b8b6d247e17e466a9399139a341c7318bb481ef31ac07b8253027a20549de40f7907a4fdc09e80f700aa094c9d5883d258e08940e9881509fe336207bc0f7107a08f464b4c6b84a64eac09e883d016a203c5c88bd317ea2cf478b8c2116ee17e470a4971819259e2129c81106c23a44995885f027a20f40ff80b504a62ed45998beb1826) (ReplayFast.packedGroup 6 0x14cc5138a2914423a044f78ccd25062f846188e391c12191c3268bff042e2e34a21881f183a206c61585bf182a160c36b845112360c846b64217902a30a440f8c1d0eae206c615879b2f2e2eec2df8c150b0a160cb87871b021a11ac234825716ae085ca74810a94d329a42aa4c618056318275cc3552b7111d685b84749d470c7c8564e99867258fa72bc8431d31324639c8c909c97210ca784deb904a5f52328c6511751366e2a2983a9ae3601c5cf4d2985d25de2642c8432b6d2c163878f1c95f315bca4f4aa18b36392a429c5a71ae11f663298ea28f571c5cb8c445d99d61172345c545211511261a492e888430ce477f441dac1a1f6220ac02327ed09fe1a58ef0828f1b5c3d540e7af6e5e6a045c0e7011505060a0808a827f04fc045410b8216022a061c0c3011502ae055808a804300840a3401f803e051a087c01f021d044600f8110810f3c2c40c84150cee1a2c344808715f20cbc55080530afa1604045880f10a6206c40b8d8b26123d4c13f44159032112457c8c85065e0434582881b10ba203c40b841d08423704434886504ff61446948415165258745978a272b9e09fa20ac4151b3637a65a887351769105620a8b589b371c7c5a38ff316a639c436b8c83142134a65608c1488434b3cb00984e883b1124642832f021a2c1442e8aa1102e3c2c0458af908d23da421d85bf0842107437b4c8587d2021a57cc1fb043a354c88f832e88933c2c04a844908d64f7c6428f36889302547858af9089132160fd822098f72ca459692fb16752bb65a58603168d112604a80931e160cbc7ed83e5002a07ec18a880f2896574422486fe920737a497d48d1acfa233e38b93d290672ccc3bfc717166d13f659b8b1f20a62c92199c1a10d890b5e61696c12e8a21220d4c51b08d612320c0c5f90351011e40e877f0eee1d4c39c886b2eee039416b8181102e0ccc60b8bf317a22f8c61696c10cba4a8451a88db2ad62ef42e58dbb2e8a011a199c3330b9636ec822971f09fa20cc5fa8b9117ca2cf4174983290675dd43cf8c53144e28844cb8ccd10920f34c4f8b7e89fb2f4cb5e8b7c86670ccc9958dbb0b1a13f45e68bc92fca2f0a27ec83309fa2cdc59e8b2716660fbc59644fd90663d5c467860309fa20a45bb8a27132e5082467cb670742314c1a58d29144d13f6301865d2aea4d9c06c8fec866713f419946a1993a2122199cbd317922f045948bab0b3e0cca27ed58109fa1a84419cbd5165655d406c8b648d433d5cc5f44fd9eae30645fa8be50c062ddc5c88bbf167a508422d8993110a3d220c0d85103022f445e18bc5178220a43248a2b1da6401c258ce5716510606c288181050620a451389971eae401c2aa8c8731a637ac59598d31bd61924596428397e630043248be2830361440c0882916ea3004b748be2830361447ab8a27132e060463d8b748303289c4cb911b30a23d5c14190070aaa321c7ab9007063e28ac76986a30a22289c4cb855314563b4cbe186a50aaa28844ad88db295a5ca480e85eb22e2456c8dc868d094e060408088d113010a0ec288f572b5249545158ed30962614474482832c8912c6c2886e310ee4cac2588829144e288446d8ccd1b3512c67f19851150e2b4c5ba8bd118022f8c27e941b171d0b5e072977710d620743bf87770ea6233cc2886a105ae36ec2c685c31052289c51589971da6205c25886b92b0e14cc97b923f190a49045b88b7731122d8235cd0b316791a865ba8bf317a2300459d92411326333440b989909f90b5e3bf881d01ca233c43587770ea6205c5764283a9125e2c113828310661ae44198a27145228b44cb89ff112e397c54b8fcf1646240c174978703a6416c06986fb10f6108c70082d70aa61a84bb34e1f90aa2da2576d851105228ac769887729124114683984f1eea12c4bc598c12422398c85948cfaeee340c2e08dbb01ca1dfc3bb98cf120e21ac40f90f3119e2e9c70f8b75171e5b8459d48cf90d65ddc2e08dbb103e41c40728d030efe1ddcc678907066e20743a98aed005a233c879952d2e0220ac3238a27145a345c2c2892d1272225c67d80ef306258bc64595eb2dd92bb63a98777103a21ac07297771a061dfc2e08dbb319e241c467881f20e23ae2467d38f30d90396bbb886b0f021ddcbdf80e50b7a61a46dd91f9102e57a4318924d1fbe4df433c93b881cb5ddcbdf886b103a1e043bf87770ea62bb431885c70ace36ec68080c9103e5224c54907101ca233cc43980f0a722d92576d77715da4cac3bf8777102e21da92ec6490a2e4a4435485fd31212bb6bdf886b103a1dfc3bb911b2a761ddc3bf881d10d6446cbdf8753103e560ca968aed16fe622c5d68b2b172e0f041044aeda4ca2bb4bbf925ca4cb2c9c59685fd0c92499292ecb9923ea2c942fe853924b963661728beab01f62fc5b28b7f17be0f34c0758bfb17e1974b868b66b17f56dc51a8a3311b6345ca4f98bf0b3e314c5b058bf98a62c82c54cc25185a305c5f98bbd16762f8cc2fc59f07dd5ddec5490eca903211c7329480a1db1dfc3bb93c510d61ddc84d97a1102e20743bf87770ea6617c87698df2eee0e4c5aa8b3717de636406c834f0c0662fc9a358dfa06e2fac5a8984d16664d1c06c834f317f289c4cb892d0ab2108c37d81d31de15dde40e877f0eee1d4c3cf839331b262fc19b871b1696)) (q (ReplayFast.packedGroup 6 0x7fc5d395691752596c40c93af173647d45cc92911725447e6788b79100a344c5cb92e910ca21c45d4911f17354ba66a6946499e336ec1b093b70b8e16f45c98b25172e33c42e38b9b0b7a2e5c5d48653173e2e4c22d858d158a2e844088ba7103a2e64948c1b11d892b167b88a3511b63a042bc8ac51ad93b162fe899e99e32e6c9958dbb0b1a2e7c40c89c910be2e645d1925d13173b144fc42b1973e2e744c5954b19e20ac2932c03924ab3aac7314cf1a76e5b224e4c86526550ac6aa58cf110322e644c58b791f62219495293af10062724730858d056148467318b92a21747e42b4499f8c92267c4fc4cf1a2162de46788b971f6207fc5d38ba91316296c5758aa724222e6c2e388712a96203459283632ad22d7a908d10b19e22ea45bc8b97223f33ac592510b973e262c5ce911f0b925b22678cb9f131633c4885515ba6563c82678c5bd19e1442e5ce8fb103fe2e9c5d4898b173e5b4c082c5bd03fe334ca44971b0209262e5ca80b5173214cc8858ba9164a456c4c58b9b0bf219340d88e2d0d4a2d7c4e789cb132e333471494809317456c4c58b79016a2e7c5cc8b95173a5b2459285cb242207fc4388ba71b16180ca978b5f144e41e606c9078a423172c5d18dbb26e9456e2c6898b16f2447e5cf8cf1973a36ecb69498b964a02d48858ba9173e2e545cc8533173a1b3c18f911f131616346789071123624a4c18952d23da2e9a678ccd32da5262e5cf80b51732442c5d48b9d172a0c7c29986cf14b62bac553937103fe2e9c301898b1052377caf1876f114a319c9698a3523fe2b54c40866319e1447e18f8b9b0bf219342d38b9b267e2b52033c6490c06019c01c510b973e2e74885880510ca509a69fc58d0b862c945cb81b11a7d442eb30910b1736172c680510ba2162e745cf911f06c65b5288fcba70d2a02d45cc8b950c0654bca1488650d16262a75fc1fb1d7d442e0ff8fb08a57219c40244f98a56024c27c951a9ef71934a4044f389e60aa4456407f8a8a02d403f8b989c5314cc2fc855308462e7c03f8b93085a2e744768ba1164a06c435289cb199a3dc45d492a528d501fe34a853303fe2e9c2398b9b0bfa1f3452d8aeb00fe264c66a899712b627345138f4f0bd21a8c4168829097a138414691d280ff07fc5d38533173617f42a984730f9a01fc3418a211456256c76985e90d465f0c20684e11ab310cc7bd85188d072e745d38533173617f49b2407f83fe2e9c2998b9b0bfa154c97b854514b62bac7fd84291316376c6ef924f1142237c1dd807f12c22734341407f8a6617ac2f498ab027201fc253498b972a180c29987cd144e2884515899711b6256c76992f70aa6108c216842f172634242f585e9015e05346ac8b9b03021a8c09c84e10a32262c4724d59a71a35647148b969a1334245cd938d0b962e5c517865d175134263268649175234245cb50b38c2e42b606b8ce6a1174adc5088d170c2a34cc2638828a03b377c00e88a12bea4af44244f4b87a23d2a7f6c7a71fb70f3c4244f758cb2290435241a78cb2069a373ccd50dce4bda7a9cb9d1dff1c445cf49c99a062e5c0ff8ba7063e20645cc8a2f23d2171c5c98b95164a27246e8d2a528d927265af907130651e063c0936c81a33d4c77f80d08f572724ade42178b764da2068cc231ba230ac4078c29102e30743ab881917e2085c5418acf16262f3c8428533105228a451089ef12b603444bd8c150f325c3a068cc231ba230ac4078c29102e30743ab8819210a20a451489ef144e24e44cb8bcf17e2085c1b68a83159e2c4c60a8c330f321c64387871b028e2b64b878b570bca0974131826101a2062c0c494830f560cdc1ae8df51719034624e84a30a663124928896710fe034421985589ea7308c6e88c2b101e30a440b8c1d0eae20645f8821715062b3c5898be10a723d4c8428829144e28a451089ef182a1e6436b814715b25c3c49290190946098c13082f90cbe312a7b4c6df0e913d4e7a98c149eb70bc4441887f1dbe0f4cc4d4f5398663744615881917e22f8429c8c23101e30a440b8c1d0eae085c1b68a83159e2c4c3cc87190e361b5c5dd8b5726d211142e286fb17fe3f740fd864920322884a204dd19866308c6e88f53179e210c10b836d184630543cf8f5b10222074614908528093d6e6118c150f3e085c60e86d71eb64e4c696835d0ea62e34775920b05e228d46148925102614cc5f84f5b982a307436b8c230f3e085c1b68a83159e2c4c5b982eb1eb630a4a208757072e289c5148a211d9224944f78ccd04c6442c56c95632b6a13ac8c74f5b85d6204c5f88533124a28d47754f539846510c7a98f5b17c13d4e7a98c1d103a2fc44088c29042e0db46118c3326d211142e286fb1fba3054af6871b14662d5c68b81fb295d0116022813f827e031a7a9c8431eb62f847a994090b8a5f227adc5bb2f913d4e61187391c7228cc61984451b5a54e437d93950ad63d4c18887ab18293d4e68b8739042e0db45b9944105d6204c5f88f378a723bc65028c14842f308c10b8f371ea65e5c7788bba9ea72e9440f8c1d10422fc440d8c2b17c24a0c51988151852510c68b875717e217147bc8bfe9e6f085c77fcc231dfe510a78ec52b09ee3d6a77fc5bb1de34da4618432195b2175c4144217974a20845f8881f183a206c61588151852308c5e790851d9e) (q (ReplayFast.packedGroup 6 0x17f40d885b11bae28ac76986a50c9a28bc6325487904a0304c3f89b325d211cc558858d0b7a1704948902d267e393c29981b10d0649bc1af8b110d4a1934632948390ca34ba930d46f24de2094060987f13664ba4239902d30d24a4406c86030b564982a37c47319a63c82060c9b325d2030405a85bd15625c6c40c8dbb27e7343c8adc1dd104201fa060c0b5103226cc974847315fa56640604afd95fa510a060cd79018126cea21882513663f448ad987f1032319439095dd2b324cfc675902ca2b7510c57e8539104a26cc7e8944308b6413c558902d1e92268446d8a3522b6319495295d924dd456eb7f924a9367510c41293f322b64cfc4d9987f1d8a06c481649b3904a456c99f946d136649bc1af93f32886116c40c8c65158a5ebaa36c6530c9262728adc473156221c48ad49b3956251b44d9933f27a721c499549b3a8861c4c603946d06c24fcc22d856f104a1a544d993d3158a31924d9c9b306e151b62398f20a6cb2ac4412886510e24d9463253f38b3e40b257ec7212bb90dc640d807e82ab19242fe8a11141e286468b88851da620b4146815482f71a24a37415592c2166429c857502aa2bf4b0389630bd605ec05b88a106e24fca985d379261551ae29387f09f3b18247ce546585d2348c4d6544bb11a28824acc3a5109218f451d815712b150a616d8404a4733e7c937475d97421d745ce51498ede1d8c6034fab8b323eaa667ca0b199e4a8284ac5390bfa56cc2b94fb58fd23ed43e549b3904a42548a495dd072e0bac34a944b30fe17f46648db7144e077c496882522920bac17e8ab106da550491c89b310ca50a473092e8a897425417e869510320772a21cc050eba304284acab1104a0db4a258c65212a4ba4a21987f016a518e2de8dbb0209512e412881930fe0e5c175944328964ba2a21d443069640b2a25c825103261fc6648a270a72413c49250958d2a4d941b6902d212a5482a21cab1104a0db4a219277205a16c454892910b7a28bc4048c6506c20412a21c5fd072e0bac1b692cb28864a4406c902ca8872ac441293af276e04146325429a67e17f493782eb06da14e48279746a84f3a0c69e541b9a5e3f429fbc8251fa22c0c5398abf2dfe3a62373c6030dcd4f7e39d85e8a7a7194c815881918c94e661799844a72b11cc9bac7292f514cfe99f8bf6a6e34dc4603877124614dc63b2875d23754d962b78653280e4cfe3ae8bfa9c9b199c72652e997ba1d745ec529197961d745e35277976e1d745d95149a29257741aa902ca4df5ac45b5514996b20d5459d502d966a1d745984f7b944e28846b28ccd0ffe212c5f8864d17fd06567bd8195003d3dee062819500413b5e2c98c409d5f1e246d64e29879a26f269fc66307a2212a678c07f2ead31b61d092fa8d07036487c46739b6e13560e98d7289270f2c0d28404833314e4a80411183320442158c5c726264d840c984d11e3901fe2498b95016a2e6426a807f0c0617e45d38ad1173501fe03f87cd0562135424980b517322e543718b2518da2e6c2d381b11a122ea469f89cf139a265c46d8d1724de33c42e18b970c9219cc8a4868299e3124c6368b9b016a34fc4e7899724de2e7c678807e9a7f124c05a8b9900fe1f346368b9b172a2c942d381b11a122ea426a8a5b154e34fc35286ab1012200c327833710be2e9c714899d132e225c513952f1bbe4bec68783a31d5e2de2714c493016a2e646368b9b164a06c45ca85a70d4a19245cb86ab0a161354299926f0aa6108cc234d098c9a3b5c7bd4c6d80fe13545cf85cb18da33c638d8cd3168531b626a85cb1a022ea45cf807f164a124c05a8b99172a2d7c6368b971d2233c41b0927698db489c63695ec80ff2e8c24980b517322e5426a8d09164a38a45cd85a700fd38a626a897190e247a226ac4d528c915de4b8855489ab135424980b517322e540ff8ba70c0615dc5cd88712e3634bc5cb8b2516be3746c6192268aef124c05a8b99172a07fc5d3860309aa2e4c2d185771a5e21945d4864d1c52264c66a8997199a2734513884b25221a922bbcb9309262e542d18695016a2e640ff8ba716be40b487c44d589262e5405a8b990a660ac45cf8b790aee2e6c2fc8dd116be41c419c972d174607fc5d3952d2e8e13546db529187ee4bea936c5f924d93746a329291175237445c952918aee2e6c5c98493172a168c5bc80b517322e7c326939913c62e8c51a89971c5115de5cf8b930aee1704652946299e332945d18b25173e2d7c401886d10ce4ba4a968ba68aef2de459283411726124c5ca85ab00aa2e7c05a8b990a660ac45cb94a308b61c842bb8b43134226a4b2f8d8311ba24fc5af981f1c2e03641fb801689ab1b5c0e988931741124e5cf8cf11686124c2e38ca5290d124e6788b43173e5dec67882b10b9232cc2228053092e124c27b84d524231f846d6511f892e124c27b84d589aa36b2678ccf125222e5c41e85bd174e447c5d18a2f020a2ea288fd11f06c62d7c9488b97107a2e9ca9682b11cc233c48388b25066e2e7c974881910ce2e645cd85fd199236dc51581d31da635cc90852e996f22ea4879879f0d414a46678911f06c641c45af8b25173e2de49488ba325d22e6c2e38d01175243cc3cf963aa5d333ac0d88ba910322e6429c864908222a842fe8517174e2e4c42f8cb2a5232c9452d8aeb154e) (ReplayFast.packedGroup 6 0x40b4060927715622094097978f014a092463293af2522169c2ca933f1a064ba2124c0a5104a04bcbc780c124ee510c558844d1fa25bfc1a0868525220924438933f0b364ba445d926f2f06577410689211b7228d449c8e81065235b40778cb69243561460348bb8d0a4a440528825025e5e3c558824910e24cfc2cd92e9089a3f441a096ff0b1a0e841748c9d290e1a5cad14685904a0294097978f018249dc55885a70b2a4cfc9c692e8889b210c052858d018249dc5588825025e5e3c3a9844d2522169c99f88710a4e35d440687e727761f2c2829236889b030493b8ab1104a04bcbc780a50b1a343c93783a12886210c8a487cd04924edc438933f03ba01fc410987f0bfa19346eb8eb70d0a28843d487b50f663ef46668ac7161614642498c58814b030493b8ab1104a04bcbc780a525224ebc2e48c65049221c499f81b112421934c3f88bb104a04bcbc78ab1018249dc0529291275e31941248871267e06c422689210c9a61fc2e48809066e3f44410807f05e23a8c7764921818249dc412812f2f1e17245588809066e4cfc9d78c650d0a1a9441385fd30fe2484b7f8e272b4524862e488bba76e4fca342d443104a04bcbc79149139a272c68b8ccd1912568c249890d26e2343c91c444d904a04bcbc78ab1014a4a441248871267e06c40609277275e3194a2192e926ca33ac7e893b72bba1134285953d24c11136412812f2f1e2ac40609277014a4a449d7824910e24cfc63292e919d63f449db85c91a1e077403f926f00a64d9424a8451212a1132124c825025e5e3c0608cb324ed0296060927715622094097978f0ea61a1405285c3117621c42938d75101a1fc43f3824930921f2a45dc0c124ee2094097978f014a170c3428c650a8a02d4c3f8603267e1a0c32681b124de1a9468796ab13950296412868518ca04bcbc78545016a61fc2998603209e2ac4974865d117621c499f86830362029493786a51fa227341af8c8291774ba4412868518ca04bcbc78545016a61fc060927715621d4c3fe933f0d060294a0d926e8ffb149c2e587f1101a1d76124932e8d0b2094097978f0a8a02d4c3f860326ae2094097978f156221942a280b530fe14cc30180c124ee49bc6978d0723d23f44974933f28da1042097c12f2049106629c865f01f215d2097c685267e04bc2d9902c825f1a1499f902d104a04bc632881930fe17f4509864f104a04bc632881930fe17f420c80c11a6a452455887cd06b206c450987ff0c96286450d93711da6225c03a86ab1d1a474a342cab1018249dc412812f18ca2064c3f87530a4e21a478f89f30cf64c2c9488603205a39c45088d171036530220cc825025e319440c987f018249dc5588753074a18244168a27145a359444b902508321ffc2c686850a4e21a478f946b0cf60b34c5286ca8d0b20940978c6510320e94c3f8609105a289c6b284190ffe510c3888aac89270f447cb412fa88604bc5078ccd1ca6285c4f28a1113d6413c69a91490e22301c581904b0eca36e47b88eeb07a2124c4509371241a244427595d71ad9124ea218711180e04bc5078ccd1422345c6dc94c9104a0e944168609089b2084c3f4437948250a2097c12f252239c4816412f825e1ffc20cc359205904bea218711155a1ff42c694430e22301c38f90251086030493b8ab10ea62094293902d0b424ba420c84371fa25bfc68f8a3b112e04bcc6e86790fd60b34170840526f20cca097c0c124ee2ac4293902d0b424ba40978afd003104be69a94430e222c0c8a48c070eca412c3fe96ff12b2319c48f88251fa2347c51d88971466258451a89390e3e40944218ab10f9a1d4c15082df05b61fac24983ff080a3f5c97182c326e20e24413811d0eba0e1c1928821025e1fdcc3f86610bd510de293858d13662bf422682df279e0b243f54419818249dc2c68ab10a4e40b42d092e908be1a54603876520962c0c55f8545288634d48a4875324de512434289b315fa113415082df043a1fac16482c31fbe0f441e38335083210dc0e981d10215117e2349458886f40b406092771562149c34a8765288634d48a483051b6e24844948d1126e233348ff4419a05a030493b8ab10a4e301c3b2904b16062afca21904f1a6a45243e687f705da0bbc20c81e512424dc44508063122221f44b68265093e117c21b874d117627c2490c14923b606dc494892d199a289c7b8882d0c8e17dc362441991f223fc47e88ad10fa25ac4548921093e117c21b81ab0f72225c20c4fdf937a58dc4ac892d02422294183830d11fa2c0617681e495fb19d49f849b38cf22c02342d44924de301c3b2904b16062afca21904f1a6a45244128fd12dfe4fdc342863d12b2083c8b940c1904a11cc06093752f1d113e1e8953e818311cc558882513664ba4060987f089e3f44816834115fa49bc1d082e928ca14cc94885bd1fbe200ca43886518c951964128fd124de0ba41d0902d209e51944929291144e3f7c6eb4afd904a113c7e880c130fe26cc974904f156251bc2c685bd0b824a4457e933f1c9e14cc1b192a51906319451989e2a90f20947e896ff236e20b29a0d34110593f7e2fb85fd1e324c4c99f8fdf23f2621490052618e2a301a227d48713664ba42399261156240b4a4f933f10e2135c730844e89af01b429284d70325527ea43946f24de2094060987f1562))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x15bc8f08dcaa24316f42e092711c9d1e6e1c4852c8433025410c943c8be71e6c2f9511f874e448490e404986920b3c1e787b100913fae0ea81db06920db45878a7f15963fac303860922862284251891104ca412c5198a3b13d6225c3a692bd07a24d2a825cd3f115a4af48b54feb961e29fc56581db06920db46eb8a21145a33344ad88971a7e3fac11992209fd749442f785e9027219847f5502d8b3e39e27efcb3700fe3f7c1248bfd0742209419b8bef30fa33242fe8361145a29e45aa8897226d3f7e03f82eb05fa2c3c53f8acb166e0cdc61383c707265b2c6be90b106c22f3449c8b8b30f2549c0898bdf1d4637e27e9cbf916662db46088bb50b62145c0d8875724cd3f4606f800b2e91196e32d865f1dbd3e5e22285c9223d3a5e22d859f1fa5369e7a283b31e8a07f46d3831a9c4f10fc37e4da79e8a07f431c8d210ac61bf26bad6a313c534d65f78b3724822dc2680c3a12e261c6c7c68b47144e1c5c51489ef132e28843ab86d70e362b645278adf15362d2c7f98b570942128c6808b5b04922d34bc28b1e9a0333347f6891b1a7e0bbc1768c4a8a5720942958dd715da3404301871b17dd340638d8bcc98df07e412742d785ae305a322c5c118de398432286b10c5a18c464f93b91fde47c42b4464598de4c4c92686450836112c0368e9729de47e2322d24d0b8248042c386790c8a4df2572c70f15c932de6f38e9729b131be2e08c6599a6367a578c63d25f62bb43e38b8094e354441e694bb19ee1d5cb898c108497092c3e349f185d20f348db8c529337182445248678a724ce2342c76726b90926680881b00fe17042e3858d10321a145ea8bc1165609245bf886716ca0cec548880f17c5219e2e086850b962eb44338bdb1c6a22ee3908b48849317043428b2b0b8e2f0440c8bd50b962eb440d807f04920efc42190f50b1a219c40b8bdd1a5e2acc5338af716ca583c06c838b1baa24a4498894112b63374a33837b0aaa155c2ec85df04ba098c578468785d60e2c1a5899a8d0b092434283e707d2006443385cb2656370428f87bf27b914ae60b852b18251a1640d807f04920efc42185c10b8e43d42e5858d10ce206434288d5126e268457c880f0d0e0bc445d8e35251a52d4837973d1c2251cc5268adb165a196c30194010db21094b6b48bb908643d445d8b45163e4a8c5a848bb80fe0bc46d392ac8d0f20645bd8b8728ee089c71a948911751a162e0881b00fe210c2e390f50b961a1c5be8b7b16462e1c342881717111a1640c8b811546295c5738685101e2e3a343c9430b82206c03f8249077e210c2e390f50b96163443382f10d0e2ed45e48b3312c6205c608849b0dbe27c45a88e3516da0e2c63749f181f620645f58b0714ee2b0c178804d068a31dc49e8d7b12ba04a41c28a71019e3d6c4078391182d1a1e40d807f108617042e390f50b96205c17889630dae27c43438b3491a7594c5bd452b904a3044c268ece8493206c2e385cb0b1a219c29588d3049201fc40c8da7149a1c6462ccb6d17d62f245488b3295632cfc5a58b4715222c7a526cbaf16c22eac5488b2684932934469852b00fe205c42185c10b8e43d42e588190492268466a8d1718221d5c5da8ac318b21b7c9874249949a205c60888671a5e29345c3852b11a61d5c5588d1719aa092442185c10b8e43d42c691d7149a01fc2e5881905e2258c36f8bb518b3209453b8b0717d62f24599984d136e0e644184ab1926e219c1248d2f20de293629585cb10ce1c6438d8e35168927c65db8b3525462e224dbc603149925ae97d8bec91a714ac3e685cb101e5042295c07f0a56304c40b8c1b0492172c5dc8b0f14fe2b2c59b881917de171c5e688430b8243d443388d30d0a203c61248d39772116c4d08f4917161eae9958dc08d0b180c66a8d17140a0bdc52683990eca20c2295c07f102e172c2e3858d10ce20640ff852b183e30445f68bb717962cd4402833715222dbc95296928a5701fc12485c710ce20642958beb0d0a2db43d582f11a5e2e1a3d5c8670b82171c124807f10322fac3428b6d03fe613460b884321ea0e44697906f28ae24dc68b894312c6605c418468583fe0bac60b8bc930662cca295c1ff00fe092442185c10b8e43d42e5886710321b5c34287ab0a560cdc1af96d905d6585c1c58929060e248439088d31779248659680d91785234e5d59833164d1eae0ff82490b8e219c40c880506be0d8459f8b5930c22d2c5a39833163d1a1636b81ff00fe210c87a858d10321a143d5891b124e1fe440289931252234c4ae893f12920cdc57c94730c8e21743e087bf003205dc45d8921163e4a8c5a24921a3ae07fc03f8e352e7a43dc1e08e111bea084410794b516422b6c59692af01fa56f485b8603195a09f421348bb971e2c8c5c08b7d16822a4471a8b5c8f5701fc83882f1254a2d02342c80500fe210c87a83370dae11348304249902e210c2e085c721ea1634433881917aa2f045958bdd17b61b5c1248805066e206c03f8a9116ca38d46978b4916fe113610690f6849317045ed85cb175a2f8c0ff94a8825f1eac75a40c181823534b5240c1970a03044db8b7a81832e14b7a836316ba02949d78b9118a6288466680c11a0e2dfcad186470cba5174aea970c818302941b18b5d18a628b444b8a21199a2e24438987b170e3dc44108c68814b) (ReplayFast.packedGroup 6 0x192c1d18e7523a519ce0ff8c2d201a557c91583a10ce65f446eb8fd3144d19ce0ff8c2d24222e441748672a42335342228cb30b924eec90884968f9f2cf45f28b9118063f8c448845d0f9e205461644198b36273c4ea88db112e275c20c91713072570a247c4d3091d498605a8252a4bb61942a9525583fe30b45e98cd51a2e397c5bb80b517ea1e6e97d879b25ed48e6064852ca46f06c41aa812aa4671494919522ba456557a481cbd3016a03642d5890317e923ce47981b2a46718b40c9522ba3d230645ad8871245541d61e38eeb072628ec59f889720e948361d091f38c0644d632e8eb6a20b5afc60246738ce617dc7b6467387420ce43394f07816a62da71cc0b517e52a161e6955919de21224b3c227150924be4d88c27125e2efc7838e3916ee30b44b38a2707423f4e8828b3c9e0f3c1c5f28ea71c722ddc6168c21184e1d5c4b38a27125a171ca068bbf0742522c6dd8b9105d236fc19c92c103a60324c508d7324661b446074f079c723c1c7538967144e24b4a078c2716ee30b42e083a1291636ec5c88dbf03a635cc9124f07984230b471c8967144e02d45fa8f07177e309c616875731662dda783c0b517ea2f4c5bb8997315e2cf2753cc272e42326cbb78b5b1c722ddc4b38a27132e5f44a108e912c9e341a71cd48b2cca0d8c71c8e9128a938e66ca8bf5184e303c5f28c190e322efc6699783047e16342e58bd3185a2cf40338c0292cf525c4b38bd31c7261646108c27185a3a9caac8b769d4f38e44b38bd30b8e2a54a074e3992ce2f4c6a4c9b1281e326e43b8cb29573014c7cb4a0381f203d4625496792ce30b44d8cc272e4208fca4549679842309c3ab85451052180cc3147d192ce10ca3e7cb3d0b363d9a3d1d0e12a6a26823d0cbad17c62f047838bd88ed7165c92e450f99aa265c4e68a27105231aa01cc7cf297660ac01c880f0a1d00e664d8d490f9e1e6459a94bb3056206412491f300722ae47318bb72cf62fb403f8f2f0ed63a9c3d089b1291a169c51686ab0d4a225c3e986491dda28945ee8a071d211e862e497831a1e55123b5c7cf0f322cd4797807f297660ac40c824923e600e455c8e63176e2fb43d187a1069644d43b58d1516a626c49db97f880731f3ca5d982b04922ae440c879917da273468b80391c72275444b8b3523e659ec4178ea710521f446a48f2f1406289419b939316a535263e794bb103660aa64dc7cf297660ac1248ab9103247cc6088beb0eae2ccc64d81b117b6166c32486a5139a345c6a44c9ba9761f3cc1588190f321d5c1248ab923e62ccc64d8b51226a3a9caa1835f1fa6352694c8d489fa72e1c3e794bb305628b444b87c71a93206c5cf4c9b8f9e1e6459987571fa61f3ca5d982b10320d8c7488d492cca326a7e9cb3329761f3cc15881917d6092455c91f31d4e206c7e9834b00fe170c6dd9201a8ae34528f9cab91e5a17f43cc8bea905f375caac8f2c8f9f52ec59b8c27103209245f78bfd101e30942fe91f316e248044178dd7144e265c72f8bcd1a26206c3e751c3966e206c8e15201901e2064124911aa3e752ec613881917de09245fe8c1b101e30942fe8b37036220bc687858d24022f7c32485390d4a273468b89610bd21cec94c91f2a40320bc687858d06be2cdca5d8c2704922ff40d8880f184a20645f785fd1a26170c5e68bb90a66206ca958a271456265c769855308fa1aaa417d4bb184e306c4078c2510322fbc1248bfd0bfa2cdc41791f390362e8a8f8c8a724a2239409c85eea3c314cc502482f97160bc4a7c83911dda254468b8943291e20ba8e1cb8b068261f28b9cc130dae11328b5cbcd0bf25ada8a4cd1725f5415e7a58cb11bd91dae17580d90696375450a8d8312a21daa7f9c3d1034a4f923b5c7d10ed61db45019221034a48c27efd1f314c9364e59b8bef17fa364c5ef49b193622f227dfc5f92c6935266a48bb89b272e2c6c998669cd72d9c5908b5d30ce39ac63b4f0581f24a0271ccc05180e1e646044dcb8a723efa64dcc9b18322fac1248ab91ef217f492a4c9b8f32567c1248c9b157135265da8799176d326e6038f2d24ca2fb23e7cfdf06be2dc2287cc17184a1e6460f4435a292372c89085bd0b82170c2c687cf26c616342de85c30b8244846e587cf20ae10d46138bcd0c9a143c4cb92f71a6a0324296838925f628ac7698d488a1f273c5138a35105a20a4146850e886b16342de85c30b8244846e587cf20ae10d43998b5a886b145c3268fad139e27344cb8d1712c220b44148039051a1dac21a87331fe510d61c4802f0bd617a40a7840d19362bcc21a4c9ba4824bdc064852d254d1f3e5dc928b177e2d148018bab164e1f3c64d89cf139a265c68b924125ee20b45b0879b81921e6a3e7cbab20062ee478287ce993745ac4cb924125ee2d84064852d07124bec5108ccd12b638e43938c9aa2d726d45138ecf0072326a3e7d05715562ee49458a5f15de2efc8018bab164e154c4c98cd5132e33344ad89cd144e3d3c87385e90d46069c4168829255613843e7828d1142213c46f83bb2092129c0068138a0af415c5e68733168d415e2998553132633544cb8ccd139a289c35c882d10520a3428791c316b5143e0d3864d20ae2b2c53f850ea293170c5a58bef226f1ccc5d74c9b8c9a17a47d690572f86103427084331936129a6e5c5c117fa)) (q (ReplayFast.packedGroup 6 0x16c02b80591c231c448574d6f95de01dc03a807300b6015c02c871d215d340668b8ec30ea62c34677c35315b52c366c1907f19412bc668b8eb50a8a180c57d8af1016a2c4a578c39705d64a5c56d474f8dd2432a315c4450b8a15a2314c34f072e48146fd91450e3e2b0a032c8190c52309c03292248c5302d440c861b180607fc6168629045617dc3158d4d066e0d8c59e8b7703620e8441090f3268118ae40c806528a118a640c822b06c218a405a939b276e2cf402a87e32f622dda314c0b500ca20641158c27181e4edcaa3431d8e3a2efa032c8191832019461686250c5218ac18e80b503f22bb4615435b86b62f4a2afc71f03d10d6e2d68b3c80cb019440c835b103a24ba1adc8190ca9019640c8c1900ca17dc1ad8c2b0abe2ddc8c694ab2736300c5e990e31422345c76e8d2d15d90d6e40c822b06b602d22afc81905fa209403285f70e9e2f4c05a8c2b0abe300c40c8c19303a2bb638f8b5a8e9f206460c939b1d5e0d6c922455f96ee30b497390e286b74e6c313981a863b2bb469086fe80cb2064032881d06b630ac497874f1aad019640c806516ee0c7437c81f9273602d45788c2a86b720640328add16ed0c761158b5b06a230aa032c3371032157c03281fb04562d6c1ad8c2a80cb019418e455f866e20645868c2b0456201466986bd0abe49c21adc35b16792c3640c835916792bc640c8adc95db18a440c862517a6187c60194fb0cfa08ac5ad8b7718560d442d287ff1422335440c8c03185618945e985a50bee108c899855a95bb0d4c59e42ff85fe5932288c5110c961a8a247c5bb1a9e15a45528053011601c4234848e950325a42194a1f9a2e335a4b5c6f72a721e4a3f0c72f184d1f26420930d01d234820c0c64f03011ace36a867f85ee246a339c8ff03c91956b7d8c2a8a57281460c44fb911622944728883081a4aea27ad893105a30b2173c84705ce2122121c24316622e14b848bd887ab2f4459d8b8f17c603ec2ca89d91c710a760278e43009e494c027922884eb090c3878dd281472f347c18bca809f013c1158053014634141ea85c31a0e21dc14e84f52eee13ec37c881f143e09d403f95192a5a524c3cb907489f7207ca3e44f5809e028c11594bb016a426c9e28d0509ea2d5459b9519179a2fbc60d8c13009203642998603074214ac36b92cb144e0bbc4968feb04fd13d627d865509ea34045e446559a022faa27dcd01182113d63018ecf145a225c510895b199a28a44ff8a27125a1d5c29983a11a025d645a88b3314ee2b0c16c8449234a09fc9cb8ff324421f6c1e781db09ce47c21eac0a300a6013c11584f5297602d427d83d516e22d8c5b28b6726922dbc941852199de4d1a27dcbf3184a2f445f18b3b183e4a0c2ca8a35132e236cb2e94e71f226144211845115010f5627d83d5179a48345f743d59a022f242908a27144233341ea92a116590f564cb83d5244d14861d0955912d513ee5ef8d0117b513d605a80a3009e08ac40f807f28fa5284a3d839316ce180c32e9128814702d405143b7966e2e2c7088bde814708ac05194bb009e029c7af83b71e0e2fba1dbd3c5156a14cc3018a7116aa2cdcaae8b8b1826212467b820d146a4d9cbb689971272108c08bc329022e1562173d8552ed10b2eaae96428147013c05380a2853b1484221849684e33e9c5e040a79a5e5d9468740a3903e013cbbb86f90dee07f40fa80a3088602d4029822b00fe029c33f82710ea2524c27a84950b96170c7278fe3225109c63cb850509f654cc24a85cb1c9d028e05a822b053a207c03f80a3014e1d443cb82c70592484c55a867f21e6620451a8a3314760e44a9989391a2e225cc268b0d15e25962053c07f016a08ac12b80a704e2484c55a867f07220b2c5868bcd17de452449b42cb87220b2c5a88aed0f3e54ca165c2d9264a570456e42758b861acc2c140a38f92028a111cf390b1e108c351927321c1013e40a804f00fe2b440ee404f90262054408822b00fe19f47a883b5009e386c37d86f908460c6c06490f3106a47a4401858d0b863d5cb2183b7146a265c49c85572e79013e027843b0dee08ac40a807f106a47a4697880321e616342e1865522265ce47ab8fe30e365f5a027c8150cfa20440fa82751ea20ed407183170a5a0b9c19b8ad107da43cc0e98149045601fc23982232e72401c7ab8fe3076e61cc51a8a39199a235c49c88db1da651ccb9e8a55009e17e45a58bd517026344596422380a6170c042846b044618fc1658019027f042409f404f9fc640cc352972903625f5c591804f165908ae115892f10224034aaf822b125e1f8437c81d3245619cc5ad8c2d2fa235bc5bb8b3d069e29e47e9c81f00fd35beaaf900d045624bc9158673016a48acaaf900d045624bc3398bd318062cf42d387e10dee10ec22186f903fa01c40fa80e3185a5f442118f170aa6265c513882d071214b443b8d070f9d1f86806822b2f4224ba339d03f193508aeaaf900d0ce62ddc3f085c9088a353411593191aae125c37f852330ad1f86915955f0ce62ddc0ff8c032fa202d43f0835f1a1e2cf4748858d03623f8c92a8d6e8fc348acaaf900d0ce62ddc05a8f1717ea07fcbe88bd30f9a11cc6018b3d0f9e169c6838fd30aa6108cc2387e10ded3f4e5e985a7036230b458d8a8b19aa265c4e68a270d4a1aac6ef882d259a) (ReplayFast.packedGroup 6 0x1a5468885dd12c60e5c6c18d17161a0d347618ca1051620b41ca82eb1972132457888a911fe3dfe398874e961b3dfc68b8ce90f4e3b0c6118767161a302a7bfc7a71efd3fae6fd89629f4f17dc92690849e73205c59a4f0795e2345c1cb8ec3105a182478398188c53345c76185450eca0e5c705882d09921a545788d8305d632e465083951a22606485188fd1e0e001c54b862903c93c1e2648af112860e5c1758f071ea2258a674c7a71e723dfc68b8397105a20643d38f39210a205c60e85f71552360c1758307019249346744f7f86962ce279ccf391a2e0e5c4168ec309921f3457889431b060bac1a68df712c632e41838395223e4b440e088a525d6281436e8741070202bc56188829e0f1b7c3b28f069e73345c1cb882d1d861324554869510321e9c57889431b060bac79c9085069a37dc65c8307072a0a2c2a58d11114a2abc7a84f399a2e0e5c41685f7155221a42a28f390cee16e467c86c703224d349264f3995521a5440c87a71e72345c1cb882d1d86132457889431b060bac1a68df719720e541458d11114a14e45598f509e732fc429c8be09e6f2f1c3018be89d5f1b3c5ec4c4b959e2a0c6254ce999d22fc23dfc7bf0fcd33a679b8be095533abc40c87a715e2360c68b8397104a0bac761882d099217dcc288aa91fba3ce45358be71f3e3dfcc0c876511fa22847d38ca1060e2fac50280c90a8a33a405984450ace2ebc2e8856f0a86003c39081e49f4f20641a98b2c9eff206479c881717d93ce640c87a71a2e0e5c4168fdd1d5e2aa46648f391a2e3b0c586c75316193c1e4a190a30e823c1a7a8c5dd208e06fca6d4f3986a62cba796cbeb0e2e2fba757c6e31d5d3c1e81d83808ce3360c1cb82eb069a37dc96886708f4f1e9c66f8eaf9a2e3b0c40b80a49bf70a2c9ed874e8f4f1e9c6fd8cdf0ce6345c1cb8825181e3b0c27a87672cb6309a3d3cdfb0ce6345c1cb87a717ea4bec5e94ea7920e20323d3cdfb1a2e209412487a69bf719cc40c80651b060e5c17580b513a6337c3398c0f1a2e37eca728c269bf72cf42e38c030a8a368c757822a99bf19cc4128cdf1bf62064115912322422f9405a85c718062cf440e8ea71d5f1f8cbbf8b909bf7345c75a8f071bf62e041cb867319be3abc1248be7104a61442de988b2efe2cb2783c3970ce6337c75782491bf6360c41282eb224661442fe85bd17062f5c59785390676258c65081d317f21b5c79680470df13abe68b8cd5104a2fd427a85c70b822f4c30194209bf7337c3398d17072e20946fd8bf509ea4bec2e38bd29bf7345c1cb82491bf620b47c688171e5937ee1248cdf15e2360c68b839705d63abc43289c9100a0cdc65c8ca103a6224c24d8abb17ce2d345fd8b2f272e37ec24387531062181c85191448937360c65081d311260e5c17583071972337c5788d17104a44bc6eb8b4b156e2cb45f689211d863e7c26493970b7a451424d988a9d5f2ff48978bee99bf360c68b8809066e437a63dc45b1589270603e813a8f4f614475a46739286345c17583c71bae243c3d389c10ce62f2405a86cf1c722f0a339cd1718a61e9c37180a5103a19ca4e9c8090ace0cdc7bf46739a2e375c4a183c70f4e243c33986e31b060bac17e836d13a63abcaa046738ce60db4a31965b1a2e375c1e387a71086209417e836d1fc6622c7328a3b112e31ec9db94250e265d0a63dce65146a24e43d38d171bae250c1e3890f02a2314c26495bd05d646445788d83072e31ec19b8cb919424b4464588a1037e5eea63dce651476225c51a88db1272235c68b8c5312860f1cade87a713820e5c7058dd7121e054426482eb23222bc46c182fd06da20242c69771312a61eca398f7d2282337c89790da9383360c1cb82eb0a8a375405a8d17072e209463d47a78ce61f3468b8dd712860f1c487815118a61324175919115e2360c1cb88250f4e32e418388a913ea1dcc4e085450a9602d4ac9984c9383345c62986730f9a0bac4a183c72322375c2648af1121e05446c187a7197222a44fa8773194256f43a088ff037e079411380631382340668b8dd712860f1c487815118a61324175807912c61a542ee86188f4f0bf46828d171bae314c33987a706960ce43e68943078e243c0a884c92b7a0bac8c88af1072e2c8c9808a971652292c6dd89f51142441c3b9826321121d0470989248f4f0d2c19c8d1725e21e9c59193d3165d315605a98508f4f0bf468246739a2e375c4a183c7121e054462984c92b7a0bac8c88af11b060e5c339802b015e22a445288a111fe246446088df1a02213462a87a713460d2c06f93290a9604ec03e80a912c51e9e0df87a703c921365e68dd5166d1e9e6eb8151078e0bf41b682272a32556482991c9129e01f43d38ccd027617644264d019a2e314c6eb84c912860f1c487815105d6464457883971b0656f4339802b114a230445488ff114202bc06485f70a8a3c6406f834b194206fc4b981e50e9e1d9c56597bb17bd19ce183830b06920d2c01681bf166e22a462a867295e3345c6808b1315e22c6c5288249225e2bfa578caf115e63404589809f013a360c68b839705d60f1c6eb84030bee253c6668f0701920c1c1a58ada9e0f3c6457b8da124962bfcc508afa9dbb2bec40e8b0a9d5f1b3c71cc5dd12c5340602d805700ea01dc02c80731a0246ec03b807500e6))) (q (q (ReplayFast.packedGroup 6 0x300c05a8f1704a63dbc0ff8eb280f3306459e8b910b1a300c5458b1b0a8a17246d18bbf00f2253c0d88df90ca101e622d80fb0676316c4428e671e92481c74b8dbd2cad003e3388079001e1e9c84f400f86a202a4113867100f2003c0168af11286345c1cb82eb18063324761882d051613244458dfb11ca258c18580bd001606fca8343518ce201e43d38c2b15ba19c403c8d83072e0bac18387a718560d44a4843958e522efa1a8c0c9167a03645e9862b2ea1056e211856c81671ca460740a98ce201e43d38c2b1b06345c1cb882d15ba0e5203cc35102b6345c1cb882d1b060bf4b5a8fe900f202a4059435182b6345c1cb882d1b06089c1a8834d07290d4668b8ec3072e20b4264800f005a2bc41758dfb12c60f1c185cd17072e20b400789432b7a243c0df85dd0179056e68b87a71d860e5c41684c9001e0a2c016839b15e2250c1758acf078e56f448781bf02a222a444588a113ea26fc0ad89630bba42d405e82271a01056e14586e90e821dca08ac679003102f60078d171d860a2c1cb882d09922bc401688a91232229447e888b11ca250c17581e51c16099c05e813b00fa060c80640b3872a0bac578800f005a345c1cb882d1d8613246fd8963051622a448c86951286360c183854b1a2202cc2ee8007155e18a413340a9801e345c761828b072e20b4264802d07362bc44a18d8305d629f41e38351121e0c1c1ca92eb022a152c05440b3801e345c761828b072e20b4264802d15e22c344cd40a98bba3442007cd8305d60e5c185802b13460e6c57889431a2e3b0c41684c902b6003c37180a90166222c97588e51186150c1a989630e820dec1c08183015e1d3c09d454385d61e9c0548af10736345c1cb882d1d8613246c1830b0056003c371815b01663bc497541159a2e3b0c4a182eb12c60f1c3a095bc8167360c6fb82eb1286345c8c886710f4e0f1c61540a99b060bac1cb830b1a2e20b40ad8ec313461e9c57889430a9602cc0548765050246441c081830bba04ec47188c101be0d4c3988c1c815302cc2a5815b099200ac44588c30696037a007cd8305d60e5c1858d17105a056c2fb8ec30992032401589a30ce21e9c5788943014a1ce4054854b01661b6406f8353024604545678c2b18162f3c90b88a9182a2464444837d29b6099c824800f03861ecc2a185d31fba493492f45438f6622843f98d110a8624342318a351d021c32444c5dd0e6320745f846d99a2e0e5c4168ec3099219c4578894305d622f446188df1116485c1409191181e0e041ed85dd027502a66c182eb072e0c2c68b882d02b63b0c264802b13461e9c578896301520d4c0668acf181649f4afe40a985d6258c68b8ec3014a1ce46c18397061620b40ad84c900560e6c3388af112861cc455f8c0f25d60a048c88381180a02bc36d86d9110e222447288c3123202a43a7d2fb01bd1cc668b8397105a056c76184c900562bc44a182eb242e485444588a911ca230c48c8fd104ce180c4e0439b8ce21e9c57889431b06345c1cb82eb1d8620b47c6913b0ea613243b3839b0a8a24542e986090e62268c185802b0192319c44588a9118624647e88353024604545678c2b18163f746d68fa717762f8429c9127231e33b2398c9151286345c1cb87a70ce21f347c6913b105a3b0c2648af10c1200b445489192066177447f82eb05fa0db44b1874f044e1cc4a1749158736151468b83970ce220b476184c922762bc46c182fd19d2291c0168915044e0d440ee83950d2a344248acce9148e345c7618767072e20b489d8f8d12862452674c36d05fa209468b87a70f9a2fc440e94408737345c57887a71ea22a0c33887cd179e0e6c48888df19ae30ac6748397105a3b0c4a18d8305d625cc783830b0a96034c4e0896301520df27a8cce91a2e19c43e68ec30ece44ec1cb8f8d105a250c5238f5117a625cc48acf0702a2536c81981bf25da2452783c02d1a2e3b0c3b38397105a132489d8f8d15e2250c175888b115237ec47288ff1232258c0f29033017a3c1a7a8ca47005a345c7618767072e20b4264913b1f1a2bc44a18d8305d6335c1cd88a911be244447f903313820c1c1a881e500163c1e0df95089383345c66b8397105a3b0c4a182eb0a96034c4b1813b03062702523cd17072e19c44168ec3099244ec7c68af11286360c17589a306160d4c015815b111622a445288e5118624647e8854b01a6258c4e080a915ae291c60c40a987b20f6c0549800938356f448789c1015133a668b83970f4e19c43e6882d1d86132489d8f8d15e2250c6c182eb0ba64bec304908517a6298c557888b11522294461891912e62c344d1830b06a63f42586cd17072e20b43048ec309922bc44a182eb1ea23faa338caf11286360c68b839705d620646748ec3105a1324586834d1972328418383950516222c45488e511fe24643388f071f1a40cc057903f027617747bf503f80fa0f14806d1c92b793c1e5f792fb179919c66c182eb1a2e2aa46748b0d069a32e41cb882d072a2bc476184c919420a2c03189f7114a1a542a28d11201a2b2c78386710ee5403668b8397105a360c586834d072a2bc41758cb91d861324650828b115224644a18f8d201a40ca7bfcf7f12c540ce1cb82eb06fa536c15691c8a01b345c7618d8315522c341a68ca105160e5c416839505d632e42648af10a8a) (ReplayFast.packedGroup 6 0x27c58981ff161e08e457b807300ea016403b805700b642bc1108adf30be197457785c9276e2b9c66980fb11022b8a32ac09f162602d457d82391eae2bcc57b807300ea016403b805700b642bc1108adf102a2bac56d85950caa2bfc124886d10222c6c918865d0dae38149958ae68cab2bcc11c8af715b6165404f8b13102a02d457d81ff04422b7c04e85f9033234245738b1b10be4caa11cc07300ea016403b805700b642bc04f8b1304422b7c11c8b1703fe03dc328423984422b7c04f8b130caa0d8c571836115ce0ba456d8337074208e44a98951125a345c1838dd501922bcc78c85f71059195604f8b131a2619c457f809f1626088456f8af3016a2bec2fc86d915de168c32a96071606273c4e680f7132e345c58b92f725f6375c064838922622b8a36cc09f1d222c4a338c09f16261704404465580e601d402c807700ae016c38990ae8ca346ec3878b0e8c570ce46944543813a02842a58faf1b4114363cb87df24f61b34323858d19c6211a1cdc5bb1a55027e04f8d6e8397369c2b5844700260c6a04fcb0703962bfc31581cb15fe150c58d850d15ce0e6c04f809d1436225c20283c110362baa315c39b2bde1ffa2a1c50d15ce0e6c1e695eb129e33344f18d1f1db9072e2a1850d15ce0e6c29381cb162e18ac58d83cd2bd6253c6668d1f10222c2a315c5430a4e072c4078b1683970e6c1108adf0396254c4a8894f1272359468b8ccd0ffe16343158b1b10d23c7c40d867b15d63a84361462b8e222c0c2868ae704422b7c1e68d1f10922c2c3838777258a608a0e5c50d15ce0e6c04f809d080a3f5c1e681cb15d518a69bc91468adb2bfc32494fc8a871c5c587450d8a862b8c1cd86290ada1634315854315c60e6c1108adf013601dc03a807300b6027402b805915b616b42da8af315de2bf44d98019043a194457583e1066a03bc32a895312a2235c68b81250192073458b8dd70bee4024286465595c608e440a8b168ca318ac2a18ae307360e2cbac82eb12a625444968af1060e2c5c06491d88c572bfcaf7854315c60e6c314c7ff1436225cbac823907162c5c40a8aea8adb2bdc2d08ada8a9719243298a508a87088456f807700ea01cc02d805700b2132c286ce112375132e1ae939287370e6c6778ae287372c1c1108adf066e01dc03a807300b6015c02c93930e2246ea15fc38919950886039807500b201dc02b805b215e088438f8b12844301cc03a805900ee015c02d90af04422c5c0ff82be844301cc03a805900ee015c02d90af04420afe38d8b0e84730e84bac422184420d5456d422189962b8c11382392eb257ac1c48391077e2bac0108ae7079a072e40d8b1a8043386c29692131a4e072c110956729de0afc1c3882102c6008211cc4cb15c601cc03a805900ee015c02d90af013e026c4a9894f12ae218c6668ed30e421c545778b0312e20e6c5178b1b0a1a343c0e98ae7041a08e2286c07300ea016403b805700b642bc1138893246213d468f8ae687372bfc412809d014216341cd85c90d562064c2844f586be5332265c07300ea016403b805700b642bc26587152375132e1d083492eb2254468b882500e601d402c807700ae016c8578dd709961c8457744cb8bee25c47b68c5488f310e42b2442190be013a1cdc58d15fe2c6ca7e96070ca6448457b4351956e4a84559430f8cca19845ea430b94c21a92129cc030b4a2f4a11fc0650ca908ae60780652d3902f605e86090c0e22a205ec82d10520e943b788a880f301c49bc8d6a80cb02f4115807900ca172c48396c480f302f403c8c272f7e489205ec0650456514411f8871125e02f45bb886b1a5902f659e8253185a0e8405e8903177d08fe402822b26562e440328b3d017a08fc2e08be501f6094c6168bd3177e0cdc1b18b7705d20e8423c425383fe26c211fcea7045502f65df8079281902a637b86f9088e07bc0fc86f500e101e6b2d806580f201946a4407980f208ac483880880cb01e4601822b03fe01945e980b52fa23c5c7b78cd316ed0196115807919a6300c03c8b3d03622ddc05e80650ace03240548f34817b08ac59e87e317220ba40ff8c2d00f20e841a58c03036202f461087cd044e2a2c56b8b1b17ea624c129823f09ea4d046db80d5145628b41e483cb112e101c700856905b64944211891d123e22b4633850d0ec6132a05ec22b03fe30b4601881d31262cf405e81b116ee0d2c3f183a12682207c8794253819208fe0ff9893045630b459e80bd16ee1f8ca8b8b90817b08ac03c8d791a1e1f3a054c22b0fc610845c84079983202a42e48bbf167a08ac05e8b7700f21f8caf840bd815202f40ff8c190b925cfa05ecc19185a08ac05e96fd01521724b6340bd81521724601858d0a8a368c5df8b3d03623064762923d17e902a62c68c0304562f4c05485c3047e43d459e97d11ede2ddc05a87cf1fc6029c7479255139902a65e9858d180608ac0548b77017a0d8c4e789cd132e345c2e68253185a5f444168389016a4d6c5fa8f171621094e11580f72d5e498492e8bd281532efc5e98c030456173405489cd289e345c07b8e9c817b2efc12980bd1679094e5df805504562ddc1b18c19162a5b7a05ecb7717a6300c1158c19016a2fd478b82531d6607fc05e838909ea289c4cb8e47061e59e460740bd84562ddc389935b181d02a659e8bbf17a6)) (q (ReplayFast.packedGroup 6 0x2044563412580f62b3c01f80411ada279450b8650810f1c7c54d407b80f62afc043812b024a01ec55f81ff10e22aec5698ad7000a2acc01e87130e2a2aac54d8e9106c22a5c55181b1079a18aa095c07b157e00145598a9f0e261c5455597311535049603d8abf10ca021e3878aca80f701ec54d812b010e01ec092884315360014559803f00821c6c565971b03ba01fc1738d6d103e2b1a173c00515665c6c55d8a9f15a6278468b8dd70bfa208455b412580f6049454d408780f62a6c0438ad3024b07fc092408780f62a6c043812b95ae2194092408780f62a6c0438abb10e2049638d8aca810f021c55b80b5152e001455985bd007e00f40208d131a1e0cdc55183cd065224ec49c89e512a635b48c58fd3158d021e0028ab3007e00f40438aaf0b7a344c687833715460f346ba408780f62a6c01d803d152e169c043835f1546623c91b4087800a2acc03d8a9b1d221c84555407b80f6599454f407b800a2acc07b8ad300f62b5c0438aaf016a2adc3018087155e03dc5698a97007a5a6477e8abb154617046dd408781ee2b4c01e85bd1a2636ec19b8aa319160ba477e8937074217dc6c189d280f700145598a9701ee2b4c01d803d1032340c4328ab715762b2c2fe81b12cca2a7c6eb834b144e28ac4cb88d71da64904092812b1cc62abc064858d22ea2aaa004c08728e9001601e804105ce2adc29c800515ae00241b782490af62aec4d088db1a2e273c03d885f10ca2b4c56585fd120a1c6c6eb8aab15362a7cbc18a971d1e2aba03dc2e7156e14e401e804100120dbc2bd89a9127e23740028ad704922aec01d88030b1a01ec54d9237152d01ee4028337265638d46458a9e8013001456b82e7156e14e401e8041159e1c5c38e871f0e222b2c5558a9b157e0024569835100f61e242a591d70af64ff42c9864715764c2c557454b959e1c4455f87171596001456b871f15360024569807b0f0e26844ae8a190a962a7c007881b154d152e56781fb26360cdc5058a9686a314e401e804110d22aec9fe85990c9217f484a89a11ca22a7c68b8337057e20b203dc00915a61c4455f871f15361c7455582e7156e01ec180cdad155d01ee2b7859314aa180c4d08cd51c82108c37f81fb153e489c54b4009800a203c56b4007a2a607e47a2400585ce2adc29c803f007a010432e857b1342269466a8d1713ca35b45638005159e1c5c38e871f0e222b2c5558a9b157e1ddc6968dad153e2abc003881115a5001e2c98539007a01043018e5125ee0c044164005808200fc1738ab70a7200f432e857b134a27946b688db146a26844b08d1700f600240038005147a0d4455d8ec1159607fc56985fd0bd217ac2a58f79105a1dc43b7814f151d152e1738ab70a7200f4020865d0af6236c51a89a513ca0d4455d8ec1159607fc569803f1ada26844b08d17147a152a1a8c04105ce2adc29c803d0cba15ec46d8a350ade0d44020803f05ce2adc29c803d0cba15ec4d289e51ada2b1c2b787970f3e2b2c4388579157e1c4c55585cb0a4e20343ae87ee8af321c402388ed1126207cbb9454b80ae17f47bc882d0bd217ac14684bd029e4baa1b7c65d0c9201941248aba85cf0b9c567854b1576166440c8ad7008200f43298579007e0dba328d151152d15b638e8aaa8a970b9c567881915ae15bc01f80410a962abc2c9836f14a9152e1738acf0e3a2aac20785438e222afa240c717159d0b9e05a82e70b8e186c2408acb0e1e1c6455f914715551206b2d80b485cf206456b803f00820b9c1b7c9a513ca35b440e8ac685cf206456b8abb0ca600f402085790b362a5a11cc2f3243108862f5836f10950286a428bad0b522f0204fd8d316d102765f781ff17e1026e80a8be28113315ca2e884680e701cc5c74077ae6e20a203ac0b505cd01ce0448b8480b718547fc40599db25e0c773405780b2015c02d807300ea01dc04f8b13215e088457d80b50a86171c04d8aef081e19c4328409b84422bec04f8b13016a150cb598423314203242e38adb04722bdc039807500b201dc02b805b215e026c04e80a108b6167c240897911ba32f409645438442294456d823915ee01cc03a805900ee015c02d90af013a028457f854b0b3654f42a18b0b078e207c575422195b615b458b823915ee01cc03a805900ee015c02d90af013e2c4c1108adf013a02842e985390caa2bfc2a58aa10bfa1a9c2cd8ae7139e27344cf89971a2e2bbc9db8af3105a49046cd838924722b8a32acadb0ada2c5c039807500b201dc02b805b215e08e457b809f1626088456f82491636197432a858d0b8e172c5798aef00aa180c22d985f141a22545878b0301b221c4995965f15c5195604f8b1304922c6c56d856d162e08e457b807300ea016403b805700b642bc32a85f70c062bcc3388b0f0e1e617c8a68b028ce3027c6528b128cab027c589865515e619c46528b0e8ce3027c5898249163615b458b823915ee01cc03a805900ee015c02d90af04422b7caf6867114660d8c68b8dd715c5195604f8b1304422b7c32a8adb04722bdc2ca809f1626092458d80fb079a33b236cc5971d8919c6039807500b201dc02b805b215e027c58987191a9a2bba32acdbb15cd15b68ea865504722bdc039807500b201dc02b805b215e027c5898adb0ce22c6c124885f15fe32cc2cd8aef131615b2338cadb0caa) (q (ReplayFast.packedGroup 6 0xca2002c0050471015e02b80bc95af015c6254ad380ae4baa27dc00500ae13ea567c00500ae38a232dc00500ae196a373c00500ae1b9a20cc0570831280e002805714052b2e002805725a92b1e002805720952b0e02b80052d1d2afe00280571eb52aee02b800524a113ce02b800509e52ade002805718c12ace00280571d312abe02b80051f512aae002805720392a9e002805722ad2a8e02b97e69543015c002908e953f015c002914288ab001402b8454936f001402b89b69537001402b9110937b015c00289bc8827015c002841288b3015c22c4a97800a015c92d4215800a015c10a4a93800a015ca0c4a8f800a015c85849bb80ae26ea53ec00500ae3ae2530c057000a55a252ac00500ae457a528c00500ae440a523c0573031274602b89d0947b0014709469180ae1a424fdc0051ffd138e00284e293eb001402b8a9293bf001402b922e93a700149694955800a015c4aa4859800a015c42c49c1800a015cb6549bf800a4fea4d8c00500ae57da4c3c00500ae261a45bc057000a22da4d2c00500ae57d24cfc057000a577a4cdc057000a3832385c0570e15262e02b800513f50f4e02b800507a525fe0028057207525ee02b80051af925e6002805725791e9602b80050f4924ee02b8b04925f001402b910886cf015c0028366922b001402b9018920f00148234905800a4c0a11ac0050469240e02b916891c7015c85c447580ae001423a48ad80ae001482448a980ae3442213c00500ae109a453c0051fa922960028057201d00460028010910f0014443487f800a21fa451c00500ae25fa441c005110521f6002887c9143001402b8c489133001402b8ede912b015c00288ac911b001402b888c9123001402b88a68107001402b80829117015c445488980ae22a2031c05700c521ee02b88a490d7015c633486380ae2282430c00520511fce002887a8fc7015c00288a28fbf001402b897a8f9f015c62647a392e23c823aecceb16411d3e0ee807e84b309645fc473199d62c9a37acd5726d91ba602b80050cba180c9508705112a43843d189a1085244420b2c165182d19c628386928cab015c0028a6716ca2d245f192dd16fd19466f588288c57001499a4599af1a42945a7412b98162f3c60a86cf0a6604aa2b6c7c11f89044619881110659150e29c98d689af22447b38be489034de480b937a868f0d1c2b2436fa6f217148134351a6f249321a3c4d708950c0659b8b5517de167c29c865d31a10b9e59b8bdf237a2ff2095cba516ae39245c64115a9e62e92043d4eb183101ee6158ba5182a302c5c686cf095101065f78603179900fe28387e6807b2e143888b86807719d408a400595860014559804100f63984557803f007600f4683880510062aac19b858d0e422a5c54d932b1c6a2a8c54f82e92585010654b8acf010e2b5c1ac82e71576206c0208aa715460f0409542e7807600f42d981b11eca1ffa020c005156601ec567808715ae0b9c180812506b200fc0208fc5102e1e5c3e08ac700321b5c4d9870d0b1a277a180cacf00f6021c56b82e706b2206455b800515660efc0958aa307d20f941f38aa702f600644078ad31a2a0e4455d851f315a16342dc87ff1a322aba095cacf06b200fc01e831f065224fc50d812b157616ccbc9412b959e01ec0438ad706b20014559867710362a9c095880f15a504ae01e8acf007e0ca449f8a1b1272254c49b8d171a4a31041c885f70b1a4b5c20041258d1256aa043c2e7024a2a8c54b834706022aec0438711157e00fc020871d155604ac5638d6d13ca28dc68f412b800a2acc2df877726d234b45578a9f0b5a04aa180c03f024a2a8c01e8301079a0ca2180c041007e1c4455f893b127e279450d8d6d0ffe2b1c38e85a50eee0c045554125810e2a5c0928a9f0e2204ac55f858d0b6a16b45559369155d04ae1a9803f007600f402087111bca2afc50b8a1913ca35ec38b8d6d02522b2c56380d90eee2abc6d6856c824b132c2a1407b824a2a7c03d8acf02562b4c3888abf0e2e1c7c5658dfd153504ae03d8acf0e2201ec5678351157e04ac557836f157e1204551812b00f6209443a8125153e0014559807b159e1c7438f8aab153616fc0fd835d263a51d46a9821d23ce1612240c12b155e01ec567803f007a0dbc56b83cd113224fc50d8e71152d0dbe40c8ab70c0614cc03d8acf024a2a7c38b871f15962a6c43481fb1576438c2d28a1119aa345c2a98d0b105104ae03d8acf007e00f41b78711157e04ac5078c5b09022a8c44c8df5079a2a9c40d8ad68a9716ec8ba448180f62b3c3888abf024a2a7c265808686df2b3c1a8c359152d04ae03d8acf0ffe1c742c693691555049603d8acf024a2b5c40c8ab70e2e2b2c434886115762b4c2fe8dd7144e359409542e78e2e2b2a095c07b0ca22b3a092c84300f62b3c01f8041069a1c4455f8125157604ac1a88acb10de2b4c1738ac71ada27844f28d17142e375c3ff85f70b1a1c745558a9725f2451c557435180f61202173c07b159e0d34569887305ce2844007881f154d0b9e03d8acf0e222afc3bb800515661ffc2c6871d0e3e23b437c8aab153607bc293843b2782042c4d993c3003104ae0928abb008200fc03d8acf069a1c4455f8aa3191624dc49d8d8313ca35b438b8ac715961ddc43786f915a6074c6ec4125908601ec34a8875024a) (ReplayFast.packedGroup 6 0x13565f58b4b0ff6343c3908f0e89870b94187884310ee2cb45f381b104aa2d2c1aa8bf317866144b4c85a72de62d9c03f8beb09aa13d40fa84c306be3a4400a8bd51fc603bc40f897517d913d612a8ee889870c3c5f9825516960d54b79807f0b4e06c4bb484c289ab09541878bf309ea224cbb498b917d9095626a8251acca2d9a112c1fb06c6094412a82b92536386c11244d591ee2f0c26a8baf061e2fcc1728b2d2d322f9c438957291ef13545d7830f17e6210c59688f706c236ec2658d130b1a171c5b38bd517ce3f8c1d0906b2e66207c5f68c7b17d523de26a8055061e2fcc47b965f16cd23de5968b8106825da453582e914c22f542de889fa36e2a9a26ac30f17e629ac596889f16ce0d2c47b8b812ed20ba45498aaf09aa248247bc89f16ce2cb41878bf306c24edcb628bc32d322f9a44fcb2d061e2fcc421836319a65e0cb628e91199616345f398511fc60e240d88eac861f0b94187889f06c607ec47b883f199523de3fd98d90139227e17288152e6621b45f3889f17aa368451d88970ff602745a593ad1659227e18787fb013a210c07b8b4b226e11fe07b81ff009e369c7b6430f8ff60274421830f01ee2d2c89b841781ee07fc55c804e861f2fac5b387fb013a508c3fd809d0f3e2f5442182e510da3f8c5f386e3044e0c3c5c08dbb1eaa2cb41a581b10b1a265c46b88db0e323c3c5e1892124d641f4096860b2372227a187c2e510da2f545f38ceb16590b963fd82e500ca0c3c18f83cd17d623dc04e84170f3e03dc71a884930ea11fc5b348f797d62cb418782e500ca2fcc47b8bef100a36cc5b3836316963b945ea845d0e4225c45d74ee5900a0b94032830f17e636cc5b38363100616345f58b2d06820f3473085c122422f0c5f396f3036201fc261c4c31b7215726d9cb2d14d629845498bd51cc2248247bc2e500ca2fcc5f5830f165a0f343cf88490e362d2c71a946116cd105e5a587fb0e360272187cbeb17024cac172830f17e607fc7a48baf0ff61c6404e430f97024cac5a5830f17de0b947a49136861f0b94032932b169629ac40288031a5e0cdc2c68b2d16ce0e8420b8be712e2596cb8d8baf17863d5c5ea804d20ae270403f830f144e265c46b892d20fa318c88e920504fe109454f430f85ca01945ea8f5717862d9c401858d169629ac6298ddf0aba012458b849b061e22522aec81f17d9126e0248b1712f23b9444a441790062d2c3fd9699178623dc78742e584922f9c17281ff17e6201419b8b2d036239741c8841717aa39845e19851105a4d0451383c1132e2e0472f948316cd105e17281ff17e639741c8824917ce2cb40d88805066e28bc2c6881717da1fec535977f17024caca418b4b16ce0bac2ae849b178623544a889cd1e1e36cc51290c73072105c06a82d3112a218c58b86110a26499a72ec8431e650b964078bf310863ccc1248be7165a39745c0977f17aa0b945f54e5d84922fbc9958b4b1cba34bc5b34e5d97ce210c4078f3317e62aa44a88e5c85cb2fbc68382e49e9332cc0274f358a2e3c5ebbe9376940328045f44f09a6d62fc2783c8991986084a1a2c34518e93bc68ce916303593b7ec65889c9dbb1e3444e4eb983620d5491b93d502593ace09981351d5f098412e8aba9d4f5aa44a94e9d96f62c9c5d6977f17613a6660b8bf9166650fc5a84e978c8e17d47f14e939272549a6decdbd15f2165c5934e839e3261ac8fc4e678a064dfa714cb2f16462ccc6ba8b2c84db00641f090fd1c5215fc0b7826d070d38a62378cb69c27018c4b64e118b8e21c46c54e0d82160052702c08b2ace4d526fdc3e1232d37ae0df81e6930f261c2534dbd8b362be26d1cbaf0c922ec26c9c68f30dd2ae641e81ff15a22ae2003c6391a42001a22fc5bb08bd35f628b97fc8d131a249f84d75841a31ba6b7c08b0acd35ae5858b309aa70d946894d49a8262f7a485cb2b12162eb2189c3130ad51d765ae875d16c934ae5978bd7170603ecc3b4c7d98fa2d72694cb7129f2364a27ec07f078e46a427e4c4d8c6e1e2c22095e6930f25f445044e1888e313225bc1b11f7a1a9425b84e10b6221ac4c34d11966e2f7c5f78d11171534665998beb170e34462fe81989a072eb43908bda98df278c741928689a72cfc5b0873316e1091e22284db09a6091c8a940b9900621c405c49e78996597a05cca2f01710a5e14b8c6e87cf0f9c4f34d018b722362677c3ef16d933a62c380ef20b9322e14c86fc98cf1c7c5a24c61ac0a2dda14dc26104c6280a100c29b0046080262ac1fb06ba4012626c7870dfd29ee5458a770f5229ea625cb330b422f6a624cb310b422f62620c0a510512c6e08a891a962f1d943b1886296272ffc5f094090c9220645f84b118be217b448385ff10f52c3e3e680d0961b3c244314b0b99d62fda22ec45d17cd2c1e4768c1e960b41bc5ed47318e622eb2443c88711c90e7e1cf9788960707fc4128c130d9e2bc257fceaf17b522ee5ed88bb17592bee3908bae95ef0ce44bd893912a92bce43e886295e330240ff8c0c95df0f3407d8e9319da2d9a575ca63165229845b14ae793c2279468b8a371bbe34fc571c89510c52b7e0d084048f87305c5f1974517e62ef43e18bd095bb2d945b38b21205a2d8256dca6717c62a4c5b24275aab62d445f592df249508e6b5c865d04ea2fba05ec0fb068a))))) (q (q (q (ReplayFast.packedGroup 6 0x393cbe743218eae27b4513832085a30bf41ab88d51fc6219404e827d0c922ff457d8539102e2a9c41786d71442246c40d960c84fb23547f1881704fa235404e8bd70c96193c1ab8fe310ca2f7c5338c7b20562bec01c8aa70eae3de45138a29125a27bc38c8ad9175a127459582d10916027a168c1b106961a648ed885884fb0d5c46a8fe310ca2f7c40b8aa70eae23547f18c7b102e2a9c1ab8865007202745eb864b0c9e2094c458bdf15f620a45338227145228b44f7889715b25c3c0df849d04fa079447c88ff1656225444481b105a20ab41d2840286e30e441b84c7b95f6235404e83571fc6219463d8649191931ee46a83571fc621945ef870f15f52ae642c840691ab206446a945d104201fc0328ab9013e1e9c49b89511a5628048b24ab9957202d446a882100fe5e0c02a965f103a20640328aa7014a55549054ab9904201fc46a945d05e2206403283c7104a2b0c19f9415041a3cac742893912a620743d494ce91ab235440e8aa691ab2ae4561881900ca208403f83c7016a50546dc8a33001e027c1af8d4d11a92ae640c8065104201fc1e38391103a20640328aa7282a36e45198d17001e382c04f96fd280d11369aa94ee86af2ae4662835728ba31ec7f18db1103601fca2e82f107220274561833f15f61b5c795893712860df42f1844c9b630f041b84c7b998a2b0c40c80651006505405a85c911ab1c84b054357998a34bc04f83571032456a1abcd2f1fc6206c03f809d1b62200c6628d05063e2b0c3d388d506ae200c2e4908715850d5e2e4858d1402193c3258c7b220e2eb41e1804d06ad36c669780b51fc60274727881b2a5e289c4cb892d083a2804c6998e117813316662881900ca38d4995945d079a52dca2e83cd146a24e46958a0131a651845954cc59fc60dc4995945d013a38d41b683c1100a0cdc63d8bd716d262543d3893698f7280468a8b2a95f72fe45008bda95872d345008b4895732a9c55c881d1fc52ae640b8aa797f62f74500c6530c92019440c809c93eb0134c1c835786ae3ae2406c1d90609202e624872327d118e631c8d7e8abb148c24b4357919a226200ec01d046f02745f883570ffe286c44b8bf507a2283c6668a41080a212c50c8d7b165a08dcadd401d813a2fc41ab87ff0d2a2fd45078ccd003a22dc7298bea803b02745f883570ffe284468b8bf5141e3334732884b1732202c00e855c90172fd404e8bf10ffe284468b8a6b134a0e8c51187650ab91ff61d18e8d1445130e95b8a0f199a3d2c5088d171bbe14c42c98c811aca37cc4de8c53079e2b0a172d6a71dd90a963b382d90549027600b8b4b04a22fa438a8bea802f1fec04e8beb05ca005cc28824900ca2fcc5e1825117d229ac3878bef10e238d45968b6701b21ff45ea9121101a0d8426147fd85ca005cc28824900ca2fcc1288be90e1e2fbc4388e3516ce15bc4058baf0b961ff4406875306c25c32405c2510e262fa2172cb2d04a22fa440582e491633a0c989480b84a22fa44058b6706c63c4c500480b97d609445f490c110162f541288be914d607fc4328bf300ca29845c083610e262802405c0170bee29ac41e85bd1e322fcc0648beb11622fbc43280651b76130e5498b8088bb09445f48be709863312172ccb32b39005e00b8bc3101632cc5d7825117d20b9400b8bc310162cb40ff932b17e639844018b8117aa171c22e8be72efe3972405c80b16ce005c5e189f503fe21944388bf300ca2f9c1d08dd7145628b47698897165a06c4657976906c236ec689858d1fc61a92500c7fb1e1e20224bac5bd26262a94320480b802e2f0cbc1880b175d005e00b8b2c813b25d404e49f597de25d61288a009243217c71a401797d61fec00b8bf3013a22c6128942c802f005c5b3825117d222c495290c291632fac00b8b6710162ebc66985c30b963f8c2a28f5717ce36c41b1825117d21b3c64189cd1d1d202e1288f1317d1005e1288be914d6036400b85ab0b2a169c5d78bd517ce0924963806517e62a4c5c0880b098721c4861401781b209445f487fb002e2ebc86b98c317e61c9404e42e58e4a2fba00bc2e517e6036417e854504a22fa41a584c31326267466a8c5b11ba24cc44b89cd14ea22c45ea8f57002e2e04995885f10da3f8ca5640178696036400b8e1707ee26b2458c34b0ff6027453592c725663a445f381a706c206c45c097691c061aac1cf88a689870d2c3fd82e517e60274239825117d2089c535922717aa4b1c9598e9117ce0d844fa81b12ed2254c4e78a350d5622c442442e581b2630c913855517aa1fdc748833707424b2a128c25500ca0b941288b4b10ca62d2128c4c304a1122e669836303f65e0c785822509161bea47bc41500aa089227ac249102e20ba261c4c317861fec5f584f5175e3c3c9b444f585ca0954032886525f9130e172825500ca217c5f9824917ce18346eb8a27132e397c596425584aa2d2c17284c310e262d211ac86b0469135643897bf009d130e2618b2d061e095426a884317d6077403f8bf316962d9c40f8bed17ce13d43a98c5314423334ba68bd5042e2bea27acbeb04aa2d2c6d68afa89ab2fac187884317ce09545f984d517025da422e8bd50b7a09545a5820d06aa13d449c8e811e560ca403f80ef103e161c5f684511ad913d612a8b4b06aa0c3c5f98953146a462c6dc855d00fd) (ReplayFast.packedGroup 6 0xd8c9a7824900ca01fc0ff88110072315c51a82f106c658e40ff92c72225005e0088249025201fc034805110da07fc5b88bb91022204c60d809d002e2f3429981270b82201c6c5833706c62e2c8b98b54824f07fc59b85ab10260274299806517be19743be8d2f1715005e436881303fe2ee412480650c5e171c15888071b162f7c1b1830117150046094807f00a201a4124806503fe005c3718813061e049c5dc9859166e0d2c53f838b05d60f1c5e6884d058a14cc06c85ab125224c49078ccd12823374a33837b0aae04d409b85d903921094428887f00220abc3a288a10f661b82093c24900ca204c03f838b05d60f1c436869503fe61640938f57102247b452e80390b1a0cdc7759013072628d45198a3b265624b449c8943112e5cf46ea837b08022c9c59a8b2b04c2449c52a41278492019403f81ff01ee0e4a00bc12900a201a41f798590492019403f838b05d60f1c43686950be62cc45d98bc72afe46141a580d91252360c666894112a2519c8d28b4f024e204c00b41278a66049c90785d92ad917ce03f824900ca07fc40880391026027482782eb1dd6404c51a8a33124a27ac29985e70be62f2a3e1d16116890fbe094807f07160bac1248065078e01440348811049207fc60480650072204c60d809d0da20b143228bdf0a7219748e742c5979a21342998d2282532054028412786c2201c60283ef1b9903ae1928935025102e6647891b0e8e1d2417b809b8946127412e8af280d32b44028c051024e25c416240518136303460b8c5f01722f44075972f17c602d40288c013132614404e853301363034616876b0f8601a46d080ef2e8a0efc69d40eb817202d40288c01313261445e8809d0a6603ac7168b3a81d70b142e1812716ea343c07547c394723b4c51a80b917a21a943468b3a8ed7268446d8cd5146a39042aa8429153515de5198961146a265c3028555029a17aa208cd3f19122282141c28303650b1604d82c48173104409385770b7a02e22bbc411024e014405c85c729a1104604d8c0d182e10442e48cbe8823026c6068c171b76317a1eac97910c50b5e27388952bc90a0e44888f484ab509c82e4127984a410c04dc051050630b4093809b04aa02d43e1425581362ef460b82552cb6511a141cc1704aa026c5de828310e24cacb434283813651e212ac12717c6026c5de8051185a3004a0b859729a2305cad68255103e307c56283612d0d095604d8127182e56b402894d116762f8c5de8c010b2e505c616807f298e39943ec8a3b01de225cbca84cb06be4c7400a41658282031a093c12716b2026c0b24127824e5c6c600809b177a014459d85b101d60d846898bd1016a0274c2898990a663a3c71689cf16ea265c2bb40ebae36014405c85bd01d5049e61290ff0137026c2e1936900a2026c2e181271d220cdc3718c2d150e2f44027822706c20d8c5c7974516ea0ba405a825505ae14cc30286010506253c49492f51f1221ec47e81e50382492216bc09b1d22049c028804f06c20d8c5ba8c2d17a22cec06c82550a660a0c4c989290ab23b2c7c44283999a0b5a093c05101363a44b8d8c01024e0d7c59d8b752f7e2f44141842324e26144c4c885285070144bdf809b2e36049cc488e912776300461688ed21aa02d481e850b30a262646ce41278136170c05c409b8136014409396c50b960d8426a8802824f026c59d8c1717c601446168c01282e62442cd81270b9202d45e88f573086235471689cf13962dd44cb8ccd014e3904ba68423160d049e02894171802026c59d8be31a1e2dd49b480b517a22354935409b971e2f8c59d80fb00a230b4a6885cb194a5e441ea8a95081e2dd404d888080a32064124809d18021dac42c8127171e01441418be30a7223542088b3a91ab17dc7b6985080a321643b585c326d221643b58d0710ca3094093824911aa4eac59d989100a22dd246ac76b1a0e21949e2412790b21dac1248c011032027459d989111aa29a474885c3066e4eec1af8b751f2e61445e885330b4e38b492080d90c8e267446e812701de1612534c76b10b25efc1248c0110b22cec5f1859b1032027429c8283312261445e898431c5a273c5ba899711b60d7c6cd90c91e1603240779679002923563b58b3b0492300440c809d10ca4ebc68394832dde61445e882831c5a2dd242cc81710b1226e6fc8d691be9216660b8c0d0ed60924600881910862cec44d858d0b8617241418be330a22f4487a8859171e38b45ba8d2f06be2194387908c9137303460b8a2f196921661248c011032066404e476b977a5cec3b5957a8f0f013491b476b96761dac5e8824910326144600809d2cca2dd4920899d19aa24cc4e68c6b1392206c5c7807f071626b23b5c819013a1e1c5f1853904920a0c6008bbd167616c4a6b89a911b624fc4e7876b265638d45c78db1296920be40d8ba68f0f59b4730476b8492300440c809d10ca1dac61240518696089c23982491802206404e985117a2169c2998e2d01b24904141864b0c9e29a44ce8e9100a2225c1b0889b171e380c44a4699985230746118c150dae1e64764448b8f0e5c1a190c91311410b461ab88d51fc621941688d4917f90b4613e8ac30e362bea13ec8d5013a0d5c7f1886515f631ec815827d0c922ff4168809f06c607ec66988170b1a2a9c19089970e32368c18c8d4d0192)) (q (ReplayFast.packedGroup 6 0x60c0278c41103e5d720c1c545309e4ef40c18bb8829f026405380650a8a18341b08e91029e20a4416828d309e02d404e864d03062ed45dc8b61164e1e7c24192408307029c0328545016a027432685330c1a060c53f8c13166e34d44c98cd5132e33344e68903121a32240d3889483073a244e78997186a48fa0a7ca2b1da6289c4cb80650a8a02d404e8d350d7219349208e8916c102662a28099033104fe21190348133029c3068065030628cc68b88290c9a14cc4b085e9097a20b414685eb029e28e4769813f0dc60264017840d00c625b421985a308fa3eb204cc183146a265c05385330132151430690ef0aa5060e05380650c9a14cc09f80990c1a060c15f855308460b9c47695a285cf0194ab180470ded0afe2a290ee8563103425c85a308650886057814d0271060e032864d0a6618344c9899712b6289c414882d051a17ac0a785e9097a212c4238c890442060c39d84ed00fe207c918424380723ac4620413f8132029c2a2813f033104ee09d88e1114104fe09f80650c1a1934ab682430b46391c66a8997139a289c352882d07ee212a121c9e316f504fec1a809d0c1a01945198d1718821ce44168829051a28e476989610a6619342f485eb097a053c09f8bb314e63a24569413f8c1a01943268a391da628d44cb8e471d1e2c9a05ec0d90dcd026609f80a7013202f43e680650a8a02d404e864d200e090c147c60d146a28cc51c89971da632ac35281b10dcd090e0ba8ad4827f3a4419b8825014e01942a280b5013a1934306813f164643a474789cb199a05d209fc13f1d22026405380bd0f9a0cdc0328545016a0274326860d048644a403f42438dc61934299860d02ea28cc68b896110524bec2f485eb04860a3425e814f14962c7c569887b1c52128c002424394723b4c7474175903e568a09fc0a70a8a02d404e8065027e2e1459885a70c9a18340ba901e827f029c04c80650a8a02d404e864d104a04fc5c38e99048504fe05380650a8a02d404e864d0a661b3c09f84a9048701fc0bacc37103e029209fc0a701322ad40328545016a027432688250c1a2c8c8748e8f139a049e68b881f188102f62a2829c8133029c2a280b5013a026405e80648133151405a809d014e019430680990c9a2c845ae98971d1d02660538065013a049c66983630b1a170c299860d0a8a026409f89e3146a28cc46d8c830d9e090a09fca57170a2dfc49d86e8824f029c03285450c1a049c05a809d0c9a04fc5918b5d0b4e06c41b182bf1d5904fe306864d13c628cc51c8d171da64bec747838926b62c82093c0a700ca1514938809d017b0bf43068dd728965ab2053ca6f014e2da409f8065190e02f45498b82817b05d409380bd0a8a04fc027882510ee4caa09fc0a716d2151440c809d1c9e04fc5978c870d06545c2c68dbb1705029e053813f969a02f44b340a7851e20642a28e4f024e029c5c180bd17fa334c2e18dc9102e04fc3ab8bfa851f049c05e8545104a0a7443b8e34814f049c05e8825014e1514093817506be3a44a6e82d11a1e37242c680bd165e1b8c5fe847314de206404e8e4f06e24bec5138a29144228b44cb895b112e3904be785e90bd6103425c80c9015e053421983192cf225944b681d3169a237c03182d906aa1db49ac828f080e05f41bb813882eb02f4638413f965e0b446f19708817b151405a8127017a170c09f8dbb169a3a441af8b69190e2cbc9dd88030a8a0274727853318da289c4cb892d0ab209fc21181d303be125c6da8bf6827f049c05e8e9105622da41b18bf92da22e0c17382f100fe20942a28127017a170c51782b116d202d431d8e4f1d220d8c03283cd231a46d498f8071027e1d4c87695b119ed04fe74886f70df210ec0fa8311028204fc0ba42e78a8a049c05e85c3145e0ac45b480b51c9e3a441b1919f169a2fe4597806517060f3419b8e85068a43ec49b8d17103e58f2158c127017a170c5178065170629bc17e8c87152502f61588c0310ca151405a8e4f013a0b445eb8a2f100a16345978337017a0d7c40d8b692c1a60ca05ecb2f17ae151405a809d29ba29bc5c18c7301f65c243be92a5134226a45a6919f19aa258449f80bd2f9e39042f485eb064e0f2c06780d7081a0bcc44381388563210c5fc82b121f6151405a8e4f05a244a47e942b18a8a02d459790070a8a393c04e82d117ae1a0c75b92a113b22da41c48a3501f6265c5c192392f9d066605a809c824f15140938b69309e321c05a8198841331442ab41998a8a43e404e412784b259948494069878217e42a2984f00aa0d0468a805103fe049c03481990606105407b822516c9049e1a083c11a2a01440ff82f10bf214cc5dc82e701ee3024b7b8c1280d31514c27806917662ed452f81b106820f0417885f9063e14cc36788d3124e43dc49b8951139a3374108820f064a10040c0851101e60e341c78a5080d30f0417885f90a66398c10489cf1da60e341c789970aa615546558e47084a10ac067887b1106301436d8926802f613c5938b2916623f3c59785f92ded004602881ff10da01a40948011002e049c31785c70aca159c0e4cecd09a213e2093c24900ca01fc1e3886d024e2d844088813176e400c5da86d71b7228cc69788d2824f0924032812716422d8c2d592c716ca204c677809c824f34c4436880506c6049c3998b40824f) (ReplayFast.packedGroup 6 0x4d740d88d151d5a289c51683c50c96235c44b89f4861f2ad415f872105ca2c9a15fd883163d049e021802110320274299812716da206c838881716de28144a894bc824f0afc02180211032027429980a70c1a151418792c905d2008440c809d0a66029c4cb89252482049a187cb191b5259ba15fc043014e2e1c174958a8523384c219425f8b1e27e493686e71341053e38a8b84824f1b5c79c40438042029c306804305a2049c2c6825f10ca053c1488a2714563b4c3529729051e1a34b714291829e097c0108865014e183440d8f46829f049c12f88010086008440c809d0a8a0a44785814f25f60e2418b935b04470054ab3844c829f1b8c093825f0042219402185450b9a11cc2c682d11032027429980a70c1a289c5108a2b132e256c7698d0d0aaa154c2f485eb0d4a5ca4147814f015e12e4206868d0446138c36d8b3285231b8c0938021008615142e684730b1a0b4440c809d014e1834148425f8042010c2a281270b9a11cc2c682d110320274053860d100a0d7c12f86e30523205c148881b2a5d0a46299860d0a8a289c510899711b6256c68685550aa63aec27485e90bd602bc25c840d08661b5c0a684e312ca249446f82ed05ee2c845b283850271097e1b0835f024e0cdc01080430a8a16341688819013a14cc053860d103601fc2628c591a4a1304bad830e844714cc30692fb1d5a289c5108a2b132e256c7698d0d0aaa154c2f485eb0a225f0c74480af081a05e421984e312ca237c1dd88950442129c3ce825f1d91049e09380211036343ca96414f87120b44053860d07423a3c595858f1c6603242968b20824f049c010804305a2206404e8533014e183497d8a27144228ac4cb88db12b63b4c2f5828f1d12053c148891b01760afc6878222857f1b8c168802110320274053924105da2cac2c78d371bde46e4be184e28523053c37181270042010c40c809d25f628ac76980a705a218341478e89144e236c4cb8d0f04464904595858f21c234dc2328e3e84472d941118b60829f029c306804305a2049c0108819013a4bec5158ed3029e0a3e7478b36829f053c6878ed483b725fc315414f8042206404e804305a214cc053860d024e209497d8a2112b617ac2f48a2b1da6289c46d899705fa446c744828f2eb601fc1f2814f03b50a3e57f858f21c234dc71f9141052211920edc32f01de076c2c78dc283b74bec51388db22e2370a0a7c361029d049e5178020808700840938a2f024e010c6dd8d0f029f008440c809d0a66029c306814f144e28b44cb88971a6a48fc7c583a11cbe53d43938b1e829f3de44168dd72f965122093c127004221942e1858d0086206404e80a70c1a209440b904f014a310401c850f14563efc76983712e2232447e18d7d1dcd049e02185c30042205c052814f024e206c40c8545104a34bc64b414f8086170c01089c91e41049e0108819013a14cc053860d0a8a3c9c4cb8a2715e9010e0218127066e3a440a796651b81053e0538545024e0cdc74890ef029d049e02180a703b6049c2c685a71b7613320edc0432cca0d7caa141278042206c093414f8086008440c809d0a8a04f477186832665049e053804300422064306854500fe54bc62c8a27132e34d4093836126563a449d14127804220642a2807f18b21c6c55840438ade0c7c0108819013a029c4e48865145e520c68388050b1a0cdc40d807f0a8a2ac4526952d0a661834a978a27145628b44cb88d71da6225c0218d0d0aa6318c0c0864b084a27d45908a7922565d8454f40438c1a010c88a8eac80870bac299860d0a8a31b41d08e2d21f2289c5108db7163e2c9c069899712b6076c0ea8c63156e154a010c0430f9a026403280a70c1a60d404e864d225201fc0a7835f0042352c17e864d0c1a0a3c4258c891a7e049c4e686a51fce0fdc44c92fb11820ac2093c60d024d0086299860d1a1e16349b382fd0c1a1934894807f1096322469f83bf00420e2497d8a2b05623b4c45e8fe7112900869ad8020856314cc5138a211456265c4ad8ed30aaa17ac74792bf015e03720a7c0a70c1a0194c1a809d0c9a44a42998545057e1b8c0a78dd70742289c5108eb7132e33344ad8c891a7e17a42f584ed113222444b488e5044243e41588558829f1834326912900fe0c0c0a78a388607211c173c81f20810afe0538065306a0274326860d0606294c5b58b6d061e377cb0195e310d6019432682bf05ce1ecc208430f829e28aa181c0a70c1a0194c1a809d0c9a44a403f85331bae38b4510881f199a2ccc7b88b3485cf0194326860d146628e468b8ed31bae591215fc0650c9a18344238eb714720e840a7ced32c89010e0538545029e02d40218a3514660afc4cb8d171a6a4cf440f84e88087029c02182d1029e151405a8f5700ca558c423911905ce151405a8a27132e34d43cf923e85cf4bc47e942bf9466345c0a780a7034f1834a9741838b1a4d9a0a7c545029e0a746e0414f81320d7c9c9804305a2029c30696b90b1e582489c80a72d72163c2a280b51eae0274168809900ca1834a198e23077e349c0778d910ed64412021c099014e01942a2860d029e0d7c05a809d0c9a060c74888f71dce010c61a9672830702d421a8d0e829f053c5108ccd144e265c05380650a8a02d404e8d350a661934760923e829f053c05380650c1a15144168829051a))) (q (q (ReplayFast.packedGroup 6 0x1d45d58077179a32940ccc58d0b8239e45e0407780423ecc03ac24900ca00842e58ca5179a013c3cf8cf71b7601ce1e68b7c80cf00845e480478dc63aa4438871323d22eaa010c04700ce01d401080730b820ac46324073856201d403396f9056201d4033854500420924032853100e6302459b8bb92b02415c2169835013a01049ff865d1326090c5068739125d01ce023807306be0ac42a2830f077e0cbc077819900ea019c03b85911dcd01de010824900ca299403b89a0861f01cc158806700420924032830f17661644c1a809d249601dc519430f804209240328767061e60d404e430f8a42492a165cbd916fe2d241c8833f054902b6056832480e70b2c01082490562019c412854500ca5604c1a809d1eae180c3d080730cba0f344258ced146a03ec4cb8b31132a4ffa165c021049201d42a280b505950ac6023854500ce01d447b8dc080ef011c66a8d170f3501d60238545004209240328871016a0274299860300ee32942c685c11a5e4d9c03a87970af2568c32e96911ba5049e0379836814f006433a98ac80ef019c023802110e23c8a023c0670a8a20940239835013a14cc30182b100ee2cc4abf80d9318661c203bc2b1306a0274299812700ee0084438932b008e019c0538a27132e24b43e181df0e5a09fc59340a7813a180c0538c408563049c03b802110e24cac02380672d9d049e03380470a8a209405a809d2c123b9c76c85330c0603642d5957530e202944cb8a27014f3ad47e940778a8a0084124806500ee0ac40cc4077808e00842a285c1194a01dc301819880ef019c27f8825004209242a2904500ca01dc68b80670b820214abb404780ce20942a2802104920194c1a809d0c06029c18785c1194a4114a44804729760d145108ccd2b6a556c9c781271f81011e053830f00421704a449835013a180c1248065008e207c37c807f2a5e41c487981d314f2345c67d8b5c868b3b3caca43278b8232946e0430f814e60d404e802104920ac403240a7b06a02740338021014e1704b8d8dbb09a60084b8d88250492633c19b85c11b76019c032839300fe207ca5d8127163e2c9c3998b36824f180c29980d9074231b4965863d1d6e289c51487f505de0bb41e783d10cc2265c4f788a1068a4bdc2ac887f0b5610345dc93f9176d029e010831f306a0274033824900ca0c3c053860300424cac438812700ce09240328b6116ca2c84c2f8b6c861f60d403395af013a019c010824900ca029e301853318da289c510899711b6333469f80a701b2489c2aa85ab1759029e30185330a8a2cac593969f1fea433c532912b079e2742033c5450332209401085cb0492019c6528545014e013c6dd90450c060c3ca978ecf103e5652187c02104920194412854500ce172c652804f1b76029c301830f208a0c9c1e680210492172c0338ca50a8a013c0328dbb014e180c1878a27125a265c2998b2301b2636c13f432794423334513892d10921e7c5c38b33074226b2187d38f061e2884666911910910c3ea97881f294d0ac62e982b116ca2c845ae859515dd0ac61588b2b16460f347fa42b18c0603646369517144e4efc5bf40678a8a008412485cb00ce25c405380b5013a180c0938077144e265c76c809d2d72180c9139608824f2f7c5b88dd1166d029e669829c80cf00849c685450042010c05a809d0c06172c93f8ed91bae0e84513892d00cd021617483cd2a91019e6dd971729bd010e2e5824919a64e3414e4021904a008440c8043061e470c187808500ce049c02180a7176a1c9460293ab1b81029e0428067024e010c38c871b0e1e2ecc9d58b44810b049c01080670b860ac466980a710320274327864b061e010c299860d064e20b45138a2d132e3a0444b834500a62ad40428451102e00e49118371166606c4a8243718eae14cc30697c509461b5c38d8b4120b61c3417a87ce868b00bc0158558864f0dc401042b1864e029c093804300fe0ac42d3858d16462ccc669839120462c7a158c07f014e0c3c09382fd0042206404e85330c1a0d1474486a30a2214541f28a27145228844cb89ef12b634342a985e90bd646742068137026a0fbc3b383bb00721ce425382b113010eee299860d1442256c2f581370bd2289c4cb8553081a467468683f7152e218c36a83bb122a129a1fbc5330c1a28844ad85e9144e265c2a9840d1a1a0e641588981094e1f7c9cf42b18c1a231c15843ef881a10cc271896512da0eec44a8063094e1e7412d876d1ed10f96053860d0faa20a21a2c9cd0633345c40b952a80cf029c0108819013a0b44193807f0c1a151480380672e523aac99440678a8a401c41280a70042206404e8043061e0b44193978100fe14cc18c83e503720d1403382f120da2cca1f2c12706c6010cb404319814e0084021812705a20c9c03f82fd06310d165c2806716450c9e40d8020861f008440d8127004221941878d0705a24a9417e8043014e01fc18cc8170c1a0c645138d2486332ad449c967f160a3c0c82f430f80421514b858021102e049c010881b00fe4a940218819013a14cc053860d061e413c05290bb221d0c3e010881b00fe049c9528043103202740538ab5061e4804599430f824e008451788650d16206c03f856f254a010c40c809d014e121c3a9830f00862ad403f802110320274053860d104a2d045918b7b265a) (ReplayFast.packedGroup 6 0x13345bd8b7d016a2e040108011011e2e0c59181b10b4e2e3c0ff8cd31c6a20542e1885f1a12517426b44cd96fa02d45c080210022023c5c781ff17162e0c2998b23099a398c42f89cf1c6a265cb3744e9970651745bf8a9d1e2d13560ff94de899b2e445be8021171e07fc5c5801117062e1c05a808f18d230d2262cdd71b5613120bac3a122b23adc3d78174898b0e846db8a79061a1fdc17685eb0bd23adc0a684ed02e913060108b7d275e537a25cca8316e60e5c4188a27144224944a0853f0a820df4ade813504c62afa25bd0c52ca912a68f08bce85230cdc9c995ce800300340008290864708441e48322894f129c303860314c621aa253ca6b1786185443544879436225c5078c5b079660a4200448387fe05f4203447b8342173a238ca1b112e283c6668a111a2e2694431886b109213cc478981286772e3459c8ba5179e2fc45b9833b1521119651a8a3b1aca225c3ff869f0801117611c8010889b2ccc407824917f220645f58c170bfa09245fc8c1700422f24226858d0b624da45da444d84922fe40d88c1300422f2422686a51cc60b445da85bd26d1113660989cd1a2e205cb3144358a3e10b643487be885711142e28527084a125c0fc8052884b17143144415982e2fe47688f7887ef127430085e886e328647698a0f199a3dd219fc84b108e547c11c95b1067e17f41b8433f908e08e4ad88e6507ee0cfc04e43f79096211c410951e8777019411c884705fa03040ee807f1a0a027440f95b1067f01946eb8a2d112e28ac7698a2713ba211c3cb884b07a232241d080212ac647ac53d833f112a24740eb805d00be05240d787b91d5a1a9c203850b05ae11ec16693d92d1a029482781df0de5075e20888bf11c2375c5158ed31442256c513892d10960f4464483a102ea002c1768139060e0c142f680df03ae12da19fc90d0f5e30420bacdd71442256c42583d119120e84208889911c2241c2f5822125960bbc09c40c180ca08e441283a1004220246dd833707de03040ba864705a2161445880ef0bee3bf4634833f30b505d60108239074201941f782fd02ea28d4519892d1272236c68b8dd70bee22c42b38d2b019238dc1838b8716f62dfc3fb937682eb08e41dd807f02ea01921f7c0b516522df48788eee8183209411c880310ee36ec03283a107de0b441dd807f2f7e207c052980b01810fbe4128239100621dc6dd8809066e0194082881f042e02944f880c087cb07e48a943bb80ca0bf41b681dd0f4e36ec5198ad486e3208404e433f80ca208408242518b8e36ec12484d5196508e602085c7049201940428251180a29dc11c8b87194a2a4c60980c90ece47bc4e3954f01de191c64f8dd2847302141288c050082171c11c8dbb15ca25c4609423984a229dc04282390492019402085c705fa207404e833f00fe544c3d38a3324962f6c32288712656201caa08337125a25ea19fc81f0471094602085c7194a08e4124806504a20cfa1a2ccb11f210cfe1c98fd284a309240328085074201042e382fd194a36eca6f960929120ba41e68c9d10921e7c53f8a61113e5ae211cc0850082171c0528c531442333419f8ca52b32092403295b52ac60f341288238867f0cfc0428f2112e248d219fc085180a0cfc57287a318250cfe04280410b8e3294acc809d1822092403280a518a6288466694bb18264a8454296b904a3537c9db8644810b0e8412480650082171cb2d8085044e36ec40480e52976094419f8c13150a2e1a072c0e501510cfe12480410b8e02146dd965b0742019419f8b3717165574121433f849201941d080412cb6021411385c71b76202412886d729760bf4a4486950eae5564542920b144e28a45108a2d14ae2c8c03f892d13de333444b93971fe6208456c95711fda117425184a10bc2175c450905b05da21fa128ca072ac22cd4121cc9d2b690216020808504920194b2d839300fe207c12185c704a10c3e0d283d12c6d0ac61d08a27146a375c41580670c122c5a128d1471b81090e12480652cb652ec1c9807f104209441d085c705fa17dc31893791bae18f475b8279144e28a41e883cf0c8e19743308e8113de2284489824317be327c7f791751b81090e38d8b4916a6160c3ab86d72e1e1144155870c810b0214020965b049201942e38c1316a20b6413a807f048617dc40f8dd729763044514875713fe1f6c6e088090a1611149dd849684870104b2d824284eb337c70a42439eda3702042c0412cb60924032839300fe20840428c1314ee2d44aad8b871526112413a80c90bee49345ed408584920194020965b072601fc1d085c705fa209412882430bee375c7258d170cba19540428b8b103e29c2121c0651f42502c1d082e9079a011c0168a7f2d9a293a023d1fd1525010601080b517920104023419996fa565c03bc3cd156501060208021168e01dc5e6897108e101de0109722808300845e1824900ca01dc020879f03322df499597e51b75066601094b280ef092403282fd004221c4652932b2e3628245758bc080cf34fc8ff8894808f00845e48047049201946eb8a21199a00845e48bc700ce2eac2e58ca5179a013c3cf8dbb00e62122033c02100ce09240328dd7144e236c5e480b5178601d46528bcd0f3e1d5ca998fd3179501d6124819900c9019e12480651bae289c46d8021016a2f0c5e48067178e)) (q (ReplayFast.packedGroup 6 0xefc5fa86470592067404a8693109628d46b283e10a4e5a2c358907b0ac22f0a164c3bf0c8e19ec01d8bf51a8e0aba0b0c507059202745f8816117ea19ec3e08f2c82c3157c04e8bf10b9e1e5c323869514d605845cc88472e6628d45198a3b1aca345c44b848d17e608dc4ac83911a4a482c1ff87532622132416687d711522fbc972946b175d12360b08b99029a2d9c421850f102237f431f4161891a5da40b086470f2e213c51a8d650da905862e7848d1702191c3cb9769109e28cc68b850702c108a61d08ab305d208a20b0c09d17e20d0c4218beb0c7e1f2c15e82c3013a2fc43cb87110e3a2fa45d7881528d62fcc3a98d5719ee314c2fb8b670a1a0584866448d813a2fc442185070f2e191c11b8847146a35943ff858d0daa18fc5f598dd0f961c4438e867117d22ebc9f6935f0a4e1604085843b09191b565f5809d17e21c5c5f787bd00760aba2e7c85717ea1e5c323809d17e2211c51a8d65051202745f882370ffe1ac41578beb0e3a2ebc83d85cf17850b2616494948d4f111c37b469f85d20f7234ec5270fcd1a2e04e86a717e118ee31d8bee8c571dbc435443d887a35ba28acbeb013a14545f8455f8b1e2d2a157c09d17e22f543458237813a14445f8423386da3cca0a6c63b07160bac1b6809d17e20d342af8bf52e6605e47758e651aaa04ec20083ff148213cc15488bd112227140a68a11046e360c4a18669060e11d4a3381af036236620a6c09d17e2157c5fa836d2e6605e4775838b069a39946aa813b08021ffc853823282770e2c175895312a224b44a1830706f6519c1578185015e053409d4233813a2fc42af8bf506da5ccc0bc8d551cca3bac1c5834d14821a74119895107fe13cc15488ef123a2b2c16d85a100ba06ca119c38b05d6360c4a1830706f6519c09082af14a905e61c582eb069a28d45198a3b125a250c44b8df7060e0deca33840125ea0ffc1198153054605e40578d628abf0db431586470abe2f9c33b869f17a918ae5f7862b03420db404e8bf1069a203c5f9800f14221ffc2c6869d17ce21a436585270d732ebc353c71d17d51a7634e855e8c570e2c175836d013a2fc434f862b17864a5c596462b97aa02745f886a717ce18ac27446a7813a2fc41a682fd10d216e433b8cf90b0603bc44d8b8111b2147c2938ef28d3f02745f8834d046e1a2e3ff86558b422cb231dc09d1e1108de11b863b0ca91a0e48e82da8cab02745f8834d17320bac1c58a111b060c1c50d8897141e33344a18bf52e66199c1ff840128ce054c48280af22d918ee5cc862b9422003c810455f813a2fc411b84e9a2a22cb2144c4e917d108de5cc8a11141e003c6668bf31cca07a64078bf483cf06c459641c1813a2fc45968e711422345c66a81d303820e846298d0b15d1070637184ff0ade02745f88b2d1ce2284468b8ddf141e33344f5835914d6157c144839110c622245cc88ff03d2079c6f581c11036207c5fa801d046e2fb44bc884709d61d322afc6e3013a2fc45358a23051622245f588ff0abd18a636d88828be702745f885cf8b5a2cb22d3c71117d1163e04e90a889ff02745f884ff0af3289c6b285619ce22cb228ac71d175d13fe04e8bf10c2a13fc6f98b668a230d64596450f89da2fa227fc09d17e21854276882917d21d4c69684f9a14e2d2a276c09d17e213a63888bea89af306440c8bea89ab03fc192818b20c913363ff8a0f1902422c571433ba912617452c802126120cea260cbd11be62f3a19dd48920e254b419d94310ffe284468b800f25f62d9a123c7ff3059072e4108fe282ab072c2b086fc829f28444b08d170bfa3de466d8154811f023c5a08b87029e091c5c3808f16825efc83043119a2616f4c34856906221bea1bcc825002207fc7cb4247811e2e1c5a08b7d00422e3c0ff871b1715023e0478247170600442e38cd304722d72123c3790bee023c12397830b923db45ae84cd171e130406044cd8bee3db426a42479646091c5bf859b0d2a51740d88b8716f613340ff8b8b0a2e13a4354881913962e446668c84899b091c5bf8b8716f601541bc8b8f0bfa02742668363162a5caa266cb8f10322e445918b5d074241ac41090f2848f0de42fb8695011e20f412388b086f31a540478379171e13342de824716f6135c5ae84f90181135e2668d79011d091e04785bd171e3534bc18b5d018220642609147088a091c4ba44cd964606c42668379171e1a54047945d16fe166c35289cf139a236c68b8af92f062c62266c379171e1a5404784cd05a216f427680c109ad13b61bc8b8f011e1a5426682d10b7a13b45bd8d7909f30de45c78b23163228ac5178ed31cc62e2a276c7f709f2023a266c7f706f22e3c0478b23099a2dfc2de84ed0b622dec27ccd4d2f060cdc5ae80c10742130496580c922e913b604785bd164606c41bc8b8f1d5a0e8426bccd316b9133659181b106f22e3c2b7859b153a3ab4410932c86f3023c41e837910262a721bccb23011e20f45bf859b0d2a51740ff8b8b170e0de40d897831e6a2dea1bccb5d1646023c41e8b7f0b361a54a2e81ff17162e1c52b948903621a944e789cb125a236c6668af90aea15cc65985c908c6118442f8b9131465d4c04e97bf14060de45c280c9004d023e5918b7d016a00845c08b8f002214cc5c1808f099a2dec26b8b5d1c5a1934959945c89af) (q (ReplayFast.packedGroup 6 0x21405a90f109d102166dd932b00a200842e58871010a23dc5b144e99b761634028802109d202d4c288bc527de3ab2274c02107120e849ad8b62898701942fc864d06c236ec748858d0d4a5ca434696c288f700ac016830c88cb201440183610b92367a1f6c07f17490eae1e08df91f26519a157c06518550a16251849d15e508de170829e83cf0a1404e4161866239bc00a409d90d64d1200ec01d013a2fb200ec01d16ce0fb40f38bf282b30e841a68df30ffe288c3098611141e35943b28ccd12f621ac24983cf055d053642484650c7902760a698d4803b02745f8801d17ce2cb42d9835919e600745f38b2d036202745f883590b6605845358ccd092605641e783ed17e61ffc5088a191436359468b8ed3112e36143fe8895046e3d3c144d19910c5056600e8be702c2124c596814d109621246aa828902b22fca144c01d17ce06c404e8bf106b216cc0b08a6b0ffe4c147bd8a1914360e8c7698897080a0aa411bc99f1cea58820acc01d17ce06c404e8bf106b216cc17e88250ffe286450d8d7b1da6225c2028401055213cc142891d129626141d5805f02b2057435587d30a32143416d40ad816202b20a6c09d17e2144404e8bf1003a2f9c892814d013a2fc400e8be7046e2fcc0b087ff141e286450d8371199a3b4c44b8eeb0a1e0a2459643fd878e24141fe88e110d609ec8c042898f2e0f1c00e8be714d606c44bb84050d560e341c782cd0552142c4538bef0f0a1faa0a6c23717e602745f8801d17ce05841e3814d109628d46b2916e829b02745f8801d17ce0e641c7838d0bee05341e3884314d63f8c32c86570d2e1a6c3ff8a0f1432286c6668d7b112e3bac20282a909e6228445e891d11c62f0c59680e10512204483d8bed175e3824b244399878e11949838e64846f05841e3809d17e200745f3823703d30e44982884b08ca44a20b0c01d07322d9c2768be903d22fcc0b08a111a2e3ccc692935d30a21d4c23d84a781d24db223dc39916ce13b45f4847b2cf2157a23dcf33170207a45f98237013a2fc400e8be7165a11c62d9928f1dd9058604e8bf1003a2f9c8928160886f1f444504399829a3cca159c2ef1105079e04e8bf1003a2f9c27483a117d602745f8834d003a2f9c5358a111436345c44b8dd718a63e7caac86110eca2224491871f03ce1ee2157c2af0cae2282157ca11141e345c66687e3108d08ce51e88f883831d941cc8a2282c302745f882370ffd007604e8bf126d602745f884f90a8a0acc11b801d17ea206c40b8b9917da0e440e08bd5055e164c5088a1b1446345c44b87651bbe3494253891f02c2429c3dc416197de0acc04e84f903820abc5088d170a8a00745fa881b1732349443485f702c211ea0e0cbef013a007415984f917e22fd45968e711422345c1198baf046e206c5cc83910b5a288c3a984ed17d205345b38d2d0e6a2d2a00ecbeb09da2fa45f782b3046e027400e8b8109f21a545f88a6b0e3a1c7c5d78b4b08e207045ea82af098610dc62a8b66838313b45f482b3013a2fbc00e8b8109f22fc45968e710b5a284421b81c11b06315413f8b6688e3027427c857917e110de50d8897141e333415984f91bbe08dc2a28b992e660e442c742b387da2fca0cec5270b7e62b200ecbef013a2fc41a185810ffe283c6668515003a2fcc4088bed1a3e2faa00ecbef0a2a0f3404e8bf1068613e42c087ff1436225c5078c5b199a284468b85450d2a29ac6ef884919c235542c783a3003a15bc7a6908b033a11c415992fe803b02745f884f90a8a0d0c5f785810ffe284468b8a0f199a286c44b8515079a377c2c783a31aaa3384421869514d6007427f886310d6270c48f866900fa10da2c7c40110560ffc4169311094e241228ac51517ea203c5f98869013a2fc41a185810ffe286c44b8a111a2e05842938f31072234941e084010bee2922119c52717ea21a42df823321323a845cc45818be613e22bec3a100ba06ac8ed8f950f720bb448f856191f60792286c5b51b4913e604e8bf10d722fac04e84f917e10b263c4915282c305845f5419d846e02745f88bd514d660fc2c98ddf0999058604e8bf10c8e06745fa81610a1a1c7c164447988f235ba286cb8119c228d46b282ae85930b245b385150c762d2c11b809d17e206745fa816117aa191c5968a0b141e33347328b9918aa169a164c515059208dc04e8bf1033a2fd40b08bd50d2a29ac26184f997861714388936917d10b2604e8bf10a2213e45f982c9141e33340ce8bf50c8e25ba27cc09d17e2058432a8bd4859302743ff8bf0833b02745f886b9013a2fc431d8869059219ea0b0c63b07da2fcc04e8bf10cee2fd401d81610c8e06745c08ce1146a28cc6b28d170d162ebc5968e710b1e2d2c27c82df0ea6123227ccbc3013a2fc441485f720f60a22246c7e90d6e1faa0cec3ed17e608dc04e8bf10cee2fd4323869514d606745cc97331cca0e448949159146a28ec2648d65112e1ffc2009311165a16b40d588a8833b02745f8867717ea00ec0ce8647091a15f42768b2d103e2fa45f58bed0e3a3dc45d78a3526d235947388bc2891b02745f893ed09f10fb61f68b67029a20545cc43ed8c7613b42af8dfd17d106760ce863a8593149c78f84f8833b216c04e8bf109da2fa40ce8b9907da05345b38beb0e3e132c5a5419d813a2fc435c809d17e2) (ReplayFast.packedGroup 6 0x2f0c5318bcb1782507cae3860709464cdc002887a808328cc68b882b074620a40ae83890bee314c4f58a351d02209400a808f079a210c00f8109008216342e385c905a2043c402831710ee02640b9cd6b17b1043e00f8015011e0cdc1b188bb11b624e41e68af91efa1fdc58f8c75166501064018041101104262fb8843003e207c1b6918316da2dbc5b58b6514a61b5cb878f6d2b8e2d8425d845b10c6584c6b6404186c601047b6913f1b8235bc0c6809981d21bd2020c01f002a023c5ec91cd166221c4585401f903e007c04c81ff00a2029440d806500820054047971b2de2031661b80c28133010400f927e810b20940984041803e010404c881f107a014405285bd002a334c40d9489010a030e410801c813320f402885bd194a1914239823900b101061608099002217040208cd316c50266160801f178e2f2405a801d178a3d8400f881f002a023c0ff881b00a201940528c36803f030c0628327018a030c00f80151b8207fc40d805101325c9a062c01f002a1fec07b93ab00a200845b1804107420fbc27440c3803e00542e180c301ee4eac028802116c6206c06040c39d220cdc00f80b5003a207c00a808f06ca2054021805130a200845318bcb17922d1c5e2881b00ca49a442a90f11ee635d43b28eb714661fdc17982f5074a258414285e8803f007c21f97bf0621007e00a801f2f7e030c0878093033611bc9dc40c38b7a5472042c01500ca16f440f808f13e2460c70f401f803e16f440f8015010a53bc084854b0ad2159c061806b0c4e05cc318881b1b26025413983f3070d030e04294ef02fa01c4ad2808529de208400a8d530b7a159c2fb881f002a023c41e8051314e08e4124971b230651a4032934919ed02162de8c9f0b0e140cbdf846e803f16f400f80c3018a152c885401f810a20840ca801f032e327a258cb1f30ce2d2224dc2d11b962f5a1ddc9cd06cd0a5e14b879286cf1a8c35285172fe90cfe0ec82848583008409440ed849201941e68011004216342e08bc101da33b2081cb63067258bc1cf80ad195e037c1608102853b60a41e5934084b3136c26c41ad8a725a842ba417d8b7a633200ac821103600540944163a7d60142098c05103fe39f45708af0810b058c0b38f18802b00540be8065003a02141b6881f026216f46dd96f10c9a007403280a5279228cc4e685fd108e0eecb469041035a0d7cb3d8b351a9a1a942d88142835b00742fe80651bb628845158ccd1da63dc459981b10d4a16c45da8d4d06be0eec5b64131814a00740988a331a2e3de412c81d502eb0d7c6a6413185a20294032801d0a8a211c42595b1077e17f44148131144e28ac07788db1da606b41af8d4d028605d4128c5970b622caa0d6c01d0bfa019442381ad230645c42c683ba82630b4405280651a4e0cbc1b081d5144e2884515892d199a3b4c42381312b61005640f882502fa021400a8c9b10ee1eaa00ac17d00ca007404297bf002a2fec5d88bf904a216342de82d117ae587c7b842519b76424a00ac065003a19342fe817d010a005426583611012344c2c682511bae0e845108ead199a52e41fc833e802b00742fe8085002a16f41888d0f23f203bc14e8a351466235c68b8dd7167e2c845b083038b621e1a14ecd0f00ca007432685fd07760c0a00ac085053a0d7c98e80151c0a0c5c1d786f4869f28d451c88db1da645c4b94429d80ca007432685fd1a0a094475e833e84a32db41818cb115b906b65ed969116ca3ac4629417594ca5ca2098c95b199a34142fe813116423c045b241318bfa0e8423d84c502ea2d3c5ec8c070a7204c20bac5fd03be07645a98b1f169205d42cd81ac83ab3de441583a116d105f604285c702fa36ec65282511b8105f6042823902fa171c6878b6a82fb05f40ea845d22ee05f40ea80851c2239f20eac0850b8e4edc6528e3c82fb02143878ae5276e38ba051c05100423d7a042c81f1036021440a805100422d1c05a80a303aa1704111817d009e3aa2111c02110e2362c11c8b6282fb00840be41d78e662f320eac06500a2008400e985121e201940108bcb03aa170c9348d0f1d163ada0eac021178a613c59481b10d4a272c6668f731791028e1b680b5010a20540eb805100422d1c0518b6304460a740bed1931799028e1b680b5003a021440a80511eae0194010827103ae028c5e08bcb168e05f45e687271e6e013c7cd417d816a007440a80510c1202140108b4714c621c48f48bab16525a7c026834f03aa3f7c6768a6502fa268468b849b18a5075605a801d00a21824303808500422d1c53180f501f2126c6298a27144224b446d8ccd1902459c1b38410814700845e0806517962d1c53180a310e247a45d58b292d3e0d541118b630092375c5138a2111b633344ad8c8122ce15d426281d51405088e4388d2e83af0144010806504e23d5c5e58b4714c60074c288bc502622d8c1af926923963adc5e38389263a088c29641319f06375c1d0834914423adc666895b0f5e075c2f585e9098a104409884a303aa21fa1a2c3452495021640a8051004213b427f8bc5016a61440428bc714c600741b0881b1792019487888090b1a1434b01882d249e0e94435850f096228e2287d1ff0821143651584b19da612c227fc8711c6a13e622e8b6289db01440108ea9010b1fec04284e990360aba042c0510042)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3ac047835f1782092400a807f00ca0f1c41280b502c200740778ced0146163411140eb815200440108249002a01fc03282f1063e2f041c883c714c65cf459489371272345c4a18953146a4d7469291911aaa3d2c13840a98b8e329405440e5802a01fc04782f1255a417485f905e815303ac054810f0022005403f824900ca171c0ab8dbb20e243cc0479489025233ec339952d1a2e209407297c082af03ac087819a8253004400a952d104a0924032807f14ce2d945958adb0ce6277c0898d8c821f171c66940a98b8e03ac669819b01d6171c12480650022005403f8dbb011e43cc8389489015200749258a35146624e43398c77164102a62e38dbb011e0044412824900ca5acc207844700aa207401c8e85040a0a5c05440eb8492019400a807f02fa0e4c269810f002a01fc1248065078e055c0be85c7025208e459b8bb9054a01340758d0f011d03ae59b859f049201942e3801500fe0bc418080fb23de032407541298492019400a807f0b8e2c7c4048d0f066e023ca938939146a04a448442398b8e343c2b7801500fe00441c8824900ca0f1c0478ab505e23a9c93c410f821e005412480652a3208e422e8b3e8473005403f8011049201940ab817d04ea134a087c239021d09ce3cf9528821f005403f824900ca0f1c0be808f156a0bc41398b5517be043c01c8d5f1d0909ce2e3801500fe0924032808f05e22ad40088391078e05f41398b49021e33ecad38b5284e7005403f824900ca023c1788ab500220e4493c90231d462f6a11cc5c71a1d055e0ab8239002a01fc008824904e601920abc23902fa19142e3824900ca00545aa81571a1e546211cc5c7197905f60be8239054a402c1aa9608854b2cdc1aa8b548473171c11c880884e70e441e3900b054a0b6460283ff2d7e54a211cc01500fe00441398391047109ce0be8e4284e3132453e4157802a01fc008839114fe0924032808f21e62f7c1db89371272345c4a18953146a4d747a38a3108023d2c92584c902ae0ff211cc249002a08e41af90f3011e05f403f801100ca09cc13882ca84e7005403f823906be023c178817d002209240328ea30f8e402a138c271163e2d3ca938d970d0909c615287c716623a4c4a9423982fa066e00882391db105f62e38011152a08e484d410fae361704322810f02534d843c0410f802a01fc124806500220e4ca968b3f16e20b641e383ff129e33346ad40ed863e2ad4032801500fe0bc42de83d719f6345c18f88b10bee07fc02880151a4a01fa02cc81700b2005403f8819003a092417880ed021e00e40948b45176e297c5d88bb9107a01442fe875707820e4494c8a29144227bc4a08ad92e1e3acc1be41298b7a396c08782491032007498b80510bfa014400a807f1b8205f494c8a2d0e32225c094417d802a01fc1e080510b7a0c7ca1d93ab30d24d2477c91f882533bb459b410f8b7a28ba076c0590492206400e801500fe2eb45eb8b49295207fc952805116ca0ce4c418b2a80b30164028822727d5016602c80ec82132da4007893681db09248434059802a01fc68182e50b7a28bc38d8b36808317f40614015858201640208bc9002a007e0ff8f60802b016402086e31d52207c02086e300a2029402c8bcb021202d400e801f1cd20054047810f00ca49a413891cb30a203b4652410f80a2007c05a8f57002a023c12492a530a219bc5b1410980b201043719435018b008409840598082007c08480c51612031402c801f0ff6066c5d6810f275e0aba062c04102121c4c02c80c5003e07fc028812905a2207c02086e3014a00543fd810f055e206400e93af254a14e40ea8bb11f0e36f2087c059003e07fc028812905a2207c02086e3014a005404783cd021e5c04bc183a102f9031602c81ff00a204a440f80410dc602940848015011e09cc03280c52da109ce9d78d8e8337010438981088253596c02cc10900821b8c094819b002208e4389805883370104371881f02523654084870f033508ce19082648337007c00a808f0ff62f7c5fe8b371a2233ac0288195901e0aba094ce7d008104260208129182638bc3fd819b055e20640ca8bf9003e2f6c00a8cb310be04220cdc19517f2007c5ed80152a62023a0cac0410252304c37185c7002208e476c872719a62d42094d65b003e2f6c00a808f17f204a4a988064825307fc028801f17b6005440c8d188213346402840418ff601042744099804201d64078050808304a400a808f079a026451a8a33147624b449c88db1a2e225c0208075021206541748dd706720e8496f92c51972376497a82290bee3274107895503ca011c1199106832b207c00a801f2692596c0bec75d16d1042600a808f079a026451a88db008201d440f80a52f7e0054020881f014a0154b2f8dc1002a207c02080a5011e0f3404c8a3511b601d402a965f003e596c0878821002a023c1e68099146a236c02080752cb65a6c00f801d0212057668c8bda8213596c00a801f0212023a087c7311761042646d872109625a6a03ac81f0042005404783cd1086007c05a8bc317962f247ab82710eae2f340848bab29fe01d46524109903e49a405a801f002a25c4803929e8083005404783cd008202660108843002a007c40f95b5294a568cb2d82d0808328cc68b8021002a023c1e68843003e207c414882b02ba0e8c02080b524d2) (ReplayFast.packedGroup 6 0x30145998039011e515c1a0808516a243740ff8051014a4e14c4184d6810b005403f82f106c65e0c74880b5206e4ce45ed40398412007c6088b33180a29dc82781050022005403f835f010a5e0c74880b5179240dc57d801d04e617e474781ff139600e46098755122902161af8c05010a01440108d4d179102160ff8e94803f021400e801f00420224098835f004201440ff801d020a17e4008801526563a4442f8fe300ca520451a8a391da6130c14740898412021400e801f004201440ff80390a66413c008801500fe023c1788925146a03141b18e351d22217c0448064818b021400e80c5003d02161048011002a01fc40c927110260194bc185c900a23534052833706be023c879824b05e233ec68b935c803f174c042801f02ea0d7c5e38b4704e607fc16a401f810a0d7c2e99783178e007c13940858ba608240088015010a0d8cbc18cd31d222ca42c68f571fe2381a042c5d3010a2d1c5a78e7d03fe4ebc1244085802a01fc04290f32af253dc9d78e7c810b2ad400a807f011e0bc40828c75126e345c0428ffd00a1005e00e8017166504a6028812900425a52084c0b5003a0414008801500fe019413a864d21de17e45948bcd078e06c448b810884eb041405a801d00ca193400890ef002a01fc13a9481146a28e44cb8ed306ce3efa13acbcd2b364042139c01100a2614474882718022008400a807f1a4a28ac7698105165206c480382d10d49092e082801500a2039440c801d275e17f41258a271e8d092e0478105002a01fc49c88db160a3cac25840e580220b440724249802a43cc008806500a201fc04782f1156a041400e864d1d322b54b0d82be8413204440b820884733324111c81d00390826032801500fe041440e801d1c560144082801d0bfa00548be807e81cb019400a90f3156a03920ebc065002a004419b836306be010c87982d101cb4794072419b962217ec2f641618e923abc3a3415180a204142fe8ab5011e004400a807f30fa0afc1258d24825301440108011002a01fca7b985c8227014401081050022005403f806510ee200c73091212de62ca2084c6a90d4a17e4acd4105802204145a68967021204a40088105169a0d54537801500fe07fc028802107222f14089815100ca0f1c5fc804303ba0d7c04797bf233e0bc450e8ea317ee3a14169840123c61ecc0d2876f14f905469d78042822700440ff805100422f140848129002a2f5c1688151146a044c40c801d275e058429c8bb106be167cc394161802207fc0288021178a0b440a88a3502264ebc08280ec82270054089807e82a307fc008805100422f140948105169a0d54496801500fe04245eb8939312a0d7c5b48ca103a628fc5fb8d73001e28cc16880ed02273994032410980222fe40828b4d0a6e00440ff805100422f140828b4d1a9a421a082c01102120544b7581510212004400a8363020a014441e8bc5083a321c4988cdd0226210c40c801d256614ccc27820882270d8c00a801102120414028883d083a24a40ff8bfd06c2023c4758064820b00441b08109002a00845e285bd022628bc08280648227004400a807f06c62da40078951126e0d84047833702a22fdc0948bfd0ece37e40898a1482a304240948011002a01fc3fd80f700a200841c88bc50b7a344c6dd8cd3066e023cbf6960d16d2003c49b895119f637e41578819145e2ff427a8a27125a0c1c089c1131c1d0426008801500fe05840ff805100420b445e28109100a35340a8886500aa279c0328b6902c739940078a32821305840ff805100222f5c00a807f06c20d8c084989482a300445fb816103fe01440108bc505a2005403f839117ae2fe4537880510123534432858d1762019422d83c72e02399489483450ede1dc451a8a331152236c4a181512f7237720b0c01117ae2fe40948bfd02c20d840b18819003a14e40cd8e6d00a1066e1b08bd7002a01fc01082d1178a4edc5d8859f1bba268468b800f0d0a2da49c98bf682c705841b08011221a058c0bec8130039058e00a807f00ca00441e39433146a24b40b0836117fa2fe45eb812930be2ec49db932b083a1c3c5fb8ccb03f620fa0b0c01117ae0054bf69895127228d40b0943300c90586094801500222f5cc4a893d12ba24dc0478819003a01d400a807f0042003c24d8bc516d25e0c5d8415784e64692094c011165d03b600880ed2125043e40c801d0a72004400a807f03fe21940288357001e5d7a076c819003a004400a807f01da2bec5a88bdb176a2db459985970362043c60981ff00a217f48d0410f8f9a1cb42268c0481db22ec40c801d0c924ef4076859708b6043c59b8b2103fe4254028410f903200740d886d902c503b6324801500fe2ee45b08b2703fe0e2c2cd81b100a217f475640eb802a01fc1c582eb058902a66e080438022005403f81ff00a200840218bf9179216f46898a2f066e0194a8980a9011e0bc47518eed166502a60108bc90b7a004400a807f1a1e2db4a12800f12a1010e0ff80510152005403f85bd145e344c00881dd06be010a054c0212d09028e09a837e808703b40474011802200841248065002a01fc05483c7008611745b180110042092403280b517920074669858d0b82172c5e08bab08b60d12021c011004202a427c80a9002200845a380a300862eac0eb971b014702a40088021168e)) (q (ReplayFast.packedGroup 6 0x396c02840c18132023c00a807f0782010c00f8105004217f45e68b6308922d1a054c01500fe027c40c801d108615bc00f809920e2023c08292b300a20084a9685fd1992289c516892d1272225c05494f716c60ce4183829d020502a60828015013e210c959801f00a254b440c801d199228b444b8a27127224b42e1809920e2023c03f8d4d066e3bd4650830703a60f049628e0f1fae032410280ef059a15a42528ca8813f007c008801500fe077404f8043002257a204fc099002a43cc008801f016a027c19d84172db5027e02180150022007ca1b809900ca01fc8799071020a02d400e864d159a28ec44b8d71300a1e7c3678533239d026600f8011002a01fc04c80a90b8636ec0ee80a9013e0084028809910be341a054c0990152027c0108051013203dc1b08043101e05d204fc09f179204c4060809f0132010c00f8105002a01fc5b6844d07162ccc0d8834b01f254146c495408263027c04c801500ca544c087c01f16da010c008801500fe50944a98951125a003c028883d00a602a47cb95408183027c0218c12813f026402180c1013e2f3407cc5bd1b75027e38c809e8183027c239810e813f026404f85bd1b76007c06080f9002a0144a968043020a0044a158819003a17f46648a2d112e53d4387958e821f02a404c40f9808602642de80111b76014c7cb80a88183026441e85bd1cb6025a04fc09900862f345d585c31b765c8a04cc0c10022401c00a807f016a00747ab809f05d6041404c80651fc603b473280f90bf228d451c834f124a3b4c68e86cf10c25ca204cc0c1016a004404c83611b764cac2e6885f04e5026604c8105003e02d400e8015008608f48b540edaa6e2f0204fc01f01822d8c010805101da217c0828819003a17e49958b3f002a01fc5b285310022027c5298b6d16423a3c4e7841905ee5a0a076c011003e027c0608b63020a005403f80651cca28e476980b5003a17e4b2240c18086007c06093b701da4ad406083610086007c0828011002a01fc3fd810f166e59a45ef8113055e2064736911a82270f1c835410f81824edc1b08113021e2012089c0ed01824edc0328719002a01fc0828b27175a548c970410f820a0214008801500fe206400e885f00a20b442fe800f077503b6021801f18262db406093b70086041400887fb010a2bec5da80f90a2e0abc22680ed08c903e600a807f020a2f6c599951325c103b600a807f1032007442f918700a103964bf819a812f007c00880968183007c06080432135030608280c11402007c6828043002a01fc175838b01f2206400e80ed01ca14e4bdf8a4f16a22c7c5aa8b4f0362166c45a86cf23be24947228ef11da6254c2319199157103e60218105002a01fc0328e6520d213f2072c0c1003e010c00a807f1032007407685392f7e03e40728c13194e302207ccb33194e2cc2072c105002a01fc1c5906312a2003c09840c18086007c082801500fe1fec5ed8b6516562d245ef815707160abc83180ed12a65efc4968a3f17b1021602781131655013e2cb804e808700540ff8051003e0414021808500ca039407c808f20e2522408785bd1d46030477a410f803e0414008801500fe0b440b1875c81f30044032801f002a0144a96807f020a36ec9db858d0b7a0b440878a5316da2c845b08b6518c20f1c0d88a4308b628cc51c8ec50fee14f43ec8d1712863b4c07c91c123220df48408b0c821f00540b1807e81cb0044042801f012f00543a74085808607fc028801f020a004400a807f103200749d78865145e16342de80972656023c74e808500b214e422d810f18f9025e00f80ec808707fc02881050022005403f87fb016a614400e8039055e28bc0ff8051020a004405a9851002a01fc3fd801d00720abc138812910ca170c995804280731934894401f80720d8c04b8d13003e03940eb8f15007203940eb801f06c6025c0ba8021124201420bacd130211039604b80390022005403f81ff254a334c6bc805100ca448405a802121e244a204bc039003e0154104801500fe03940328175012e07fc02889e7014a456204bc20901ca0054032803902ea548451c8ed3146a236c00f8105002206b400e81d71dce0944b7c8e79012d075e01c8363003e015498e8224835b0d8c9c98d9482eb0414008827d1fca0576409805081cb00e41b1801f041204140088819003a4a94072805105a217f49c9943b279227347e181b10d4a166c089c5b1175903964908038818b14e40d6892501f227b40b0408990320072042cb332efe2f6a01cc01f020a00e402880850086022440c80c502ba0044082801f007201440428043018a005403f808f0112206400e85fd04e20b4402c8f771b7a45ec4d040c5810a520c044c03900a2004400f808500860b441048105002a01fc03280e52a42075c74c8a3b112e533c687858d11762b1422d8b27238e2d12042c01f1b81013e2cd8b2680734fac00fc01f009e00e41af8d2f1a9a02d413981ff0841013e00f83632f0638d466581fb016a20fc1394039803e00e40ff97bf016a04a201cc03900a6007c0428379101e013a042cab5011e0414008801500fe01440428819003a61f438d82be810b004464d804e80732ad4047801f020a005403f8b3316a200e4609832b089a444c23f8112807307fc02880212f7e2f2200fc209020a005403f904f003e) (ReplayFast.packedGroup 6 0x13f632e850c82db16fc0b641298fee04a2087c613021d06960d284fc8b1f174c34945818ba619022bcc5d3104515de2e9868e8abf174c32144b38ba612ca256c5d309590076311801c8a7b189c00e453b8c4a007229bc66d003914be310801c8a5b187c00e45178c3a007228ac61b003912ae255801c8a231f340a844fb805613ea286c5390ed5140e23d89ba89ff0f3457b416d90d205b219ec33d0d3d07266e781c8837313040dc40398bfa00e21a0c5330aed0a6e1a098828007000c14d44fd8cbe3c1227cc06d246513d678e852e89db16b4859408d811a055a274d7dd02e9138e8d6815c89b71c2c03b40798b8a01e225fc4bf1ab10fde29983f689b3000c50144d7ae820572017c02f152d134e01784e2898b00eca2d4219812208620d4c5bf0351130eb1581da898331240ab44bb998e08f225cc637240512de3c1982489634c9c10244a9afb60922252cc430491126ebf883ec88ff58b40ae4465ac620fb222ed65103b51136b198172889359dc10a4421aba60fb220ed44d04291066aa6815c882f4ec410a440f955a055a1f9cc3902e90fbe61d8172879317d400e43bb9422345c99443ab82ba0e1e38c81d686f33094bde81da866b1ffc38897412c650aee15d83348023004481c436b802212da1b4c0110971091e008824686cf00442544365802213021b1c01116250d860088b0e86bf004458d4357802229b21a7c0110d310d360088ac0822b004408a433b80222b5a03dc01100f50ce600891aa81a30044068432b80225012194c01122b90c9e00891f6864300449674311802260b2180c0112fe50b96008978e85b30044af942d580225952168c01121790b2e008956e858b0044ad042c1802230c215fc01128810a960089090853b0044a22429780223d72147c01128bd09f600893a084eb004455e42738022361a138c01106d10956008836a84a30044439424b80222d5a124c01117fd08f60088a82844b004443c421580223072104c011171908160088c2283ff004443a41db802230a20ebc011177506b600885d0830b00445f0417580222f3a0b9c01116e5058e0088b3882bb004460a41578022302a0a8c011186504f61a19288826300445ff8c29102e0abc098864d044504c60088bcf0c1a205c15791290257207c1f641298bd217bc0c2921a824b1ffc388834d16d5044e3e783c90651043e1d281af1d5904265fc8c170bfa57e2082c0ed1665040e0768b3081fb004409540eb80222d5c59c835501d503e668b8819003a54b46648b9b15522da207bcb330e222cc2076c359231103ae0088bff18522e9468a8b388183004498440b58022312c60a40ad8266218a054c01127665fec5c6409faf4e026600897a31775025e0088819003a2f8429c8b1318523f742f4408f802230a460e939f18150216556807f8e2258a203ac011151101a644689fc80cb21a436440599f8a04943e0801880a302ec251849d03b5013e0088a83174a307409b81330509010e3ff8031869a59d2010c01117fe2ce45b98c290696345200fcb5f174e37cc1f6401785e2490c6fa40159b4e1f22008c021020a010c00f8017002a01fc04c80110ff600c415788191a520074032838b011e0f0459596bb195e06c44a889570756003c769805110be32cc0428bad3012242a010c099011e019419c801500fe0e2c027892d08f624e40828043003e005c00887fb00620abc40c8d29003a0f04010822720e2280470b85391fc20c9407e8b33041e1a442c68e5b00a217f496c8a790fe62492027c7fb00620abc00a810500ca01fc1c58819003a289c664807480630264047801500fe0f0400b80430022614c0328099011e041419c801500fe0e2c1e080170062013c3268657165632bc64e80a8809f005c0188099003e0054027403180ca00c404c808f0672005403f838b125a268c0ec83c11272007c8388307015a4a1c23d81050042089c00b80111402044c69e8a331476225c1cf80690a8a27ec29d86d3203500c60188099011e005c0088172806300c400b88430042004413e815d1fc500c604c801f002a00c400b804f8022395a018c099011e04140328339002a01fc1c583c10042089c00b801f20e200445008d3d04aa28d45198a3b1a3a03fc07e8e871286003c44b803106f601440e180691026007429c80590b1a013c003914680b3236c02c40699a7a28ec44b8339071600c451a88db04aa03f407f83c101da401c298805880cb0264047801f251a0264047801f002e005403f83c1020a01a43ae806480d3007c00b8b65002a02648388105103239aa010c021012d016634882148043010c04c8819003a203c0a840178042005c02c80b5013203dc0944021813e010c6e040178132007c07c802110be3b840108059016a0074021801f002e2dc458180ea802f004400f8015013241c403f8059018202d400e808f013e005c08280691f65008600a807f00b202d404c808f0ade007c082801100a26144010952d307a53dc5b18a27145a0ce4a8b8939112e431c08140f980b2027c02181088183016404f8043003e004405a813c815304ec7754059813e15bc04c808f0086004405480592bd2005403f8099011e02a404f856f00b2004400f81dc81530264047801500fe0f04087409f818239840548099013e206400e804310be0542060c0a9013e206400e85c30182))) (q (q (ReplayFast.packedGroup 6 0x92c390815c81c308543b1876501ca055c02682490ea60384075815d028208c639081559a5a092a0a0cdad03ad04b605483550996092a075c1b1047a05cc162834b1d5a4d0496586590cae0f3c06a8ae2809b03940ab82150ea6058c07582af0282092c0aa812d04620134070cdad04e9013612481b1047a03841e383cd079e0f441f688150806076c3ab876508b201344e68d17105a267c1d283d4809b06c422c86ab0d4a3f9c16b8653133e22640268a27119a235c75c4459946628e468b8ed3133e1a92070c2fd0a8a0d5412481b1047a11641f688150806076c3ab876526820e9443d886300c6230430e898d146a28e446b8ed301c201341854459849206c411e8623147228ec76988971cea1162118c1630282092c07582af01ca092410a823d099208c41f683c708b218944a7445986aa06c474693ad22f210041c786428463092440a804103b504b607281570282092c07582af0492058c0d887f5042a08f40b981dd05da0bbc1f6840308b217dc320815d046204b4273c64d018508c61d082ce825b0d543d48f712c6e0c3c51a8a3314760f3c46b892d13d6225c7468407025a035443d88631106244444a8265093e1d32096c12d04620c3222cc2150492058c07582af02aa05040ee83ed0806092c07281570aea0b3c0b98355036208f43ab82c50092375c9a08a27144228b41e888d7199a225c27382d7080e22842d884588aeb07741f6817302c609240d8881503b6375c5158ed30d5609d410b807488071d8c167c81503b505560ba80eb055e1fd410a8155078a08140ed875b0eb219a20aac7cd018205d40b1814104960d5407582af049206c43fb80e5042a08f40ae81552c6e36e41468a35146628e451d89971a2e3b4c44b8e75080a0b3c20185ff0c85100e306899f1d1d055607582af02ba03940ab80c102ea09243fb8215047a1d4c1e383ed102a076c63f815483f30f1c2e641558eca1d8c30681f8828303ac15781630fee03940ab8249042a08f43a981550eca1d8c0a0817501825a64306817303f6057437f842303f3154c4c98cd5132e33344e68a271fce07be4d28db8828303940ab87531a5a03940ab81550806089c0b187f7042a1d4c0b982c505d20bb4177834b04121be40f781f902821a9c03841418ec61d943ab824902c606c411e8149162e222443e892308121ee42bf814112a6031c46d80ef021606141b180750ae9100e1f6866f0229055607281570ea6076c201881507da0454175817303f6369ca8581552796004a201c1db0806197c0b9440382ea03940ed80eb055e09240b181b10fea055c10a81fb002220541f68115078e3baca858a3b0712004c44b8403096a0a1c2fd40eb81d6206c08a40eb811209242e4864f0c9619c434280890fee092410a88250bfa206c07583ed05f20bdc69283c306ea0cec51084a312b617ba338c0e50ce2055a342c80f03b519ce0ab8173001307ec1ae80088ce3206c1f6866f85d6132c0b945c98b9205cc307c2eb0c89172633785c901ca055c0ae84cb01121d4c247c24b0caa16ec2228d4f28a62a946d3848f00de16022e4c0890492058c0d887f701ca055c0ba80c10c1e17e474780c901b227344ea817312c2225cb3c90e70bd2092c1aa8e8d10361722337c24902c60d8c03a880f0cdb02240d881db0bfa3ab41c886448cd320542fd83ec8cbf0bac2e646558e42075a322c81b07d9190e03189f70ee919062c680c1228e09d231fc0111d6d0c4e22383131f9518ee4ad93de8c4f1fdc3269315108d189666686239b720572310c24b0e2a057230fc53320a90f561ea88468c3b124c4bc88488c37098c19d460f8a6617e44a68e8e8bff183cc5e45fb8fee092411e827302fa39942fc85c7146517d608a91d081cb1b8c17280e502f917ce38981d68bdb05cc10494891c61177e0eb85d38e2605722e7d63702b9039637182e501ca173640a83ec81cb09242e682af0b9e173415783c7049208f410a875f0ec203944b089430c9a1ebc3d8873d0e7617442ff886b114204d42f887f7070503964f589610b9a0abc1e382490c9a08543b0875f0eaa1b4411e884f1476225c2e9874d01ca098413185ff033622241b9892302c625dc0d883552e95174e4b089430b9a0abc1e382490c9a08543b086d1047a1d0c2e9919d0bda177c1c182f905ee0a122f6c249055e19341e389430ba625841b685eb0b92473a2e9c7f70bce0e0a072c74d0bd2098c29f80e48ba31ebc3d8873b0bda04d40998ae281471cf405189788b9f28cc71545cd8dc6203c17245cb8e2a092a2e4c3ed05ee013a2e3c9610b8e128c2f445c792c2258c87382f712fd170e06b809c8b8316ec2b3444d889a2f7a2ded7f7222e2d52226cbdd0eae2f8a215c215040a1d540ab43c5842a1d5c102427b97c6076c67e8bd0834705cc5b6842b268505fe1e2813506fe0df41ff840104f6098c3fb82f9034605fc14285f088572db40b983ef1036113440785bd16c60b24bd6442585c207cc3f4842503f208da212c2c304ed0b2621582c9084916f65ba952d02e6022497d85a7944e35947388b20889b203c0b9803116ea03e4508844d0ffd04a64b09399140a0bd414281288b3f1b7c36e8cd512c238cc72083f721ce02bc269414f8a7228440a78763279111b60bd810d08d9166e299925725f5165e17594ca8a1b16fc01d933b0031) (ReplayFast.packedGroup 6 0x62b429381d70642067c42886610cc622344fb8775097a131cb6b855305f20bdc4cc845511d20cea0cfc175146a28cc4cb901b0aaa05cc064801326e5059e02680eb02ea17dc01082150ea6076c22582cf02ce006415083f502ba0abc008832b05b2058c0cf832d036a0b0c15b84e50b0611441f486bf0fd1139635e848f8d761f9a0dac23d036a11442c1858d0b7e075c247817306ba0a02247d07905610fa61508175047a1d4c0da82c32f6906d6a9986d70a661d8c3b281b51ada0b1cb208846858f1d9433086630106225448c8b1705560e946ef80d7035628a451588b313de17943a641b58a66278457386612fd1067e16382b930961afc3f5416780421d4c02680eb08960b3c0ed8215021a059cb83855e82cf05dc2fb823d029206d40b38b17033e0b641f483ed055e25e4a99444b8bee01bc035855f0895119ec6e87e688970224157842b8022107e061832a81d7008431786310c5a03ac172440388de359c713856903fa379a1fac3e70ad903ae16481d72fd603aa1eac86910b90b3e28b852f00e103f6c6e858e807f147c01f404d81fa030c07e804d059d04a64db81d6809b0f54157801107aa01340ba86030a6603f41b6821502ba0abc3b28209047a0b2c31e8849074a28cc58b88df02510f5640d80fc8797463429396e48783264c0ba918d0dee5b9421185270aa616440eb436b869a0572181c41f08cd0c0629986430c0a04cc1808945136a0e0c3a185ee860314cc86989250dbe1d0439f897f128d06f64a28a35037903f607e948902e608241f683c1009a05d410a830105ca076c371800f12a228cc18180890a66003c49b87650dc60e2c10483c1047a4b140ae82d50dae083cb0b85971252036c1b58dd88607076c104823d055e25ec6dc892d04510c060be83ed01fa05cc1c58209009a05d410a87530a66057436b835f125236fc0e986ed0df2055a0aac6d71c9103f610483ed0782045402681750042085411e875302aa0b940ab8339085621bc407817d0ebe1d841578533124a246c4a28a35132606f41c488410bee3d0c07e817505c207dca35831b060239da0dec37d06f604d4099873d04c2218c4288661112905561f6804d02ea08543a981bd02a908c61b3817c837b08241e0815d05aa1b5c72489390a6628d40448db9055d01360de8753060601340ae823103ad06f610a87530042082418180d10532076c3b187650dc608f40b982c529120ba40de82af011221a440d83ed07720f040078937079637640e9815d05aa3ca4125820f084a0794270807111fe052444443cb87da08f4494894106fa0dec099874104c6291c483835e837b082417487650dc608f41e6807715262abc4bd81bd12720574b1b8c7502a60dae0f288fd148d0a66407889d102a0abc0be83ed04e2476414c816f19310c8e78883c886070134010875305ca0ce421580e1902a0fb40be880f055e2274317820904e203842b242718b1a16e40c2854302c5038640a862f10de159c06480e101cb13e400940e187da0e24104817329123cf42f68597089624a429c841b18b633a40c2404d80421d4c2e2804d05ca055c215886f0c5e227440a85270aca159c0b783ed088201e400989f302e60dac125404d80420b241e28f3b03b5008607082af00420f143424021842a057436b80e1055e02240268249101e076c2fe8021030a14e448d8a211a4a1912010c0e1055e0394087880f03b608543b18765009a1d4c010825f8492203c0ed82090112058c14d864482f70c5c18d81fb04e10086044824902ae203c0ed85fd0f9a08f440d83ed1a4a289c5158a2d125a3b4c44b825f044e132c4478f2502e6042cbe3817b0b0a058c010858d03620d2c2be83c3234208d4355425f8492076c2fe83ed1a4a289c46b839102ba092c2478173069236dc0e9915303ae058c010825507ea0c0a087c0e1055e1a1412480e1055e02240ba85f90a6608540ae86d7009a039411e88250ec60c8c0c28363200e0f54bb5866d021e097c5408a468647013407082af08061f340b982150ec61d9412480e1055e02240ba85f90a6601340728157047a0c8c40d83ed1a4a289c51589971da619cc2728163018206c474785550d56192c2e143238eca09240ba85f90a66057436b823d0ea6249c4b1859b12be24dc1d28b17064607ec37f80c108465b5a191c20902ea17e4299823d04962ad4106961506460f2c44a8abb24e913960ba85a3049615bc04485f9063e206c1f68d25144e28ac51688d71da6225c0c0816313ea00dc2728e8e880702240ba821502ba1b5c1d0859a87ab401cb6b40e187aa0fb410a815d01c205d402682490806116629980c28807139c82a43d5842a0134070817507aa0574139861f02f90f561b68011108603840ba824903b6183419542818e42092a119c2ad046503860b180e103b603940ab8843009a092410a8753080605cc40a8da707aa0fb4320822502ba055c09683c7036258dc6dc838f14720a047698e748807100c1f680e1059d100e10a834b049206c41e3838b0b9d0a063e6823d05020a3432143d5802a004c2238d390ad50a061e38157047a1f34096864312ee0a0499140e181ca055c4218249042a1d4c07088270bfa058c0d883d502e604b40ae96370596132c0a0c24b0e4205021eac249036208541a5815d2c6e0f1c16bc0c307d90386070816281d7)) (q (ReplayFast.packedGroup 6 0x84026804501ca049c0ed87630eca057436b81b503de0fb41c88295055e022429c81491a5a1be40b981d305d6585c494830505bb0d2c0b14149804201343a9804501ca049c0ed82150eca1d8c0da81ef07da0a541578185011214e41c8815d0dae092c0a4817305d60d24b0b89291f710526125814902b90a560ae884300223bac519800f02e65c94125872103ae149c34e86c92dca637403581b683df061409381db042a057440d82af00220a540c281d708b608f419381ef02ea14c4495819f11b60b3e73c80c2852b0abc00882c90a4e1a740ba86c90fe2637415e818f036e006403585012dca0f2462a82c523e506d60c2812702ba06d41f6881b055e004414a845b03ae149c34e86c931ba4f5a14ac3ed071206140ed81ef02ea07ce8f980c283df061416480c30cba4a8451c832712ba3e3a0dac12706da0ee40ae8d2d0496052632a8d2d0795049e10a815d0dae203c4378841102a0abc1f6801102fa0f1c093814902ea14cc0da81850cba21448e78a3505d6236c0b982cf2706075a0dac86f02fa08540ae86d71082205440782af0022049c0a481750a660fb41c48163036a07bc3648525002605cc175922c83df21bc40786c127ae637483b41b593664f5c3634149901e0abc437881507da0f1c0ae82c9029216e4056913f19b105260eb81850cba214451a88db0291049e40782af102a0fb41e3817d02ba191c4288a351466236c09382c903ae03740c28149864e39e206ec67501b9049e437817d102a0fb4420836705d605cc0098dfd024d039602280210ea60b94437884101ca00fc28f809310de4f5c36440e582ae05743a9802105ca21bc072880f0f961a742f940e580420b940ab815d0ea621bc38a87130496075c16f946a81bb21bc42085b9039a15940b780ad1ace01e42938294815b07340b785b910de161c0728fee808b00840a48f4310de011428f8753052a1d4c01080450292057410a80ad01ba0abc29685f71e8618bc0ba8011036a19740c2886f05b220540eb85f302ae109414041b58dae09e411e85cd02cf14cc1e38851146625841fb85c6815b08540ae86d701ba0abc0088021029214b431781751e8609e402285f70c8e19d405681570ebe059c51981f910a1059e299823d0b8e17320a4c021008a1d4c0a486b1007d052606e82e5055e011404a8093009a008410a875302ba00440b386bd036a07bc28a9379029207cc26241ef80420854026804501ba0b940ae82af0022059c35e81b503ae1b5c0ed87630eca137c11e8175033e265c46d8e8103de14cc49282cf030a07144db8162838b07147c28d6c859f1974ab541ef81ba0abc2fb842a836b08540ae86d701ba0abc00881db0ec61d941728021008a147c26f85f7009a08f43a982c902ea0cac0cf80c30bee0cac0ba84df012a06d4299892503de315417187eb0a0a4f420f7c1db055e54cc0b982c51bae0bbc17683290c7a28a433183cf13de08cc19d84a30e99059e0ed87630eca0abc28f84df012617dc11e875302ce05d4195819f11b607bc0c282cf03ae030c0da91352dca315416242cf8b221c8473c824b2d120b3a0f7c5f70126147c157816706560b640eb81ef01850b66049819c83df137c239823d03b61d943b18175033e17dc190823d031a058a0cfca27146a07ba0c6c5330dae265c7408925136e154c0e284771ad9059e28a82c9029216e4c56414983ae0614075c5392542197451a88db064e377206ec021008a147c3a9842c808b00843a980450d621abc075851526f2052406e92b10cf505260b3803a81d7008402286af0d62191c2fb875302ea03ac29b8677007614cc0a48f4302cf0b743f841498ea64f84157821503b605740088f71065628ccbf482c30fcd03ae01080450d5e1ac432385f701d60224296819f055d03ae0ae81850ea6028c06ec4670b1d028e10a86d702ea14c43238021047a1d4c407881b0cf6076c1f687c10eca1d8c34e85c703ae26842c88ddc808b028c24580eb02ce028c056802101ba0abc434804d103602240da9387042a0f9c1ea815d0dae1f0400c83ed03b605d40c285310bee08f43a98071029205c458b81630d0e05cc696818d008a10241e082938cfe26fa0dac06f00d6157a06ec0eb02ce028c056818502ea17dc10a81db01ba210c215419f83b644a416b40dd8a6208f432e912901ba0e9458b88df033e28d451988db12c217ac2f4873f12c602ec09c838502c5067e6448ac681bb197489a882d0c762882056c6e302ea061429885f70f9a008410a823d104a203c2968f430c6a2054157827907da19741e3914f02e60e2c1758301033e0fdc3a089b912920dea051c0eb02ea059c0c285310bee008410a823d05ca055c19c880f0a5a1d7c3b082af0cba067c40a83ed078e171c17582f905ee28cc428873d0f621ebc2e889b51372265c4a480dd06fe028c05640dd8a620e3c551887b005e22844608559034a03720cfc925136a17a439d81f9239d059e02680210ea6059c172880f10de067c4d998dd091d067e0ae886f02ae06742f9416781d60134010875302ce067c00c810d1e8621bc40787cb0d3a06d43f686bb136506d6149947f0df9067e010880f055e21bc7a182150ea60b740ae80110dae067c35d87f0833f203c048815d05420abc3198f430a5a17dc437881507da0f1c13c81750a66209437187cd047a) (q (ReplayFast.packedGroup 6 0x18bc0ba85331e8609e42fb8739000208f40c68925128a27b43a3970f094620540cfc3ed078e059c131866301d506367a1878d102a075c7a183ed05d605cc1d9871302ae07f437e8dcf0635060eb07837d172d052667f817c825341ec0a84101841a0572075c3ed042a00043a482610e8e08f40b084a1009e0e3c872833a81cb250c85186070a82177443d888304c60e0a062c6031a8102de00792468157241c896888280a31c6c38b824a809b145480440458b8a4da2003c445273a085c0228f3b000e01d452280c91b5a30f437d87531a42074c2bf804d00a208540ae820502e606141b186d70f32203c1579563146a28cc49688db13d61d1c24c9051061211443fb857280a301340228007148a111437d81d3187a032410b8f3b07de01d43ff8a11141e360c666830905d6203c11f956303965432026c445187a013461d83531065013610b8045000e111461e85651e7608540ae8173030a09244078815055e1194ba68a351aca01440be4045842e30fc0558a4521fa03240229009047e19042228dad2eda25ac2678e972ac60de451a8a331aca345c41480b7009a092402082be816f1ffc1238041049102ae0559368809b0fbc6f2804d166502ae2fb8c3f008a085c2c685c5047e02dc05580c50ffd02ae11f8a11141e02ac68b8ccd089a558ca0b8653039657ea062c3ef009a135a05bc215040a076c1b18f82815708fc5088a0f1a2e333441494172ac50116044821703460de405580b7018a011429c93a6818b085c60880b518262ccc3ff87571422105468b8f632011011605b80ab042e068c40d97b3008a281438b8a1127d21ffa05bc1a30112206c10b81850a72057410a86d7008a495c15f40ab842e068c1bc8089015614e405b821502ba1b5c40d846520020afa05bc1a306a62ccc59a8b3710361b5c3ab846520023b0a055c18506a62caa028c2eb0b1a171426b804d047a0854000820502c6061412483630f3214e477886d7018901361a9877e808b0bac67840018002034201fc8831311008679285871ed6042a000c04d00421d4c02280e5000200fc051817500a221a405585bf086a0f9c02c810d2b8a162a055c8691366426402c851f07cd028e16485b9249a26cc89f8583269a11bc28f86c480a30abc00887530042013402280e5024e000410a81db0eca00fc0b186e302ba08f402880a3125a3a040558d6d08a2160c20f85bf104e185c0eb8a470e4223f41258d2d02e609fc5808dd481570b5c7758a3b112e0e441e381b50156092a058c0810dae13bc2758d6d0e9a0aac0e18391078e084c055c355045a0ffa051ca351dd60b5a028c2af02c6076c3b18765047a01440518a3523fe067a051c53302c61b5c11e89971d02249405189b30b06071400c846b0251028e301823d0b1a16fc0c681d680a3076c15786032a661d8c3b286d7047a0a8402886630cc20b1c0cf8ae7112a35b44cb8b1708a2035c2c1858d25ed01460ed86030a660abc18f823d1ee241541948a3514660e8474089610bd2439c0288183038900fe09381db02ba08543238677007614dc15780111ee228cc00581750a66180c19583e12fd20adc161848c801714dc33a803b0cf219dc16485b9249a159489f8d6729b2087c2bc943d03ea09b2000c7530042013402280e502ba002c00081750592075c01f82af10d219ec3e090d1050100fe0c2815d0592075c323812703b608540088f71146a236c390824b036a0c9c16783ec800300fc00082ae807f151400581850ea60084026804501ca049c0ed815d011221a430180a2800306143a98021009a0114072812703b6002c32382150dc6057411e884300223dc451a8a3311b6345cab58ddf03ae291c29380ab00021ad434e87f1007e328a055c9a70f9a1cda000c18502ba3dc451a88db2ad6075c29386e3063e08f40f980ab08a243842ca80008157089c7b88a3511b655ac9e881d680033dc45198d171bbe2c5c4648a3511b655ac29890550af6000405b83d10201002e10a87530042013402280e5024e057418f814910d20abc00880eb049600340058174801b0b2432a400b8496057432a81db055e092c0f983ed030a1d8c3b286e302ba1b5c11e875308e6149c006845108c2118c248819f084610ec4cb82d1016236e45198d171bbe291c460800b11060bbc05593a902e5002e298800b05da030c301910081630abc0ed823d079e0f4444a80b1162d003611e815d03b61d943b18185055e0b7c29886d71ada082c103822f033e0b4400083d1001a0a52117c2af047a076c3b2876305be35b410385310cca08bc82a80b7052a000216fc9e51d0228dc6e3819e852b0abc1e883cf0a62076c36b823d01622c5c45c889510fa0e846e386651256127c5198eb70a9a239a058c2af07da076c30b83a5226a030a006c5310ec61d9400680b7016208bc0cf8895132e259458b84330c2e1562117cdc70cca46ba000c7630eca36e451a8a331476265c7408d17112e35b46ef822d045e081c58b92db07fe22e441380b1000215620f9c18502ba1b5c11e8391078e3bac51a8a3314763a0468b88970e42075c164817505a2377c17c82f7162e21f42308d6d045a08bc1ff40eb855e076c3a980eb059205d40f981b507d907ce0c28c5503df0b140f940eb83b606d41f681d7030a03ac06141b59dd628cc0078d2d02e505260c282150ea6) (ReplayFast.packedGroup 6 0xec41c4800300da013c408886f02fa1e2c29284f90b1a16e43ff8a0f1436225c07e8ccd01e20f1c5cb865d2a4103f61ff8401059a06843f686c90a0e03f20cbcb2b164a3f3459e40f587a20f3c1e388a1172e25f453280f50825031e61383c717450256595924b16790246613924b17bd013e00a80130c6e047c71d403f964a619c5cb40159022203c0278091012a00540e7853b1e8a00fc2dd856908720c6c10f81f1021632a42c280c708d6065c2bb41cf8122013c2e0803e81d74a84423864d17ad025631785c50acd024600180eb009e0054074803f097201c40f381cf0a76013c075801501d200fc25c8071000607e431c8815106e40940fb82e1046e3ed43f48fc70b76022c13b8469012a02449be85770b1107e6027801502a1073e02780eb002a03a401f84b900e2000c0f381ce83e708eca928bfa839f03a4075804f007e353c25c80710b7611e40f8801504fa05446bf82e1046e073c134824f091212143f590730b0503ae01f8edf009e3cec0a8403f81d6013c00a803e83cf59ac8124015802a36bc112403f81d6205403a804f000601b4617817d0ffe1f3403a8473141e286466688851af63b4ca3981b91806303c59e8be51752306410581b10a7238949fe86b3195a1aa48cc80f508c200fc28c41b9aa42543c0ca414983e6079a088c149047d03ae027862f0b8a11e479d81b901d6044493f41b98c5e013c2e290271dba000c40a817d2872081c51a89392d7207e429c865d0e4606e210fc31b03e20c6c0fb8356841719243268be4809f20444078003009e087c1058275000601b411787fe84771934a90422f82fa20541058a0f199a54845078ccd0c9a2e6cad88eea845b134427a421f977e1ca460797250e6a2d6a106d4c90e52548a105c04f000603ac71d84cb0b79081e1038bdd17be4d445cb42078cba492c73294c325062e8a100c4cf0965013e0019491009e0c9c40a90f302fa000c03687ff141e333462d988124965a4458241f9876e2e8a0f9c65d2ae1079e5ee8b7f17be0f34704419599fe492c5eb404f809e3b7c0f98e3a809f000c036804f102a05f413a87ff141e333407080f1872a303a070d0f319fe56c4c40404f802a08943c284a702f5000e40880e100063d141d98da702ae59ac3104003809e038400180f107660ed403c80e1009e000c078818b023f004c1d8878f088e322c2b540f1840a03c40ab8e3b0b8a11e4393824b022307b4a854101887a01c2078c2052e4a3cec125873303ad000e0b1804f00020854070806d101e21bc40a817d055e0fb41e380eb0712004c1d983b51076149427c836f062616342dc81d7067206149258111068a28cc51d845708a627ac44b800307fe1d241668eda81d721bc44e80150f1a35fc3c580e909020c6cabe8200809f03440808daf067211cc40782af0f9a09240b181b1047a01b440a83ed02fa09cc1e3804f030a01d46d08539146a28e451d8ef111b63b4c44b91991e7e1aa44bb81e70809013e15783ed078e0854000823d0b76057400895210ace11e481396372b8e28cc51c80c9037609e41c784a3128627ac142804f01d60be42a080f1115504060c580e109960daa070c811032a040416081010672082408f862f10de20540be83ed04e24d840c98d7f0a4e038208fc2090492047c0fc8249042a08241e681010672000411e806d02c606c440a817d04e604541f68ad5146a28cc51c8a3b127227ac7698897064a4ae420080ef071a0e3c2c281610b1a25e414441f98492085410483cd02020ce4000823d00da191c4258a35146628ec49c896113d6225c40a817d022a0fb4637816303624ae44bb8405071a0e3c7c08abb0e96070c1b9819a823f061467581628203203c1578811042a04041028209079a382451d8897023e3cec1d541f3839a03a4690936c823f210c0368249102a08941f68015071225dc0b14101841201b44078785055e0a6440a8249022a05f46fe8c6f0202092a036c0a900da573c265811b86b203da088c3c719d901b6054833702c60d5412581f900da004c03880e9062d01b619b80a902c60d5412581f91e8a01b4103820c80db01b419b80a902c60d5412581f91e8a082c0f980ef02220c54408820d00f2046c40a8841101e0cbc198822507e2087411d85231d3d046e0368d7f02a1044608d81110882083208dc0a904163c340a8411187620fb403683370152058c1aa824b0416055c0f9815d0d9e07e47a2811b023e203c157820d078e12e40c2807904920d8c6d08a35146628e446d89eb1da61aa428584dd093206140ae81630222022c408817d081208540008cad00061d2a106c0a90316082e0b18355049659e40fd972501d23f2400941f383e6092c1aa816283e70cdc054818b101e0abc0fc8f45040e03a403c80710972061403a81f302f9081e18b856b0882004a088c21b022107e61d9966a83e707e4676418b8bbe055a0c3c18b030d072e32788a0838b024c733409b8e72000411e874701361d220dac2090bea0fb20cfc18d10de0264a0186472bb5059e1e3885102ce28cc12e89eb2e1d06360ae8f430c5e05d429685f710de1b5c3d4818d0a4e067c40a8279047a0fb408a81670c8e19740c285bf136662b20cfcf430f521b5c296862f02ea14cc13c85f70e720004492894513da5c3c40a873900021d1c251823d033d06363d486d70a5a))))) (q (q (q (ReplayFast.packedGroup 6 0xe2c8098c9d1d0a28d4b1b8133026a04dc10780ab11e5064e5088a0f1b063334c4086f92b9a425c8c1418b818e00f40b7c7851bfa19f43c8403d807a0d0c827881521e601d4001817d025213a43ff85330b1a498c7a94129a1e628445078ccd294a620429996532b9901d640880c70252052440a800300ea2f4c5f28b911842306436b816e829352246fe8ab480eb031c094881521e61e1443780750a4e1a743f8879731ba0b3415e9881003228d451d85071aca225c3ff858d15be378203ac0c702522054879800301421ffc5088a0f1b06250c66694a510966204ae6818b00ea05248c1418b98b6333440a8dfd305e05f2094c1292ea105bea4d8ba88253205487980030252212451a8d6509d202a495b97df01e104a640a817d2d1a0a5c388812882930e2c23a4129970e2f6c5cf83430cba4a22063c00302a2031c1578205025220440ae816f02e617341e382eb029105be2658050829308547048231146504a640880c702ba0b2c10282af000608547048a330462205408a40c791a2052440a81510006132c40880c7272204a438b80c68253544c23f8128818f309c5e680c702de2dc20c1cbc9301a2db20a4c811029105bea5d88491466306c5d18c130dae05e4299901a82932054879800301525bec094d4bb109228d46b287ff023f0fcc2d698150961044636b901a81ff05e4508884b1dd6360c4a1847481fb0a5c3ff40f197b6556cc13884881bf14dc2c140dd83663a32068c4051ce6100200ac175030a14c414b80148167350c95b40afb04e3baa056c3431e51025634a8aca8123199c07f906480d313547cc805580d21eda019c605215900566f681628007203c4088015055e000c0b98001042a20541f682eb078e05740088eeb0dae404cae38a35124a179c0be40078066001c4674033800e59f200ac80f006601543c28dad102a05f4a488003002a00c404a8a0f0121025600a8ccd102207ca048c2750ffd01b617682b280ab000c019823f00aa204440a800707de0e4cbf1951880ab000c00a803100661b8c2a2823f102a44f41e3805505d60e2c4b9806d022228d45198a3b125a35944a188971bee0c1c97a80ed28ce0dec1cf81bf03ca02bc47f88c501bd01b65fe872f17610156001801500622d845b485af19c60442019c80f0065013e09a9762806708ac40a8015000600cc0b983ed04920f1c0be864d109628ec44b91a902c500ce0018015102a05f494280310a8a313c0198a35146628ec4968d651286225c65d80ed1ea60bac1e3838b1bee519cb08830706f606fc09b82a30ed222f4488887d21464722019c015102a05f4019884b1cca3bfca6440338c9a313a011d8c91469005640780150c5e00cc437804f039a16e44d9806d00464d343c280dd0d8d008e0c580030c5e013c2dc8565006600544d981cd10de0d1c9a680550046106c6f386cd098a02b4035889d04061f942cc821d049d013e019881510220054317800300da0c9c027878502fa049c018807516ee2f945d48c2118321ffc29c86d72fa501d63ff8a0f199a548432e8b9717b65a44775406d90de18bc2e2806c809f000c40a8811009e0abc0b9818507da0ce417583c7266e05f2027c327000600c40be80f100061ffc5078ccd1422250c40a8811009e01d4106884a80eb19745cb90d907160f1cb0b85e30305013e5b2865d18c100ce01981cd0c5e16e42b2801513664d340a88f3b227e08b40e486c50cea11bca6c883501a23c942de4033806617149b4815080670a7440a817d009e000c1938043141e333403a9481108a00ca03ad2a110920f1c5cb40338122492c9d24015901e18bc00a85c5006621bc036c52703261b340b4856680670054001862f0066082416582af02c608140b9806d030a204483d88152b6a5b847d8406d82e60ba40b187c5127228d47048811042900ce00a862f0252204400a85c502fa4da40198a0f199a0524a1c403390165e4a00ac06d1022205403a8327006600540be407590de18bc00181cd0b7201d43c2884102de064c65b851f1de501d62dc862f0aca21bc1a3841b1ca900ce19390f3000641c4a4487ff1422283c6c18ccd18b6540cb9a884b1aaa05f492580950cc62d945bf8bdd172e0cf4b118e9b21460e2c44c80f30066220a036c0032f3a0b2c157806d102205cc0b18243041101b6001817307161732027c7e1177d005610482af02c60fb42a181848027300c1e38b9a8007203c0be804f002a004c05984b900ea18dc08f83b10712000c03687ff1422283c07e89611022333425c81b9181e2ea45f28c21047e300c3688539189a082c48d849906ea17c207ad50d2a4102ce00a80f5102201b4027827500061ffc5078ccd076207cc5df8003002a004c31b811f016503d600a83b1002603d403680030c6e047c02782750ffe15bc25a8389032a083407841959422283c50c8a1b128633346bd889728e60ffc200819527c62cf20cac84b1092355452082a9116e06c40d783fd164903d60278275002a004c31b84b507620e24001806d035a10f40dd817d0ffe073c39c8a0f110a3334508896104ea03f40cb819501d60f1c07a84f11f222e5a0e7ca0f110a33340dd827501fa065c0dc819597522efc5f28c03078619249fe8e2522ce115c26c40fd941e286c6668897032e06549f18400809f00541da83b300f200540098637023e) (ReplayFast.packedGroup 6 0x1b3c0ba80e1000605cc0ed82c503360c1c96589290a8e246a0cdc54f0a925642070c00301b6062c0ba817302ae076c11e82ef01c210a421785510dd61bbc162882b1b562a82070c18b02e60bac1f687f701c2000c0ba817303b6058c06c82c51056289c4cb818d0ab10386175819681b7062c0ab817502e6036c0ae86cf01c2000c30780890a66076c81792f681b7062c0b982dd01b6062c00182af02ea05cc0ed823d058a038454792c1078e065e095800081b7000c0c5815702ea05cc0ed80db074e078490b8a27125a038418640db8006062c0b982ef05da1fdc0ab817503b608f406d802f058a47ec0b140db85da1fdc02f8cd70c2e036c0cb819a833f0ea430b80db2595065e1d48617032e15520cdcda91335065e4ce89971266289c18686f11061062e0c597dc832b068c175881b1739064e2d68b328317062cb129285031630140018c0d16625f3406c8a1119aa003c97b80c31739063630180c283174a140be8711166616b406c92f91422335400792f701862e7a0bec00329c505be3ff8a0f110a333472684cc81e7000c60680a518a5027629f854110fe228c142809d033502fe1788533026e03cc06780be82cf2264450888310d61804895413d96c614c45b241118a663e8a081c65d1759038606c8162818f42843148962813b192c0e5403d97f62e0c5fc8dc51735000e4078002803717e432685331422283c50c837119aa2584666892f1da6006c2a985e9191247fc20689868007204404e803d000605f40ba8249055e19340ae80110222173200dc60b0035027601e8003018203840be809d007a000c40a80c717a630846018103024f39c459e41038bf214cc5088cd50aaa032460c8a05020e59e457640c7902a05f4063809d0f9a00f4001810302ce04f43ff86e3082e17e4326812682cf000c01e817d102a040c0b38e71165d059e01e881502fa04f65078ccd03e5040e5e28b95020638aa092c5f90c9a33fc2878d3f11c204944e68a110d4a0fe43ff41258a66335409240e1807a000c060817d018e027401e8003102a03845e98c2118062e445d48533318e0bc42958a1081c343cc37187cd027a038451a8a33147235944b08ed30ffe1124299810f0c9a17e40b3853319fe17e473f413d978a2df45ca864d0279043e5c18bf90686338c68f4103946a35940768b28813b00f400180c1007a040c124800302ea05f41578157018e043c3e685f90a66193410a823d02ba00447b990550e26189c51a8a3314720d0405d899713d63b4c7fd8553028e5c3c0c086a3085202740e3825b0675040e0819750824f14cc0938a35146628e44cb89611da6154c0b3c5e90d461034250847d097d049e2fc8533108e212c69f8e650f5e0fe420886a511c2273c4e68997024b25842aa822121cd040e00197dd0326040c5078ccd102a5482082cd1f1709040e09280c70f9a000cbee8127020a040c5078ccd1dd620545ce4105824a000cbee80c70f9a049c08283c7102a3bfa082c8490e2228d46b28104824f1964b4688452f561ea43d88979270224748718a1b112e1cacaab80d0824b00f462740438976294a01ec81100860abc10a80c7031a000c0ba803d10de20541f6815d002205f408886470cba0614aed81d70e26055c3c28126822314cc10a86d7078e000411e8167239e214430282f705f228cc4f5809a8087204402140f7aa262e7c5b6898b10920aa4b0840438006010c5e9817d0a6620545d48c2101ee041c5bb838b18321b5c48d892929d903de063816f2ea2010e063886f01ee1e140be8815000604940ca85330086164c2d485ad032e062c59283c71dd628cc51d8897033e0444293869d0fe2637415e801900760b62088cb61022210720cfcb6d176a584429382cd0fe1062e0c5960f17b65c545ee4043833e010c5078a1b199a225ca908647035a0f1c77587972306592c3f441ad973e1c745c985270d3a16fcc6e98ac833f062c51a8d6500850656063816f01ed049606380f7102a1e144378003172a2f2493483c72b9628ec44b871f168e37f45b19611059a1c74a358baa81ef20540be8003032a5f7494281250b5a03da092c533209e0494508901b1ea5065640a817d007a031c43780032fba065481297a506ba149c2df89b31cb2029c36693cf10724f820cac18b146a35940c9ce7101ed062ea90865d17ba2e5ca628bda82ab2f64b4692a0824b1ffc092847e82932e545b19269078e05e4ae5403d902200f4104800302ea0abc11e80c7000208540c58785102a05241f6811502fa14cc0ae80110dae05540da835f124a092c331892913da34b40b090b702e5062e01e82150412000c0ba82af018e0ce40ae881507da04540c5818502fa0d9c519819e83170fb410485312d2e058a01ec811007901d66668c5b009e4164c40404f999a316c69f83dd131500f603a856f018e000c40a90f302fa00f45e98b9118422ea460c83430a660bc40aa86d712361fe45ad9705002e24a44a4820f2e9e1b8c6fe8b77071637dc0278dd50b2e0dec63c825d0ac2232a01ec0c702fa20548798003007a062c5be8b89170e14cc36b8db9146a2494838871f1bfa2d020c5c0c7007a05243c2817d102a43cc43786950006062c8388193032a14cc97281971d0a620451a892d124a1c0c37c97ef173d065e3cb869d028506565318bcb172a2f245b19269294a)) (q (ReplayFast.packedGroup 6 0x12a40cb881f01861934ad182750045059687991f5008502de04781ff032e027413a80b718062ea40208df2816f023c0ff819704ea1ffc5088d17013a076425481df088e10fc05b8f250a52042c17080710afe05920efc2750ffe284468b86f7016f1d4c05b41d994b62e6c8fa81591be62e842fe8222832f11142dd907b0736355c1f2915300e2157412296e682b71c740e44119801e28443ff84a90b5e2efc5da800b80162dea04ec2eb072e003c50887ff0b1a09d48ba9147019217dc965408f804e076c162808f102e091c10a81730c1e0274434808902ae08f406d815d0e2a092c38981d70a4e171478f867b0d864c2c2fb827905c21fbc3cb811902c504ae43485b90cee340478d84f71de504664189067144e28a406680d5125a27bc182833f1929023e04e80db004e055c0ae871303ae1714157817303b60464162812b00020854008808f18a6324c5138a21145a27744968ccd112e056c22788471b7213ac11982ed101904ae0b982af025604663e681db047a0e5c175800f078e2544519884b25b62124557844f09e60aa40ef81e10d0503be331884a813b009c12481db023202242fe8157102e0ce46208a27145228844f7895b011209240ed85fd102e00040b9860f20b624b440b8001011208540ae81470a8209240ed823d10360fb40b18ca101de07840ec809d0f5a026a08cc0270582009c157815701b61f340ed82c5049205cc11e854502ba1c5408c8a35146628ec4968d17112e485cb018f9f10560a9444586ed123e230c182830d0f720bbc8df41198492124c0ae890d0e261b3c0ed82c502e61514155819718a6289c4ee82b3042a00447b98db919264e7c1e7811911421bcc48981e103b20992159c17304920aac0954197832e0aae0ed800f078e25448d38162854b485cb018f9f10d502de7bc80c28017003c49b80b70e0e2c72001c00300150a8e001858084f7000c13d429d80060de2098c00302610a66001979e8213000c084429580065352144c0030985025e0018096811f000c047401f8006007a140c00306c909f6001834e84ef000cad6427380064e22138c0032fa109b6001989084d3000cba2426180060caa12dc0032599094600198c4849f000c271424780060b92121c0032c3908ee001845c846f000caa942318006505a117c003207908b600195148457000c15f422980060a92112c003298d08860018a86843f000c128420d8006307a0ffc00303fd081e0018b8e83b7000c0ed420380062dd20fcc003167507c60018bd083cf000c61241cf8006305a0e6c0031801072e0018c2c8393000c5de41bf80062f8a0ddc003077106d600183bc832b000c3ca417d80062d620aac003174d03ce3b8862a81df0e5c175861301aa4b2a013c1510006009c6028b6b181a036c0798089102e065482780a52892314c5118a271272249429c97a717b2103c4348cf90a4e206c68080ef173a37d45c240f38006009c5b58c0d181e05f40da968d014a03cc9058a21173a33340aa80c2836b009c0be81b5142206ca0dac0030e72009c0be8bd9036a1a546068c0f0f9a30145b58a7301b6151402e81b389821ffa02ecd171bae314c264800f12c2360c5078a1b1aca33344428897137a371c7a58e53114222544be8983131e23bc3b9805d1d1a0a2c30c81b31dee1684209417d8006009c6069449036a1a546078c0516d629cc2b7817d2d1a413c60380a501e628a45108a2d13de333444b87471ca63dc422784eb113222dc25185e100da246a0bec0db0ade009c0da8695181e30145b5854502fa25445088a330ffe394c9ca822300ce26ac2db881f000630345398b9d29920bac0dcca8f02424f920bec003004e2dac0be8c0c836b000c0138c0d16d62fdc0dc85fd1bae345c0da41b9804e2dac0da8d17044603ca0daca11081e1ffa0bec00f103e2e72013c0270e222fe45b6817d0006305c68b800f1bae01045cf417d94220cd2013c0db004e068c388817c83230f9c28f8d0082fb05440018c17102e21a405283a1204a288c2c697a50a4e3c7c33d930b0d960b846bb8019032233e405a402782a21c440be80db16da30640da895114221ffcbd2858d0a4e009c28a80b50a6e1b140d093e50186544a013c17d183206d4508872912a22db41d08a33089e1ffc3e69025044e036c0138739103e03da013c58d07421a542a280a51822009c62941b596da0e8468b800f1c162e7c40f8c10835b0bac66041798006283cb0b882e8297197476340438ffe010c6b289bc827733341e68ce1109235540c48571114901860018a87174e531c175838b02f23bac7328d55027658442278401055213cc48e82db00ba018497a914b07f9017e1e68228804f009c51389dd125a056a013cc531442333469f83a1144e24b423d8a2d112e256c51489ef0da206bc477891d02961ee402f849d036632543a581210f621ebc50a802705b608cc96d4055910a333429c865d254232047268c8900a9061e4428ccd0b3a14e40d681872495056e13c81e114ea4de490e80c902b61bca0a5c91d1356218c3dc86090356052c2db85390cba17aa0d7cd3f158e25e47ed41ad999a06b44bc92a0835b2214666859d0a72492c9508e4d219e0ad402a40c78a66031a0c5c1750c1a375c51389971cbe058a06dc0db03160b740b940e18006076c62286f281b7036c0c5815702ba) (q (ReplayFast.packedGroup 6 0x1f34164819b03ba2ddc1018b5f2a5a04f20eec19b0026023c16480430d2a062c14b80ff034f06fc11280b303e1062e0e58ba917a62f94007982080c3023c030818d2a5a25440c583c725b61ddc3dd8d1a833f2c945cb95cd199d066e009808f0592149c02185bf03362ddc1018b5f16c654b430183c72252067c9a0419b811e004c2df82c90086066c04782c9003e0bac0d3952d001e060c50887ff0372180c2cd87012a6506e6007895105d6298c59483c70371007e0aa8b95164a180c2d6801e834f0bac1648527039e08940f8838b0a66069cb088401059a0684362864720aa08343bb87bb0919069e4a9894f124a33343808eea833f191c199413d878e2d941018a5316c6422c2c992b7144628445078a1b0d02335468b8897027a4c44569413d910a333410181c116ca294c5b1813d21165b7494a8e4d099a22b4818418b8316003c4a88a1114661ffcc0883c72c22100477587b11aaa0b3452a87970d5a4fd20c5ca5b172a2e5c0c58ba08087030c021418ba116164c95b8a231422283c6b287651a2e5b744d289bc80bb062c31e404980ba2842021c0430092066e14781ca8093010c0098695009205cc0ae817507da05be0ed800f146625441cb82eb047a067c4e083c71dd6113c2008d550f6a0a0a07fc7ff1436225c5078ccd1422345c66a952d144601845298b6316da2d7c5b2813d252a394c1e3816e80c3003c0c640498092010c00987cd00c2080c0f881bf02aa089495b838b01fd0186a96806114a62d8c5b68b5f16ca04f41e38593256e1a045118a0f1436333444b94bf02df4c440b740618d2a06340078060831b54b4a0e8b9f14b62e5c5ca908b0b264adc00f892b144628445078a1b1aca185c4d8828b050e360c66688970ffa09fc2418e530505018650880fc80931f34030804922fe1f34021806100920596b33800f14220592030c20300c2089c1144049802616fc29385372a5a01245b68b5f078e088c8208b6f2a66062eb1b81698bee0cca0a4c3c7141e121c66694bf15950126a9680130ade010c34a8223031a05249b7800f031625445198c1116a2544c0248168831b088c00985bf0a4e14dc04780df08d611a48da97eb095e14bc1e4818f0d89062e38f8b4725f22c7a0b4c44f1595059619087fe82932844007936e824b003c672404380860abc06181db011e05cc11e83ed05d60f1c0078aaf1466074c77588930021010e009808f059252440618042818f1c7c38e8b448087004c04782c9008605240928a11141e286c68b8943199a225c0638a5304062d7c5b28b612a5a54bc4158f4b078e16746b084c90d020ff41ff40c7818e02da0a4c08f05921f341138223064e1ffc5078ccd02924104ae44149818e0182021c0130a2a023c16485b9249a14dc06480a321e605240ac8f25210608a4a96907100860c1c4948c5b2b1a1cd42da8b1e82b3355c0b49352829314542dc913f0a6e4934a778584824b1ffc45d84190b3a319a08cc32701eb1ffc063ca11001e599a011cb1710c6181c41440138046004c0ee80c703b60abc12483ed02620592063c023018e072c601825116ee094c6f940c78026413401180131fee03d42d2811880371c7c58f40138046004c0ed817303160922009c023011e1b8c0098c1917a6072c6018a8b04a22ddc12991b121c643ac5d48a1119aa345c50f825b105a0a3417f801b1842291c0638f3280371f3439c8ad3098e11642a9401380461f34009801b018207345e28b69031a37ca00dc7cd011e008c00986e30182006c08c81cf0ffe283c666836d024a030a08cc7ff14323b4c5078ccd1422345c66a808f0dc61f343068c471a1a0dc44168fe7051a04645b68ddf1ca62aac44a8ad3117a131c73a85530ab606c4b0c41199422345c977401b8ffe286c44b8a0f199a28446c18d1716c607c45318bc90502314c7cf890d0742056472984930c22225456988bd0ffa0a2c0d88efa8027089c00d8bf916d22f140e68a6f00262e6cb068a8f001e2abc069895114224bcc3f9819b0ffd006e113801b02921ffc5088a0f1a2e333408c81f3034e07820a4c5a5093607c401c81488037089c39c80c10ffe284468b811903c2006c0d3c1a700c107860f8800f1729065e66a8603244e1b9a011c023032e05ca0efc1db0186207c32685fd0c7d065e12482af05560fb412482af03b6207c0b2c0010022215406140238046427401181dd26de077c54c87ff141e41346668a99103e065c0b28a7716da056460841df8046413401181dd26de023c0ef87ff0b66468a0efca0f199a207c10b81df039e08347b980c283bf030c5078ccd1422345c32685fd108e56548208a7b0fc6050c2d7837083b31cd45a841658e3e2d4cba68b4881eb073c020c71f02f9008e0118a990ffe284468b804116ee2da45b2811905ce3eaa020c02315321ffc5088d1701ea072c601800f1bae01045d440f580462a643ff8a0f110a333411387cd02ca03d40e681cf04ee06fc0cb89d7103e018207ac16500462a643ff8a0f199a284468b800f01ea12a40208dd681eb54b45cd823901e905960118a990ffe283c6668a11011e11144768165032f073c1188f710419059668b8d5d18a5008e0ff808f032e008c8bf411996d2080c5af952d073254ba011c08f03fe065c01180b782b6073a011c08f03fe065ca48808f03fe065c05b811902ca) (ReplayFast.packedGroup 6 0xc0218013011e1b8c23982c90222006c5bb820316da2d8c5b286030cba422c05985931a6633f41e783d101fd006e164801b03962f940108bd280370b24088801b0442073c0df823b03e21974059892b04f600b41e783d108c21c2444c806d2539006e164801b17b62f24010c593008d006e164801b0c060a5c6f9401b85921a5437187cd1782298c14b8b290ffe333c3d480488007010c009808f000630645bb831d0036072a001c07722fe000c03b80430042073c5e49589008f180c6f94021800601dc021815b0f9a028a001c07722fe004c00185b91366023c0108a77039e556c5c382e915262abc06481d300c2159a010c077018e004c00185b9136601dc33c809302b6023c1d08021008e16d46f98a230bee1d4c89f85671e4a5714a77858880ef010c009808f059201dc0128b6c80ef004c04782c90006010c03b820303e214cc11085bf02ee26cc0fc820725f216b473d82e91422283c302929712c6428466a8ccd073a1b6c8ff8e5302cd01de009808f0592000c02187cd00ee2d8c299860314a616fc37189b316422d7473885ad09da28445078cd51a2e33342a9882d1052347c05ec4c707462b4a03bc013011e000c03b8042814f04341f1832e80ef16fc16489b300ee180c2998e7b149613fc591407787422ca45318b7d00ee0f3438386a08007000c60c831d03962ddc0218013011e006e1648bd30c0614cc73d8b3c8007006c8bf801b000637a4001801b018d000e00d80430026023c0538a77039e2ed40128b33000616d4aad87ff1aca25ea053c01b0086004c0ad87cd014e028e19087ff142228646bd947301463d62053c08f0b72000c38e804794be2dec1e683a1008e01dc2fb87070c79008638e8b268007000c31686312fd5006e0218013011e0b2400d8b630a662db41018a530016207c5b78b2109da39c45088a0f1a2e33349a38e5300ce2c5a00dc0130b7e023c16485270016010c012802104aa014c24a846b08d2006405382290026023c16480bd0c0614cc73d801a817b298c0cc40a79bf63832012c1cf17922ccc30185ad1be5008640f8227059211cc371802103e207e41068e710a6616b406c86d71422285c5078e7b123633544f28ccd0c020bb417782e90aae394c8ff8d3f09a63c1c2058d6c8043207c11385bf0042180c2998e7b166a292c1d08c6d0f5213fc5138a210c7a24b47408ccd079e0f440534021903e0b245948bcb074200845be83cd193a347a010c527059216fc05e87ff07422ca440f8bcb061e298c113836d0f9a0c7c01082a1056224b47409397014e28cc51d8d1712c2225c7ce8dd718a600943038b171576222446f8895124604e433087b90be20484c5840a7a3fe3dc444c86471986160c22895ff1ad900862df8527003200ec053846b0352008421d87dd0402142205eca631422283c50d8d17199a225c7ce8dd718a6394c03385f70c0e1d4c58b886317963a349e081a100761b12055ca771792065c5ed40a399aa02f497b402d8ef24ada005c04300261a543e6802d0016076c11e8173055e05741f682eb001e0e5c49b8951146605bc77583c7155e05d43da83ff24964bcc0338185123a16e416d89b305a9002e009808f001630640e5871d177e0b24147400b8016073c0ad800b0406041c1c58013011e0b2405181f08017041c02180132a5a002c5b697ad078e023c29382c916c6180c97d9533145a1e5c82088970eee346c1ff400b820e00b40bb80430026023c3718125001e163451980ab001626cc08184188017003c4a890f3001629dc5c3897b125a017a055c00f14660494a968695011e1f3423982c902ca03dc7e680aa81ef003c519895105d654b45e4951301ee180c2cd8eeb0e8a04ba055c00f1466049417594bf23fe22444d785b70c064bec9658a27145600ac05541078086004c09e966681470bac0cd402d8086004c34a808f005a076c11e8173055e05741f682eb001e0e5c4a88a33037605bc1e38e651a7e3bac0ba924b151e2abc9f283ff25e600440c280c903a6054c16684f310c61ddc1a8829f0c0e095c097402d805a02dc016917f005a028c00985f7011e599c0928a7903a60184190400b8e3a002a030c631193100b60218013011e0b240168061034e072a030c0430026023c164802d022211cc05185f70dc601845bb8b6d16be2d945b1865d211602cc2c98d3319fa0f641ed80ff9256118421b4061805a004c04782c9031600b4009808f0592149c34a80ff031a0594030402d8026023c16480a30bee010c0168c1903962ddc5d4810717a60e5c53c859b03a61b5c4498c20805b004c04782c9005a080c0aa81f105d60e2c0cdd29703f100b6009808f0592028c2fb8043005a2d8c2d3952e805b15bc04782c908e61a5409e82eb024a003c1cb8eb514f24b2c5198a27144228ac0e9802d1282224ca90866302ca19840558bc91822544c2cd95330e8a06b2055c00f146652fc055889882cb16b40dc40ab932223341cb82eb18f216dc8ee859b0db602aa09ec08f0592007a051c13d014645fc08c80b68207399438e8102814704f48bf813d292204f405b813d02ca54b40218013011e4934064800320e243cc18392cb125224cc666894115aa17642ea890f0ff22e7c52d84db16f1000e2dc8565088e44fc92680a30cea000c6b384ad0eee1eec3a8826f29b104f6009808f0dc6)))) (q (q (ReplayFast.packedGroup 6 0x5e9403c827921e65d442888051180a2e140108a27144224e46668b1d0e0e6202010ca731a4a4d74304860700420292028c3910e222e1c59982f100a21ffc02a893712a2417408e840080ab0e4468b89431a4a4d741be86e51c7101465088a0f1a2e382c027404b800600942dc936113660d740a897a500f2149c57e81f708be006401a81eb0115010e00180250b724d8428a853702a25e9429386c527ce06da01bc5371366037c0a283c904463c44255830280630e445fc8b3307325bca012c025004f0a640e740259ea60094013871118322fe459995131a29009e607803917ed00961c88223014a0214511401b85fa000a007c6070c12218c4bf80a28007003c01b81a305ba003c0ae8003040a076c16280370346022440d83ed02c6205c1e2821504fa08ac18886d70f32098c51480cd01aa27bc04d400f8006007c01b81a3001e02240128717006e068c00780310112000c5e6801b166d003e001801f006e068c01880271036010c0258b9f001e28443ff9629008a5e62025c717008700dc0d18031004e206c0018ba300c2027201bc003006e076c0b982c5040a0574157879f015600dc0b982dd006e0abc001815d02e6010c34a821f009605d40b783ed00a2061401b82af00861a540ae817302ea05bc1f68003040a1e7c0f781da80a305d400182050f3e076c0b98055144e28844968ccd108e212432383bf0e3201440eb85bf02c626cc13f98ad03a6146c00c93ed0b0611a4aa8810a80ab05d40ed817318da030a025c037000608140ae82c10142010a01bc0032df601dc0598055291200dc02580270dc61c5c53b8bc9170e556c1748acf15262a3449689391aca034c02f8dff0ffe04ec4a7407781660154a4480370096000c6098a7f179a2e2c03b84ff152635942a487fe80ab000cb7d8003003e00c402a800307dd015602a88cf00aa02cc00180b10e2e5f841f940b1844e015405980db0dc6284468b8d8322761c5c53b8bc907424aac6ef818310f62ccc17688fd03ca09fa02ac0b300065c0c00183a101662f3453f8c1301b61b8c18f80430d2a284450b8a0f1436345c6c189eb001e279466688971bbe31b46eb8c531746394c2278615166e015413f8503108e0a2c4808911112a02c456940b3808600c4013800300c102ae10482cb109232740b14043800608fc021824903b60b140b982ab03be0fb203bc0032aba25ea021c003047e02cc54c804300621ffc5078ccd015601dc2528003016d02ae00180aa816f388c32994bb103e5202059c0b700060a74018800301821ffc5088cd51d760fbc06080310ffe284468b8717016502de0018031004e085cbce40b380062ff49778bcc80ef000c03b8bde81572da488c8e2316c901de0188a990ffe284468b913b141e33345eb8a671f3e3fb424980768147244413340a1808a0e1a047c3db01dd01de94988a1238a21aa030c0452f39015640f94ba803714cc00d404b800630ea021c003053900de001801f839e002e38b81e68007002c0b982dd0005002e0188003803e076c1628003102e000410a81a30c1e02240ae86d70016061429c923a8017000c40b801f042a057436b81db058a00040d1860f0112023c01b88690cee206c005806107d6180c05181748017000c04780890346007c40b860f000208540ae86d7006e206c33b8869009601dc005403782c6076c162823d049207542cd92c10bfa06c45158a2d02ea032406a8db726823b4c44b854b080e38040eb8275054e00dc35285130469007e05080030086068c40b808f003e073c02a871d03920b2411d87fe803f028400181a3011202ac14b881b003d02ae02180030346028404782c910360462050c0030346028440d81550716205c1068089039e1b5c05581f10a66165c06c81f8815702840e78043011e0b240ad40a18006010c434881b0cee068c04480a107d6028c00f816d0641028e0018677011e0b242dc8ef30b0502860018869103619dc0d18089009601dc00fc125003d01de2c6832113660672025c003011e0b2409540438006068c40b808900962a643ff80551036010a02ac089037e08340e785390dae05e2025c0030346205c044808f00aa083413681cf051207e436b87ff02f228642998d7b03e2056c2a580930192012a02ac00300aa030403b40938b76152c222907b02e2125c29182a280ef1ffc508881b01f101b636b859b3005019e6ab8fa500e101860ed88311442250451489ef07da082411e815d0dae051c1af83690a8214fc1e9887f00b3098c1c085e70e9501560478003042e068c40d827501e901261648047818e37a2021ca111b06003c65d8b9b17422e5c016c649029d00a602c85b91365008639c8ad28017002c0ed401b8c0639ea005c3ed02e6058c54881748007010c005800303b605cc15782c5103e057411e81db042a000400886d718a628a451089ef199a5c3c0a387471a7e3dc46dc82ad0946175c44c806d13d1004e29088468007010c0098695011e1b8c3e68003003602dc8bf802901421ffc6f98a110c0602ac0108bd2805352443e683a1005229dc5ed8bb508321ffc6f98a23141e182402a8187162d00a62a286950dc61f3419380218ffe283c50c8d65004233346bd80291ca60ac402497d880430e845088a0f1436345c6c18ccd112e3e746eb8c5308f634fc72980670c0e23bc06e88628037) (ReplayFast.packedGroup 6 0x6842009457006e02d2024c52710d2205c0528b9d26ba0e445168a23112e163436581a1080255e42608037833a16fc4d94021814a00843888b9f17f20e448aa8a2280432e741c8840f1445002e01b81cf0042002a021c0030a4e23b425b86f90fd610ec0fa82e30572042c15d4021800600dc0e58021009207c4021822913b608bcc408a351aca39c40fc4049800600dc0e58155039e008402182070452276c11781f9310228d438e89390392549c10b81be8087000c0e784cb008100de021823f008600dc010804914ee2e7c60980a10f4a1ffcbce8045009501260018043006e0084baa83910e2e3eec1f98603096237c2021c003006e00840218c1917520e440518b9105e21c7c5ad89db18421b5c2cd8bd3167a0a6c60182c90639010e3e680370042010c8798049173e2e1c050839105e201445e4860325f6166ca998a211282013c3a28ac880a30bc41c88a7705922ed40288c1100aa16d459940558ffe37c451181c11aca181c0de40518006276c0ec4049808643cc01b8021009201441c88055015a28844a792fb26ba34945318b7d17965294988860905e228cc072959280ab000c1c887cd0e72276c38f8b41168e0bc497d8075144101460018021006e010c0248b7926de276c5d086d7025202c2024c003008643cc01b80210092015402887ff015a1634510935d1a4a1d4c2fb888f275235ba02ac0030eee276c6d68046809300dc01080492cce085c0cf4049800600844ed936e808700dc0108043173e02841c880491792180c0c98df08093000c2658048808700dc010804300aa017438f804d2aca2d1c301953280bb000c010803700aa2e549b786032e4a0e2404a8df080ab000c01b802109964dbc01c871f018e0b245a64051878e28445078a1b00ee345c666889726ba34948ff8db9011e52fc98884c92461010e00187cd006e0084371873913b6010c9b780510e3e2d1c7388b1e80a30f1c1c88a11143601dc68b889725f64d746928a63010d010e00180210eee36b40734037806e08fc01b802100860144127858d2f3a4da40254051800600dc02180210e2e2e8c5c5839105e23eec1f98b371ce211c402f8148808700dc0218b9f04465c72021c0370042000c38f871709962d5201bc003004200dc055804318322a2c5d48bd300a22e44879871f16b6276c61081270dae0bc41c88a11141e1a0468b8943140a316c9ae837b0a6a3f8458b81c3137d01461c88bd31516306434a831f0446308436b805121ea2f9495b8593253a284450b8a0f14460bdc68b89e5110a015458b890113860a4c2308cfd1ca2062433580811a8a1c3438f821280a30e4459e85ad1ce2288c50887531a2e349418e85f70a6e16fc29385830d8a11ac0c783230ded010e01b805d00a22e7c5e48b8700c230440218bdb01e23b5c845859301221ebc3d88077038242ba021c051173e0e4401b8bc900ba43cc05586950ade14dc0218a21129e283cafc840125ca1ffc2fb81a1176a16349984061800601445cf805d170e0bc401b8bc921e602ac34a87cd00421b8c39c89db16a201846668c5b008662046aa806880c32e7c53b8a21129e57e402a935d26b20212028c05d21e600dc0288223015a283c07e405180ba43cc05580370ade14dc111871d015a28844a78a0f0ffe01845198051084210740a18b7b175654cc17895be80a343cc2df852701620e440288d2481632e547388b2480c362046dc87b51e5e0182056cccd18b662046dc87072b9a02b45c440af8e3e16b458f405d806e01745cf951317920e4453b8223166630442d68e711446283c50d8077199a225c58b8849089e25e202ec71f00ba00dc0108223009a2d245a38b432aca02ba02ec0ab006e0084111871d0e3e01741909667028642ac3ff405d8006088c29b85bf0a4e132c5a18b532aca0e441e3805c815700dc0558ba9180609c45e993c721c502ae01b80a10e3e02ac5a38b43169a0e442d2860d1be102ae01080c10ffe284468b86510ea602766968002809b132c001403780420274026949100060274010804d006e0c9c3ff8a0f18b6333402384cb13b643cc58298811b725a44ae68b8900be2cd204ec021013a30645d48c0301462e442388b3c8147000c2658aec813b0084050809d21e6028c10b8445153223b43ff8a0f199a36e4a6940a38006028438e8b931762039c1c88143029902865cf951303d22fe204ec0030042132c04e8a990ffe283c66694b10f52088ca69409d8042085c063409ba6da000a01bc5b90a6e00dc28a913f0ace160c0e2846e812b16b45924021804e0084ba8403185f221f2010c0210062301438b81b3299229cc5ce8a11141e286c03b8d17199a225ca4e935d1b72021e988808589922b4a018c0210e2229dc5cf951317b60e440188bc90b264adc6b08a23141e286c03b80f3199a225c48283fe80630e445ed8a770a8a00c459980b50d2a282c9c58df1144601dc3b8876f115101de1e3868080c3113c04a405f94163174a9340558c2e46ca028c1690801012e0c98bc880872e7c5c383d705e2333462d808707ba35541ef88b68043009c010804b173a2f1c1c880431661012e0108711173e2f241c88b33008716b46f88a230c06088c05240218042409201bc5b90a2a159c01b8564804300840134025800607dc0f6937902010086001804b004a16e47a9804326c2)) (q (ReplayFast.packedGroup 6 0x21a00ec00700321b8c3e6801d2b9e3fdc01885330c0602dc84e80270ffe339c6f88a11141e00ac1d28cd51a2e333401140279fee02bc025401d800e0064018801d064222bc2998603004e02a4bc98ce71422032468b98bb0161009e0268018803b00c400c80ad00a2001c00480a3004e02a403686fb0192108c00e802d0a66339c2ac835b0b5a264c66680cc805b007400c8009014602b40038bd324d201cc67b87531e4a00b200ec01900120144013806d014600740548031015a001c2fb860316522f4c9348ccf178216fc0168f25043200ec0ac402d8032014401386fb0876110c03680952fd5009e004806100be019a00ec0070182006405680512f2628445078cd51a2e3334069801d105a0e24036813f0df5007600380c12f26283c66680d3046e09c4306810e800f0064013801d000e5e7200ec0270032002404e95cf008e085c22282c9209a2a640168a191af651cc019801d0bfa082c5098048806701dc6ab809a804f006400480a100be01dc058804d11a23604023401980ba046c01380192fba144400487ff1422345c01980a5268e030a019c7ff143235eca398a111a2e335400487390186180c373919b25f64d1c01984c70dd60a34569405d804e0064b13871100950066004881b001202dc00c984100ba01bcbc98a0f199a22140388711166630645c3814b018501be26087110169017600c80b7014a046cbd2902502a20024027808f00ba2a643ff8a11141e345c66680c3018e3de46014019816e5e948128151001216ec053807f0a4e024c22f8079004a01bc0478087011609ac0e8821915fa090400c84970ac64f9a03fc07f1422283c68b8ccd00e21c4453b8c1918222fe4ad180bf2c06578c4cf407faf2601fc04640a78b76002402780a7011e017470c801903fe14749f885070fce09640ca4023804602f45e54023835e008c58b95e081ab556c38b955c817b180c97d9347017a466a066cb33166a347c59140c781d6031c06695b0807b16e4049803c81a72f4c03994a4813b014404e84e11aae01dc04340cd8bfa3d02063cb33166a3dcc597401d803a15aa019c5330b5a00ca05fc3cf206102de40f800880e330146078105180d01769bc801e803b007429e808700ba01c2001c12d000502ceb928002816305ec00140ad93b6000a055c2910005028e62a800281431e04001409581c6000a045c08b0005024e9b08002812359e4001408fa9c2000a01ac0350005021ea4c8002810b4ed40014081a642000a00dc01b05f501de074800280eb006c0f1406d8636000a034c317000501861d6800280bf0ebc001405d83fa000a029c1f7000501460fd8002809f0d7400140458a4a1b12018c0c300130024ae780a9009a00c2020c0c10642015414b4031801200c40048711270100fe001868907ce38749e7846d065d00f62dc93cc80630d64598401f8006171423c9361043607b403c82e10499003e00185b913664d840128315036a0b84126821b043a1312005c6090c0e218c018800e80130024005801e804304cc302838f24b1002e00580890012010401e8021007e30e43018045144e35943ff8717032501160018ebf105100f65d18bcd007a2cda01fc00b0082022401f88cf00124652020c0092f3a00840228009003e000c010804f008203043ff8a111a2e19443a98d2d009e0104036404f80121292020c0092f3a002c04485fd004200240168319142100b63ff8217153100860a880098012073c02080210012073c0058817041a1b5c0aa8299009a081c14a82f102b607e4044805510ce06fa010c009039e010400481cd039e002c144802102b607e440b820d02aa0224026820705e200b410b81bf0a7246f2016c1f101da14cc7ec4021804e00260058817011200840169667008e01340048327009e33d4582404f8e3a2c9c5db8b7b175a1b5c29c80fb002d00260058021001200b4023804d2cce21a433b83eb00ba02743a98391144500b60048021001602241648055052e00b401f871f173e2f241dd87fe807f2c7c5a38b43007b180c9e38e70805b002c044800900aa00841648111052e11cc3718817009a00b453b8b9f18222ccc5c38bc917b61ffc301804e805b022414b87ff1422283c68b8c5b005a4ca4b9e402d852e1ffc50889611a2e33540888b7917422e5c5ca86d72732180c6ef8d330aaa4bec6a88829098e017a004c00b01120024b3384a904ea17f49e387fe8013002c40b802d007a0084044821700120184034403d8016022454c87ff1422283c68b803d110a17f4692803e8013022410b80c10ffe284466a8d1700a219443a98008805b000c010802d0996011a016c0210016205c044804d00a601b40498a990ffe284450c8d171af60424a39871f169a2d4c0168b4880db002c04480c100d21ffc38f8a11169a2d0c68b8ffc80d3002c0448bf917924aa408440618e3e2d0c5a98b4107220bc4036402990d20644014405f851a13ea02ec0030b1a0c842c193611aae571202ac67710d200dc0b64051965e17f412140098006022400497ff084601447528b7d08e22f12028c22d23362e52027c0fb05e22844507939912c602fc8518c5b0b3e220c904865a807b2f5c29c803c80932cd40168b2a807f2de401f8b9a8043002c40b80a5004221a481297a50a4e3c7c33d80490e222e7c9ae8391145a288c44b858d0d96) (q (ReplayFast.packedGroup 6 0xa5c32280090032001c0ba86030a721b5c1c8882b1c42289c5148a21145a035c067899711b624944f780b9034a32b417b87ad084e0cec12e84a30e95000e003800d0412000c00582c903ae0014044800f030a14e40ae8817042a1b5c0b180a901f61c8400b824b013a0fb2006c0070006002c026824b001a0572005c009000e00640028089001e061429c815d102e085436b800102ae00440ba860302c60a5c0098209015203ec00582f5002a289c4cb893911b6274c2a99709070a32b432d8429022500560038009268e05d2005c00700160022009c0070012001400188690022003c40b800102ba02240ba809902ae004c2938f1f0cf60a5c40d804f07da0e4471080c9006a01a40298273036a05ac0324013800e1882008c007000a022400781850a72057440b82150dae058c0088209015203ec00b83ed10360012008c00702ae05742e58007000a05740ab800310d200449bc862d00a60b84042946b0be50046003800302ba013c00f8098801f001c0048005000621a40ae8817042a1b5c00080890cee206c1f68391001e00440ba882b0a6628841af804d006e0d32008c00f000a000c434881b0cee0b2401e85b9005201ac3c4858307d6100a007c00702ae001c002800302ba01542f94003800e00240028089049217f440b800102c6000c10486450012591c94c4003800e002400c82490362003c0018005011217f40ae8817042a1b5c000881b009a0fb41259299072228a45108a2d13de25044ad8897028e45e4c1c8a2502fe226416980110fee016448340118032001c008801309462aec099815f0702032c30d40138bde0ddc3a54011800e0be417b83750676128c2f7400f800e001440d83ed000e002400c8005102e00040ae81570492003c0ba8713011214cc10a85fd105228a44f7814714563b4c51389970dae1f340b18041036217fc02d8181061605844c287ad1129003e003800f04be0012007c0090032001c0028817000202240ae8215049217f44148a2913de051c510895b02ae1b5c40d83ed001e06141b180970a720fec48a84a30d6604d409b87ad0675003e003815d02ae172c003800502ae05742f9804f0b7600fa005c0c502e900160038009002a002c0ba86030a66003c1b680050dc60abc0ae801d042a000400886d700264d1c67b80c50cc619845138a29079a0f3c4cb89ef113222443a4874702c625a40e3849d0946006c06792f70ab216ac219401d903e003a005c009000e003c002809d04960054157815d00160004008801c801f001c0048015000a0abc0ae83ed001e05d43018261004e349489487970eee02b40988a270cba092c49c818505aa010c32a400f800e0fb4002800f02b9007642a800d0491002e00380050016057200ac0c30059003e013800b800e1ddc0568140800b002400c8007003a055c0028185055e003c32e81750c060574005836d0d9e00848f992a100260e8c1d28a3514661dbc44588db05a2258447290e70176005409c4021800e00240ab8005030a0abc007801d02ea180c0ae829709fa1c147c8401d800e002400c8005030a0abc007865d0a72002c0ae81570d9e151440f82150002004400e8f7120aa18243038a351466277468b89eb0ba6578c02b87490e8e018c47f81c7094625b4218871500ea1bca002c00702ba055c2e58007001200640078021001605740ab86cf055e1f34002802304120b2c40f8215000200446dc8cf72b8e28d451986090bb6249468b939905ea578c14240238b72024c012804f1366023c70c8081036e4de401d8044800b001c0048019044e058c1b681570d9e0abc0ba85330c06027c011820901520b2c01586630cc200bc00287b5042233dc42487710ede1bac51a887b132e24e408b89d2800b002400c8603005e14cc44c80831142248c07980c5268e00145138a2d0852265c4e988970ab20484068402f80120e94019402b80120064301853319c2487c51a8a3314761dc43b78997124a345c4b08d51112e0bcc02b8ddf21ce248c017888b233615644728121027201f406840238b7e013c4d98e190a19008600380090492002c0ab82af001e17f4326881f0039003e061800b800e05740ab85cb000e05740ab82270016058c01580090032001c0ba82af07da0f1c1c886cf0b36180c29992fb05f20bdc1309129144e28b43d987b50cc6265c44b80211132228419d88fd01e610a407085530ab201d409192f280170064004800700460fb40138739055e0f1c1c8815d02ae1b3c016800f030a14e432e933724964564894807b05ee28d451987710bee013c46d8943003e002c0eb832722cd003e003802d07da009c011873902ba055c2dc80930ef6003c05480310be500ce0d593408063001c00c8009022a082415783ed078e0e44293807904f20b843f5879704c262047428a33041e250c850800a801f013c007402d800e00ae1f68223004d008e00383ed0046009e0038009055e0004008920a8047001c00483ed055e092401c8222803b001c00482af042a00448e54019800e08f2004c1db000f002440d80190012001c0fc81cf03961c5c38f871d03ce05f40e4809d015a028c0f8822f04d2334473840078032001c00e88d107e6014408f80310a66180c0118027144e28d497d8829071251c405980d52b69009e4cb8d6525ee5e4c0648090804700247db80ab2ce2) (ReplayFast.packedGroup 1 0xe0d84000800704090006003815d000a022440b82150002003c0c2800302c6))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2466244 : (runProg 6 (evenMask 217) (s2466244,get4 s2466244 0) p2466244).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z605 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1719 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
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
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3631 := (m.bitC 32 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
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
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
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
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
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
  intro h32 h52 h58 h59 h64 h76 h115 h122 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2466244 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3097,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z894,Z3830,Z894,Z894⟩,⟨(R (R u32 Z1610 32) u64 64),Z4145,(R (R u32 Z1610 32) u64 64),(R (R u32 Z1610 32) u64 64)⟩,Z2334⟩,⟨⟨(R u7 Z297 7),Z3320,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u6 Z1067 6),Z3932,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1821,Z2420⟩,⟨⟨Z495,Z3498,Z495,Z495⟩,⟨Z1281,Z4000,Z1281,Z1281⟩,(R u71 Z2000 71),(R u52 Z2595 52)⟩,⟨⟨(R u7 Z697 7),Z3670,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R Z1453 u61 61),Z4068,(R Z1453 u61 61),(R Z1453 u61 61)⟩,Z2214,Z2785⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u125 (R u121 Z3150 121) 125),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z947 u115 115),Z3873,(R Z947 u115 115),(R Z947 u115 115)⟩,⟨(R (R Z1687 u105 105) u113 113),Z4161,(R (R Z1687 u105 105) u113 113),(R (R Z1687 u105 105) u113 113)⟩,Z2359⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3372,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1110,Z3948,Z1110,Z1110⟩,Z1866,Z2453⟩,⟨⟨Z540,Z3547,Z540,Z540⟩,⟨Z1333,(R Z4016 u76 76),Z1333,Z1333⟩,Z2048,(R u52 Z2657 52)⟩,⟨⟨Z739,Z3718,Z739,Z739⟩,⟨(R u32 Z1494 32),Z4085,(R u32 Z1494 32),(R u32 Z1494 32)⟩,Z2233,Z2812⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3210 u122 122),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z985,Z3897,Z985,Z985⟩,Z1730,Z2379⟩,⟨⟨(R u65 Z396 65),Z3415,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1150 71),Z3966,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u6 Z1920 6),Z2479⟩,⟨⟨Z612,Z3589,Z612,Z612⟩,⟨(R u32 Z1381 32),Z4033,(R u32 Z1381 32),(R u32 Z1381 32)⟩,(R u57 Z2083 57),Z2707⟩,⟨⟨(R u1 Z802 1),Z3749,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨(R u32 Z1535 32),Z4113,(R u32 Z1535 32),(R u32 Z1535 32)⟩,Z2255,Z2841⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3292,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1019,Z3916,Z1019,Z1019⟩,Z1760,Z2396⟩,⟨⟨Z446,Z3443,Z446,Z446⟩,⟨Z1202,Z3982,Z1202,Z1202⟩,(R u7 Z1962 7),Z2511⟩,⟨⟨(R u70 Z661 70),Z3629,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1410,Z4051,Z1410,Z1410⟩,Z2158,Z2760⟩,⟨⟨Z863,Z3786,Z863,Z863⟩,⟨Z1571,Z4129,Z1571,Z1571⟩,Z2287,Z2899⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z3102 u116 116) u122 122) u123 123),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z903,Z3840,Z903,Z903⟩,⟨Z1640,Z4149,Z1640,Z1640⟩,Z2339⟩,⟨⟨(R u71 Z303 71),Z3325,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1074 6),Z3936,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1838,Z2425⟩,⟨⟨Z513,Z3508,Z513,Z513⟩,⟨(R Z1293 u58 58),(R Z4004 u115 115),(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z2005,Z2606⟩,⟨⟨(R u7 Z704 7),Z3691,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1481,Z4072,Z1481,Z1481⟩,(R Z2221 u123 123),Z2792⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z952,Z3877,Z952,Z952⟩,⟨Z1701,Z4165,Z1701,Z1701⟩,Z2363⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3378,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1120 7),Z3952,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1876 u5 5),(R Z2460 u64 64)⟩,⟨⟨Z551,Z3563,Z551,Z551⟩,⟨(R Z1347 u59 59),(R Z4021 u76 76),(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z2059,(R u52 Z2661 52)⟩,⟨⟨(R u32 Z749 32),Z3724,(R u32 Z749 32),(R u32 Z749 32)⟩,⟨Z1500,Z4089,Z1500,Z1500⟩,Z2237,Z2817⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z994,Z3902,Z994,Z994⟩,Z1741,Z2383⟩,⟨⟨Z421,Z3422,Z421,Z421⟩,⟨(R u71 Z1156 71),Z3970,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u6 Z1925 6),Z2485⟩,⟨⟨Z633,Z3596,Z633,Z633⟩,⟨(R u32 Z1386 32),Z4038,(R u32 Z1386 32),(R u32 Z1386 32)⟩,Z2121,(R Z2722 u61 61)⟩,⟨⟨(R u1 Z811 1),Z3757,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨(R u32 Z1539 32),(R Z4117 u115 115),(R u32 Z1539 32),(R u32 Z1539 32)⟩,Z2263,(R Z2857 u115 115)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3298,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1031,Z3920,Z1031,Z1031⟩,Z1774,Z2404⟩,⟨⟨Z466,Z3458,Z466,Z466⟩,⟨(R u57 Z1220 57),Z3986,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u7 Z1971 7),Z2548⟩,⟨⟨(R u70 Z670 70),Z3635,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R (R Z1426 u76 76) u96 96),Z4055,(R (R Z1426 u76 76) u96 96),(R (R Z1426 u76 76) u96 96)⟩,(R (R Z2167 u105 105) u122 122),Z2766⟩,⟨⟨Z871,Z3801,Z871,Z871⟩,⟨Z1579,Z4133,Z1579,Z1579⟩,(R Z2297 u61 61),(R Z2907 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u125 (R u121 Z3136 121) 125),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z916,Z3859,Z916,Z916⟩,⟨(R u1 Z1650 1),(R Z4153 u115 115),(R u1 Z1650 1),(R u1 Z1650 1)⟩,Z2343⟩,⟨⟨(R u71 Z311 71),Z3333,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1089 70),Z3940,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1848 u116 116),Z2433⟩,⟨⟨(R Z522 u76 76),Z3517,(R Z522 u76 76),(R Z522 u76 76)⟩,⟨Z1309,Z4008,Z1309,Z1309⟩,Z2019,(R u52 Z2649 52)⟩,⟨⟨(R u71 Z717 71),Z3701,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R u32 Z1485 32),Z4076,(R u32 Z1485 32),(R u32 Z1485 32)⟩,Z2225,Z2797⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z3183 u58 58) u61 61),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z963,Z3881,Z963,Z963⟩,Z1715,Z2368⟩,⟨⟨(R u1 Z376 1),Z3385,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1127 7),Z3958,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1902 u69 69),Z2464⟩,⟨⟨Z587,Z3569,Z587,Z587⟩,⟨(R (R Z1372 u89 89) u123 123),(R Z4025 u76 76),(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u57 Z2067 57),(R u52 Z2665 52)⟩,⟨⟨(R u32 Z758 32),Z3733,(R u32 Z758 32),(R u32 Z758 32)⟩,⟨Z1514,Z4105,Z1514,Z1514⟩,Z2241,Z2821⟩⟩,⟨⟨⟨Z164,(R (R Z3237 u59 59) u61 61),Z164,Z164⟩,⟨(R Z1001 u116 116),Z3906,(R Z1001 u116 116),(R Z1001 u116 116)⟩,Z1746,Z2387⟩,⟨⟨Z428,Z3430,Z428,Z428⟩,⟨(R u32 Z1172 32),Z3974,(R u32 Z1172 32),(R u32 Z1172 32)⟩,(R u70 Z1944 70),(R u57 Z2493 57)⟩,⟨⟨(R u6 Z642 6),Z3615,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1390,(R Z4042 u115 115),Z1390,Z1390⟩,Z2132,(R Z2749 u113 113)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3762,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨(R u32 Z1544 32),Z4121,(R u32 Z1544 32),(R u32 Z1544 32)⟩,(R Z2274 u76 76),Z2863⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3307,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1051 u69 69),Z3924,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1798 u115 115),Z2411⟩,⟨⟨Z475,Z3470,Z475,Z475⟩,⟨(R u57 Z1229 57),Z3992,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u7 Z1977 7),Z2560⟩,⟨⟨(R u70 Z677 70),Z3645,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1434,Z4059,Z1434,Z1434⟩,Z2177,Z2771⟩,⟨⟨Z876,Z3808,Z876,Z876⟩,⟨(R Z1584 u96 96),Z4137,(R Z1584 u96 96),(R Z1584 u96 96)⟩,(R Z2302 u61 61),(R Z2911 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u125 (R u121 Z3143 121) 125),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z925,Z3863,Z925,Z925⟩,⟨Z1661,(R Z4157 u115 115),Z1661,Z1661⟩,Z2351⟩,⟨⟨Z315,Z3341,Z315,Z315⟩,⟨(R u70 Z1100 70),(R Z3944 u76 76),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1852,Z2437⟩,⟨⟨Z532,Z3524,Z532,Z532⟩,⟨(R (R Z1319 u89 89) u122 122),Z4012,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,Z2034,(R u52 Z2653 52)⟩,⟨⟨(R u71 Z729 71),Z3712,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1490,Z4081,Z1490,Z1490⟩,Z2229,Z2807⟩⟩,⟨⟨⟨Z88,(R u125 Z3192 125),Z88,Z88⟩,⟨Z972,Z3885,Z972,Z972⟩,Z1721,Z2374⟩,⟨⟨(R u1 Z383 1),Z3403,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u71 Z1142 71),Z3962,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u6 Z1912 6),Z2471⟩,⟨⟨(R Z601 u5 5),Z3575,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u32 Z1376 32),(R Z4029 u76 76),(R u32 Z1376 32),(R u32 Z1376 32)⟩,(R u57 Z2076 57),Z2700⟩,⟨⟨(R (R Z790 u76 76) u96 96),Z3741,(R (R Z790 u76 76) u96 96),(R (R Z790 u76 76) u96 96)⟩,⟨(R Z1529 u96 96),Z4109,(R Z1529 u96 96),(R Z1529 u96 96)⟩,Z2250,Z2834⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3247,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1006,Z3910,Z1006,Z1006⟩,Z1752,Z2392⟩,⟨⟨Z437,Z3436,Z437,Z437⟩,⟨(R u32 Z1181 32),Z3978,(R u32 Z1181 32),(R u32 Z1181 32)⟩,(R u70 Z1950 70),(R u57 Z2502 57)⟩,⟨⟨(R u6 Z650 6),Z3619,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R u32 Z1394 32),Z4046,(R u32 Z1394 32),(R u32 Z1394 32)⟩,(R Z2142 u58 58),Z2756⟩,⟨⟨Z854,Z3774,Z854,Z854⟩,⟨Z1549,Z4125,Z1549,Z1549⟩,Z2280,(R u52 Z2878 52)⟩⟩,⟨⟨⟨(R u7 Z293 7),(R Z3315 u96 96),(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z1057,(R Z3928 u115 115),Z1057,Z1057⟩,Z1803,Z2415⟩,⟨⟨Z481,Z3488,Z481,Z481⟩,⟨(R u57 Z1235 57),Z3996,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u71 Z1993 71),(R (R (R Z2589 u113 113) u116 116) u122 122)⟩,⟨⟨(R u7 Z688 7),Z3660,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1445,Z4063,Z1445,Z1445⟩,(R Z2195 u59 59),Z2781⟩,⟨⟨Z884,Z3823,Z884,Z884⟩,⟨(R u32 Z1593 32),(R Z4141 u115 115),(R u32 Z1593 32),(R u32 Z1593 32)⟩,Z2330,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z3099 u116 116) u122 122) u123 123),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z896,Z3833,Z896,Z896⟩,⟨(R (R u32 Z1611 32) u64 64),Z4146,(R (R u32 Z1611 32) u64 64),(R (R u32 Z1611 32) u64 64)⟩,Z2335⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3321,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1069 6),Z3933,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1826,Z2421⟩,⟨⟨Z496,Z3500,Z496,Z496⟩,⟨Z1286,Z4001,Z1286,Z1286⟩,(R u71 Z2002 71),(R u52 Z2598 52)⟩,⟨⟨(R u7 Z700 7),Z3677,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R Z1454 u61 61),Z4069,(R Z1454 u61 61),(R Z1454 u61 61)⟩,(R (R Z2217 u105 105) u123 123),Z2786⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u125 Z3155 125),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z948 u115 115),Z3874,(R Z948 u115 115),(R Z948 u115 115)⟩,⟨Z1693,Z4162,Z1693,Z1693⟩,Z2360⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3373,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u7 Z1113 7),Z3949,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1869,(R Z2456 u64 64)⟩,⟨⟨Z543,Z3550,Z543,Z543⟩,⟨(R Z1344 u59 59),(R Z4017 u76 76),(R Z1344 u59 59),(R Z1344 u59 59)⟩,Z2049,(R u52 Z2658 52)⟩,⟨⟨(R u32 Z742 32),Z3719,(R u32 Z742 32),(R u32 Z742 32)⟩,⟨(R u32 Z1496 32),Z4086,(R u32 Z1496 32),(R u32 Z1496 32)⟩,Z2234,Z2813⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3211,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z988,Z3899,Z988,Z988⟩,Z1731,Z2380⟩,⟨⟨(R u65 Z399 65),Z3417,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1152 71),(R Z3967 u115 115),(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u6 Z1921 6),Z2482⟩,⟨⟨Z613,Z3591,Z613,Z613⟩,⟨(R u32 Z1382 32),Z4034,(R u32 Z1382 32),(R u32 Z1382 32)⟩,Z2086,Z2710⟩,⟨⟨(R u1 Z804 1),Z3750,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨(R u32 Z1536 32),Z4114,(R u32 Z1536 32),(R u32 Z1536 32)⟩,Z2257,(R Z2853 u115 115)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3293,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1022,Z3917,Z1022,Z1022⟩,Z1763,Z2398⟩,⟨⟨Z453,Z3445,Z453,Z453⟩,⟨(R Z1210 u96 96),Z3983,(R Z1210 u96 96),(R Z1210 u96 96)⟩,(R u7 Z1965 7),Z2541⟩,⟨⟨(R u70 Z664 70),Z3631,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1416,Z4052,Z1416,Z1416⟩,Z2161,Z2761⟩,⟨⟨Z866,Z3787,Z866,Z866⟩,⟨Z1572,Z4130,Z1572,Z1572⟩,Z2289,Z2900⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3103 u116 116) u123 123),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z905,Z3841,Z905,Z905⟩,⟨(R u1 Z1644 1),Z4150,(R u1 Z1644 1),(R u1 Z1644 1)⟩,Z2340⟩,⟨⟨(R u71 Z308 71),Z3327,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1076 6),Z3937,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1840,Z2427⟩,⟨⟨Z516,Z3509,Z516,Z516⟩,⟨(R Z1294 u58 58),Z4005,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z2011,Z2607⟩,⟨⟨(R u7 Z706 7),Z3692,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R u32 Z1482 32),Z4073,(R u32 Z1482 32),(R u32 Z1482 32)⟩,(R (R Z2222 u105 105) u123 123),Z2793⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z957,Z3878,Z957,Z957⟩,⟨Z1704,Z4166,Z1704,Z1704⟩,Z2365⟩,⟨⟨Z368,Z3380,Z368,Z368⟩,⟨(R u7 Z1122 7),Z3955,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1880,(R Z2461 u64 64)⟩,⟨⟨Z552,Z3564,Z552,Z552⟩,⟨(R Z1348 u59 59),(R Z4022 u76 76),(R Z1348 u59 59),(R Z1348 u59 59)⟩,Z2060,(R u52 Z2662 52)⟩,⟨⟨(R u32 Z751 32),Z3725,(R u32 Z751 32),(R u32 Z751 32)⟩,⟨Z1506,Z4102,Z1506,Z1506⟩,Z2238,Z2818⟩⟩,⟨⟨⟨Z141,(R (R (R Z3234 u59 59) u61 61) u64 64),Z141,Z141⟩,⟨Z998,(R Z3903 u76 76),Z998,Z998⟩,Z1742,Z2384⟩,⟨⟨Z422,Z3424,Z422,Z422⟩,⟨Z1158,Z3971,Z1158,Z1158⟩,Z1926,Z2486⟩,⟨⟨(R u6 Z635 6),Z3598,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R u32 Z1387 32),Z4039,(R u32 Z1387 32),(R u32 Z1387 32)⟩,Z2124,(R Z2725 u61 61)⟩,⟨⟨(R u65 Z821 65),Z3758,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨(R u32 Z1540 32),Z4118,(R u32 Z1540 32),(R u32 Z1540 32)⟩,Z2266,(R Z2858 u115 115)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3301,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1035,Z3921,Z1035,Z1035⟩,Z1777,Z2406⟩,⟨⟨(R Z468 u76 76),Z3462,(R Z468 u76 76),(R Z468 u76 76)⟩,⟨(R u57 Z1223 57),Z3987,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u7 Z1973 7),(R u52 Z2553 52)⟩,⟨⟨(R u70 Z673 70),Z3639,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R (R Z1427 u76 76) u96 96),Z4056,(R (R Z1427 u76 76) u96 96),(R (R Z1427 u76 76) u96 96)⟩,(R (R Z2168 u105 105) u122 122),Z2767⟩,⟨⟨Z872,Z3803,Z872,Z872⟩,⟨(R Z1581 u96 96),(R Z4134 u115 115),(R Z1581 u96 96),(R Z1581 u96 96)⟩,(R Z2299 u61 61),(R Z2908 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u125 (R u121 Z3137 121) 125),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z919,Z3860,Z919,Z919⟩,⟨(R u1 Z1653 1),(R Z4154 u115 115),(R u1 Z1653 1),(R u1 Z1653 1)⟩,Z2345⟩,⟨⟨(R u71 Z312 71),Z3335,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1095 70),Z3941,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1849 u116 116),Z2434⟩,⟨⟨Z528,Z3519,Z528,Z528⟩,⟨Z1312,Z4009,Z1312,Z1312⟩,Z2022,(R u52 Z2650 52)⟩,⟨⟨(R u71 Z721 71),Z3707,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1486,Z4078,Z1486,Z1486⟩,Z2226,Z2803⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z3184 u58 58) u64 64),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u52 Z964 52),Z3882,(R u52 Z964 52),(R u52 Z964 52)⟩,Z1716,Z2369⟩,⟨⟨(R u1 Z377 1),Z3386,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u7 Z1129 7),Z3959,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1903 u69 69),Z2466⟩,⟨⟨Z590,Z3570,Z590,Z590⟩,⟨(R Z1373 u123 123),(R (R Z4026 u76 76) u115 115),(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u57 Z2070 57),(R u52 Z2666 52)⟩,⟨⟨Z761,Z3735,Z761,Z761⟩,⟨Z1525,Z4106,Z1525,Z1525⟩,Z2242,Z2823⟩⟩,⟨⟨⟨(R Z188 u76 76),(R u125 Z3240 125),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R Z1002 u116 116),Z3907,(R Z1002 u116 116),(R Z1002 u116 116)⟩,Z1748,Z2388⟩,⟨⟨Z431,Z3432,Z431,Z431⟩,⟨(R u32 Z1174 32),Z3975,(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R u70 Z1946 70),(R u57 Z2496 57)⟩,⟨⟨(R u6 Z644 6),Z3616,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1391,Z4043,Z1391,Z1391⟩,(R Z2138 u58 58),Z2753⟩,⟨⟨Z845,Z3763,Z845,Z845⟩,⟨Z1545,Z4122,Z1545,Z1545⟩,Z2276,Z2869⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z3312 u96 96),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z1053 u69 69),Z3925,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1799,Z2412⟩,⟨⟨Z477,Z3471,Z477,Z477⟩,⟨(R u57 Z1231 57),Z3993,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u7 Z1978 7),(R Z2566 u58 58)⟩,⟨⟨(R u70 Z679 70),Z3651,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1436,Z4060,Z1436,Z1436⟩,(R Z2191 u59 59),Z2776⟩,⟨⟨Z878,Z3811,Z878,Z878⟩,⟨(R Z1585 u96 96),Z4138,(R Z1585 u96 96),(R Z1585 u96 96)⟩,(R u125 Z2305 125),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u125 (R u121 Z3144 121) 125),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z926,Z3864,Z926,Z926⟩,⟨(R u65 Z1670 65),Z4158,(R u65 Z1670 65),(R u65 Z1670 65)⟩,Z2356⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3351,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1102 70),Z3945,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1854,Z2439⟩,⟨⟨Z533,Z3531,Z533,Z533⟩,⟨(R (R Z1320 u89 89) u122 122),Z4013,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,Z2042,(R u52 Z2654 52)⟩,⟨⟨(R u71 Z730 71),Z3713,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1491,Z4082,Z1491,Z1491⟩,Z2230,Z2808⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u125 Z3193 125),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z978,Z3886,Z978,Z978⟩,Z1722,Z2376⟩,⟨⟨(R u1 Z385 1),Z3408,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u71 Z1144 71),Z3963,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u6 Z1914 6),Z2472⟩,⟨⟨(R Z602 u5 5),Z3577,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1378,(R Z4030 u76 76),Z1378,Z1378⟩,(R u57 Z2078 57),Z2703⟩,⟨⟨Z792,Z3742,Z792,Z792⟩,⟨(R Z1530 u96 96),Z4110,(R Z1530 u96 96),(R Z1530 u96 96)⟩,Z2251,Z2835⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u125 Z3253 125),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1008,Z3911,Z1008,Z1008⟩,Z1754,Z2393⟩,⟨⟨Z440,Z3437,Z440,Z440⟩,⟨Z1186,(R Z3979 u76 76),Z1186,Z1186⟩,(R u70 Z1951 70),(R u57 Z2503 57)⟩,⟨⟨(R u6 Z651 6),Z3620,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1395,Z4047,Z1395,Z1395⟩,(R Z2143 u58 58),Z2757⟩,⟨⟨Z856,Z3775,Z856,Z856⟩,⟨Z1550,(R Z4126 u115 115),Z1550,Z1550⟩,Z2281,(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3317,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u6 Z1060 6),Z3929,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1810,Z2416⟩,⟨⟨Z484,Z3489,Z484,Z484⟩,⟨Z1237,Z3997,Z1237,Z1237⟩,(R u71 Z1994 71),(R (R (R Z2591 u113 113) u116 116) u122 122)⟩,⟨⟨(R u7 Z691 7),Z3661,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R Z1450 u61 61),Z4065,(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R Z2196 u59 59),Z2782⟩,⟨⟨Z886,Z3824,Z886,Z886⟩,⟨(R u32 Z1595 32),Z4142,(R u32 Z1595 32),(R u32 Z1595 32)⟩,Z2331,Z3052⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z3100 u116 116) u122 122) u123 123),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z898,Z3835,Z898,Z898⟩,⟨(R (R u32 Z1612 32) u64 64),(R Z4147 u115 115),(R (R u32 Z1612 32) u64 64),(R (R u32 Z1612 32) u64 64)⟩,Z2336⟩,⟨⟨(R u71 Z301 71),Z3322,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1071 6),Z3934,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1829,Z2422⟩,⟨⟨Z500,Z3501,Z500,Z500⟩,⟨(R Z1291 u58 58),Z4002,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u71 Z2003 71),(R u52 Z2600 52)⟩,⟨⟨(R u7 Z701 7),Z3689,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R u125 Z1458 125),Z4070,(R u125 Z1458 125),(R u125 Z1458 125)⟩,(R (R Z2219 u105 105) u123 123),Z2790⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3158,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z950 u115 115),Z3875,(R Z950 u115 115),(R Z950 u115 115)⟩,⟨Z1695,Z4163,Z1695,Z1695⟩,Z2361⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3375,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z1116 7),Z3950,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1874 u5 5),(R Z2458 u64 64)⟩,⟨⟨Z548,Z3553,Z548,Z548⟩,⟨(R Z1345 u59 59),(R Z4018 u76 76),(R Z1345 u59 59),(R Z1345 u59 59)⟩,Z2051,(R u52 Z2659 52)⟩,⟨⟨(R u32 Z745 32),Z3721,(R u32 Z745 32),(R u32 Z745 32)⟩,⟨(R u32 Z1497 32),Z4087,(R u32 Z1497 32),(R u32 Z1497 32)⟩,Z2235,Z2814⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3231,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z989,Z3900,Z989,Z989⟩,Z1733,Z2381⟩,⟨⟨(R u65 Z405 65),Z3418,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1153 71),(R Z3968 u115 115),(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u6 Z1923 6),Z2483⟩,⟨⟨(R Z627 u69 69),Z3593,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1383,Z4036,Z1383,Z1383⟩,Z2117,Z2713⟩,⟨⟨(R u1 Z806 1),Z3754,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨(R u32 Z1537 32),Z4115,(R u32 Z1537 32),(R u32 Z1537 32)⟩,Z2260,(R Z2854 u115 115)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3295,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z1025 u5 5),Z3918,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1769,Z2399⟩,⟨⟨Z454,Z3446,Z454,Z454⟩,⟨(R Z1213 u96 96),Z3984,(R Z1213 u96 96),(R Z1213 u96 96)⟩,(R u7 Z1967 7),(R u52 Z2542 52)⟩,⟨⟨(R u70 Z667 70),Z3632,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R (R Z1422 u76 76) u96 96),Z4053,(R (R Z1422 u76 76) u96 96),(R (R Z1422 u76 76) u96 96)⟩,(R (R Z2164 u105 105) u122 122),Z2762⟩,⟨⟨Z868,Z3789,Z868,Z868⟩,⟨Z1573,Z4131,Z1573,Z1573⟩,Z2291,Z2901⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3104 u116 116) u122 122),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z907,Z3854,Z907,Z907⟩,⟨(R u1 Z1647 1),Z4151,(R u1 Z1647 1),(R u1 Z1647 1)⟩,Z2341⟩,⟨⟨(R u71 Z309 71),Z3328,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1077 6),Z3938,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1846 u116 116),Z2430⟩,⟨⟨Z519,Z3510,Z519,Z519⟩,⟨(R Z1295 u58 58),Z4006,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z2013,(R Z2620 u59 59)⟩,⟨⟨Z709,Z3696,Z709,Z709⟩,⟨(R u32 Z1483 32),Z4074,(R u32 Z1483 32),(R u32 Z1483 32)⟩,Z2223,Z2794⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u52 Z958 52),Z3879,(R u52 Z958 52),(R u52 Z958 52)⟩,⟨Z1707,Z4167,Z1707,Z1707⟩,Z2366⟩,⟨⟨(R u1 Z370 1),Z3382,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1124 7),Z3956,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1900 u69 69),Z2462⟩,⟨⟨Z553,Z3566,Z553,Z553⟩,⟨(R (R Z1370 u89 89) u123 123),(R Z4023 u76 76),(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,Z2061,(R u52 Z2663 52)⟩,⟨⟨Z752,Z3727,Z752,Z752⟩,⟨Z1512,Z4103,Z1512,Z1512⟩,Z2239,Z2819⟩⟩,⟨⟨⟨Z161,(R (R Z3235 u61 61) u64 64),Z161,Z161⟩,⟨(R Z999 u116 116),(R Z3904 u76 76),(R Z999 u116 116),(R Z999 u116 116)⟩,Z1744,Z2385⟩,⟨⟨Z424,Z3425,Z424,Z424⟩,⟨Z1163,Z3972,Z1163,Z1163⟩,(R u70 Z1938 70),Z2487⟩,⟨⟨(R u6 Z638 6),Z3613,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R u32 Z1388 32),Z4040,(R u32 Z1388 32),(R u32 Z1388 32)⟩,Z2128,(R Z2726 u61 61)⟩,⟨⟨(R u65 Z824 65),Z3759,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨(R u32 Z1541 32),Z4119,(R u32 Z1541 32),(R u32 Z1541 32)⟩,(R Z2271 u76 76),Z2859⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3302,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1041,Z3922,Z1041,Z1041⟩,Z1783,Z2409⟩,⟨⟨(R Z469 u76 76),Z3467,(R Z469 u76 76),(R Z469 u76 76)⟩,⟨(R u57 Z1225 57),Z3988,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u7 Z1974 7),(R u52 Z2554 52)⟩,⟨⟨(R u70 Z674 70),Z3641,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1428,(R Z4057 u115 115),Z1428,Z1428⟩,(R Z2169 u122 122),Z2768⟩,⟨⟨Z873,Z3805,Z873,Z873⟩,⟨(R Z1582 u96 96),Z4135,(R Z1582 u96 96),(R Z1582 u96 96)⟩,(R Z2300 u61 61),Z2909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u125 (R u121 Z3138 121) 125),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z921,Z3861,Z921,Z921⟩,⟨(R u1 Z1656 1),(R Z4155 u115 115),(R u1 Z1656 1),(R u1 Z1656 1)⟩,Z2346⟩,⟨⟨(R u71 Z313 71),Z3337,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1097 70),Z3942,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1850 u116 116),Z2435⟩,⟨⟨Z530,Z3521,Z530,Z530⟩,⟨(R (R Z1317 u89 89) u122 122),Z4010,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,Z2025,(R u52 Z2651 52)⟩,⟨⟨(R u71 Z723 71),Z3708,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1487,Z4079,Z1487,Z1487⟩,Z2227,Z2804⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u125 Z3186 125),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u52 Z967 52),Z3883,(R u52 Z967 52),(R u52 Z967 52)⟩,Z1718,Z2371⟩,⟨⟨(R u1 Z379 1),Z3388,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1130 7),Z3960,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1905,Z2467⟩,⟨⟨Z596,Z3572,Z596,Z596⟩,⟨(R (R Z1374 u89 89) u123 123),(R Z4027 u76 76),(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u57 Z2072 57),(R u52 Z2667 52)⟩,⟨⟨Z769,Z3737,Z769,Z769⟩,⟨Z1526,(R Z4107 u115 115),Z1526,Z1526⟩,Z2243,Z2824⟩⟩,⟨⟨⟨(R Z189 u76 76),(R u125 Z3241 125),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1003 u116 116),Z3908,(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1749,Z2389⟩,⟨⟨Z433,Z3433,Z433,Z433⟩,⟨Z1176,Z3976,Z1176,Z1176⟩,(R u70 Z1947 70),(R u57 Z2497 57)⟩,⟨⟨(R u6 Z647 6),Z3617,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R u32 Z1392 32),Z4044,(R u32 Z1392 32),(R u32 Z1392 32)⟩,(R Z2140 u58 58),Z2754⟩,⟨⟨Z847,Z3764,Z847,Z847⟩,⟨Z1546,Z4123,Z1546,Z1546⟩,Z2277,(R u52 Z2871 52)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z3313 u96 96),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z1055 u69 69),Z3926,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1800,Z2413⟩,⟨⟨Z478,Z3472,Z478,Z478⟩,⟨(R u57 Z1232 57),Z3994,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u71 Z1988 71),Z2586⟩,⟨⟨Z682,Z3654,Z682,Z682⟩,⟨Z1440,Z4061,Z1440,Z1440⟩,(R Z2193 u59 59),Z2779⟩,⟨⟨Z880,Z3816,Z880,Z880⟩,⟨(R u32 Z1589 32),Z4139,(R u32 Z1589 32),(R u32 Z1589 32)⟩,(R Z2324 u105 105),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u125 (R u121 Z3148 121) 125),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z929,Z3866,Z929,Z929⟩,⟨(R u65 Z1673 65),Z4159,(R u65 Z1673 65),(R u65 Z1673 65)⟩,Z2357⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3352,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1103 70),Z3946,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1860,Z2442⟩,⟨⟨Z534,Z3545,Z534,Z534⟩,⟨(R Z1321 u122 122),Z4014,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z2043,(R u52 Z2655 52)⟩,⟨⟨(R u71 Z732 71),Z3715,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R u32 Z1492 32),Z4083,(R u32 Z1492 32),(R u32 Z1492 32)⟩,Z2231,Z2810⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3198,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z979,Z3895,Z979,Z979⟩,Z1724,Z2377⟩,⟨⟨(R u1 Z386 1),Z3412,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u71 Z1146 71),Z3964,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u6 Z1915 6),Z2473⟩,⟨⟨(R Z605 u5 5),Z3578,(R Z605 u5 5),(R Z605 u5 5)⟩,⟨Z1379,(R Z4031 u76 76),Z1379,Z1379⟩,(R u57 Z2080 57),Z2704⟩,⟨⟨(R u1 Z795 1),Z3743,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨(R Z1531 u96 96),Z4111,(R Z1531 u96 96),(R Z1531 u96 96)⟩,Z2252,Z2836⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z3262 u123 123),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1013,Z3912,Z1013,Z1013⟩,Z1757,Z2394⟩,⟨⟨Z442,Z3439,Z442,Z442⟩,⟨Z1193,(R Z3980 u76 76),Z1193,Z1193⟩,Z1952,(R u57 Z2505 57)⟩,⟨⟨(R u6 Z653 6),Z3623,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1403,Z4048,Z1403,Z1403⟩,Z2154,Z2758⟩,⟨⟨Z858,Z3778,Z858,Z858⟩,⟨Z1552,Z4127,Z1552,Z1552⟩,Z2283,Z2887⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3318,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1063 6),Z3930,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u52 Z1811 52),Z2418⟩,⟨⟨Z490,Z3491,Z490,Z490⟩,⟨Z1269,Z3998,Z1269,Z1269⟩,(R u71 Z1997 71),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u7 Z694 7),Z3663,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R Z1451 u61 61),Z4066,(R Z1451 u61 61),(R Z1451 u61 61)⟩,Z2203,Z2783⟩,⟨⟨Z889,Z3825,Z889,Z889⟩,⟨(R u32 Z1601 32),Z4143,(R u32 Z1601 32),(R u32 Z1601 32)⟩,Z2332,(R u52 Z3072 52)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z3101 u122 122) u123 123),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z902,Z3837,Z902,Z902⟩,⟨(R (R u32 Z1613 32) u64 64),Z4148,(R (R u32 Z1613 32) u64 64),(R (R u32 Z1613 32) u64 64)⟩,Z2337⟩,⟨⟨(R u71 Z302 71),Z3323,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1073 6),Z3935,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1836,Z2424⟩,⟨⟨Z512,Z3505,Z512,Z512⟩,⟨(R Z1292 u58 58),(R Z4003 u115 115),(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u71 Z2004 71),(R u52 Z2601 52)⟩,⟨⟨(R u7 Z703 7),Z3690,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R Z1475 u89 89),(R Z4071 u115 115),(R Z1475 u89 89),(R Z1475 u89 89)⟩,(R (R Z2220 u105 105) u123 123),Z2791⟩⟩,⟨⟨⟨Z35,Z3178,Z35,Z35⟩,⟨Z951,Z3876,Z951,Z951⟩,⟨Z1698,Z4164,Z1698,Z1698⟩,Z2362⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3376,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1118 7),Z3951,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1875 u5 5),(R Z2459 u64 64)⟩,⟨⟨Z550,Z3559,Z550,Z550⟩,⟨(R Z1346 u59 59),(R Z4020 u76 76),(R Z1346 u59 59),(R Z1346 u59 59)⟩,Z2054,(R u52 Z2660 52)⟩,⟨⟨Z746,Z3722,Z746,Z746⟩,⟨Z1499,Z4088,Z1499,Z1499⟩,Z2236,Z2815⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z991,Z3901,Z991,Z991⟩,Z1736,Z2382⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3420,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u71 Z1155 71),Z3969,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u6 Z1924 6),Z2484⟩,⟨⟨(R Z628 u69 69),Z3595,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1385,Z4037,Z1385,Z1385⟩,Z2118,(R Z2721 u61 61)⟩,⟨⟨(R u1 Z809 1),Z3756,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨(R u32 Z1538 32),Z4116,(R u32 Z1538 32),(R u32 Z1538 32)⟩,Z2261,(R Z2855 u115 115)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3296,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z1027 u5 5),Z3919,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1772,Z2401⟩,⟨⟨Z457,Z3456,Z457,Z457⟩,⟨(R Z1215 u96 96),Z3985,(R Z1215 u96 96),(R Z1215 u96 96)⟩,(R u7 Z1968 7),Z2547⟩,⟨⟨(R u70 Z668 70),Z3633,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R (R Z1424 u76 76) u96 96),Z4054,(R (R Z1424 u76 76) u96 96),(R (R Z1424 u76 76) u96 96)⟩,(R (R Z2166 u105 105) u122 122),Z2764⟩,⟨⟨Z870,Z3795,Z870,Z870⟩,⟨Z1578,Z4132,Z1578,Z1578⟩,Z2294,(R Z2906 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u125 (R u121 Z3132 121) 125),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z913,Z3858,Z913,Z913⟩,⟨(R u1 Z1649 1),Z4152,(R u1 Z1649 1),(R u1 Z1649 1)⟩,Z2342⟩,⟨⟨(R u71 Z310 71),Z3331,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1079,Z3939,Z1079,Z1079⟩,Z1847,Z2432⟩,⟨⟨(R Z521 u76 76),Z3512,(R Z521 u76 76),(R Z521 u76 76)⟩,⟨Z1307,Z4007,Z1307,Z1307⟩,Z2016,(R u52 Z2648 52)⟩,⟨⟨(R u71 Z714 71),Z3697,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R u32 Z1484 32),Z4075,(R u32 Z1484 32),(R u32 Z1484 32)⟩,Z2224,Z2796⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R Z3182 u61 61) u64 64),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u52 Z960 52),Z3880,(R u52 Z960 52),(R u52 Z960 52)⟩,Z1710,Z2367⟩,⟨⟨(R u1 Z373 1),Z3384,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1126 7),Z3957,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1901 u69 69),Z2463⟩,⟨⟨Z580,Z3568,Z580,Z580⟩,⟨(R (R Z1371 u89 89) u123 123),(R Z4024 u76 76),(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,Z2063,(R u52 Z2664 52)⟩,⟨⟨(R u32 Z755 32),Z3729,(R u32 Z755 32),(R u32 Z755 32)⟩,⟨Z1513,Z4104,Z1513,Z1513⟩,Z2240,Z2820⟩⟩,⟨⟨⟨Z163,(R (R Z3236 u59 59) u64 64),Z163,Z163⟩,⟨(R Z1000 u116 116),Z3905,(R Z1000 u116 116),(R Z1000 u116 116)⟩,Z1745,Z2386⟩,⟨⟨Z425,Z3427,Z425,Z425⟩,⟨(R u32 Z1168 32),Z3973,(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R u70 Z1941 70),(R u57 Z2490 57)⟩,⟨⟨(R u6 Z641 6),Z3614,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1389,Z4041,Z1389,Z1389⟩,Z2130,(R u125 Z2734 125)⟩,⟨⟨(R u65 Z830 65),Z3760,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨(R u32 Z1543 32),Z4120,(R u32 Z1543 32),(R u32 Z1543 32)⟩,(R Z2273 u76 76),Z2862⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3304,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1043,Z3923,Z1043,Z1043⟩,(R Z1795 u115 115),Z2410⟩,⟨⟨Z474,Z3469,Z474,Z474⟩,⟨(R u57 Z1226 57),Z3991,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u7 Z1976 7),(R u52 Z2557 52)⟩,⟨⟨(R u70 Z676 70),Z3642,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1431,Z4058,Z1431,Z1431⟩,Z2170,Z2770⟩,⟨⟨Z875,Z3806,Z875,Z875⟩,⟨(R Z1583 u96 96),Z4136,(R Z1583 u96 96),(R Z1583 u96 96)⟩,(R Z2301 u61 61),(R Z2910 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u125 (R u121 Z3142 121) 125),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z924,Z3862,Z924,Z924⟩,⟨(R u1 Z1659 1),(R Z4156 u115 115),(R u1 Z1659 1),(R u1 Z1659 1)⟩,Z2348⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3339,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1099 70),(R Z3943 u76 76),(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1851 u116 116),Z2436⟩,⟨⟨Z531,Z3522,Z531,Z531⟩,⟨(R (R Z1318 u89 89) u122 122),Z4011,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,Z2028,(R u52 Z2652 52)⟩,⟨⟨(R u71 Z727 71),Z3710,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1488,Z4080,Z1488,Z1488⟩,Z2228,Z2806⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u125 Z3187 125),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u52 Z970 52),Z3884,(R u52 Z970 52),(R u52 Z970 52)⟩,Z1719,Z2372⟩,⟨⟨(R u1 Z382 1),Z3390,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u71 Z1139 71),Z3961,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u6 Z1909 6),Z2469⟩,⟨⟨Z599,Z3574,Z599,Z599⟩,⟨Z1375,(R Z4028 u76 76),Z1375,Z1375⟩,(R u57 Z2074 57),(R u52 Z2673 52)⟩,⟨⟨(R (R Z786 u76 76) u96 96),Z3739,(R (R Z786 u76 76) u96 96),(R (R Z786 u76 76) u96 96)⟩,⟨(R Z1528 u96 96),Z4108,(R Z1528 u96 96),(R Z1528 u96 96)⟩,Z2245,Z2829⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3245,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1004,Z3909,Z1004,Z1004⟩,Z1751,Z2390⟩,⟨⟨Z434,Z3434,Z434,Z434⟩,⟨(R u32 Z1178 32),Z3977,(R u32 Z1178 32),(R u32 Z1178 32)⟩,(R u70 Z1949 70),(R u57 Z2499 57)⟩,⟨⟨(R u6 Z648 6),Z3618,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R u32 Z1393 32),Z4045,(R u32 Z1393 32),(R u32 Z1393 32)⟩,(R Z2141 u58 58),Z2755⟩,⟨⟨Z850,Z3773,Z850,Z850⟩,⟨Z1547,Z4124,Z1547,Z1547⟩,Z2278,(R u52 Z2872 52)⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z3314 u96 96),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z1056 u69 69),(R Z3927 u115 115),(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u52 Z1802 52),Z2414⟩,⟨⟨Z480,Z3473,Z480,Z480⟩,⟨(R u57 Z1234 57),Z3995,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u71 Z1991 71),(R (R (R Z2588 u113 113) u116 116) u122 122)⟩,⟨⟨Z686,Z3656,Z686,Z686⟩,⟨Z1442,Z4062,Z1442,Z1442⟩,(R Z2194 u59 59),Z2780⟩,⟨⟨Z882,Z3817,Z882,Z882⟩,⟨(R u32 Z1590 32),Z4140,(R u32 Z1590 32),(R u32 Z1590 32)⟩,Z2329,(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u125 (R u121 Z3149 121) 125),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z935,Z3868,Z935,Z935⟩,⟨(R u65 Z1679 65),Z4160,(R u65 Z1679 65),(R u65 Z1679 65)⟩,Z2358⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3359,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1105,Z3947,Z1105,Z1105⟩,Z1864,Z2448⟩,⟨⟨Z537,Z3546,Z537,Z537⟩,⟨Z1322,(R Z4015 u76 76),Z1322,Z1322⟩,Z2045,(R u52 Z2656 52)⟩,⟨⟨Z735,Z3716,Z735,Z735⟩,⟨(R u32 Z1493 32),(R Z4084 u115 115),(R u32 Z1493 32),(R u32 Z1493 32)⟩,Z2232,Z2811⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3199,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z980,Z3896,Z980,Z980⟩,Z1727,Z2378⟩,⟨⟨Z391,Z3413,Z391,Z391⟩,⟨(R u71 Z1148 71),Z3965,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u6 Z1918 6),Z2475⟩,⟨⟨Z607,Z3579,Z607,Z607⟩,⟨(R u32 Z1380 32),Z4032,(R u32 Z1380 32),(R u32 Z1380 32)⟩,(R u57 Z2081 57),Z2706⟩,⟨⟨(R u1 Z798 1),Z3746,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1534,Z4112,Z1534,Z1534⟩,Z2254,Z2840⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3291,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1015,Z3915,Z1015,Z1015⟩,Z1758,Z2395⟩,⟨⟨Z443,Z3441,Z443,Z443⟩,⟨Z1196,Z3981,Z1196,Z1196⟩,Z1958,(R u57 Z2506 57)⟩,⟨⟨Z656,Z3627,Z656,Z656⟩,⟨Z1405,Z4049,Z1405,Z1405⟩,Z2156,Z2759⟩,⟨⟨Z860,Z3784,Z860,Z860⟩,⟨Z1553,Z4128,Z1553,Z1553⟩,Z2285,Z2888⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3319,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u6 Z1065 6),Z3931,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u52 Z1818 52),Z2419⟩,⟨⟨Z493,Z3495,Z493,Z493⟩,⟨Z1275,Z3999,Z1275,Z1275⟩,(R u71 Z1999 71),(R (R Z2593 u116 116) u122 122)⟩,⟨⟨(R u7 Z695 7),Z3665,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R Z1452 u61 61),Z4067,(R Z1452 u61 61),(R Z1452 u61 61)⟩,Z2205,Z2784⟩,⟨⟨Z892,Z3829,Z892,Z892⟩,⟨(R (R u32 Z1609 32) u64 64),Z4144,(R (R u32 Z1609 32) u64 64),(R (R u32 Z1609 32) u64 64)⟩,Z2333,(R (R (R Z3075 u58 58) u59 59) u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2466244 ok2466244)
