import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2464782 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 139104127639757) (lf 155653) (lf 155653)) (node (lf 55528894275619) (lf 3408241) (lf 55528894275619) (lf 55528894275619)) (lf 33539064504349) (lf 972894631594852500)) (node (node (lf 1433745) (lf 136904835801273) (lf 1433745) (lf 1433745)) (node (lf 58827026571307) (lf 1187847) (lf 58827026571307) (lf 58827026571307)) (lf 96716463925156082222497824) (lf 990912328639266970)) (node (node (lf 12282175639) (lf 3293455) (lf 12282175639) (lf 12282175639)) (node (lf 62125695672361) (lf 16644186232) (lf 62125695672361) (lf 62125695672361)) (lf 1646665) (lf 70925010313249)) (node (node (lf 14832378013) (lf 3408193) (lf 14832378013) (lf 14832378013)) (node (lf 66524279136309) (lf 128655343566906) (lf 66524279136309) (lf 66524279136309)) (lf 8707854109071898132676) (lf 66527500738601))) (node (node (node (lf 1089541) (lf 62129856929839) (lf 1089541) (lf 1089541)) (node (lf 6641602578041397330052) (lf 3375485) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 139101174472891) (lf 53332287332425)) (node (node (lf 1450129) (lf 16980476092) (lf 1450129) (lf 1450129)) (node (lf 837765199746654370) (lf 13422878792) (lf 837765199746654370) (lf 837765199746654370)) (lf 869298094524989600) (lf 68725718556701)) (node (node (lf 84122774184073) (lf 3522841) (lf 84122774184073) (lf 84122774184073)) (node (lf 12282405043) (lf 136349643374616) (lf 12282405043) (lf 12282405043)) (lf 128107668906181) (lf 15369789635)) (node (node (lf 10805829787) (lf 3539273) (lf 10805829787) (lf 10805829787)) (node (lf 101717107974313) (lf 123158724870216) (lf 101717107974313) (lf 101717107974313)) (lf 16040845519) (lf 1117024664621449416))) (node (node (node (lf 1368199) (lf 62129856716849) (lf 1368199) (lf 1368199)) (node (lf 819747502366670982) (lf 10200743941) (lf 819747502366670982) (lf 819747502366670982)) (lf 9298023808194401632412) (lf 15101272217)) (node (node (lf 29139004465171) (lf 70926621089857) (lf 29139004465171) (lf 29139004465171)) (node (lf 15906218155) (lf 16644104312) (lf 15906218155) (lf 15906218155)) (lf 46734412128323) (lf 139103053717661)) (node (node (lf 50031738724379) (lf 3195173) (lf 50031738724379) (lf 50031738724379)) (node (lf 1387139475112755220) (lf 100067638165556) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 12175328513094859710530) (lf 130307497681093)) (node (node (lf 53330676293661) (lf 3440987) (lf 53330676293661) (lf 53330676293661)) (node (lf 136902151184537) (lf 125358956118106) (lf 136902151184537) (lf 136902151184537)) (lf 132506252353741) (lf 131407411962059))) (node (node (node (lf 9887797121271134814212) (lf 1085498367919587504) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 101716168335525) (lf 14630469637) (lf 101716168335525) (lf 101716168335525)) (lf 106115691372703) (lf 52233044189259)) (node (node (lf 117108525703317) (lf 3514795) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879702695) (lf 13422960712) (lf 11879702695) (lf 11879702695)) (lf 125907840344261) (lf 15101321423)) (node (node (lf 981886983818403986) (lf 3375413) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1499191) (lf 116560447045686) (lf 1499191) (lf 1499191)) (lf 5436448837) (lf 13208364209916567142438)) (node (node (lf 1306066984232058915) (lf 3506533) (lf 1306066984232058915) (lf 1306066984232058915)) (node (lf 103916399583387) (lf 138553766936676) (lf 103916399583387) (lf 103916399583387)) (lf 51133264076821) (lf 68726792478765)))) (node (node (node (node (lf 548899) (lf 132507057823917) (lf 548899) (lf 548899)) (node (lf 55528894341157) (lf 3506545) (lf 55528894341157) (lf 55528894341157)) (lf 35738221977645) (lf 14564352151)) (node (node (lf 1695879) (lf 136904768684216) (lf 1695879) (lf 1695879)) (node (lf 58827831861283) (lf 10201653272) (lf 58827831861283) (lf 58827831861283)) (lf 96718788228421268019740704) (lf 53332555817037)) (node (node (lf 12282224791) (lf 3227925) (lf 12282224791) (lf 12282224791)) (node (lf 91882494582086001678942224) (lf 98966247473176) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 99135164195684672269221896) (lf 106390194929471084095537184)) (node (node (lf 8117414157133615939732) (lf 3522881) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 31339772715033) (lf 109964048269376) (lf 31339772715033) (lf 31339772715033)) (lf 6376005711) (lf 62129453998121))) (node (node (node (lf 565253) (lf 61030076833839) (lf 565253) (lf 565253)) (node (lf 56627600613411) (lf 3473789) (lf 56627600613411) (lf 56627600613411)) (lf 139100906021037) (lf 48933972287513)) (node (node (lf 1812111379) (lf 1949918) (lf 1812111379) (lf 1812111379)) (node (lf 3288703019) (lf 14630838362) (lf 3288703019) (lf 3288703019)) (lf 13356277955) (lf 123709890977949)) (node (node (lf 119309428007063) (lf 3277083) (lf 119309428007063) (lf 119309428007063)) (node (lf 12550856883) (lf 102265856147496) (lf 12550856883) (lf 12550856883)) (lf 8560226109437932765320) (lf 1053967672365564066)) (node (node (lf 10671579287) (lf 3342667) (lf 10671579287) (lf 10671579287)) (node (lf 106115288719513) (lf 131954818023496) (lf 106115288719513) (lf 106115288719513)) (lf 62128917192783) (lf 1117024664621220008))) (node (node (node (lf 79790579942186610048679940) (lf 62129454063665) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 26940786663461) (lf 12080021509) (lf 26940786663461) (lf 26940786663461)) (lf 35738356244535) (lf 123709622493385)) (node (node (lf 46731190542357) (lf 3187075) (lf 46731190542357) (lf 46731190542357)) (node (lf 12684992677) (lf 10201735192) (lf 12684992677) (lf 12684992677)) (lf 55530505183301) (lf 9298167940976811278492)) (node (node (lf 10404368998033204142098) (lf 3424553) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 103915996995749) (lf 116560312827956) (lf 103915996995749) (lf 103915996995749)) (lf 129206375243971) (lf 128108474179749)) (node (node (lf 106113677910173) (lf 3318163) (lf 106113677910173) (lf 106113677910173)) (node (lf 9150449853405433495704) (lf 136354072559706) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 8855446076609906966672) (lf 1071986469458493610))) (node (node (node (lf 1286277) (lf 1085497268139327664) (lf 1286277) (lf 1286277)) (node (lf 128105521160359) (lf 15301640197) (lf 128105521160359) (lf 128105521160359)) (lf 105015911309487) (lf 1558297154291458122)) (node (node (lf 7822122132367603810436) (lf 3211529) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12819226795) (lf 14630920282) (lf 12819226795) (lf 12819226795)) (lf 8412634141899923931268) (lf 14967070879)) (node (node (lf 1946378261) (lf 3506485) (lf 1946378261) (lf 1946378261)) (node (lf 105015642841239) (lf 12214648886) (lf 105015642841239) (lf 105015642841239)) (lf 7315628109) (lf 57731273498697)) (node (node (lf 15235063971) (lf 3424615) (lf 15235063971) (lf 15235063971)) (node (lf 102816351084699) (lf 16912449638) (lf 102816351084699) (lf 102816351084699)) (lf 1531272257522401300) (lf 68727060930637)))) (node (node (node (node (lf 1597573) (lf 139104127590573) (lf 1597573) (lf 1597573)) (node (lf 125905424130211) (lf 3408249) (lf 125905424130211) (lf 125905424130211)) (lf 68723839311901) (lf 14161600663)) (node (node (lf 927837191354318982) (lf 1711438235534458972) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129204361732267) (lf 12080701492) (lf 129204361732267) (lf 129204361732267)) (lf 106115691421857) (lf 68725718605909)) (node (node (lf 31338296188937) (lf 3211543) (lf 31338296188937) (lf 31338296188937)) (node (lf 132504104607919) (lf 109961363914776) (lf 132504104607919) (lf 132504104607919)) (lf 114912455614661) (lf 123710025212121)) (node (node (lf 6375612447) (lf 3227973) (lf 6375612447) (lf 6375612447)) (node (lf 31339638497305) (lf 125357211287616) (lf 31339638497305) (lf 31339638497305)) (lf 14027448519) (lf 132506789388457))) (node (node (node (lf 1613957) (lf 132507192090799) (lf 1613957) (lf 1613957)) (node (lf 56628003266595) (lf 57349) (lf 56628003266595) (lf 56628003266595)) (lf 139101174472885) (lf 66526963769369)) (node (node (lf 14161191059) (lf 15973728446) (lf 14161191059) (lf 14161191059)) (node (lf 7315267629) (lf 15301927012) (lf 7315267629) (lf 7315267629)) (lf 13624729795) (lf 139103053766861)) (node (node (lf 6789122479188201341064) (lf 3522845) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12550824083) (lf 119858042454056) (lf 12550824083) (lf 12550824083)) (lf 1663051) (lf 1603340847951945796)) (node (node (lf 14966579351) (lf 3375445) (lf 14966579351) (lf 14966579351)) (node (lf 136901614297241) (lf 123159530176596) (lf 136901614297241) (lf 136901614297241)) (lf 62128917192777) (lf 59930564976683))) (node (node (node (lf 6198790635083801870468) (lf 111225898279995991998988336) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 57727649128485) (lf 12482723845) (lf 57727649128485) (lf 57727649128485)) (lf 35738356211743) (lf 119311307448473)) (node (node (lf 83418980732527781374738436) (lf 3252619) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3288719403) (lf 12080783412) (lf 3288719403) (lf 3288719403)) (lf 97926681079912863791333380) (lf 53332690034767)) (node (node (lf 120409073885339) (lf 3195179) (lf 120409073885339) (lf 120409073885339)) (node (lf 103916265447573) (lf 12080431156) (lf 103916265447573) (lf 103916265447573)) (lf 129207314800843) (lf 1044961022799544484)) (node (node (lf 106113677893785) (lf 3473761) (lf 106113677893785) (lf 106113677893785)) (node (lf 34638576050203) (lf 128657893703776) (lf 34638576050203) (lf 34638576050203)) (lf 14295916739) (lf 62129722712165))) (node (node (node (lf 1679517) (lf 15168323762) (lf 1679517) (lf 1679517)) (node (lf 128105521160357) (lf 15704342533) (lf 128105521160357) (lf 128105521160357)) (lf 12819325087) (lf 122610379350219)) (node (node (lf 1237015) (lf 3244301) (lf 1237015) (lf 1237015)) (node (lf 16040583343) (lf 15302008932) (lf 16040583343) (lf 16040583343)) (lf 1630279) (lf 1826975)) (node (node (lf 6241624093) (lf 3391803) (lf 6241624093) (lf 6241624093)) (node (lf 855785096552530070) (lf 138550679928886) (lf 855785096552530070) (lf 855785096552530070)) (lf 14832738507) (lf 62129454243881)) (node (node (lf 12013887651) (lf 3441003) (lf 12013887651) (lf 12013887651)) (node (lf 846779546229620890) (lf 136355548954736) (lf 846779546229620890) (lf 846779546229620890)) (lf 121510330785941) (lf 110016824868412175078228012)))) (node (node (node (node (lf 1335443) (lf 9298240007367613317292) (lf 1335443) (lf 1335443)) (node (lf 99517413531813) (lf 3506553) (lf 99517413531813) (lf 99517413531813)) (lf 95509714816837451367415836) (lf 118761350283414)) (node (node (lf 401425) (lf 1711436585126035516) (lf 401425) (lf 401425)) (node (lf 102816082649251) (lf 12483354682) (lf 102816082649251) (lf 102816082649251)) (lf 869299194305118384) (lf 53332555767837)) (node (node (lf 84628054252196339615170568) (lf 3408153) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 7084346957107568115856) (lf 125354526933016) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 128107668906183) (lf 1013431976714698912)) (node (node (lf 4228112407) (lf 3408201) (lf 4228112407) (lf 4228112407)) (node (lf 66524816023593) (lf 136352327729216) (lf 66524816023593) (lf 66524816023593)) (lf 14966972619) (lf 136905372803273))) (node (node (node (lf 319495) (lf 16040943791) (lf 319495) (lf 319495)) (node (lf 100616656707747) (lf 139269) (lf 100616656707747) (lf 100616656707747)) (lf 139100905971869) (lf 16711885013)) (node (node (lf 7748434236364146507923) (lf 70926889525345) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 90673421238059478307651620) (lf 15704580202) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 8338874188302428700867) (lf 123709890928797)) (node (node (lf 7969822190145161576584) (lf 3359011) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 31339638464533) (lf 128654135607336) (lf 31339638464533) (lf 31339638464533)) (lf 50033081278531) (lf 13134568226422339960868)) (node (node (lf 53328528793625) (lf 3490133) (lf 53328528793625) (lf 53328528793625)) (node (lf 136901614280873) (lf 131955623329876) (lf 136901614280873) (lf 136901614280873)) (lf 132505178595529) (lf 1630363545428901930))) (node (node (node (lf 368657) (lf 132507192107217) (lf 368657) (lf 368657)) (node (lf 89464347790445215167578120) (lf 13422362629) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 106115691405495) (lf 136904298930329)) (node (node (lf 99516339626131) (lf 3350935) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228243495) (lf 12483436602) (lf 4228243495) (lf 4228243495)) (lf 117111747289283) (lf 15101321435)) (node (node (lf 120409073868947) (lf 3522863) (lf 120409073868947) (lf 120409073868947)) (node (lf 846777897163571348) (lf 138550545711156) (lf 846777897163571348) (lf 846777897163571348)) (lf 1053962173398221003) (lf 7449927751)) (node (node (lf 8265006124671624773776) (lf 3375461) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 105016045559987) (lf 15301656676) (lf 105016045559987) (lf 105016045559987)) (lf 1728659) (lf 68726792478821))) (node (node (node (lf 385041) (lf 205616728293430) (lf 385041) (lf 385041)) (node (lf 8560118005452542083208) (lf 16643981317) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1581121) (lf 999920078253867210)) (node (node (lf 100615582834835) (lf 3162383) (lf 100615582834835) (lf 100615582834835)) (node (lf 35737416622121) (lf 15704662122) (lf 35737416622121) (lf 35737416622121)) (lf 13490512067) (lf 53332689952801)) (node (node (lf 12684861595) (lf 3309885) (lf 12684861595) (lf 12684861595)) (node (lf 1515577) (lf 119859250413626) (lf 1515577) (lf 1515577)) (lf 15906513101) (lf 66528037642341)) (node (node (lf 29139809902627) (lf 3309933) (lf 29139809902627) (lf 29139809902627)) (lf 35738222026797) (lf 121510330671253) (lf 132507057873069))))) (node (node (node (node (node (lf 286725) (lf 139104127639725) (lf 286725) (lf 286725)) (node (lf 29140078370853) (lf 3441009) (lf 29140078370853) (lf 29140078370853)) (lf 68723570860085) (lf 990909030104334484)) (node (node (lf 1695889) (lf 16712007896) (lf 1695889) (lf 1695889)) (node (lf 58827831877675) (lf 1105937) (lf 58827831877675) (lf 58827831877675)) (lf 96718788228421268288241712) (lf 999919527894007962)) (node (node (lf 100615985488019) (lf 3326223) (lf 100615985488019) (lf 100615985488019)) (node (lf 62126769446957) (lf 16912449553) (lf 62126769446957) (lf 62126769446957)) (lf 44535120453701) (lf 53332287299617)) (node (node (lf 12684861589) (lf 3440961) (lf 12684861589) (lf 12684861589)) (node (lf 35737953558569) (lf 131953878499386) (lf 35737953558569) (lf 35737953558569)) (lf 1695823) (lf 57731139051561))) (node (node (node (lf 73733) (lf 62129856897103) (lf 73733) (lf 73733)) (node (lf 8412490009117514285188) (lf 3391869) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 103916399665325) (lf 66526963769429)) (node (node (lf 1712273) (lf 16980345020) (lf 1712273) (lf 1712273)) (node (lf 1053937981860438178) (lf 14227767303) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1597507) (lf 123709890978005)) (node (node (lf 101715094462613) (lf 3162395) (lf 101715094462613) (lf 101715094462613)) (node (lf 12550840499) (lf 138548666662936) (lf 12550840499) (lf 12550840499)) (lf 128106595131529) (lf 15369789603)) (node (node (lf 10805829783) (lf 3162443) (lf 10805829783) (lf 10805829783)) (node (lf 101717107974297) (lf 125357748158536) (lf 101717107974297) (lf 101717107974297)) (lf 1712209) (lf 1117024664621449384))) (node (node (node (lf 1630343) (lf 62129722695761) (lf 1630343) (lf 1630343)) (node (lf 819750800968704134) (lf 10201636888) (lf 819750800968704134) (lf 819750800968704134)) (lf 9298010295745849426076) (lf 16711885001)) (node (node (lf 46731190509587) (lf 70926620958785) (lf 46731190509587) (lf 46731190509587)) (node (lf 11879686309) (lf 16912449543) (lf 11879686309) (lf 11879686309)) (lf 55530505150531) (lf 9298167940976811344076)) (node (node (lf 50031738740763) (lf 3227941) (lf 50031738740763) (lf 50031738740763)) (node (lf 1387141674136010772) (lf 102266661453876) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 120410416455883) (lf 125909316706469)) (node (node (lf 53330676293657) (lf 3490139) (lf 53330676293657) (lf 53330676293657)) (node (lf 136901614182553) (lf 14630568026) (lf 136901614182553) (lf 136901614182553)) (lf 132506252353737) (lf 129207851638955))) (node (node (node (lf 1286289) (lf 8892402629997261095088) (lf 1286289) (lf 1286289)) (node (lf 128104447402149) (lf 14630821978) (lf 128104447402149) (lf 128104447402149)) (lf 12953575607) (lf 52233044189211)) (node (node (lf 117110136316053) (lf 3547567) (lf 117110136316053) (lf 117110136316053)) (node (lf 12819243183) (lf 14227767313) (lf 12819243183) (lf 12819243183)) (lf 125908377215173) (lf 15101321375)) (node (node (lf 981886983952621714) (lf 3391797) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 11437260579666835849238) (lf 119858981978166) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 6241787981) (lf 1908841)) (node (node (lf 11208532131) (lf 3539301) (lf 11208532131) (lf 11208532131)) (node (lf 105015911276715) (lf 15704342630) (lf 105015911276715) (lf 105015911276715)) (lf 48933972254741) (lf 68727060930661)))) (node (node (node (node (lf 9518817198302440767492) (lf 139104396091597) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88253503491431971867082756) (lf 3539313) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 35738221977629) (lf 14967054535)) (node (node (lf 1433759) (lf 136904768684216) (lf 1433759) (lf 1433759)) (node (lf 10994520702001000833058) (lf 11274616839) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 96718788228420168508112928) (lf 68725987057755)) (node (node (lf 6715326495144419672198) (lf 3277077) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 132503030849709) (lf 100065759117336) (lf 132503030849709) (lf 132503030849709)) (lf 99135754527523827993837576) (lf 106390194929471084095471648)) (node (node (lf 1302559) (lf 3547567) (lf 1302559) (lf 1302559)) (node (lf 35737953542185) (lf 116561118134336) (lf 35737953542185) (lf 35737953542185)) (lf 7449731147) (lf 66527500509225))) (node (node (node (lf 1122437) (lf 13503516619794991923246) (lf 1122437) (lf 1122437)) (node (lf 30239724216359) (lf 3506557) (lf 30239724216359) (lf 30239724216359)) (lf 139100906021021) (lf 66526426865689)) (node (node (lf 10134659219) (lf 1949886) (lf 10134659219) (lf 10134659219)) (node (lf 3020251173) (lf 15033171975) (lf 3020251173) (lf 3020251173)) (lf 13624713411) (lf 121510733455565)) (node (node (lf 101715631349909) (lf 3391773) (lf 101715631349909) (lf 101715631349909)) (node (lf 12282388643) (lf 105564391079976) (lf 12282388643) (lf 12282388643)) (lf 8560262138234951729288) (lf 1876069)) (node (node (lf 12819095707) (lf 3375437) (lf 12819095707) (lf 12819095707)) (node (lf 136902151184567) (lf 136352864600136) (lf 136902151184567) (lf 136902151184567)) (lf 53331750395977) (lf 1925227))) (node (node (node (lf 79791760533807327459983364) (lf 111225898279995991999184976) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 22542605918217) (lf 12080685108) (lf 22542605918217) (lf 22542605918217)) (lf 35738356244527) (lf 136904298930389)) (node (node (lf 46732801155093) (lf 3195139) (lf 46732801155093) (lf 46732801155093)) (node (lf 15906218149) (lf 11274616849) (lf 15906218149) (lf 15906218149)) (lf 55531042054213) (lf 9298154428528259072156)) (node (node (lf 102815008792731) (lf 3457321) (lf 102815008792731) (lf 102815008792731)) (node (lf 103915996995733) (lf 119858847760436) (lf 103915996995733) (lf 103915996995733)) (lf 129207314784459) (lf 130307497435301)) (node (node (lf 106113677910169) (lf 3375457) (lf 106113677910169) (lf 106113677910169)) (node (lf 9150449853405299277976) (lf 138553095848026) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 8855446076609906933904) (lf 1062978719843958954))) (node (node (node (lf 1417349) (lf 1859795) (lf 1417349) (lf 1417349)) (node (lf 128104447402121) (lf 15301910628) (lf 128104447402121) (lf 128104447402121)) (lf 105015911309471) (lf 1558297154291458074)) (node (node (lf 7822230218758660702340) (lf 3227913) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16040452267) (lf 15033171985) (lf 16040452267) (lf 16040452267)) (lf 8412670170696942895236) (lf 14967070927)) (node (node (lf 4093878299) (lf 3522869) (lf 4093878299) (lf 4093878299)) (node (lf 100617327796375) (lf 128655075131446) (lf 100617327796375) (lf 100617327796375)) (lf 100344827939109294114947140) (lf 57731273498665)) (node (node (lf 11476983971) (lf 3539303) (lf 11476983971) (lf 11476983971)) (node (lf 855787295844221098) (lf 131957099724906) (lf 855787295844221098) (lf 855787295844221098)) (lf 1531274456545656852) (lf 68727060930605)))) (node (node (node (node (lf 1204359) (lf 8855504637150434525356) (lf 1204359) (lf 1204359)) (node (lf 99517413499043) (lf 3424633) (lf 99517413499043) (lf 99517413499043)) (lf 68723570810925) (lf 14966907031)) (node (node (lf 1187857) (lf 1711438235534458940) (lf 1187857) (lf 1187857)) (node (lf 102815948431523) (lf 12214255623) (lf 102815948431523) (lf 102815948431523)) (lf 106115691389089) (lf 51133398294557)) (node (node (lf 48930482233353) (lf 3227927) (lf 48930482233353) (lf 48930482233353)) (node (lf 106114751766697) (lf 116558433779736) (lf 106114751766697) (lf 106114751766697)) (lf 128106595147973) (lf 1013431976714764496)) (node (node (lf 2080595991) (lf 3342661) (lf 2080595991) (lf 2080595991)) (node (lf 66524279119913) (lf 12885737536) (lf 66524279119913) (lf 66524279119913)) (lf 14966989007) (lf 136904835899593))) (node (node (node (lf 1105927) (lf 16175194319) (lf 1105927) (lf 1105927)) (node (lf 56628540203047) (lf 1105925) (lf 56628540203047) (lf 56628540203047)) (lf 139101174472877) (lf 66526426767385)) (node (node (lf 10403111059) (lf 70926889590897) (lf 10403111059) (lf 10403111059)) (node (lf 4094009381) (lf 835591) (lf 4094009381) (lf 4094009381)) (lf 15235342531) (lf 139103053766813)) (node (node (lf 7969714099905612644488) (lf 3359007) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 6863008549520194945170) (lf 123156577386536) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 50033081294923) (lf 1603340847951945764)) (node (node (lf 14966841503) (lf 3391829) (lf 14966841503) (lf 14966841503)) (node (lf 106115288703145) (lf 125358553464916) (lf 106115288703145) (lf 106115288703145)) (lf 101553901350691461298487312) (lf 1630363545496281162))) (node (node (node (lf 7379382255801213173892) (lf 111225898279995991730552880) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 57727112224777) (lf 12483338298) (lf 57727112224777) (lf 57727112224777)) (lf 34638576148527) (lf 136903762026649)) (node (node (lf 83418980840616371454885892) (lf 3260675) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 4228259887) (lf 12214255633) (lf 4228259887) (lf 4228259887)) (lf 112713432342723) (lf 53332690034719)) (node (node (lf 102815008776339) (lf 3309867) (lf 102815008776339) (lf 102815008776339)) (node (lf 101716973625493) (lf 128654940913716) (lf 101716973625493) (lf 101716973625493)) (lf 129207314768067) (lf 1062975421309026468)) (node (node (lf 123708011454617) (lf 3490145) (lf 123708011454617) (lf 123708011454617)) (node (lf 1414164371881812010) (lf 131956428636256) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 14295916691) (lf 68727060930667))) (node (node (node (lf 1679533) (lf 991335) (lf 1679533) (lf 1679533)) (node (lf 6789194545579406164104) (lf 15704563818) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 12819292335) (lf 121510733439179)) (node (node (lf 30238247673875) (lf 3260685) (lf 30238247673875) (lf 30238247673875)) (node (lf 8781505959783715651750) (lf 835601) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 56630151028807) (lf 1843297)) (node (node (lf 85837127663781805736280084) (lf 3440955) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 828762948696850582) (lf 105565599039546) (lf 828762948696850582) (lf 828762948696850582)) (lf 15906480331) (lf 66527500755017)) (node (node (lf 15235113123) (lf 3457387) (lf 15235113123) (lf 15235113123)) (node (lf 855786745484361882) (lf 138554572243056) (lf 855786745484361882) (lf 855786745484361882)) (lf 121510599237829) (lf 132507057873125)))) (node (node (node (node (lf 1597587) (lf 1957999) (lf 1597587) (lf 1597587)) (node (lf 125905692598437) (lf 3539321) (lf 125905692598437) (lf 125905692598437)) (lf 106115557187765) (lf 122060287819926)) (node (node (lf 663569) (lf 14020102025498287898684) (lf 663569) (lf 663569)) (node (lf 129204361715875) (lf 12885426183) (lf 129204361715875) (lf 129204361715875)) (lf 869299194305118368) (lf 68725987057741)) (node (node (lf 84628054252200188107210760) (lf 3424537) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8855234388183685070992) (lf 10201382936) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 128106595147913) (lf 1013431976446263456)) (node (node (lf 6375596055) (lf 3424585) (lf 6375596055) (lf 6375596055)) (node (lf 66524816023577) (lf 138551351017536) (lf 66524816023577) (lf 66524816023577)) (lf 16040714443) (lf 136905372803241))) (node (node (node (lf 581639) (lf 1080995317913600174) (lf 581639) (lf 581639)) (node (lf 100617059377319) (lf 1187845) (lf 100617059377319) (lf 100617059377319)) (lf 7084401006900703232156) (lf 14564368537)) (node (node (lf 1220629) (lf 70926889525313) (lf 1220629) (lf 1220629)) (node (lf 11879686315) (lf 16107044871) (lf 11879686315) (lf 11879686315)) (lf 1613893) (lf 139103322218701)) (node (node (lf 7969822190145161560200) (lf 3391779) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 33538661720085) (lf 131952670539816) (lf 33538661720085) (lf 33538661720085)) (lf 58829979639883) (lf 130307766132963)) (node (node (lf 53330676293663) (lf 3539285) (lf 53330676293663) (lf 53330676293663)) (node (lf 136901614280857) (lf 136353669906516) (lf 136901614280857) (lf 136901614280857)) (lf 132506252353743) (lf 131407546245347))) (node (node (node (lf 630801) (lf 132507192074449) (lf 630801) (lf 630801)) (node (lf 89464347826474012186542088) (lf 13422862408) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 106115691405487) (lf 136903761928345)) (node (node (lf 117108525670547) (lf 3416479) (lf 117108525670547) (lf 117108525670547)) (node (lf 7449600047) (lf 12885426193) (lf 7449600047) (lf 7449600047)) (lf 125907840311491) (lf 15101321423)) (node (node (lf 837756402579759250) (lf 3178801) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 828761849185206420) (lf 102266795671606) (lf 828761849185206420) (lf 828761849185206420)) (lf 1679437) (lf 7449927719)) (node (node (lf 8265006124671624741008) (lf 3391845) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 105016045559979) (lf 128658162139236) (lf 105016045559979) (lf 105016045559979)) (lf 14698569923) (lf 59930565189709))) (node (node (node (lf 647185) (lf 2039929) (lf 647185) (lf 647185)) (node (lf 8560118009301034123400) (lf 16644087928) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 70922862583841) (lf 8191345281055680184474)) (node (node (lf 10268893331) (lf 3211535) (lf 10268893331) (lf 10268893331)) (node (lf 62125695688745) (lf 16107044881) (lf 62125695688745) (lf 62125695688745)) (lf 13893181639) (lf 70925010329633)) (node (node (lf 14832345243) (lf 3309887) (lf 14832345243) (lf 14832345243)) (node (lf 35737953558581) (lf 123157785346106) (lf 35737953558581) (lf 35737953558581)) (lf 14832738501) (lf 62129454227529)) (node (node (lf 55528088969251) (lf 3285391) (lf 55528088969251) (lf 55528088969251)) (lf 35738222026781) (lf 990910679573217476) (lf 139104127639781))))) (node (node (node (node (node (lf 286739) (lf 139104396091621) (lf 286739) (lf 286739)) (node (lf 55528357437477) (lf 3457393) (lf 55528357437477) (lf 55528357437477)) (lf 68723570860077) (lf 990910679573102740)) (node (node (lf 1302663) (lf 16712007864) (lf 1302663) (lf 1302663)) (node (lf 58827026554915) (lf 1187975) (lf 58827026554915) (lf 58827026554915)) (lf 96718788228421268288241696) (lf 1810525)) (node (node (lf 10671546515) (lf 3178773) (lf 10671546515) (lf 10671546515)) (node (lf 62126769446953) (lf 16912621692) (lf 62126769446953) (lf 62126769446953)) (lf 44535120437257) (lf 106390194929471084095537232)) (node (node (lf 14832345237) (lf 3473729) (lf 14832345237) (lf 14832345237)) (node (lf 35737953558553) (lf 136351925076026) (lf 35737953558553) (lf 35737953558553)) (lf 5436465227) (lf 66528037642313))) (node (node (node (lf 172037) (lf 62129856897071) (lf 172037) (lf 172037)) (node (lf 8412526040113556504708) (lf 3416479) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 103916399665309) (lf 53332287332377)) (node (node (lf 1204243) (lf 139104060407996) (lf 1204243) (lf 1204243)) (node (lf 1053944579064430763) (lf 14228185172) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 5033730115) (lf 123709890977997)) (node (node (lf 101715631349911) (lf 3195163) (lf 101715631349911) (lf 101715631349911)) (node (lf 12148170915) (lf 98967321215016) (lf 12148170915) (lf 12148170915)) (lf 8560262142083443769540) (lf 15772442819)) (node (node (lf 12819112095) (lf 3195211) (lf 12819112095) (lf 12819112095)) (node (lf 136901614297269) (lf 13422608456) (lf 136901614297269) (lf 136901614297269)) (lf 53331750412365) (lf 1080992018976014504))) (node (node (node (lf 1122313) (lf 70926084186161) (lf 1122313) (lf 1122313)) (node (lf 819750800901554310) (lf 11274616837) (lf 819750800901554310) (lf 819750800901554310)) (lf 9298023808193998979228) (lf 14564270233)) (node (node (lf 46732801122323) (lf 70926084087873) (lf 46732801122323) (lf 46732801122323)) (node (lf 12685025453) (lf 16912539772) (lf 12685025453) (lf 12685025453)) (lf 55531042021443) (lf 8265136760400524181660)) (node (node (lf 50031738707987) (lf 3227943) (lf 50031738707987) (lf 50031738707987)) (node (lf 11363464596172608667668) (lf 105565196386356) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 129206509478091) (lf 130307766132933)) (node (node (lf 87045020344130017658339344) (lf 3539291) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 7084382990303170461848) (lf 128657491050586) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 8265082710607389065360) (lf 1071986469458690250))) (node (node (node (lf 1417361) (lf 1085498367919390896) (lf 1417361) (lf 1417361)) (node (lf 97318121824393) (lf 15033171973) (lf 97318121824393) (lf 97318121824393)) (lf 12953575599) (lf 51133398212635)) (node (node (lf 117110136348821) (lf 3383707) (lf 117110136348821) (lf 117110136348821)) (node (lf 16040468655) (lf 14228267092) (lf 16040468655) (lf 16040468655)) (lf 125908377247941) (lf 14967070927)) (node (node (lf 1286173) (lf 3424565) (lf 1286173) (lf 1286173)) (node (lf 105015777091763) (lf 123157516910646) (lf 105015777091763) (lf 105015777091763)) (lf 7315529805) (lf 62129454243941)) (node (node (lf 11476967587) (lf 3359079) (lf 11476967587) (lf 11476967587)) (node (lf 105015911276699) (lf 16107044966) (lf 105015911276699) (lf 105015911276699)) (lf 1531274456747122756) (lf 62129722662989)))) (node (node (node (node (lf 1204357) (lf 139104396091565) (lf 1204357) (lf 1204357)) (node (lf 88255274378863047984037892) (lf 3252619) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 68723839311925) (lf 14967054487)) (node (node (lf 1695903) (lf 2072701) (lf 1695903) (lf 1695903)) (node (lf 10994736874783114616866) (lf 11275395112) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 106115691421881) (lf 53332555816989)) (node (node (lf 1253401) (lf 3326229) (lf 1253401) (lf 1253401)) (node (lf 106114751783081) (lf 102264782405656) (lf 106114751783081) (lf 106114751783081)) (lf 99135754527527676485877768) (lf 106390194929471083827036192)) (node (node (lf 2214846491) (lf 3457347) (lf 2214846491) (lf 2214846491)) (node (lf 35737953542169) (lf 119859653066816) (lf 35737953542169) (lf 35737953542169)) (lf 6375989319) (lf 136905372803301))) (node (node (node (lf 1220741) (lf 16175194347) (lf 1220741) (lf 1220741)) (node (lf 56628003282983) (lf 3539325) (lf 56628003282983) (lf 56628003282983)) (lf 106115557138605) (lf 66526963769417)) (node (node (lf 10403094675) (lf 1818814) (lf 10403094675) (lf 10403094675)) (node (lf 3288703013) (lf 15033491552) (lf 3288703013) (lf 3288703013)) (lf 14161584323) (lf 139103053766869)) (node (node (lf 101715094446217) (lf 3440925) (lf 101715094446217) (lf 101715094446217)) (node (lf 12282388627) (lf 109962437656616) (lf 12282388627) (lf 12282388627)) (lf 8560262142083443769480) (lf 57731139018789)) (node (node (lf 14966579355) (lf 3440973) (lf 14966579355) (lf 14966579355)) (node (lf 101717107875993) (lf 138551887888456) (lf 101717107875993) (lf 101717107875993)) (lf 62127843418185) (lf 61030211084363))) (node (node (node (lf 79791760605864921497911300) (lf 111225898279995991999184944) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 31339370061861) (lf 12214255621) (lf 31339370061861) (lf 31339370061861)) (lf 35738356244511) (lf 123709622493337)) (node (node (lf 46732801187861) (lf 3219847) (lf 46732801187861) (lf 46732801187861)) (node (lf 15906349229) (lf 11275477032) (lf 15906349229) (lf 15906349229)) (lf 55531042086981) (lf 9298167940976408625308)) (node (node (lf 120407194837147) (lf 3522857) (lf 120407194837147) (lf 120407194837147)) (node (lf 99517816152213) (lf 123157382692916) (lf 99517816152213) (lf 99517816152213)) (lf 120410416439491) (lf 1062977070778040516)) (node (node (lf 123705863954585) (lf 3408225) (lf 123705863954585) (lf 123705863954585)) (node (lf 1531963) (lf 125359358771296) (lf 1531963) (lf 1531963)) (lf 1745107) (lf 1071985919098699946))) (node (node (node (lf 1679493) (lf 1859763) (lf 1679493) (lf 1679493)) (node (lf 101716705222821) (lf 835589) (lf 101716705222821) (lf 101716705222821)) (lf 12819325111) (lf 12765570287955624935450)) (node (node (lf 7822230220957683957892) (lf 3178765) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12819226791) (lf 15033573472) (lf 12819226791) (lf 12819226791)) (lf 8412670172895966150788) (lf 14967070879)) (node (node (lf 2214830101) (lf 3424567) (lf 2214830101) (lf 2214830101)) (node (lf 105015642742935) (lf 131953610063926) (lf 105015642742935) (lf 105015642742935)) (lf 14027432139) (lf 66528037642343)) (node (node (lf 12013854883) (lf 3359083) (lf 12013854883) (lf 12013854883)) (node (lf 855787295844221082) (lf 136355146301546) (lf 855787295844221082) (lf 855787295844221082)) (lf 12544200349672429617172) (lf 68726792429645)))) (node (node (node (node (lf 1335431) (lf 9298240007368015970476) (lf 1335431) (lf 1335431)) (node (lf 125905692565667) (lf 3449251) (lf 125905692565667) (lf 125905692565667)) (lf 68723570810909) (lf 122060287918278)) (node (node (lf 139273) (lf 1711438235534327868) (lf 139273) (lf 139273)) (node (lf 129204227498147) (lf 12214919222) (lf 129204227498147) (lf 129204227498147)) (lf 106115557171361) (lf 53332555767885)) (node (node (lf 84626873552489231146975240) (lf 3277079) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 132504104607917) (lf 119856968712216) (lf 132504104607917) (lf 132504104607917)) (lf 110514274869385) (lf 8302034753247350751392)) (node (node (lf 4228112411) (lf 3162439) (lf 4228112411) (lf 4228112411)) (node (lf 66524279119897) (lf 128655746220096) (lf 66524279119897) (lf 66524279119897)) (lf 16040730831) (lf 136904835899561))) (node (node (node (lf 73735) (lf 16175194287) (lf 73735) (lf 73735)) (node (lf 88858040197222780681601030) (lf 1089543) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 139101174472861) (lf 15101272277)) (node (node (lf 12013723795) (lf 70926889590881) (lf 12013723795) (lf 12013723795)) (node (lf 7315234853) (lf 1106022) (lf 7315234853) (lf 7315234853)) (lf 14161633475) (lf 123709890928845)) (node (node (lf 7969822190145161576596) (lf 3211553) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1482805) (lf 125355600674856) (lf 1482805) (lf 1482805)) (lf 50032947060803) (lf 1603338648727093284)) (node (node (lf 8191210140627843104918) (lf 3424597) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 136902151184565) (lf 14227914836) (lf 136902151184565) (lf 136902151184565)) (lf 132505178595533) (lf 1630363545496281130))) (node (node (node (lf 7379454313395251101828) (lf 111225898279994892218925104) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 89462576903014139050622984) (lf 12885426181) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 34638576148511) (lf 136904298930377)) (node (node (lf 99516071190675) (lf 3318163) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449485359) (lf 12215001142) (lf 7449485359) (lf 7449485359)) (lf 117111478853827) (lf 1576312652513787934)) (node (node (lf 120407194820755) (lf 3391789) (lf 120407194820755) (lf 120407194820755)) (node (lf 103915996881045) (lf 131953475846196) (lf 103915996881045) (lf 103915996881045)) (lf 981897982156300482) (lf 1062977070777794724)) (node (node (lf 7084274890716363292816) (lf 3514795) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 1414164371881811994) (lf 136354475212896) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 1794259) (lf 62129722712141))) (node (node (node (lf 918828892453732484) (lf 991287) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560118009301034123428) (lf 16107044869) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 12819292319) (lf 121510733439131)) (node (node (lf 30238650343447) (lf 3293453) (lf 30238650343447) (lf 30238650343447)) (node (lf 1450033) (lf 1187942) (lf 1450033) (lf 1450033)) (lf 12027628456416746422278) (lf 53332690018385)) (node (node (lf 10805813403) (lf 3522875) (lf 10805813403) (lf 10805813403)) (node (lf 855785096552431766) (lf 109963645616186) (lf 855785096552431766) (lf 855785096552431766)) (lf 14027432133) (lf 66527500754985)) (node (node (lf 8338730055520019054755) (lf 3506539) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1548349) (lf 138555109113976) (lf 1548349) (lf 1548349)) (lf 121510599237781) (lf 139104396091627)))) (node (node (node (node (lf 1597603) (lf 62129856929895) (lf 1597603) (lf 1597603)) (node (lf 125906229469349) (lf 3187075) (lf 125906229469349) (lf 125906229469349)) (lf 106115557187757) (lf 122059885166742)) (node (node (lf 1187977) (lf 139104127525053) (lf 1187977) (lf 1187977)) (node (lf 129205167055019) (lf 12886007872) (lf 129205167055019) (lf 129205167055019)) (lf 869299194305052832) (lf 68725987057693)) (node (node (lf 84628054252200188107194376) (lf 3473689) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8855301943827497320592) (lf 128653061865496) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 128107132035269) (lf 1013430876934635680)) (node (node (lf 6375858207) (lf 3457353) (lf 6375858207) (lf 6375858207)) (node (lf 66524279021593) (lf 116561655005256) (lf 66524279021593) (lf 66524279021593)) (lf 14966972615) (lf 132506789159081))) (node (node (node (lf 1122439) (lf 1974385) (lf 1122439) (lf 1122439)) (node (lf 100617059360931) (lf 1089553) (lf 100617059360931) (lf 100617059360931)) (lf 9298023808194401697964) (lf 15101272265)) (node (node (lf 29138736029715) (lf 70926889394241) (lf 29138736029715) (lf 29138736029715)) (node (lf 11611234469) (lf 16107233392) (lf 11611234469) (lf 11611234469)) (lf 46734143692867) (lf 139103322218653)) (node (node (lf 1269787) (lf 3424547) (lf 1269787) (lf 1269787)) (node (lf 1387141674337476644) (lf 136350717116456) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 58829979607107) (lf 128108474425541)) (node (node (lf 35736342732825) (lf 3359067) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115288604825) (lf 138552693194836) (lf 106115288604825) (lf 106115288604825)) (lf 123709085556937) (lf 131407546245291))) (node (node (node (lf 237573) (lf 132507057856721) (lf 237573) (lf 237573)) (node (lf 89464347826477860678582280) (lf 14227767301) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 12953575611) (lf 9150593986187708924056)) (node (node (lf 117110136283283) (lf 3449251) (lf 117110136283283) (lf 117110136283283)) (node (lf 91277957943850287122169894) (lf 12886089792) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 125908377182403) (lf 1843423)) (node (node (lf 981871590655615122) (lf 3211569) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 846776247694688404) (lf 105565330604086) (lf 846776247694688404) (lf 846776247694688404)) (lf 5167996997) (lf 61029808136231)) (node (node (lf 1335331) (lf 3424613) (lf 1335331) (lf 1335331)) (node (lf 105016045559963) (lf 131956697071716) (lf 105016045559963) (lf 105016045559963)) (lf 14698569875) (lf 59930565189677))) (node (node (node (lf 9961593105864873607174) (lf 8121032761) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560118009301034107016) (lf 16912449541) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 35738222010401) (lf 999920078253867162)) (node (node (lf 100615985504407) (lf 3244303) (lf 100615985504407) (lf 100615985504407)) (node (lf 62126769446959) (lf 16107315312) (lf 62126769446959) (lf 62126769446959)) (lf 13893165251) (lf 70925010313297)) (node (node (lf 10805813397) (lf 3350935) (lf 10805813397) (lf 10805813397)) (node (lf 31339772813353) (lf 125356808634426) (lf 31339772813353) (lf 31339772813353)) (lf 15906480325) (lf 62129454227497)) (node (node (lf 29140078338083) (lf 3342703) (lf 29140078338083) (lf 29140078338083)) (lf 68723839311931) (lf 8117540287063797563540) (lf 130307900350669))))) (node (node (node (node (node (lf 548883) (lf 132507057823949) (lf 548883) (lf 548883)) (node (lf 55528894308389) (lf 3482023) (lf 55528894308389) (lf 55528894308389)) (lf 68723570860061) (lf 14967054547)) (node (node (lf 1433735) (lf 16711876792) (lf 1433735) (lf 1433735)) (node (lf 58827831894059) (lf 10200743943) (lf 58827831894059) (lf 58827831894059)) (lf 96718788228421268288176160) (lf 53332555817045)) (node (node (lf 12282159251) (lf 3195157) (lf 12282159251) (lf 12282159251)) (node (lf 91880723694654925561987088) (lf 92369177608216) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 99135754527527676485877828) (lf 106389051217826615441096736)) (node (node (lf 14832607389) (lf 3506497) (lf 14832607389) (lf 14832607389)) (node (lf 66524816023607) (lf 138550948364346) (lf 66524816023607) (lf 66524816023607)) (lf 5436465223) (lf 66528037642281))) (node (node (node (lf 303109) (lf 61030076833871) (lf 303109) (lf 303109)) (node (lf 1368103) (lf 3441021) (lf 1368103) (lf 1368103)) (lf 139100906021045) (lf 66526426865737)) (node (node (lf 1543675923) (lf 16040845503) (lf 1543675923) (lf 1543675923)) (node (lf 1417261) (lf 14630469639) (lf 1417261) (lf 1417261)) (lf 1450199766641705027) (lf 139103322218715)) (node (node (lf 119307817394327) (lf 3244315) (lf 119307817394327) (lf 119307817394327)) (node (lf 12148170899) (lf 100066832859176) (lf 12148170899) (lf 12148170899)) (lf 7969930299079227113608) (lf 15772442787)) (node (node (lf 14966595743) (lf 3244363) (lf 14966595743) (lf 14966595743)) (node (lf 106115288719529) (lf 128656283091016) (lf 106115288719529) (lf 106115288719529)) (lf 53331750412361) (lf 1117020815994978472))) (node (node (node (lf 40134926082057) (lf 62129722499121) (lf 40134926082057) (lf 40134926082057)) (node (lf 1384489) (lf 11275378728) (lf 1384489) (lf 1384489)) (lf 1564735) (lf 16711884953)) (node (node (lf 29139004497941) (lf 3162371) (lf 29139004497941) (lf 29139004497941)) (node (lf 15906250925) (lf 10200743953) (lf 15906250925) (lf 15906250925)) (lf 46734412161093) (lf 9298167940976811344028)) (node (node (lf 10404224882845128286226) (lf 3408169) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 103916265447603) (lf 109963242962996) (lf 103916265447603) (lf 103916265447603)) (lf 120410282221763) (lf 130307766132901)) (node (node (lf 87046200935750735069642768) (lf 3277151) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 9150449853405433594024) (lf 131956025983066) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 8855378520966094717072) (lf 1071986469458690218))) (node (node (node (lf 1679505) (lf 1085498367650955440) (lf 1679505) (lf 1679505)) (node (lf 128104984289447) (lf 15033475168) (lf 128104984289447) (lf 128104984289447)) (lf 12953575583) (lf 52232909840411)) (node (node (lf 6641530511650192507012) (lf 3178761) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11745452199) (lf 14630469649) (lf 11745452199) (lf 11745452199)) (lf 7822338331541218279556) (lf 1827035)) (node (node (lf 2214830107) (lf 3473717) (lf 2214830107) (lf 2214830107)) (node (lf 105015777091735) (lf 125356540198966) (lf 105015777091735) (lf 105015777091735)) (lf 6241755205) (lf 66527500755045)) (node (node (lf 12013838499) (lf 3408231) (lf 12013838499) (lf 12013838499)) (node (lf 105015911211163) (lf 16643981414) (lf 105015911211163) (lf 105015911211163)) (lf 1531274456747122708) (lf 62129722662957)))) (node (node (node (node (lf 1335429) (lf 139104127590605) (lf 1335429) (lf 1335429)) (node (lf 99517145063587) (lf 3309943) (lf 99517145063587) (lf 99517145063587)) (lf 68723839311917) (lf 14967005335)) (node (node (lf 1695919) (lf 68726792364093) (lf 1695919) (lf 1695919)) (node (lf 102816082665643) (lf 12080021511) (lf 102816082665643) (lf 102816082665643)) (lf 106115691421873) (lf 51133398294605)) (node (node (lf 48932092846103) (lf 3162391) (lf 48932092846103) (lf 48932092846103)) (node (lf 132503030849705) (lf 105563317338136) (lf 132503030849705) (lf 132503030849705)) (lf 99135754527527676485861384) (lf 106390194929469984315408416)) (node (node (lf 4228128799) (lf 3178821) (lf 4228128799) (lf 4228128799)) (node (lf 66524816023605) (lf 123158187999296) (lf 66524816023605) (lf 66524816023605)) (lf 14027448523) (lf 132506789388489))) (node (node (node (lf 1351813) (lf 132507192090831) (lf 1351813) (lf 1351813)) (node (lf 56628540153895) (lf 3383707) (lf 56628540153895) (lf 56628540153895)) (lf 106115557138589) (lf 53332287234073)) (node (node (lf 12013707411) (lf 15973728446) (lf 12013707411) (lf 12013707411)) (node (lf 4094042157) (lf 15301640199) (lf 4094042157) (lf 4094042157)) (lf 15235326147) (lf 121510733455517)) (node (node (lf 119307280490633) (lf 3490077) (lf 119307280490633) (lf 119307280490633)) (node (lf 12550824099) (lf 116559507521576) (lf 12550824099) (lf 12550824099)) (lf 8560262142083443753096) (lf 59930162274341)) (node (node (lf 12819095703) (lf 3342673) (lf 12819095703) (lf 12819095703)) (node (lf 136901614297257) (lf 119860995244116) (lf 136901614297257) (lf 136901614297257)) (lf 62128917192781) (lf 61030211084331))) (node (node (node (lf 110512261243017) (lf 111225344864161882050265136) (lf 110512261243017) (lf 110512261243017)) (node (lf 26940786647049) (lf 12214902838) (lf 26940786647049) (lf 26940786647049)) (lf 35738356211759) (lf 136903762026697)) (node (node (lf 83417800140907063963435012) (lf 3227907) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1433647) (lf 12080021521) (lf 1433647) (lf 1433647)) (lf 97926090784102505085681668) (lf 1826911)) (node (node (lf 102814874558611) (lf 3162411) (lf 102814874558611) (lf 102814874558611)) (node (lf 103916265447589) (lf 125356405981236) (lf 103916265447589) (lf 103916265447589)) (lf 129206509461699) (lf 1062977070778040484)) (node (node (lf 123708011454623) (lf 3440993) (lf 123708011454623) (lf 123708011454623)) (node (lf 34638710399003) (lf 15033221216) (lf 34638710399003) (lf 34638710399003)) (lf 14698586323) (lf 1941613))) (node (node (node (lf 1417373) (lf 1728691) (lf 1417373) (lf 1417373)) (node (lf 101716168319113) (lf 1089638) (lf 101716168319113) (lf 101716168319113)) (lf 12819325103) (lf 1558296054712582170)) (node (node (lf 7822230220957885309060) (lf 3195149) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16040452263) (lf 15301640209) (lf 16040452263) (lf 16040452263)) (lf 8412670172896167501956) (lf 1827023)) (node (node (lf 6241361941) (lf 3359035) (lf 6241361941) (lf 6241361941)) (node (lf 855785096552530086) (lf 136351656640566) (lf 855785096552530086) (lf 855785096552530086)) (lf 13758980293) (lf 62129454243913)) (node (node (lf 15235080355) (lf 3391851) (lf 15235080355) (lf 15235080355)) (node (lf 855787295844155546) (lf 138554169589866) (lf 855787295844155546) (lf 855787295844155546)) (lf 119311307530437) (lf 68726792429613)))) (node (node (node (node (lf 1597575) (lf 9298226494919463764140) (lf 1597575) (lf 1597575)) (node (lf 125906229436579) (lf 3473785) (lf 125906229436579) (lf 125906229436579)) (lf 95509714830349899919622172) (lf 122060287918230)) (node (node (lf 270353) (lf 14020102025498287898684) (lf 270353) (lf 270353)) (node (lf 129205167038635) (lf 12482723847) (lf 129205167038635) (lf 129205167038635)) (lf 7121298999747529801888) (lf 68725987057749)) (node (node (lf 84628054252200188107210772) (lf 3293463) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 132504104607913) (lf 123155503644696) (lf 132504104607913) (lf 132504104607913)) (lf 128107132035271) (lf 1013431976714764448)) (node (node (lf 6375596059) (lf 3375433) (lf 6375596059) (lf 6375596059)) (node (lf 35737953443865) (lf 131954281152576) (lf 35737953443865) (lf 35737953443865)) (lf 13893198023) (lf 128108474212521))) (node (node (node (lf 188423) (lf 16040943823) (lf 188423) (lf 188423)) (node (lf 96218610196643) (lf 1106053) (lf 96218610196643) (lf 96218610196643)) (lf 139100905971885) (lf 14564368585)) (node (node (lf 12013756563) (lf 70926889590849) (lf 12013756563) (lf 12013756563)) (node (lf 7315365933) (lf 15704342535) (lf 7315365933) (lf 7315365933)) (lf 15235375299) (lf 139103322218709)) (node (node (lf 7969822186296669536392) (lf 3277089) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 33538930286629) (lf 11275124776) (lf 33538930286629) (lf 33538930286629)) (lf 58829979623499) (lf 1603340847750348836)) (node (node (lf 1318945) (lf 3473749) (lf 1318945) (lf 1318945)) (node (lf 101716973658265) (lf 128657088397396) (lf 101716973658265) (lf 101716973658265)) (lf 123709085573321) (lf 1630362445917274154))) (node (node (node (lf 237585) (lf 132507192107241) (lf 237585) (lf 237585)) (node (lf 89464347826477860678582308) (lf 12885991488) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 11732412989545260630046) (lf 123709622395033)) (node (node (lf 117108257235091) (lf 3326211) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228243499) (lf 12482723857) (lf 4228243499) (lf 4228243499)) (lf 125907571876035) (lf 15101321435)) (node (node (lf 120409073901723) (lf 3440941) (lf 120409073901723) (lf 120409073901723)) (node (lf 846777897163571364) (lf 136351522422836) (lf 846777897163571364) (lf 846777897163571364)) (lf 1053955576194228418) (lf 7449944167)) (node (node (lf 8264866511433774596240) (lf 3539297) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 1414163272302936090) (lf 138553498501216) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 1728707) (lf 62129722712109))) (node (node (node (lf 253969) (lf 843831) (lf 253969) (lf 253969)) (node (lf 8560081976655523119240) (lf 16107217008) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 7084410014100092207262) (lf 122610245066955)) (node (node (lf 10256632915856606773254) (lf 3326221) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 62125695688749) (lf 15704342545) (lf 62125695688749) (lf 62125695688749)) (lf 113812943986883) (lf 53332690018337)) (node (node (lf 10537361557) (lf 3277117) (lf 10537361557) (lf 10537361557)) (node (lf 855784546461073558) (lf 116560715481146) (lf 855784546461073558) (lf 855784546461073558)) (lf 14832771277) (lf 57731273269289)) (node (node (lf 1351717) (lf 3539307) (lf 1351717) (lf 1351717)) (lf 35738222026805) (lf 119311307415701) (lf 132507057873101)))) (node (node (node (node (lf 873787397950718084) (lf 62129856929871) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125906229502117) (lf 3219847) (lf 125906229502117) (lf 125906229502117)) (lf 106115557187741) (lf 1777753)) (node (node (lf 1319057) (lf 16980476124) (lf 1319057) (lf 1319057)) (node (lf 129205167022243) (lf 13422362631) (lf 129205167022243) (lf 129205167022243)) (lf 869299194036617376) (lf 68725718556749)) (node (node (lf 88520954929301) (lf 3490073) (lf 88520954929301) (lf 88520954929301)) (node (lf 8855301943827363070096) (lf 131951596797976) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 114912455598217) (lf 15772459235)) (node (node (lf 86441664369572614550798358) (lf 3490121) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 106115288719541) (lf 119860189937736) (lf 106115288719541) (lf 106115288719541)) (lf 16040714439) (lf 136904835670185))) (node (node (node (lf 1237127) (lf 62129856946257) (lf 1237127) (lf 1237127)) (node (lf 783718705347707014) (lf 1187973) (lf 783718705347707014) (lf 783718705347707014)) (lf 9298023808194401697948) (lf 16711950553)) (node (node (lf 46730922074131) (lf 70926621089889) (lf 46730922074131) (lf 46730922074131)) (node (lf 12684992683) (lf 16643981319) (lf 12684992683) (lf 12684992683)) (lf 55530236715075) (lf 139103053717709)) (node (node (lf 50029859676187) (lf 3522851) (lf 50029859676187) (lf 50029859676187)) (node (lf 1387141674337476628) (lf 138549740404776) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 12175256455500821782594) (lf 128108474425509)) (node (node (lf 53328528777241) (lf 3391835) (lf 53328528777241) (lf 53328528777241)) (node (lf 136902151184553) (lf 123159932829786) (lf 136902151184553) (lf 136902151184553)) (lf 132505178579145) (lf 130307900334251))) (node (node (node (lf 368645) (lf 1085498367919587536) (lf 368645) (lf 368645)) (node (lf 89464347826477860678565896) (lf 14228168788) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 106115691372719) (lf 1794139)) (node (node (lf 99516339658901) (lf 3482023) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879702699) (lf 13422362641) (lf 11879702699) (lf 11879702699)) (lf 117111747322053) (lf 15101321375)) (node (node (lf 981886983952629915) (lf 3309873) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 846777897163456660) (lf 109963377180726) (lf 846777897163456660) (lf 846777897163456660)) (lf 6241755211) (lf 6912794663)) (node (node (lf 2885984291) (lf 3457381) (lf 2885984291) (lf 2885984291)) (node (lf 103916399648923) (lf 136354743648356) (lf 103916399648923) (lf 103916399648923)) (lf 1744981) (lf 68726792478797))) (node (node (node (lf 1302673) (lf 13872528070709319761976) (lf 1302673) (lf 1302673)) (node (lf 1400875) (lf 16912523388) (lf 1400875) (lf 1400875)) (lf 70922862567457) (lf 999920078253801626)) (node (node (lf 10671562903) (lf 3260687) (lf 10671562903) (lf 10671562903)) (node (lf 35737416605737) (lf 16643981329) (lf 35737416605737) (lf 35737416605737)) (lf 927851487757353094) (lf 53332555735073)) (node (node (lf 12684894365) (lf 3375425) (lf 12684894365) (lf 12684894365)) (node (lf 31339772813337) (lf 12483084346) (lf 31339772813337) (lf 31339772813337)) (lf 15906611405) (lf 66527500738633)) (node (node (lf 55528357404707) (lf 3375473) (lf 55528357404707) (lf 55528357404707)) (lf 33539064504365) (lf 990910679573217428) (lf 130307900350637))))))
set_option maxRecDepth 524288 in
private def p2464782 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x201c03a410f8862228a001c10f000629e24a6c8e31299043e08780f1199e330c5264949942a2522661ccc314ca187c695810d146600840c98a590c5229742e68c630c321b6c27f801b095218042fd86b901cd330e30f862f0326296265bc9ed112932166568c68947300a401387349463202c68c4a0f88c6330a4f6cc0712c925be60389b4924b116467b4917865211b41f648cd922e29220c9c029004e008c4438883075e0eac3b187990f26291452a8a7514d20c1412f87350293346c4a34001990a000202ec403192d000e0788d06800301740c980011462340c1b080f712222334492814719b603c4014802314f2000c22383cf19e229240a4891706f20e445228885110e1d8c3cf879b0c7e18e452c8a7514ca29742d88cd11942143a48bc027004a008c08e834510f3348c48c414981e2340c53c8003088e33c4524800100ba064c518836101ee24444668925028e0f3c48988d111fa28ec5198a39004e0094011861f021e0d144b188db128e221c1d783ab148a2954225807d0b0629b4664825f060a29d402fc8ab196e22b2001ca7900ba064c0008a311a060d8407b8911119a24940a48cdb01e200a401380250006017c1bc887914aa221c31f863914ca297434385ed137223844b4846319e20dd452483910686221452283f504ce126246ac2ed012121e61bc8029004a0e341cb8a49148a34ac442863f0c72190c3cd8a6514ba296453a86870bda16c44628845936a1c3c240c8dd139d017e01480250046047448c88db12c626cc6448a491a5618fc31c8a6514ba1a1c2f6400394f201740c980011462340c1b080f7122223344928149028e245c46a8a0f1226234447e8951121e23244ad8cdb0c3e043c643861f14f20d8402f8a390052009c0018a3114aa34ac5248c8907ee25844b1896711ca236c46f896f13da26044ef83d3090a1204168807d051a14ec43c88270f66211453a830919921cd45348d2d8f1a220a695c3a5110d34a669189809a4f334452e4cf5804e008c3b1879f19e934961da8886991f009c0128c8e9a4728944b14c91804e00946484d0b8052008c3b18d0b0a1e34862d88a749a3f1b5c30b4c8f991e221a686c6431a1a220a68ec9991a3728944ed4d19901a01d268bca191a2b275448f4d138f32220a688c8dd1425248e50e89229a1f284c50a89829a171e6c6858a6c9a1b29b43cf8d0b845e2912684c79f1939341e315863114ba34166608a649a07333c5264d018baa1b9c33e4cff865210841f64cfd8fc61d943994cfb8f3629d267cc42707d933de194837099eb096c5224cf389ca01d2678c321074a0dc2677c3fd112933b64b3825b19d7237c4a54ce98dca15443414ce7902201d2672c3bf1109338e34b85ec98fb31f45364ce18d7e227a66fca251445337631f888299b7321453c80f1199e33166628a4c99ab18e44444cc5998a335266cc3ab146600841908c7319860bb411f801903c60d5c1ad842f01d2335e31c888699ab06dc5198cd314ca070c52a83ab08c60dc41ba849f06560b8411f4cd38c7e1b7438d86170c36175c2c888830a2e13fa668c029004a17a2662c3af036e28cc6628a65038629542318375093e099c4424ccf90ee29b2666c6391997173430c4cc98ec61ddc52c8cc78c86220a662c63f0dba1c6c30b861b0b22175c441879f09fd330e190839f06e133062e68635197f1b7430b4cbd8b9e1a8c33e4cbb91c625aa65cc6e7115932de3788835012132d62198074996728944b1834099630c841d08372995f23844dc4cad8bd232ae4ef8a07136d32a62f48ca7868232964dc8ca393aa25a2650c999193f28944d94c9d8772222264dcc3712cd3266373861c992f1a2c44a4c95865a0cac00f4945941a2512649c3ab110932464428c8f876a0d045244c8d99122922645c8e512dd322601380250681321e1d58886990b21cc5364c8389c614ba4cfc8e1133d32063fd88a098ff193c4414c7d90e629e263dc3b5110931e623a8473012131de2e686370c313116622896298eb10c42504c7386420e941b94c7188622282637c22f14d931b6201833c93cb28bc4f24c6b8af601d2634c4cb0e69319e0c386c90ae215fc3e54c658cb2221a626c5711899318e2e686390c2d3186168828a98bf268c50e898e98bb1d443a7857d09cd31462cf8c5098b70a7c3e64c598fa21ed262bc7d90f6531565108c53945e27b2628c2f10121313e2b982c100e931362b9889e989711c4237809098931c8c4384c47906622a2622ca251421310e58b80cb1699310619e8c3f83ee1d4a61ec4710de222c261dc18707d930e60ac867c986f237c4ef4c358dda1bac0484c3391b626cc2f34c318ea61d343ca82209837002c1048c1a985f1ac403a4c2d88563062615c32f0662007a614c7c70f9a0b342b9807491f723ec613c06111df23344774c25903a2f3a611c8c70015308639285530f95307e3928727003d30760058c1b80c2231c50e88ec9833200c4008074982f154460ac6eb0cf1304e191841b07d930463f18c0f881a224a606c4cb174113de27b854d0971302e005807d1196287c47d4c0991f601f2603c8dd144d301625784ab0f89300e2eb85d9003d3006080861897ff038c3004bfd871e2d721c3c381070e2d125fdcbf917be2f9c3b28bf097f32fe45ec876d17b92fe63b3877917c92fde0ad800d00e9) (q (ReplayFast.packedGroup 6 0x18f434b8aec9b67191431d8ae11af22b926d5cda3160226cc30f8dab1592191431d8ae115ca132c6d980bb0bd136ce04f809d026204046c14dab8e5a2b346d18b010f02081c56889db136607dc30f8af9073a36ac31a8aed1b660fd421884271b4e2b7456c80bb0386230c1ad887f0642284c56a88dd0892260c2424db386ae36c61908d829b4f0fd42188da715b936ae0868781040e2b440fd820503ee2b946d283f508622b743ed8dab1b5f2a1451f80bb1b3e0d6c2518dad864a0c9c00f47db8fb613343984dab8f02187c6d38aed0c7a2b846d4c4cb0bd1369e1ce81c3118621fc5098a1911ba23844c1891f0916093c08e4da580c628fc1ab835f064e03a26d1c72d159a276c4d98af90c3e3664321863915c22b943c187310f9e1f64582889f0d0a17926d0c0bb06b535c605180a10f9e1f446b84d9f950228ec04980bf019230726cec37310e207bc11f4d738142027c34e8891113222f46b9472d8e5a2bd26cdc1bd018e045a465ca1f119523ee47d807c9b0f0acc156848a8e5b2be43968afd0fa21d946c34d998c862b842658d978c722b926cac1bb08a212226c9c3b904f91cb64d980a301421cb46c387cf10d236463cd8d8a9b1f031c19f472d83ee187c050809d0ec61d9c3b4872d04fa2c0457083b90c9e196c5688ae51592363606585e89b0f276c3988d8715c2132c57286391b1721cc5804d8987ee12126c3c8730c862c026c2c8ed00c1360e43a8ad49b0322546bfca2711ba259419f4d7d88ba12726bdc0cb0bcd35e63bf8d7789961cc26baccad0e61308e4648c229ae70fd42508adc9ae321a457e4d6f960235b64398af49ad7032c19f4d698996359e3988d6599561792674c5d519d119ce43884b51a9e19cc44f4d6385060a2433586690282051429e85371839357e1038d5f1ac3326c3994d5f8196081c1c88340934728744d1443f895615bc276443d887e01bc21e4d5d8b9e19f2670cd5b196a202c6704d5b914622843608a309ab302d40854cb5886a32d26abc5790aea1d326aac3a706dd35466a88d538d76203c44f4d5199ce227c45086bd1969353e62685549a9b22a4456846718a1352e2bf80750d7a205a6a4c57b09cd351e321863f174135162bd84ec9a87027c0518aed0c7e1c6a6a0cd4116762cb43b78b369a8335043c4877717c935065d48771174934fe69f883301222a3455a86430eee2a8269fcacd0c862b843bb8af49a7b00fc021861c9a77019403380a3102e21a269cc391008e047269bcd35174a1e0c59b4d358ed21dac5964d338baa1a0c33c861d01661acc0ad4c2f8d6630ba698c4651a5f20d44574d27906616e44334d2188c622b232bc6570e35347e4358600999718ec6654d19846e09e2686c23906e52676503899c9a171b6c683c4fb0c3534163e7874c9a0729c43ec8a6899530eec4424a4594f229140008a4119f621143b18029004632a267dc379110928e63b187931471336e3238888948b291453c4ca98c3e196c32c8cdb14b229944d989b711b6237c4cc89df1952143a66dc61f0ca6349a637c82d115129160008a410c8e221c0008a410c8e336c5248027004a0ec41e18a4d148a0d044b188db128e220c01380230ec631ba67bca25128d33d64ef88df12ce0d02654cca91a41338e1dd888698df31bc12d4cdb8002290466cc3bb19a3191c4434cc5860a097a654c7630f1a28e651c8a68991b10e421b8c8c99231c7c3e34c8f8e3e21c263ec21d06ad00060008c7c991b202c03a49038052009467148d980fa2364481494b88060f52466c5b10e19000e2ea8d1e8003000c0788001108a190c52c863f14ca0de40148023110a1d8c4a58a4907222334522494b86f222143b1894b14aa21143218a590c72297431f8a65021a00a40128023191a17b44d988db1332143c2d88a750f36291466c8389149932363428697021e29f24a5c8450c86296431f8a6506f200a40118397148a22143b188cd8f361e5453a8a690b6228e468e850e908b0de444346fd908a17b2284c9b3144a2732000c003000203c401480250046252c31f86390c86299452e8a590a12111c37e8d0714a91bf666889b31372236c4708969191e29346788c8c8a13190c52c863914ba18fc532850914aa00a401286fd119a17b44d989b911b623844b48cc5191f32444cc89470052009c01187631a16096c2878a450b6233ea466c027004a1a1434b8a7d11460fd42188421149229441a2896507aa23744b946fd80520094011811d1232236c4d985ed0d0a1a5c53e88a307ea10c446645098052009401181c319ee047448c891d11b6237c4d9899d0bda1a1c37e8a610a1217543738cda9297000c0788cf514aa34945248029004e00944a58ca914b9252e4a588df12ce323a67ac00301e200a4012802319ea297468284471a062994683c1c3023a246446d89b30bda1a1c65c8a609a0b33d452e8029004a008c6818a65038633dc08e88c51232247453a88db11be26cc4ce88830bda1d8c3cc86fd0a1e2962681ca3b14661b7430d88ad115231440d28cd299ef00a401280230386047448c891b11b623744d989830bda1214342869707ea228c53e4cf5804a008c4a588df123a04740e18d049297220c3b185cd0c3213c40148023129626742858a59032633d46868a4c99b713c430e4ccf8d9e1c32664c3a51111330e25484fe900f) (ReplayFast.packedGroup 6 0x19d633a81591c1221c26c1c3291b05382e0418081107538260418081150a28fc60f883a9bd7027c04e83bb0ca637aa67bc1f70e65288e67b8a229c0b0ed47024e078142027c23183ab093d3816050809f0941380e201889491b7236c51188909c032be441688649bff01fc54281230156042a6fec895040e28b465d833c9bf30c8c1f64deb81c604ea6f2c709112a378666f89cc9bbb027c04e810112c70ec409c48e59bc21a1404f809d00ce018c36e86e70d9237ac4638ad511ca2b2431d810102720ec46b748e5918e2b546b78afd0dce2ba436e8aed0b9a1b3c04180810c7234ac4438ad106f20eac1d78add159a23140e183051bca22ac41d8df9091625fc4c088e511b626f44b18669067a14c41038ddd15e1379644383af159a0eac56e88830ec60de46958ad100ca018c2238de508da12243c9843b13022bc445088db040e1f3c4ed87329bf722fc2d8862d0e0937e61fa83f711422b643de832907d537de1fa87cf114137a605d8de891c323844e94df5888e21346f9c81b115537be06e835c9bd7018c03386dd0dce1b246f08def1bd537c60808cca9bdf35bc6f08639110e173431c888310ae1e644558af51bca37b643b8ad49bd736dc37385cd01460284040807f00ca018c450886910ca229c57a887710e62b5458086390f1a221c69583ab08760ca44388dc902ba0fcc0f982a29bd312ec3004de7840e1cca6f2c083150a0d9c1b2861910e2378e25984fe9bc3019c03186dd0dce1b126efc6471591377604080650ff61c7c3e5887106520cac1504ddb8c8622226ecc62503861c226ebc0cb0681375631085b10e0925b650a896c93d328544f44dd3840e0cf464d8c689ba304041d481389b9f040409c4dcd80c628fc080810701d1238648f88e11411372e0328a3f03ce08826e4c01900361ca2509c4b3095e14a2240c4811425371e10387349b8b0c1412e4dc3874a2b526dec887091a020403f84271a5611da6dbc0a3014220b43fa88649af30c144264d7191722242642c4cb0bc9237e0698af90c3e02ec6bc8ac90c762b94642865b15c2132c2f489b711be277c39b8c690ec635c2642cb0101a635e4564863b15ca02ec30f864515c21dfc2658c8491bb23744da85e69af302ec6de8db7160a35b46bc8b009b830ee44424d7981a635e4576861f0c72366457287370d2e36fa6dbc72b021a36dc0318a3f114617d407780e90032006c0588327131136fe65585ec919b070c4664dbd9b6e2be43e787d911422c126ddc5570d0536de6b7810d00c628fc31c80ef01d20d2c00c801b01621cac4c4c72910e1238e47189889b5f1d9457a4d798c3e19543258ae115ca132c6568736980f25bc44c47a78b6222e442a40d39ada2c040fb8af90142027c3d380d315ba301c5688207159a0efc24f8af510ee118c56a4c07876a18fc32386391b322bb46d28ae507ea10c458287d90d2e1cc444c88ed980e2772069c7a71ada2c0406988db14022be44768d7915f9368e1d2832106ad35e63e8864315c22bd440e863f15da23146b9c5b11095247e46285b110a923b63d38d6d1602034c46d8999123207dc30f863f0c86191c31c8d9915da2b845648ae50386247c3cd8881159a081c10281fb008e0e5c568850f11da047248fcd6d1602191c564863f15da070c31c8ae50c862b846cc87a701a6236c4cc891903ee187c4638ad511922b34103820503f6011c1cb8ad10a1e04741d288ed8b5636ba464c0a1013a0ebc13e48c790ee2bd23d3cd6d1602190c570876915e91cb61cf84a08493092424140f389921cc2069c72d159a368c580820715a203cc06983a31b05034e0798da316021cb456682071446276c0fb8af901a62b943d38b050fb235e4570863d15da1a5c45a88908f4f07dc4ed872d159a081c10281fb1b4603cc0698ae516021e0456889b315f2187c0318a3f0f4e02ec1a880e9014a231c576863d15c235e4265891e918f1f6c5408a3b012635cc262800b118e232447680611b4f1a642f34d738e62247e2f287cf0d0a22923d3c9db1b461cb456681f7040e03cc0698ae50f4e247c57647a796022be4395863d15c235e43d38d70923f2be44ed8da316021cb4566878103ee081c10280f301a62b943ed8ac906f22b4430f8a811476024c6b98a13143223744708983123e36dc45183f50862369c2138add079202fc0648ad90386230c1b08061090a122c476844d049e232408d890f01ed36de30f872d159a081c5688da316021e040798d7303ee36da069cac9159a2c043c08ad10c3e177c31b863515c22bb46b98a13143223744708983139e247c0698d829b731a1425d860291a31f6444940d3808e0de45688a811476024c1b0839f06422b740e188c3023a046c05d80a706ba0fd4242848b03320be407b890f12262324468890511fa034c03e816f0b4e1c3a6b9c37910fe230c43a8d729b6f1a1456483791602284c46e8983139e36c41ae83f508622b740e188c3090a36d63848db3888e36ae36788ac9ae72b741cf8ad481e71cb45668da316021e041038ad103f6081451189db03ee2be430f8a811476024c6d58b050fb21cc425d8db315920e746da86370c6a17345708aed008e132425f88b51ae621fc448889300c2286434283f511da238430183571192247c05d8321118e046456a80f3001536d66d98ae51b4a35e41fa8ae11132))) (q (ReplayFast.packedGroup 6 0x228c57887cf07ea3a1439b88a91156219c3b1879b159a276c568843b1c0e39f41be8ad493b719d4451808100fe2a1463a8dbd08ee220430686070642367239bc7cf10ae2bd4442888306f2191c3218d9901a62b2457087690e6e276c4ef8a25140e251c4b3833d15a20ee41d28acd1c7e2b52742c67511460fd444f87cf1c622bc46db8421084e2b745688e8510ae221444183790c72191c6cc80d315ca2b2439b80cb13c632ec19f4e859c622bc405180a11156219c23687630f362b54566837b1cf939e60488c4b1cf13a0e0488e8188ea39e637888ac9a8f227c42b888506f2220c3e783f512d61da42658dd30e62277c5038967067e032c58383af186b21dc585496b8c3e227c40583f5106a20cc4168a5b1a8e2a845888a31019605e419f8c3512d62e7c4c586871376179a739c835106639cc44f88571cc639e473fc639110539f61038e6b1bcd39e656080910b9a17fc73c86029cf72b040484e79810a18dc3788cc31cef22b473ac1af0c3939ce41a8833154a2ed404886f1115a11d4738c87716c13916722861c986b30d433e867f096a155a737c1790d0123e650e88f89cdb081c3988e6b99360cf2734c4ab0aad399e5e4864f173d398e01681831461323644f88a3191a17347318a311ccb00b401886029cc717340c184390bfe18e45ab4c8d9692297c6464e618bca32ac39a4e5f88da0dda72ec7650996141c72dcca10bc9395e3ec88909cab0c1442a4e4f9c0e2b7270ac7650e61378e6e588709b8f0ca41bb4c838c9e320a6dfc7e30996350e4488c2b92de17924daca151369307e194887093bb23b439947c1942a277233acaf50ce6350c3568ae51ada2c0433a86471592175460f8871150a23943e0861d00fe35641908ad1019628fc72786851b7e2bc40698c2a9b7f2a1451f807f11ca19cc6a18d6d1602175460f88710f82187433a86471ab2393c70a8081010638c4699c83b116130ae3218ae10c3e36643b48dbf0e69307e4728d6d160219cc2ea87c10c3a19d43218ae10c8e2b2430f8d430d5a2b9403f8063147e2a1404180670d0a21b457a8c1f1c6e371c08580e90e4212dc5788c2b1a65307e47286730baa1f0430e8af5147e2a1460f81071bd9371e2ea861d15ea21b43218ae10c8e2b2430f8ae500fe018c51f8a850106019c71b8557021603a46998e5715e230ae6cc876901a61cd44ef8a07136e17b40658ad1074a109c1ac47c19ada2c0433a8643150a020c6f186730baa239443887c10d06394c1f28e548f8335b458086750c862a1404184b109fd19d66b68b011a8619cc2ea88e5010201fc51f8a850106019c30b8615115a22a44438dc706ce11dc33a887107ca396c61546758102350c6b68b010ce6239445685d50c2e221c1b3807f00ce020c54288a91b8e11dc30a888310da12cc27f87990cea20ec3e086829237285448d4e5b89621a0a6e3c367078212340858d59114238dc3dd88709a8735b458086730baa239403f8a850106019c5828e5b0c2e371c6a188b9117a2bf456e88a91c0e221c41683c11c6e042a72dcd6d1602018c03386390c7e1b326e3cdc71c211f0e3e186829b8f35b458088e51b8e1bcc6a14dc7960a35b458086730baa23940318a3f00ce1a14366863918c618546ee81071c0e2b7472d80e70c0212a472b84e90a26371c4444e5b9ada34ac5804e598f1a22226e3caf500c628fc5428083074a0ebc56880e7159a38d43008a270976330c50a8c8313ba2bc43b58dc6933728544cd4e57947e2a1400f8c95189138de00d80b31b751dce3b3877315e22b8431b8e369cab23944564e5380fe018c728c0b702b5325651f8a851929393e2ea861d020e0ca41958d330aa6007a726c32110e1392e3f18d769b5b28fc5428dad10e1385e1de84968ce72394051809f00c6019c70b86730e361b12339c6731add391627f801b003a12cc721c33310e138f621384768ce738f435b8aed0ce6385c472806500c61a144568887110622a472188571c8a2bd2721cafd15ea390c4628e489c8722a4456888715ea206c03280631c861f3c722c8a1091a36f421d846d1bd9390e57a8afd11061d8c4438af11c861e7c5668e45142a280c42683051c932b74723ce071bd939163cf8acd0ec627746f38ad11a5637b2721cafd0ec62b843d285b1077e0f0c4258add159228140e1862f140e27443874e419c5a261271ec8e50146385c04f806300ce1c6c36446739c2e018c03386731c7a1b2271fc22f008e096a71bc7630ee638da71ec8e51c77028c04f871a9c7318cc43f4c838f26320a71bcc8315c138d620688949c670da44384c838146027464146738ce623944544e2d940e281270ec5b10a0d382e19188708ce7385c4728e2d1c3e35b45808e1d1c16019403180831142221c456848d1b7a10ec1ed83d90ce61f2a70ec0810106387270fc0810106387a718c8051c5f028c050878d10d138b640280a301422bd4434878d1b1538ae2e686149c2f239470b8e298de6350c6b74e27942221fa712c0cb1c47179c710c9b91947328c19f4e1f8e3e20ea63ac0a1013e0ed463a4e1d8ff620ea47ec8fd00f9385e03180671c2e1b1270dc805114138663c5887e9c2f18e46b74e1580fe2a141b48d588903070c4618709090221fa4e9c9d513a5384e3e988909c23231c56a4e0f803605646dd4e0d8fa21cca704cc550f69) (q (ReplayFast.packedGroup 6 0x5e461448079012201a722c30700fa23e44ad4995943a265271ec77d1af1371e038806f1025359e2e786ad1146357469fc679059a05e462680749a7b06bc0d98c629a6b1b0435f80749a3b1aec35e807484df09c4137852e99a701c4039843a999b0ec44434c8d8b6220743b787d3109531761ad8357030603a2601cb8107fa2e5242ecc5d10b300c43a84737917a38d2136c4311c79017e02f8ab5007e01041368a9118e63a42152c79b1b81017e651873700be0a9417188350e6e22a436e8ca313b63a3c42e88650f9e1d8c239826d191a300c5378b51179e2e9451884391146356c34288591769300e39b89db194609b4152883505c611cc45486dd1d1e323442e88650f9e1d8c43b8b41149e2d7c5b28a310872228c6ad868516c2216626583498c42359a152c7371946276c04886f108ce11d40d281af1152334c42c83490bae13fc30d8647054a300c646c78d1d0d300e1368c030e6e22141e28d35100a3a1a601c86b0f3622141dc8a4b169e300c4028c4b84221d3a152cca30e6e024423a826d054a1e6c44289b9877225ae5a8887716810a96651873701221bc40d789db0692175c27f861b0c8e187c63181a519a611d42338c4b1d3a1cdc4ed826d12d6328c04886f1115231bc64689b91a6e090c437886b10b2347442b88a1030e1b14036807318060a9466681f49a3b34dc44283c51a3a34d64508869086e0c6268ec89d10161b140c2835d199b07dc74c8e60991b227c4518857110a0f1421c8a31156329bc4efc877149d26e643d8685113e228c6468857110a0f1421c8a3114ce1a1c53143498de222a40d78c6308ea1cdc6518c4b13b6391430b861d0c3e191c2788cc309fe12cc43889b911420d241a38d47110a1d8c3cd8e87113e1a1455889df18f321dc59349df986a3a544ef8e70936728944d985e495632ed45d28b1b166e277e26580470bca328428549b98f9e201442b888507723a1c69b8e3f13be21dc5da8ba513722c6a4efcb6116be2c2c4dcc4cb008e1cc468e850a92d7328c39b86e70baa22b44548c6f1a7a20d404881ab035e19f4341861d0d6234fa136cca313b61cdc19a826d0dce175445688a91a7a312c41a809108ea06bc722426d866a276c4dc89df002a005c51b8ab10f1a20144428883113e228431c863f030e35244b584290d8a351c2bb822104da21a24efcca30e6e017c4dc8ca313b61cdc625896b114220145ec887718f22d9a46ac04111a926e665189db0e6e26e431c88831d123a2c3b1879b07ea10847498ccd1cf126e665189db0e6e26e43e788a107ea25ac2108e931cf22ad469a879b110a0ebc74849b999461cdc4dc8e931cf2277c01f804108da371a749c83508de22aa4efce931cf126e64ed8e8b12d6277c30f864711461e6c342888506f20efc1d789b899471bbc62349b99d3a3a6c74b84cb0ed217945bf8b1b172626e406583f719453a767388bb49d37359c74cc4cb1d2f2e9474ac87716bd3a4e55a8e9190ee2a52670c30f106a219a4efce8b0c7e191c31c89db12d6228440287cf11461a1439b8d3719c23a4c4568c471d2234dc233847513bd338641a8ce111553a4e37886ef1a6e3a460488a8d154a357c5444e8b93b625ac45088050f9e228c342873711061d8c3cd8857115222ac36e86ef0de23a24670809115422a345588aad154a081c3108e7299c3119423989df19c13a262e68d5b1d0b00b4018860093bf38fc74282070e66277c50389b71d120fdc5c58b8f1b3a2e22744cb7716ea2dec6cec621190933865be8b9107ee3a224edc6431a2525ae4ed8835106620b439b896b19c21b9c2ea86b1115a34f404881ab035e1a0c30e8d3f8962155a670c96b113a061c6ce873713b620cc41a83f519c201cc03582c9086634fc00b8ab51a6a2ac43c68d47110617cc6a44d359a6a333269fc0910de222b40d281af19a6318c3624ccd807e010c54e8ccd154133864b5889d030e1a146ce89db106a20cc19a8737087634fc36e86f10122005451b8ab515422ab45468221196a33843bb857b154a18846a38ab11d07081c739c4cb1cc1351e3c687549a7f1cdc419883507ea22b4690848d08ce221c44280911a7e18e43c68aa1152a2a345528ab106fa374a4b5c73713b620cc41a887b113e0b34402880b10ae39cc442888306f2187c323863f12d63a447458d4715623a0a748c6e70baa22b433e81ab02f22fda6cec73713b620cc19a879b110a220c1bc83bf075e0f0c321863f10b23674166889d100a10ec0bc8d011d1721ec739861f12d63a2c6a38e8d90ee2f626a3c3f50996351c5e18bcf16361a1c0658e219c421792745c87b1ce62d9c6a38b689b3b227c4348187058a10ea42cc8591b39276e1fa8737115222ac36e86ef0de2276c74588851106187c31c86470c863a341d7847705c63a3e430886710161712746c379066a0f142398091153a2a845568a8d154a2a2402381c30196047443c833e9d171cdc45588a90dde1bc44ed86dd07ea1d8c3c687990f3621747458473012200fc0218a9d15422ac4666ca8d0716374c6668aa49d170fd423b82e310ca1f3c744ce851d0f2f6443b8b669d0b38fc73e838b06fa2d7271fcb2710ee2cda6dec5cd0c7217fa42ec85d1b3b17142bb889e93b711942198435091e024451b8a3100ea227c2bb88648e6f018c03280a1014619d47188db7113e) (ReplayFast.packedGroup 6 0x29fc1504f218f02120278fc043007e186278ecb1f163632345884f1b83861c2a78ccb1f1caa2c1a78bcbd10d162f1278ac08d0b3a042c30c4f13903a1eca788c1ad02b5237e46f8af09e1f1f643984efb9df62fac3ec8bdc90b300bc42c4f0d8e4e3c2e19288709e131744783c72510e13c167828f070c5a18cc58b4f07974218c45884f0597aa2c843178baa9e07137c2934c25984a2f42780c77d0f0e2f7a77fc35906be0c941114055813a015277ecefd164e0e145834efd872e0e0c5854efb8fa61f8c5ed4ef9803a07c42aa87cc9cfb18040c285fa99ff0c9c2e988709823041c1b844d98956136455c4ac588061f8c55489ed11252b06199803f00820dd255ec07102b52ae63e28a7f10312ad65b789c303d60dba51bc1e5146d2ab658483b116812aa61038c6c954b1d9459b4aa196ce0ec458c4a9d86b60d641648222953313a42fd4a9587162a46103833c951b11241c1848295131c7c2e784dd0aa612e2542c64f15071e4c4444a7f8f8a0b043e64a6383860e5c2454a37857a0882519c2050e6528be3858a0510a928963b58e7c943f22ec6084a1d8cea227a00fca77003d283652f8a0c940f295c50349fb949e27ea4eaca7f13a9272653389c8938729ec4e149bf94e626fa4deca5b137926b652589ac9357290c4d549a594de26924c6ca471319262e529898a92fb298c4be4a1588b233fa048ca3f012125d651f897492e328f44b8403d805600f2019ca3500652566010895880ab00ac02a405180560142029c02b00a5012e04a804a80930254024404d812a0132025c0350095012601a8048809b00d40264091946e024200bc0170121005600a80908027004c048401f957a007a506caa5003d281e54e801e93f72a5400f49d5958a007a4e4caad003d270e560801e937f2ae400f49bd9542007a4d6ca91003d26ae544801e934b2ad400f498d951a007a4c5ca99003d25f6554801e92eb2a1400f49719506007a043c087003d0216042801e8087010c00f40418082007a01ec03d003d00ce019801e92b328cc00f40898112007a01fc03f003d01864be8060801725f4005490d92fa243203ec9c900f923ce4fd88f291af27ec46b48d393f6234a467ca0d119d250e5068942922728344894909941a2422475ca0d11d5255e50f89a492a3287c4a84941943e2502483ca1f120d253e50e894e921f2874487492f942a24ba15cca250571078651281e082e728940b94955944a26fa49fca2512e124ae517892a833f28bc0cf493d945e26f216ec98b05b924b64c5892c9203262c480493b931625d2490c98b124123fe4ea88fe927327544e144a7940e129a2b5c9ab0ad524ce4d6856a894f263425342dd92b20b7215cc955057124c64ab82b883c324ec0f0492f927a0782496c93f03c124ae49c81e0833f24cc0cf4173925605ca480c93102e523fe497817291ef24b40b9407d920201f2479c8ff00f9018647b806091e323c403048d791e60182005c8d70015234e469800a919f233c0054c5b8e4e316a6e9c7831ba535a63b48d689c6f177471b4e4b8ede392a707c5dd1c1d35360218d4c991b22e46464d9b871a366a69dc0a11a753afe1e18ebe99f30c8c67c4ef78ed6379a184c0990611071604b81c4838f025c0e340d1804a0342183c099060d082e013820a841b009c10640f7806e03da11ac039046913d601d84f489a300a426844cf8052133a025c0230095012601180488b67026c2d9404d80460132067c025019d3bd63c98dda9bbb191c6ee4cc38086330a6a4c0311a9135160188d449ab300fc6ac45cb8146172a27fc04309fd13ae01884ea80ab00f402a45c5814617122e4c0a30b91171e05185c681cf00b407340eb805a03aa074c02d01d103b601680ec8637028418d431981420c6218fc0a1063d075604f81d483b7027c0ed4051807a0142029c03d00a531861548c6083af027c0eb4c5180863142085c03f0215090e020824289cf00c427340ef805a03ba18ec0a10639076604f81d88483010412042458082091211fc041047d13b601884ec89d300c427444ef806213ba112c02f0449088e0178222844300bc1104ea3813e3a8a75ec02d1d7939a62b78e68887f00c421f4ef38f2a2222778c63f110d3bbe0e1838d09093bb60c386cd1dd701cc2224ee9809e04e2773c5510cf13b962a887ca9dc716842c988669d2b117474a49f3940e27ca770c04f02753b7e43b8bb49dbb0efc7504965942a25924f7ca2513dd3b6e0ba849a8ff31fdc3fc807491f323e403e4ed985820a8a76bc6dd11593b5634e841511293b4e0638415067d3b460b7833e91eb01844e488f49d9f1f4c4494ecd8d162eba765c70d140b281450389d09d173a2c4254ec99a0a212a465c8cb00153b1e3458e1291df0c1c03088ef12b9264650689909d8b02ec19f4ec388422282760c7d1176d3afe3cf865b11153af6056817701d93aee0f681eb07d53ae6436871f0e460a8c1f54eb78d16224275ac81b11613a565da8e951ce13ace3cf8dda9d630a7c1f54eaf89f21862756c1f706793aae26b874c9d531f4c5db4ea789f21852752c6e711613a8e0d0817503ad3a863ca88849d2b2a9457283a7124a0ca41b7823b1d293a7e3cf888a9d3713f430a4e998a9e12e274ac8ab115a16840d880909d23170c4334e8f909a3a2e4498e8999be280273cc3f307d6)))) (q (q (ReplayFast.packedGroup 6 0x42ce57680150026272260dc201183542c620987ef112542be1d2836ea14f00ec61390a6a15b100c3488e22a15732942f350a98352042a853c58d214b067460450a3817a0cfa850c40d071a259419e4cf38bfe18040c38cf2a13f013c295509d802a005c01f509b8c3242662ce8cc2a12f192c643509599363ffa849c09b012a143c56f4de98b9a37a2622cc45067d3fae3bc8b34948b00940118a4519123fac52050918fc6212a847ca21127a19a249dc93b1459423617e84829ad70e346b5451d8d6e181438e87170b2615d4441851d0b8d422e166843aa113144c25484e8a10f173c35185fe9c1b1df4706508587ea0cf2841c6bd114538361038e0c88673d2435e8432a10300d401c8aaf040e096a83fc09b0132214a673c80f19cd41f67e5820715dd41ee3e087329c771c7c3fd802f00621d4a472c8e51c7541e6016803114be1adc30248e5813e028c472871ca0ef1adc83ac5cd0bfd37460e986411ba141ce500884a88673d2473284331a3939be26687e51cdd41c61fa849aa0df1f44398506d8d1e1792835c39307162e62834c3f71ef5419632486a30b9e3fa281ad065206a361434d87e9112140d634e84071129406619590189f0316c43178f911f021c3434e9034a0cf0c0442a5065880a418e3f58892a0c3138c3a6505f872e070c244505d8c8a3e1282dc4ab20b315bc27450579ff2380a68fc64f0f26138c68f8750a0ab23ac478505391c6275a828c44b11f5413e38281910e1d3f1e0fb8fc6a09b173431b85faa09718ec2ff50498cb62a0a823c5b1165941163a787530f26139a821c9ed1c0541061c88d6aa07f138c300503d81363cc27c6ca6d1f1940ee1c68fce92c704043238962a07324f44e550378722363c7bb8c269ec70fdc7b15035837223ea819c5910b913c467888680a063193c7f44937926e19e2817c753146e1f2a816cfe11fa940ae2ee832d10e140863469020a0530fdc77750278b5a1f5442550258656408e3938870a0430504335501f8f123e7249bc1ad0d0107160e288f3126d158e38685630e11407625d8f9ca0373e1458d5019847a0dba80bc177015a039a80ac93f13013d4e01d80351ea62a7a809c7fb11493b462008ed0a02312c42cb84fea01f1fec3a94d8f8802363a806c0490a19402e3f78a328b8b15b42e2500987fa070c242500795a2004c00b801513593b3634b8ecca00b0ea47bc5003808e046a800c199031e046a7ffc76b0e693ff600a898c9ff700544e14ff994563fde4e987089f031a6c7c04ff18c763fc27fac8ed11253fce3c68c929fe304041b88ccb06ea0cac19685fb09520102000c0250046000408c4fef89c61d527f6c101026d3fae4b48d1502313fa627185fa9fcf0cf47bb8fe583f230727f1c4dd0bf53f8606285e69fab23e47ea8c089fbf032408e4fdd8d0a0fd44514fdb914622844088c2e9fb3070c5844fd78996142a7eacd851f92232a642c9691a2a32bc4b3899d0196189402384cb190a34e437f850e9fa712ec3a84fd18e3e1d3a7ccc8f9181223f44678d851f323f227e7c3f71f553ef632d8fbc9f9b191c6664fcb812a026412f4fc9898217927e3c4bb0ea53f1656a8fc39bba2b227e0c4cb0e713ee6450889f1f7210cc3428969185e32bc006800f0022293c1d588870c3e191c3218a43137a032c7dfc4cb0bd93ef63c988829f77191c5214fb99142227c1fa84330cea0cfc6178fb781963ed65218fb3878233427aecb0f0c8e3d727d8c6430a5d3ebe426884b05f63cc27d6c78d11093eae0658eef1f5334a419f4fa78e4e0a543e34fa587ee06ec2424fa3819a0cfa7d0c017002601027cfc71f0ffe1d4a7cec0470a1d3e6e3f285af109539be10387389a7f228c44f8d3f0cf9399660c88a09acf1ab4451889f059a173c7328d671cde1fec407807502f2060c34086030b3239a2737c6ad1146227c16685cf1cca359c737818300ea313434080ad1e2139be16685cf0d5a39942ff86030c9e15f42748075095639ba7ccc6990d2a309a7cbcca50bd93e560658ca71f1d3e4e3108b889f2316c431787049f1f18946bd4f8d95e62acc47d4f8b8eea2f627c4c2071bd3346c69187351bd20d027c3c5cd0c763e1608086169f0708b41148c0a9f0316ac3824f7f84a2120a7bec7510e9a0b2c1104f7b860a120a7bcc10106e13dde1ff8f7584060cf27b9c30514c5353e3fd8d4f1a6a227a7b8cbeb0b622e9a6a7c8110e3e228416482bf0ea61f1c3e584dd0b36353a7b7c78d1ec216c45f24f6d8a1217927b5c71f0ff6227c450874d0af63da60c386c49ecf1a1c2f34f658f1a1d3a7b1c3050716120a7b0c79317493d7e53d8b011ea22fb2469c0d111a6242a7aec88707560ec45874f5b8ec61cca7acc65319993d5e0a28c1c9eab194c7a74f538b6214327a8cf490d821afc60c8cb511412ba65748017002600544be4f4f8782221a7a6c93d18a6358c3da4f4b876222127a4c89f114610d460c4f47865608fa7a2c6951e8713342f24f41936a270279fcf3f07320e3c5924f3f96560e4c5a24f3d87ee2a52148c2910f913cee30084a90c313ce65ea868b17913cde37786f1002d3cd62c9859d0a593cce22483fd090539e614f8e789e6316bc2d488fa9e5f270c43a89fa9e5b2dac3ec8b669e5706b40ae4f29834e075a793c4e50ea53c9617582ef03e93c8e04785990f9a) (q (ReplayFast.packedGroup 6 0x16c446286fd0d0a227c45187cf07ea212c19f8cbb14150086006800f0022437c52f884514b6269423f8877004227ec3148fcd148511fe008800f001a269486f8a5f0196290c3238ccd13bd0086008800f001a00844d2836513aa437c52f833500d601a423f887713f60ca421d88a30e031a142f3447f8022003c00688dd14d61e544c6878d003e008452b83051e2a26941b289d510da00bc03690df208a1fec539881d0f9e211452d876310de26dc4dd8e2d124232ec427891f109a0cfc2d18a6708fe18fc69c88870dba290c30b81250e350086008800f001a23745358795131a3c543c6801f134a0d944ea886d005e01b486f90450ff629cc40e87cf108a296c3b18a5f147a28d40108fb5019618a40238fdd098e277c1948c8714a618fc53385b10e0235ec4d889b71376314c4ce892119761ed42868d39206e0a1c27981b918111c062d8868511460fd419f896712d238b468a884b0e0234e26bdc6291af53f76008800f001a26944ef884514b6437c52f8fb50c52032c008800f001a23745358795131a1e3400f8763190e18fc53385b11f3a26647ddcc9f0bd13c56008800f001a0e2c1c88fb5140d23764228a5b0ec60034007801106ca275486f8a5f099623747da80cb0c523c541bc837f0722221c4fd8a470c7e1e6c533801f1f761a1444f87cf1ae93eee2d886290bda26dc64f899d139a143c08887070d9e348278ac84514b6437c52f88dd1f6a18a406584cb0ec60034007801106ca275451f806900da33ec6348207148e0efc443863f0e621f3c44f88a10d8a43841b08fb891bb0034007801106ca275452b8f1511ba3ede02f8a769e2b0de41c68e219f76221a46ec84514b6437c52f84cb0ec60034007801106ca275446e8a911356032c3148cfb0e621f3c44f88a10d0a0fd47104cfb93c2278c6578cbb067e3f742f64a918c8e293e1e1888691bb20f4422872b0f4921163b1800d001e00441b289d50c861e4c3cf8799110e29ac4c689a5003e0de4103884513c63bdc3e788a107ea43f419e8a4f21c2259c1178a5719d6236e1828256908b0de486f8a5f129a32ec1a080cb14863ed41d88a57149e0c14117825686cb437c52f8011001e00345488763108a0d944de87930f3e1e64535898d134a007c10387e30e6628944f1840d1976281c7db834086cb437c52f836514d6132c46e884515221d8c008800f001a221c46d840d140e3ed41df80cb0c52263467d8207111e33d439c48dba1be297c1b28a6b108a2a448768011001e003400f90df14be0d9453584cb0a022a444d287a51c960f0c4f089ab195e032c88543658a022374548879511b6299c443836510de00446438fb31e2a185c30a8d59011a13fa78ac86f0022003478a86df09fe356430c4365866a21bc51f8ed70dba0d9430b861511520f1407f8c5091b70044007800d15221e3400f87630b62439c008800f001a2a443c6801f1172437c52f869710da00bc03690450f9e236c50048dd908a2a443b190df14be0044007800d0c3e190c323863f14b626ac53380cb0d2e33ec535878d003e16c487388dd1405439e45c886d002200bc03690df208a1f3c007800d21ce212c503881b1152442645586f10dde11940484cfb8022003c00684cb0bda26dc4dd8c3719760d041038a470f36007c72589a4908b21143218cfb14b54416016802b1fd933ee1bc8a9121be297c008800f001a191c31f89ab14ce0dfc1c8869713f6291c1948ea10f36294c535801f134a100c45c8e4b11da2252548ccfb198e21b442c8a6b21be297c52d84cb1522259c4b48c37195e44148848a472216222430f863f0bda1a5c533510ba1be297c4378011001e00341e183af135618a42f686850d221a5c4be8a670dae19f431f90a90c2d4426436885914d6437c52f910794b6132c1038fff14dd441652d886d10b229ac86f8a5f0022003c00680cb1486191c44483c10786295c4c6840d1ba52a46436885914d6437c52f8011001e003488280cb1486191c44483c10786295c4c6840d15214416436885914d6437c52f84cb00560044007800d005e0cfc1a0840d040e281c5238cdd077e09f453382f5062e1a5c310801f0bda1f8c3bd89b71c5a1e9a881c305151944062658d74a1ff081c3be830520f6260c24150fd868e01ac0348329075610ea87dc13b026e068c0ec50f98a5640cc29750f7838635ec87ac5090e1143ce43b89a4a1e310343878de1113543be22e88aca1cf21b4018802f0ea2439c3c68a76a1db0044007800d0f361e644c68dd314b543ae5008cdf113543a626684c51839439e43680310022003c036800d005e41143a887930f9e1d8c3ca8a5b0f4e0c144c650e58f9e1f8c3a98a6aa1c7166434050e1801e003421884210665437e43786391d0943768298484a1b713fc30e50d98fde103c44d50d78c6a41d286ac2090e65434e3ff87fd00e943461dd90cf81c60d62866c437087201d2635c8a1113e10dc21c8c6aa19710a42158d3500ea15f444f4d679ace1ab4451889f085210ac2be8074a193111c1f650c78d0e3e3a862c17b07e1430e1f682bf07e53b666fc83f105d23b62860c21d0e9d42fe182878710a542f6103907aa17738f485ccd1b1401147620881bd0915125635b889f11460b3428e80750af21c4c38e8495216f069c0ea451d82fe060c28e50b588da0faa267c55d099d) (ReplayFast.packedGroup 6 0x9e43cd8e3aa2ab2ac40108f78a28f0de451a8a7b15620084231837102022ac41bc802108c60dbc1b8800f001a00448a289ad00d226ac1c88a47228e099c24f81a31de2075a8a8c00f229d02462d08090a297132c34b85e4a29319640ec514795620de40108371001e00340089145135a04044d5838d19ca281a8a2c021005a00bc1ad51378cf216843e25079906e1bac4584e3b85c60c72642c3a902022492001c1010c82000a018c011001e00340188d7a93bf11cc23a80908e032ac4008800f001a230445f8a0714ce049e36e8d208063049c5588011001e0034018801f0e0238ec4ef83b10756295c4628a670c7e1b74539cab100d222a445682f1107611d42ca81d50e35277e008800f001a00c400f87011c76049c44389df14ae231431f8a6693bf2ac40108d2108c622ac1b789bf85de168441d47018022003c0068031003e2ac409389d5117622e45038a670c7e321a018cab1024e00c4008800f001a00bc7f98d470f1a295c402888513aa0ebc45e8a67226e11cc23a8c8513bd049e018802f146a29ec4df812714ee20146a34127946a29ec0938885005e00c409387550f9e26fc71d8a73002200340078a3514f6269440e8ab1075e0eac4c68a570ee20c148a2884c824f28d453d8127088e26fc71d8a730022003400789a5103a452c4d68ab10ec61e543c9898d14b6451c1bc83b1075626ac52b8305228a213442987cf0b62299c83c889f1142032c31483f50e02120c47189baa28f003c51a8a7b024e1e541b2879314b600440068763137e38ec53989a5156200841b98ef1103a452c443861f0c8e299c2d880f10022003c006898d135a2ac44d58391008e446452f80cb023224747168853060a118c5035145801e00340088a3514f6452c4d6838b024e111c5588a0b11c641a4236898a86cb0bb411f4127824e295c41e89bf1c7629cc51a8a7b156200c4008800f001a00bc4d2881d228a1d543e7914722920ebc1b25149801e45428a3c00f001a00448a589ad156200841b7837706f20ec41d780f1135626341828771109a280c48d88830022003c006861f228e011c4de86550c9e299c52f81c30196045a8a3c1190236032c0e1907914cd45164df8e3b14e60044006800f134a20740938a57146a29ec8a589ad156200843b187950f26263452d83050716451c11f836f06ee22041d889ab008e0424008800d001e26ac078806903aa446452f86290196046448c891d193e38b442985a32289451e52b800f001a00448a589ad07160c1452d8763103a20f4558802100d201b4047808b0b8e45041b7837711020ec407889ab03aa011c88c8a5f0c52032c08c8919123a327c7168853228b16c453387010e39450617788aa824f2ac451a8a7b004201a400783ab06de0dc47508887047e022c170849f024e18fc0eb49bf956228d453d806b137e29dc7f9878d110a0ebc89b847308ea0c6404888591dc622a24dfc9bf088e45024dfc011001a003c51a8a7b107a451c4d28763228a26344ea89bf229626b45588021006200bc8a487530e3e29cc40e914d140e0eac8a9c36f22a322ac8a7c2ef047d4536182840d1d1d452e5588021005a00bc1d2835aa293451c8a28ab1004201ac036873b102a21c48a483770c1e22b28a4c011001e01b411f808f05de0b9c45891390f99451e035803100da00bc3aa87510e3e20528a2cab122870ebc7505141801a003c00889d5137e20f451a8a7b156200840358069005a00bc231846d14ae1104529835d135a303c51688e31ec6291c1d7879506c944fe241913d912644ee66f8980a27319dc2aa51379562008400788ab115a216441a81b1226b08fc1bb513388c622aa807c81d109916ce38f900e8b0f161c2d949bf8022003c00689be9fef3fdc4c34fb5884e0d724dfc7d30fc63ed44df871f14d532163708c84a2631a4444a512f8d22179a896c305225716c44294f7588123dd2894c8bd0d2e380a893c873138525b646288c314ee017c53d4363a0aa0122124c37b144e28b44b2896d11c60cf41248362a24b260466f8e34a2470b9c3e35121853a11bc1f94fe584063f927d1c40b1f4536261bd84491b11447e36788a8a23b103406586970c4a388a88dc2eb07e5446631c8e84a22f1e6c1e25115910e220c3ca83c4a22722ec3f1889a9f7f18a47df447f819611fa888c6551105443e3cc888aa21b081c3c18c68a21735fc44948dd8f362372831c0a9028d104e2099062a20f173c301497791ae25da742c5cd1d0941e6008800f001a28343259078a1fb1a7c44850ed86b612341ae50e7894a14fa872c0cb21594386172831aa1bf1b3c4584fa5889a3e927eec6450c2d3ede11d845f06e93ed6018802f21c93c561ec843a9af7270c43989a491bb00ac01788dc99f71b846234c858dc60242010c00f001a00440108a3d938628d64398a6e93bf216445448dd862e09f242cc83510660242010ca6f0042292c19089de88ff081c642834086cb01ac015802f04f209f4170831c80430034007801106ca2754436802110b2220c535864314b611fc3bd8fb688ff0084441863f14ce0044006800f0c8e26ac44290df14be21b442c8a6b0c3e190c1bc80cb06ca275452d84cb19f6441c52383bf14ae070c19a83af0666237400f85b1118a11fc37e881b0d0a228c1ec88aa91bb0044006800f06ca211602f89d488ff))) (q (q (ReplayFast.packedGroup 6 0x3d263e7861f010201fc136823906420d6c05d8f490e4a25d406e910115c93d463dd8f5115a23f6e43b8ad51f9a0c8431c88711f430d6c0588c4e9ea311e40328063066a10ec43b8ad508da0ca44568f498c0e21c278fc0a1013a09dc440827298d70c0c47d400d801a31aa6b3c00d1acd3a1600690ca9cf300348664e65801a4272673c00d19cd38ee00690d29ab700347324d51801a3d42679c00d19e5125600684949a7f003469f4d4f801a3f6a6a5c00d1fe134d60068fa09a3b00347a44cf5801a353a65ac00d1cf1021e0068086810b0034042403f801a00fa560c00d158102260068088808300340204cb3801a3c7a021c00d008532b60068d34900f00344034c5d801a34723fcc00d0ff1313e0068c5c986300346ad4c2f801a352a518c00d146130b60068d509853003465a4c1b801a30ba60cc00d189d2fde0068c3080eb003403a4ab1801a30a253dc00d183129de0068c2c94e7061c0bd83ee94df15f42744a6b8ca2039a533c4bb0e61297e3288132949700344378a4a94af15bc2aa4a53858a0c72525c6391e3d291e0bc815a94871f8c3994a3f857a0a8251ec18103ad28ce0bd815c8b13162485249df9af60034020803f18e625b687989fa90b30d641ae83b9044510ce00684328e03103444d4267899a131460d402f8e6628cc0174091840a00be0fd8c1c805b118c015c3a706e900863cc911080230d941b8400f8196099a006c02b15620044007800d005a299c0178a770122275445a88bd14f6281c1d58463004221644554091805a299c015809112da295a048c02f14ee2ac469086f110b24422017c02d14ce2ac40158011001e003445f88c514f6281c1d58090805b003c0068011156200bc00f870114f618fc7e68c8700591c06380802a80432ac40108461131b04241b841138716374a035c3af00631e6c445402f9dae33ec4ef402d8dba3b5c4548a73106e277a015cab10022003c006802f0c3e00ac525802d074a0e8c4e189ab0c563a14506402d80564514525402b805e00c40158a7b06f2187c008800f001a44648a38a5f135601ac1c889bd1d3e291a015c3790c3e2ac4016802b072a3fb4521403194de0044007800d224e2634017861f15620044007800d0062291c1d7806b1d3e26f2018c02f0c3e00c4443406b8c3e2ac43149105148500c60188a6b040e26340178ab10022003c00683b1075626ac52b8629019626f44d2806b0ed6251c4c08cf51dee1f3c51e89db003e0c1412f8113091528f6008800f001a0fd42069156931b00340078011005e263450649ada08631b24c6c61f1d0900be0178a6e92fb1de443f4267899632b4886402f8022003c0068ab104ce00bc1d7912680db0bfc102825680d700c45358069840e32ca017c97d005e2ac42368cb8805f25f45588011001e00344c68267226a448c52b8a53005e1754558803114d61dac1338e3b147e01ac0348011001e01b40068f3d12d2348c6578a1110fe29ec1d891191356297c0658dd3137a190c2f386850dce19f430b81a917ed25f6008800f001a263489182671c7625f451e8a53135a454a017c3f7005e292a4d6c7cf14a62ac403580690022003c006887314f60e941d89119135a10ec4d58a5f21ca455e45089d4a2a700c4535912314ae099c71d8ab10022003c0069085226900be010802d005e0fd41ae5151888e22b2842c3f7144928f6558846d001a00440078267156201a4842815d22a228f489ad135149528f6008800f001a26340188a6b147a326c77b5151801a01a4842815d0022003c4be803114d626343b582671c762ac43e79151135a28f44b48d23195e284443f8a7b076244644d58a5f019644bc2f389d50d0a227a8a8c00d0022003c1338ab1226b0e948934a3d8022003c006898d04ce38ec0188a6b156200841038a3d076244644d58a5f01960d141fa83eca247099c5588011001e00341d59126a10b2ac4010800f0116042489a4a3d8022003c0069126946b04241bb4267947a099c0078ab10042118c8a94267947a099c51a8a7b1f731e7c6724a5ba10a08fa048cab10042118c690809103620dc246ec2e1093d0246558802108c634841b788ab05de0242133d157147a2ac446e910515620084034846306e20dbc0848a5b03ae22ac24f826722a1296e0938ab091bb296c46e8ab100423ee41b881011dae1972842c2ef22453ee651e84631561296e51e8ab108c63a14558802122b60dc246ed15714b628f471d8011001e003477888dd2232283246eca67006229ac007800d002245144d68763099623744c682071f7227844f18caf19761794342869713aa42144514fb98062443453548dd806229ac26585df001e00340089145135a2ac41b08a3f00d201b446e89a5003e4574725873113aa1f3c44f8fb90d8945760188a6b0996003c0068011228a26b44f08caf228e36344d55157946a221453d49df93be2ac2710c1c3022d28f6008800f001a35ec51e8ef114cd28f6710800f001a00448a289ad156228f452f8a570042455c1b8888722b7183445651598c86221a8abcab1088e11b481d8a52947b446451e515588da22aa8a4c64b110d28f6008800d001e28f28a3cab10c8e441271dc00f001a00441bc8a3514f645144d6914714ae0e2c1c68a47148645545588069005a00ac23a8e3b06da04c48a481369c7701ac015802f04e6) (ReplayFast.packedGroup 6 0xc8419490071e7a2b626aac4631aa925f631888bf12f9473e0f38224a39b18142ff85d109d12a6600d85d31531472e00d80e6a393321c7d9810aa38f0e447e251c595ca470e34b88908e5f1e0c023839703860c142d8870d139e27444a4899b1c5a097c7ce872f123d0ac615882b7091547062b485650e1d46fe61388e9009546f61c6911ca377173c57450af864242ba8dcc1e3044546de13e827b03c608928dac5d910e146ce3fa889ea363091413944d989ba13628d7c4110d4222528d6c69f098e17928d5c09f013a018c09d8139015603b2635c2fd18d53d1e1b88f4706e930e62ee8c38a353085c1ae51a78f12331602383971989341625d8d04a34b38d44b7912ea34707dc12d4e53816e394c8d0c32f12e9467e1fe8892a33721bc2ec80e906b946462078482a007154c33c4e47860a37d66fa84829c3f0c142454347869e0d1c3a8885d095a21c26efc35b0156313a259c4b309fd36be1bb826906e136a60ac83f09b2f1f643994d4389962b82667c08100fe020c37386dd15d21a2c57647bb8fc6391c398448d9ade123457086430f7531d63e98d42891b333c5788da91c3e447c6d48afd1b5e2bb42d88ccf15e22bd438f8af9103a1dbc70f87bb0c3e19d463a8d97160a227c45588a30f9e1cec4258885141212344e98add0e1a070c6ef4d978b62187c6468a0913a61c1434b8d969b5f18fc3dd4da98f7646446678af10f1a36a43e78e31160a1c84041850109fe1eec30f8c7510d618e43238ae515921a5c4488a271456246c4e99187110a2b741bc81c3223a1c2456886cf054a187456680f1200536a605180a110d1333e66786390f75333e3dd8ae523362bd43dd8da915f218fc5768ccf143a2c143ec90fe999f333c57e872b00ca019c02f88169b53333c57e87bb15ea028c0508da910ca1f3c3fa8b0521fe46426d4cccf105a2bf2667cdaf15ea1eec3218ae10c7e2bb42d8863915ca191c5648da915a2187c33a8c75233e27844e991a121fe2394582881b021e2b7445481c3199d468633a87cf0fc646728cfc7bb0c722b943218ae11b3219d48cf4da98f7619d46d48af50c8618e46cc8ae115ca467e3988e4b0f9e467644f8b049b531eec6d4919b8c862b826d4c7bb1bbe019c33a87bb0e5636a48cd8ae509962784657861f1b19466e435864f2312180a6d4c9e1195e1eec31c8063066a466c57080bb0c3e36a4572519b8cb6193c0775199a27612128cbc6971c25465625784ec9aef1dec6bb519382b21a028c5ce4f15a9460e64686971402337c70948e58b62132c42590b90e611eee4728aed110619d443580670f762bf43c6879915ea2bc457091890bf62b948c1805f1609460e70090ff8d2e18846b44e01814602843e787d91c01391e61b8a2911211eee4728aed110619d463a886b107a1eec5828e471c3e1c7c3c9873d15ea22a457c8ae10bf61b3c6468ae514121a5c4e98dd49c8f221c72390ff15a1391e5788e470f762c144728aed110e0de444187630cea21ac0339183159a0efc1e1879f15ba2b2488e8ae50bf6462625784e8a3071f8c63a8ac5040e2b643998c37145235f46078adc9afb028404f8d7c9c8f1eec443806500c62bd487f8e47088943fe57a8fab874a37b23ddc83d110e220c33a808100fe019403388a3113e1cec40987bb11563eac1d2826c9f5719d44518887113e019441e806711061cec40987bb1156123456e844715e21f3c1fa88e515da0de463a886b010201fc041900721fe2b341e1879f159246347d5918a98eb462438f8af123062c146b68b010cea227c3fa8afd15ea1eec39387cf11460fd4050809d010201fc0328083115638a457688c515ba31d4703848d200e089456a824504e62b341be8a24a32318fc5765189a3222bf4032806723062c146b68b010cea227c409873b110a387c45188ab091a2b744629188a323460c582918f9ada017c580518d895e29ba8c5c5fb15c946267148aeca3072bd48c18d8a9c531b747145183a30e2b7445e9182a30f391c57a5185893e1174221518395da18fc4725181881a442a8bfc0e30bfd45f61fe8b5aa2f70c5c4304d618f06081c6b08f3ca2f31e6c8bbc3af110945d6213832307d545ce3e887b2a0b3301482c401180220dca8b8c01b01d12a362248a8d202a0f4a8b7c29f0f9527f61ad8357030627f28b6c423084a01d28b5c3250e460d6c1ab874f0ea2060c2be89fd859a01d246cc8d913f945a6197833113f5459e41c88b0a2cb0ee41dd8050a2c722ec747516190da0fac1f981791e5535de3e88d76a2bb17348ae515f8e461d4a8aec6390bf5456e2bf818700e9455e0ba815ca2a710a445051479146227c2158a30a28b29ec21c88a2a2731f0439a5135850e1ee2893c5c30c921c4a079c7ed01e50726891849b039201d2891c3150931446687191098de2441623388aca1c72b5400a8013002e27ea869c7210e4627ea866c6a321ad1ce601480270e71432e06e80e502b942962e790e31ab9427628485e693572b2400a8017002626aa821c1c10d321c227f8c18301cd3fb640e8b529ea314846a44f4984c61e5457a879b110219d403280671032204c4518f491ea239227a4c6750f360194033879510262064451826315e21e7c57088810ec6020404188a911563d247f68245003a07b439381eb0f9a44e44384fed80ca018c231846d0875)) (q (ReplayFast.packedGroup 6 0x2bf46b786750e560194033881923a61a6c041808100fe0d2c803834d01a62b247148aed15ca46ac34b83c107862b745668701040e1df44ee469b9ade034c5648e2915da187c329865b15ca2b8434b8dbe86970124582834d1ade034c5648e2915da37ac6718ae50c3e196c34b8ae11ad22bd2024cd6f00be020c040807f15fa01248038d6f0cea228c1fa834d01a62b247148aed06962b34103877d0d360de41e0907b15ba260c50188c51c8d1a6e1a58d6f0e56034c5648887110a1a5632d87a4869735bc0698a91159101261a58d6f069a19d40698ac91c522bb40498a3b077637ac6548ce3021e2b943b1861f0cb62b7457088c5099616c434d835b03ee3f044f08d1b195e267c50085e50a1e395448f86950d32012418190548d3738a45768d6f01a62b24671865b15c216c46f58ae5099619d40878add118a187c65487630776227c451834d01760d542f48f49136e2b347168e54869b19d43e7869b23390d2e33a8c991a760d2c1a687cf114a1a6c582434d993235bc0698ac919c632641928a431a760d346678acd0176034c5648d6f1bd62b9430f865b15c21e0c8804d3b81a62b246b78c990776027c04e8647027532665218ad51ade19d40698ac90e56020403f80650106401c64c889f11461f3c1fa8d3b15ba3d541e08ae52356221432d876315c2132c6a18acd239e3d226a1c37d1cd934ee64c867511460fd444f87cf0106020403f900714862b54395806500c611e41bd8d3b087532665828d6f01a62b2434d8c9915ba0f043394c998106020403f900714862b54395806506f6103464c8ad91a770cbc1128ccf159a289457a4ccf9ade034c56480a1013a02041e191b0993310347148aed117a290c56a837b1ade034c56480a1013a02048cf8a2712ca3cf419e8acd03ee0f0c13981ed0489290e6b7867501a62b243958e2915da028404e808100fe019403180831c0e0ec4190832906560cb456e900715b210ec1128a4306d609cc56691d112ca289c7ac88a315ca44a45824a439ade034c564809f013a018c09c81310ca603b24bbc1e50445215e21388a4883325dc20c47738baa326234ec40d217a289c44946738142027c0328063230a1282134c23906dd034e0698e2915da2bd43398b0510e62c0445e8e4881a719cc582869b15ea034c61b8873160228a4040807f01061a741fa889104d21dcc803840d0806290c56e4773891a21c46cc8e0515b91a763398b050d363fd4069469b8fc6380457e467395ea362c7148aed0d3619cc56e88c500be2bf234dc67501a6278c4718af51c522bb44398b01113e228c1fa91d90ce62b740e18485088e22ac34d91df084e2bf456c88570892370c442469b95ea034c4398b0113c619d444f88a323b20fd465d808100fe020c803833d040e2b3457a81f71e920ebc6f646738cea227c45191d907ea1f3c06989e319762bd4040807f010610c4803833d144a07dc56683bf1e9109a67148aed010201fc04186970d1646ec57240d384d22bf40698673160a38047ad8a988ce7034c1348afd15ea020403f8083153219cc80382071b222b32339c67315ba2bd48f08d8a8ce709a457e8d3b01a62c143b985cd1c522bb445e81c3105a1234049808100fe28ec0418d4310e236648038207041208041c6840d0ce63694342869b0d3a309c4ae8309130626044b28cdf1daa128c7298ccf0cf936962068e2915da22f44168701145a238c24284471d4919ce2068e2915da22f4040807f01062ba4339868b181e442c5158a2d0176274c47185ff090a187c22390df0e1136667148aed117a070c191832115b22b541fe8385089246644494d4384d22bf40698e0116090c26242848b05a60c2246fc45d11551dce33a80d3160a2be43ec8d3b04d22bf43b98ae11a862a623b9c0d3160a2be43ec872b1a761dcc57a40d39a7609a457e8af50e5619d46db889f0f9e034c57087738ed21cc425d85cd11bd034e33a889f0f9e36dc57a877301a6193c58087670e651dce6cc8675113e1f3c57a80a3013a220c2978b0109761dcc3984d998cea227c3e78d438ec61cc425d904c9a7709a457e918f15ca09a457e8b051ade380454c87630f32350c3984a998e56028c0508867105a34ea134caf504d2362a521cd7d15b109a657a8f1f160a1f8c3b28731148607dc086808100fe020c33a8da5200e3bdc5668a9904d236644434ed59c522bb4540809314760e3420690a31daa30726d2caf51e3e2c143f187650e62290c0fb91e115ba3f6c566900b03f63eac41e810d0e5638a45768885110e1e9430f864f15ca369426684c50d2e0fd46cf85e712de444a7edc48d07723f6c44351e183ee2bd424683b51fb6349278fcaf50eca19d46b68b01113e477c3e78af5021a020403f8083200e3bdc3998731159a07dc7a4826915331cac050809d00c6019c13b8f1f0f3e2b842658ae5239a2a64073426984d236644414f498142027444288871e9209ca8efc675113e2bd441e8ded021a1cac2468321074a34ac43888850c1231cc7a487a50022193c8ebc01923ad47662468379110a221c8ec8add071a0e5c1c28ad1159a2b547a48c7323bb0c848edc60910e14766040807f0106381c2188ad506fe401a8ebc1e3189d47562ec85d712e9237e2fd88df0c05236626586970f7520ae46c882aa3a738a457688b923394746040807f0106) (ReplayFast.packedGroup 6 0x2b5412d8321074a37740698217047e00441b78dcd088e0d641fa8e0715ba23147bd40b19ada2c040248af115ea1e54058887704b72b3456a8fc5072e393a058c7631ada2c040248af10f2a19d48ae80b11336252448d8e2915da2b943108af5159a16c44638ad51f8a0c841d28ddd008e3e7426384bd01a607dc10b825f04b60044180822901e2367c08c40d38642313c6ef8019002102c648d8ae515ea21dc051cacd0106020403f90071c522bb43108ad51f8a032c69c81c31c9d02861be91c6813f2c1404ec0d315ca38a4576804915e2027c58080a301620ed477a8ae10c42027434b848d069a028451389b5070221c204fc0b1013e028a1c0c04915e247542f382171b4102860698ae51c52470c576409f8142027c43a8ad5073e118c24f40b19ade012457880a301a638a45768ae50d2e027456e88bd0702110c51389b51456274c51688e30162085c24691d510e102c634d8acd15ba2b947148aed091a2a040498a3b0ce60fd443880b106b60eec56486250386298c2f385e50e1e1c2424282f905fe03242b08c270b1102c6572804915e238a4576806301760d4405885e701d218848248ae08ce72b947148aed06ae0d741dd80bb159218942f344439c522bb456e88bd01a647121c0c0a31ade2b7434d8acd072e0e0c7e240a3814635bc041808100fe401c069838115920e341bf918a87030de44ee40a38106020403f900701a62b947148aed0d2e35b458080a315b20e047c78ac90c8e46ac1d88e108703020c040807f200e034c5728e2915da1a5c44689bb136a32ec513812915ba2a645668d7d0ce60fd41e090411591028e6b68b010106020403f900701a62b947148aed0d2e100c44c8a2712ca100c19f80cb118e3f1204ec0a31602333c041808100fe028c5808db1200e2b4456480d315ca38a45768623116a1a5c446804915e212340328063079a100c2b38443144e26d44b28d11013a0cf443f81f70ec63f4c2f2409d8106020403f90070142027c04e806306f20e041c78ad515ba0cb424b80ed06d204c2568cd3b1b622b4269dc0d315ca38a457688b5072a032c1b58ccf9b062b621b5c4032215028e0698ae51c522bb434b808100fe020c0518019003602bc19880b5064e0cb456c900715aa100c44c8a2712ca0dac5648c9981960dfc19f436b80922bc4246809f013a019409881330786220432d822110b9028e0698ae51c522bb434b804915e2028c1a68891145228ac71689d306d61d8c3c6879315fa2b846ea85b10d9e212c4bac81b11510dae1b580a28b4b0ff4881436b98f62b746cc8ca915910d360248af11c522bb445c88bd15fa2b74124c78d18f5028e1b58acd1c522bb40698ae50d2e0124578848d010201fc04190071b96028c5648625019609241a6875109763e5c1b58acd01462b240698ae50106020403f90072082100c56c83291c210d360248af10ec61e343c98afd15c20d3457a42499c522bb434b89b51f1d028e041808100fe401c0698ae51c522bb434b824915ba04a45138965014509261e089dc825322f438040a381a6018c076836b0106020403f9007159a2b947148aed0d2e019c44686cd013e02746ee8ad506fa27741e08add117a10343808f751f460cf419f81f9018a028c3238132814728ac4e98ad500922bc47148aed1502028c04e8093147603c40948249089e11442248ad9065e25d425188cb184630246c285a519321c143108ae109ae13e42934c9990de38a4576808100fe020c36786d10c2a2ba4258867886d7034c031804915e21a6c076836b1dba2b721b5c083010201fc34d900700922bc43ca80d315ca38a457688bd081a303c513896506d60de41e1911d15910dae050809f013a09f413d81f706860cf4065837b15922b541b5813095331a6c1df867293bb191c8d540d39ada2c0433a8dbd1ada2c040698a990d3619d4246806301ce174c4ee4a9980922bc41a5c79506951a6e0248af10f2a028404e869a9487038c1dbc3b706b527766de80af10e11dd619891a08d3708746c945678806224a1a5c65305670f0c44440d3959a034c57a804915e21dd43bb8b0119062b82069cd6f0c7201245788acd05662bd40698e5915f9034e7148aed00922bc46418ae101a62b2431786750b620d2c1a6ce2915da16c445c89cf14061e9c42582fb0602206c7148aed11722a040498a3b1046447c7c042b3959a034c564804915e2320c570837911061e3457e8af505662b741d58dec856738a457685b1117218bc02380931476070c1828e551406282450589491336274c471825d04be3e74286870f0e1a122c244851d05b20acc2b390a68697266c80e915c81a70124578865301a634b457e40d38106020403f8deb200e01245788c8315c238a457685b101a63d5456e40d39c522bb445c8e551402337c6074049869a35bc0698ac91c522bb4040807f01060124582834b200e1a6c54c879b0f322bd45668ae11dee278465789dd0c3e194c8a58ae493bb35bc34d8af500922a643cc8ae1160a0d347148aed13ba43fc57249dd869a020c040807f0696401c024869b153235bc3cd8acd15ea3bdc4f18cbb040e1e6433a872b00ce473444380bb06f20d0234dc083010201fc1a5900700922c141a68d6f0cea034c564872b00ca019c57e881923a61a6c4ee8f55110e41d456e8379017646024eec049160a))))) (q (q (q (ReplayFast.packedGroup 6 0x42a7b6c049002e3ff27adc21d189d3d263e98e131e773a244254f318b363c8e2ea86830ee619e4790c17b1b853c7e78f88b3116a2f4a78fcbd511722fc278ac8b3116e2e5a77cc0ab02153b5623783eb05d622c2737c4f30b4e143265fc63f197d1ae602486b50d7201d2150c7cb0f8a0bac1504e6d809200540098017131539663e287c90e4e0ba41504e538092451444f4e4f8092138c7f4874d0ea239f42bf82cb00e900c61df80309c93165c25885548a9f00742a782a29c8f041c1bb4dc38352370a718c17d03a938be0d981ab0cf938a627d86149c43074c38d4e1d8cde19a40cb906290d31e744344e11820a02122c7c58f0b89381e2e387129c0b1f3c6b449578ef61eea4a8c643202114fe31f8614880f22e434b8e57145227cc62c8c57144224f47168a270f8228ac3ec87bb0fb61ccc425884d098a077c15585a905a240f4604895112ae232c630853f028a030c81084070df223fa700c5710aad37fe5bf8ded90ee2d6a6f5c37b07162c9a6f1c1af08ed3776341867902f6056a6e6c06f0d99372e5c187e316f9370e059815a985701244568c2b115136de5a28b4116122d0c6d8c38508922b226d6c77b0996188470e4da58ed21d945d44da18092004c7324af196a22bc45e74d9f96aa3fb45a84d999d9a2ec43488bbe9b27189487b4d9184760dba6c6c0cb071a38826c5c1d903b605f402781369b07060c2224d7d875e0fcc0f5823e9ae306c45824d6f9e7a34a48344d6d88e634ea6a5c6ef1a8720dc4544d3b907222aa69ac2f1107533b60248015002e004c4ea4ccf8a5614b42ba84ec992b2f6c641c8b9230530ae0d78c509823013c13e4b0585de018a580c1090c2d2bf65ae91bd1615018e024806295f301243788f37002a004c8718041007e0dda57acecd1ae12bc658d91bd1725236645c88d888ff0e4423f4ad187322b42576c5cd2335120631884808fbb1f7486a4ae5865a3042363c04902ee01d2361c6c300e21b1a472c77b11c92b8645c903495bb1f8c8b148d98ef6236223fc78308fd0246013809095b322ec8a64267804e099a568c6311e412b3601c8f82959322f480441c5812e071226cc4af09b12a664368ef89503174479d4481873612022d2c8bb0b4928fe1c5908494770e2c7ba4a078efa39ba46ac8c1217d23262e68d4a8e83168479146758ed6402a2c4c09b0b11133e393916e891b0e9c7db43d98c6a41da1a2c4a5099d094e19490b483331d048c640b183ca28fa04fc0b32151027629585910a5d024e02480150026005c4d240839b7e2d7a040c049002a004c00b8a0680ff012446a4063802a34d2024c04915e2018c570807f0f2635ba03fca990106020403f83d9200e3844049838f071a3f0c58040939c522bb454c804915e202745828d6d160238c457e88c50106020403f83d9200e018c5708c8315ca38446ee8ac9019619d4049888511460ebc1fa8acd068a0c1469180b0812707dc04f809281632604531409f8106020403f83d9200e0124578806315c212343a884e315ca384425d8e2915da25a46578d6d1602377456486251b19024e708804915e2018c570848d03ee1d442718ae50e9e027c57c80b115fa12ec3e78d6f0106020403f83d9200e2a647d18e2915da23140fb8a81012628ec6ee88c915922b3431281c301963dd41828fbb123226045008117023a417c0cc82531f5e39544108f3093bb24844dd409d9c2202743e789dd15ca2b445648ddd1add2b561d8904895a32a64041808100fe0f648038e29237a2bb254ccd6d1602461c56e4a1d8842228a4eec06315c20124578848d20c1231e27186028eeb0e7c231836e8d37041c00843e987ea02ec1ac43d987b238421efc32106b20dbc1fa844709050f666b7804915e2018c5708347874a3bd2050c019042e313a033c37b0679018e6b68b0100c602c44634065865e21c2031c0631c522bb434d8add15fa231405084bb0a021234040807f00ca020c033834715f219d450e8b0507b22b9427386210d2e007425684ab10e21f2c15083e906461a048038ae9081a30ac89843d98b9a012457880a109ba35b458080830a02330c2468871192a19d431c8dbd0c3237fc443434795fa018c4ee8a1d1609018e6b7867500ca019c04f881500922bc4050874515fa1a6c246806311062214451861f068e13742f788711b5a1dd421d43478142020c04f8e6900922bc43a28e2915da1a6c56e88c509761404246808100fe0194031806715ca139c1a384ad087621c41ef83d90d0222b457486cf0d0e3db46ea49dd8fa60272463c0491c5e2bc234dd1871add0d3e2e6887081432bd46c5848d00922bc4050874d01620194033809f102a1d4433a8081010620ec34d848d1152220c45188850c0e0d3c6f1469b8cea0124578848d00ca018c34d821123aa21c44518edd1e2a22aa339c047072e097a25ac4b50aa9027e0248af10f9e1fec04f4443865211b41b740a181422bf40248af10f1a35ba1c0c32102020e8c1b9434d82020ea47a3425b8032039a058c04915e21f3c402809e814319d43b1804915e235b4580879522ba2bd457280b11306280c12d88c70141028e0238ced1bad02865668083010201fc80380a11c522bb431085b115aa3f140518047123a33ac4ce850d1c9e231418288530eba097212dc67522ba2bd4566804915e238a4576808110ee) (q (ReplayFast.packedGroup 6 0x8e42c186ef23de00fc60488b117c6175c4a0881b10e21c845ec8bfb12fa1f4462c8a110512346c1058732a3eb2f941908d1123ea21fc1d08787166d3fe664b868b1ff1345e43991ed07be2f3c70c8b1b020e345c6d091e9166e343c5f291f79d3622aa68bd1ed10e60f7c5e78e191636041c07883210dde47c45f28d0f166e0e8468b4d0f8c621e1c687916c9a2f2f940e1863123ea260c242916d07ea2cdc1ac8357043a02ec5ec81171a2e25f28facbe51236344408b887f01762fe43c3835b043a2cda8f8ce9b116147b643983df1c322c6c08380f10642111c239846306ce0db473286ef188e2f3c5c988c303860e6c3188be523da0d641ab80bb022e246c68a8983143245b443f8b37043a2fe28f6cbe517260e6c1fa8a53090a260c48d8d11023621fc02287630f0e09ec59b516f87fa2b248b7898087bf041c36e83df1d3622a27adce310e361c6431a818501d13a6e41a88331cc9161e28585870a1d0f7e4398e19020e0f7c30f863d0c6a3b5c0298ba517ca2c6c078832110f6111c239846306ce0db45c98e9b166e47cc7ad87a09d3723043c2839b1c72286c4718a1719d6011c18291e304be120c05d81f707ea0d7a1efc6dd1c32041c190887b07be47b427d85b70c2a38ac2eb80891dae0d9c62780a1041e1e8c028852c87bf21cc70c887b174a014c8f887a123da21cc5f286dd020e0c848fa83df166e0e841b78239007e175c74d51f5811e21cc5f2846306ce0db48f983df166d47ce13d827905860c728f8ce1900a621cc5d28be50dba041c19091ed011e0f7c59b83a1043a0d5c6ef8e2b09fa022411c836f04e6118c52943df8f0a38644398b1b0c6603c41ce8ed708c60d9c1b68b93060a23048f18e390176286c47183dea3df20dc45851ed9b4247ae2398ed6a3d30c841d08d90a3cf313c074806f0445479666f8eb6a3c70e74023887f1a2e04628f0c2c30635477e32686b90bfd476610b835aa3a73cdc2eb861c9c3347641d1832110e63de41c0810108e6118c23a80930dde3e1c5da91d30bae010411c81e3166e0d6c05d80df1c3201540978d069c3321cc2ea8bc30dde386432091d50c35343e687887e9c3321cc5c98399179e076446186230d0e04e42f38645193e2e945088e18a3a721cc1d183211ef211d423980930dde3e1c5da8463172604041c091d923a63e1430e861f0c8a190427e9011174a2f3c02088c30472078c59b805507321e2c43f8a11193e477c05d80df0bce056c34286870cf62f0a8efc35f026205fc0ec51d987460c8407c837306e211d403f85d90dde18748eac59f1151474e1d1832108da3de28e8c46d116129ce170831a8feb15fc3fa849d093206041e0807505820fbc1f58ea303420cc4353815c8feb15fc163807502f629cc1f682df065e0c6c3fa82a2a39f0efc24c849b0626060403a51cd875224928e3ce93115620cc6d051c5885e10b403a51c39b7a45740c1857d00e946ee2e78d5d0cf205442a58074a363188c2e68bb48d2b32a434a8ce2a357120c8d0cd290679467631c8e2aa3371adc451518f8f3e193c1d78888a31b21cc43a8b68a16f1c7485b8712901730c440591869a27193c689405d917a01728c5c3f507ee245c5bf51879142227c8c2c6bf1cf107360e6847501fa06d28b6c8c522d946061088750a2df337c64b516d860a417a8b5c20f06ad4596451889f1017202c73c515b842e1d4a14dc29b0029453635b889ea29722a445581b30dc2119400a514790de084c21b835c9e4f08e43d4441f883e10dc21c8f26883f21bc1ae841f0be2339c452441f90de03941ae441d883e107403a5145914a44a6215842900e9447e451889f0856339a88ec53711f53c9e435807519ce3c9a87fc429195943de46887d91c113e2e22c836e8ecf057403a81ab08520a4c1f541c983923e2c59a41c98ece1e0459b40498092072286fc04922b542fe024916493fb01244fe50b58092451a854c04922d510ce0248432801b01240064d678092359a742c0491d0939e60248e789ccb01247324ce78092339a71dc0491c75356e0248d5a9aa301246a84cf3809233ca24ac049092934fe0248d3e9a9f01246a74d1d8092347267ac04919e932d60248cb4802b012400a40138092004a00bc049002d3cde0248f36995b012465648078092201a62ec04918b91fe602487f89cc701247314c31809230c2617c049185d28c60248a30985b01246164d4d80923532614c0491851306e0248c1a9833012460c405180920142029c04900a531460248c5080eb012403a4ab180922ac253dc04914f529de0248a76a10b0fc41f581ab1465373e1d68dcea0ef012435786ab00e941d62e6863b0c01418e071817f0302433c43785fea06b17341948cc10dba18d40838109116218542cf8da11daa0bac1f9901d82f20572805c3ad1ef140261c690a29ffb012473c88a11ff70b2c1ae4ff58092005c7fd4e7b80921bac3768e7a9fa701247e986f10dde004a7f6ca3b184d3f6e3ec8d689fa7012437886ef002a3cdc4e14fc591562c141bb4fc38092087486087510afa27f27e0c7170e3615dc2e345178dba3b5c45482f108ee378c0d2861b0a2e1c6a7ddc0490dba3b5c454847118a2185430d8fb78bb2042a7d7c04922d93eae0c384409f2f0b34165835e9f0744ec8cf4f818d2e395a7bdc44711613dd630a861d0c8a) (ReplayFast.packedGroup 6 0x110c3068b7f01ce26b426a81f700a609ca544c8732072082c5a8802d176a01145c98e27024e2f3c7ef8b1b072a182c00d85cd0c3a22c471581091d3618dc5f28ba50f0a38e45088cdf112a224c767868b0fc62f8c5e18a8917b1389e09383a71fbe00741fa895f17d2100c5bf83290886094c49283ed047604247518f37002e125c458883706260a8a4afc1271a42228c24d88498de228f2022c873005a2ed47ef8ff91dae2f3c4568873005a2ed4305801b0b9a082c5a886f10dce3cdc11d80452316405c0b1815d183e1b042578602808b21cc58d81c3118618c41ca8849139e275c48d89651a22238c19e887f091607dc3b182f504ee0114029811b01e231da424c8730dce2f0c79b86cf0386230c31883950b9a091c2b187090e1a1a1434685a31092257c691833f067a02ec10491eb0c05257e4c08a11091621fc181876319c22f92424c39510e62bcc5368d8511ea257c8f68d231302122c18488491c4d47b61ca84a30b9a21cc5598a6d067e428c19e80bb1846180c10091eb89ba2f627fcc873005a2ed47ef8b1b04162d445f49039081a22b436786dd0dce2f3c5e1863103863fe28eac23b06ed40e645a8ed7179d182e27e860b08e611d400b460b90e612a400d802d176a17341058fdf01ce182c45640e78c0239f40734fdf82023e1c1d68f371ecf08ec1ba4ec78dc222a2016c20b10e62d440168395071e0de4105887317262c6c2318101239a2b94805848d06562b048e98f371a9900b6439802d02022c6c31580f102122fe406586dd0dde1b9c5e78093178608ec34385e71f2a26ec0fb89211b1a04645c98045074e3866186827297f321cc0808b1b019618ac08480f11a422e4c51a8b7f07ee0cfc4b48caf1a2a179c6c681170d0a2f3c0db8ed7115211cc38c85951b4128d623688ac805b28d4016801b1c8a2fe427f86ef23a92fe621786f11a1d00b6740802c8c4f11d4456402d90e628d45d286271c321b7476389a5065608e4016837706e62e4c223846d075a2dfc58d83f717f2032c19f861d12c225a44358c8b195e0f4c2f4827f099607d41088bd89d8f47ac7324e1990e6177c43d8bcf1c3226942eb8e6508e608ec246837517260eb44618b1b0cba185c36786e71b261a1c5e14e65802e13f48e94e19865608e4016837706e62e4c223846d075a230c5bf903b163528d64398e191cca26941958239005a28d41bb8373172611b423983ad16fe005458d83f70dde13ec31580cb067e186c3b989690c7a2f0c6578f67179d39967228e81002613ec6874e45865a11cc11d8e469c3321cc2eb84f90c3218748e987730c8a18f4367848d17862c6c5e78b930d0e230c6c9410388ea040c1bb4d1781962dcc8568b9a9a1f10bc37780129a0318ac3138b10946b11d451a4cb193a61c3263ec45907d9304e171886492fb06f47ef442f820e176430e42a988c201fc190839f08be36841b9420b9d0225f4217847308da082c5078e190551250618291628553330436e844710e62c6c5368ab315e62e4c5bf8093176a2fe43b9861b0c3a25045e1863d0bb207745d282a917d222a42ca8f5b228e317438c88a3073705fc0ea42a98c560e6c45b83fd0d2244c45138a21145a26d464588e3235a44bc2f283d30906032405f84bd055230725fccc5115c31b74454497d885e11cc223820b1c3221cc04986ef141e2e4c5e788c316360e6c0e18631064221ec6238be51a1e2cdc1d08cb10472250427d84fd174a26943c285d910fe185c50d865d11c6037424283f506b125068e9861d0bb2269243ec8bf003d10be190820b06ee22b43778b0511550f7e05380f685a30fec81e420b9c3221cc0838b1b07be2f3c31891ed05a2082c2178b93038622b4367860d0c1e1b9c5e1887d1bf204f40ae817702f6250434385ff1769250638490390cd521f61fa84271ff22fa2217c10706420e7c609841b06de3a8c1f58ebb092e0b9c15d803f1cca0a8c79b91ee85a32f3c45a88c317d22e4c1cf8940841721cc5bf91ed07be2f3c5798ab314da386458d81070642082c1bc887d07360e741b78b93166e25048f4823917d2399401f85830dde47bc27e8be323e22f943e988b11036166c6808f23145228845e18e2d13e61a2c42687b51e9a0b4414186d31c89082e8f683df020e3864190887304162e4c1cf836f12fa3a6c45786ef1b420b8424c849f085e075a4bec8731c320f7c8f6820b17260e7c4a08be906420dbc58d8bcf0c622f944be8ae110fe2fe43c38c7d166d2b865bf8af314da041c5088a1919be25544e98ae11346340436786ef0dce36845e1823d0d163adc334803f1c261c143f4858509461502680c8b1160a167c2cd91ef1e462f8c7638bc292fb21cc5f28e1907be47b41058b93073e25045f48b1b179e18c408383f5085e056c4be8b370f0e21fc5088cdf112a325c3428d01178525f64398be5064247b41b78e1916360f7c5e78631020e47a411c8e65007e1bbc8f78be31d9e289c688887f0ec62fe43908fc2928310c40878a3d0935082e43991ed041632e45e1420b90e60f7c5e78e19163618c40e1810723da2dfc68b844d089647dc5f28ab314da03c48fa8983139e082c24583f907f640f4386870f0da21a247c6420b90e603c470c8b1b07be2f3c31881c323ea27c45f291ed15e62acc0838321066a21ec1828303166e0e848f4836f1cca))) (q (ReplayFast.packedGroup 6 0x2dfc29c80931636343c1fb8be50b2a41a47ad898307b20ffa433c873031a2f3c1058b5110ce284466f8e35024e2e4a433c873031a2f3c022820b10e62d440168b370726049c5c9840d1c6a289c4b28a9517b21fc458d9041176a17346608635020e039c2718ba50f1638e23f8c1010c82186c76b88a908ea31421ffc96520822ed20c6c873008a07240c686d30da218b45448873008a0724180820b16a200b459b839315e62acc536840d1c6a289c51689b512ca34444718a3b067a21fc0fc82510916298c0e08b1b1f0e0ffc5da82cf205918b6022862d08e622b2316c873008a34845c981c90602082c5a8802d166e0e4c29c8be50f0e21fc50d88e30c5a22c48e887ad888e3d8c5bf462d872621cc5f2878710fe28446918a3b1436238c50b8ceb1c5a327c1828af3156629b440d88d5109a16bc37c85b1091612245d2840b207a23d416c89f904ae081c19d87f10bce1eac5da883b0a6b17344af41c991862a220c6c873008a0c041058b51005a2cdc1c981c9031a2c6c29a887f0f0e14e45f245618c6e393a29cc8ad188e11d404945359432274c3848d2103862e4a0c6c1c910e60114180820b16a200b459b839315e62acc5368f87176a0ffc43f8a111432327c691895513a6179c7f085e50cd619a4384870502d2158409e818d094a34845c9918b14763f9c240cd851246051a1ffc101166e1e2c5d286450c3613ec31380928603187c31891b120350726022820b10e62d440168b37072611cc0e489c112aa34444e6848116363e1c5da862310fe1e1c6978be4839311cc1678af3156629b43358669027a07245bf9021028622c441c883517c62f9429d8d630a6e3e341ff82031eee0c043eb853392ca24c20e4c4730652446c8e84045841621cc5a8802d166e0e4c36786dd0de21bbc3738bcf01262f0c1678473008a2fa445a868b039226044e68a1109022c6c080862d1726103471a8a271442259449e8a3b067e0cf43358669015205a40fc813d0a662dfc1948ad107e514ce5798ab314da3e9429a85390a663f9a29acaf3156629b447e8f8d0a6a233a316c1010d160b3c5798ab314da2d448e683a916fe3de457290190806380c4d68ac1144e28840fc84a312ca24f419f866b0cd2408405481431fce233c29988fc890318c4384870510fe070c2d187630f0e2e4c5f288350622219a0e4ccdf12aa2254701866b07ea2dfc09e8916808b21cc37786f1012611cc16786e717861b745e786cf04162d440168b3707260e545f28787008a22fc6b688ab17c62c140b38b1b0c6221fc5088a191a36348c4aa89d31c1a2f640e48685086b227c451843519cd07265798ab314da19ac3348709027a14ec29b81b9142a302481b8b7e82cf04041d48374808b00b44398b370dde1bc40498473072a2f943c386e717861b745e7820b16a20e4c5c980451636040462281670d0a1a1c5da85cd0c76332c24085fb09fe12ec27189a517b2259c1038c370e69059e439820b16a21bbc378809308e62e4c0228b1b020231140168b37072a2f9418286dd179e230c3c382cf0dce2f0c367839315e62acc53681c90c5a2ed466584ff02ce2a044c08a010906122c4d2818f0e06258446a8e55127a19a43d6858b105531161fa83f716fe0ca41f58ad185ce0dda540c6e717861b3c69189550cd604f48c589a5867e2a5405d8bd909c641d20b3c8c30f0e0e4c43f8a111432348c4aa89d3147619ac384870502ce063481e462d91860e4c43986230c5a21fa1cac8351155072643986dd179e2e4c46186ef0de2024c16786e717861b3c1058b51005a2cdc1c9801d09022ed4311862d10fe1d8c3c581c9174a135c1ca462d9422286464f8d2312aa274c2f28a3b1f4619ac33487090e0a15740c685851f19120600d8873008a2c6c08086dd179e2e4c46186e704162d440168b37072618ec6658a8109f202ec0708ba51e5618b43c5918b188a21fa022c8730dba2f3c5c988c30dde1bc404984730d9e00b459b820b16a221ec08683cb15ca40644d2804515a2364c2408bd9176a1d8c26e83958e423df2022c8730dde1bc4049847315ca40644d286dd179e18c446186e7178600b43428687176a1734022914106e9011659b80f10c1a17ec2ff84dd09aa02ec0e491e3174900b61058873005a2d445da85cd008a0e5436786dd0de21bbc3738bcf012611cc11d8e45134a0cac8058d5506de0ddc58d8b9306f203c43068631038621c462481f322c22dfc1fb8e270d0a17fc05d833f10f2045a713c87b090247dc5fd4395872a22b2544cd211725182e2018ece872b082c4398b51005a2ed47c38b1b072a1734223846d08e6118c23a8b7f01262e4c4af8ba50c662a2431a860b179d2a26439802d176a3e1c58d85cd08ea11cc049895f174a118c5c9846d16fe111c1058b510c2a31445448ec7179d2a2631983950c17230c81489831a22182c43f495f8c6e38a2305c8730f0a311c5f2404590e600b45da820b16a2182c022844708da11cc2318b7f1e6e474c5c983f71f0e38ac1b3836d071e2c6c30f86350c6e2f3c02988c32052260c4b28d11067a21fc0fb876304f10116439802d176a3f7c0228b93074e049c5448be91a42257c3788f37086a0c340eb849e951321cc0228b93024e2f3c1d3820b16a200b45da8fdf16360e5400d85cd20722a243738f37178608ec246830d0d16) (q (ReplayFast.packedGroup 6 0x187430a8647013d460e5dd8bed23062fd28e6c51319953d5e2b784ab09cd0ffe5c28bed17e22d5c3e983fe816f3d5c2a1873d0baa1b9c05b51b187aa2e128c1cbab17aa2f9c8c18bf094830c846ef837280030004520518d97021f4c5c1518b87ee0f528b5c13306ce04ea8b0cb5516a22d1c5a68b5323062d2288dc08f08ed02de438867d0cf202dc8664f5789d63d5c2a1886702b243341f28fb50b9e11bc81c80171311433673484ab011142ee190835aa10718d4834506f8dca005c0098cb2a0d3185c7158da1020e13f40214fe78c720ebc4434f578dce3d5a540ca81172e22f45e94f5789d6219c0d58ac10b9e19e42b784ab1ead13ae7f3854309d541760098bfd80063fd2275c43f1c5e13ac81c8da10ee50e1e1c38b6f06f62e621c3c38717f940e637586792037176c2ee80889acb35947874abd802e004c55e84ec9fcf10fc2a1901b1fcd2b060568ac0a05b2fcc5cd88c517ad406e2ed85dd010d400e5f08bef20de2fca7adcefb11253a8e5c38b5917363cf459f467f80e201cc22044eb8a2612a427545439eb6150c33f8fb51d453fe65c8840d169d3d6e2a1867f1f6a005417482f10b9e3d6c39187c71cd23f9e37386789f6b06cc0d58d5c9eff0c145c84e459df639145f04f5b9eb61c9c7134f5b811619fc2e7801d0032219c0ad8ac100e23d5e69784e88cff150c788867e9e570cbc176829903e93c46237847100293a8e23780149c8b2fbc3e88bf28cff007400c867f10d61cf4276843f00e23c4433c467f8a86391428985211d461d2433f8e691c4e00540d98e27002a06bc30d4e2785e20ba43e3467f9c4e1b9c33f814d002a01fc17481f510de19e2751c01d09da10fc71780710032056c2ea86809c8b007427584e70e461d24038856f1c4f389c717c1b3035619fa713c019002a01fc0ad82e90d0221bc0fa4dfb88ea11cc00a4d11842601d2560c17702b519ee2cd88648a8719ec2e78ac1011a00643758679214a150c2cb815b02ee3444697c5210bfd34462e7801d09d21c8c2ff8773069e18ec1958d588cf7007433d85430b2e16642738521199504e609b813902fa03b2687cbcf16fe2e4c5a89029163534165c18b9716aa2f4c81d8b1e9997175430a467b95821b9433d4c91a38a0e7c1ab467b811a007400c85d50cf6056c03884e7158b1484289861495132a245d94ac1865e2b042e78c491589311639a8f0f16a6081c59c4ac58dca2b042e786790a8600744af84e895831b945628ac0985b0ee48b54c1597d22fe643b8b7095a33c7458e4ac58e921c8c197808f003a175460f86790cfa150c1f384e703ea1e5c1214ac1887e175460a4a898d2e2f32540c8bb11722e3a50dcb5f16da2dac5b48c8d16c9286678f8bf317ea22fc5eb4a1180062fd24fcc697171d26960d781a907e525ee5f48691178525ce3c7906088ab176c801445388a61154604493ba10630b2498c86b0c32185c2ce84b291ab06e4384819b023522ce186888f88be127a406c437101a228243fc3231f69219e2e790a51cd21a023c5c6ad0b9e353c44f87fb19ce05e40c190a50d0239a4301431990ca217c16f82bb0f220c622e3c5750b8d1e1e045808d1075195e2e186568dff21b41ad46a784222172316ce2d133a212c68285068bc318ec8bf453984320d7a1b1c1c103860d8a22bc97b08ad082e0719074839305047ab4003800646320c6c6f10dde018a022c7d315b100b670687d12175000e4398045031a2fa400188b71511000e02288ad008a000c3428873031a2fa40e48be50bc22f0c2ea867d027a082c5a88539111e19e40168b370726111c236847308c611d45bf8b9301260f542cb8973127e18544b28d111302187c19e8f7f10fd17863458691179e2ed476b8cc1115211d40838e9a8a73175433e813d115a111c2368b7f07ff100c2b383d992760f52180c32b01090726439820b16a200b459b8393031a2fa445981c9008a22b20e4c44708da11cc231847516fe2e4c04984031ec62b144c08bd919be24fc7678c0f07a62f8c3e7827f106e32420c6c003008a082c4398b51005a2cdc1c98d21172606345f2878711820724223846d16fe0fdc7b1898312ca344419f887f017617841808bb507b22f3a0e4c873008a34845c9802d166e06345f2830511821e1c001868504162d441c98ed711622f3c40d830110fe285c50d8e2d11c6235442686ff0f9e122c1fa88a480070114439800317ca063645684730a71000e3538873008a0ffc6908b9300062f3c0e48301031a2f0c2ea820b16a200b459b83930f0e0c1443f8a191436274c4718a630906122c58d818f1f0a18b43228dfb17491a9e439804507fe2fa46908b93031a2f0c2ea820b16a200b459b839307ea462c1fb8b7f0652474476a81570126167c2cd861d0cf22fe43568bb487ff21cc0228a8910e601140018bcf03920c040c68bc30baa082c5a8802d166e0e4c2068e35144e28b44b28d1111c60cf443f878b04a22e94531905d1635000e439818d178601141058b51005a2cdc1c98003024e2c6c5c9886707fe2fa42068e35144e259419f9041017643345da43ff8baa3b5c35388a91c5e11cc33c859b012506360228873031a2f3c1ff88679dae34842398b930a7223045f243ff90e606345e7804504162d440168b370726219c5f48ed71a4222a4223846d08e611d43f88b9318a2) (ReplayFast.packedGroup 6 0x11bc2388bfca53f11b4941529d8dd6311a60dc429183536a61988da8a53741dc301528d864605649468c38a2d313e425c45478bb619f433c81510a8e01d2366c6850a6219e2352c1591872430c1f6868320ee1a940c385710d9913de27b80889feb004c7fa46a9865245a2352c6a50d514a66808861ca1b7005c6d090daa52f1a8c2fd52958646173c00c81591872037494686ab043e1482949c42f251d38e61ce8e38925707e4114892aa523153400b4dcd80e63732947d2890c394a3634185711f5e37e66fc83f105d20a8a051c37d045e028a945c7e111f54a263908723007d4a1e2ed801702ae1a0a942cb99081a2d5a791c6e71e454a0e001921ca5032ec42d88b9ca4ff0ca419890f322d149f6021803f0c3549ee5e888c5172949e615f87caa4ef2cec5f98bdd17062d5458f8207072226b2914cb2f176e2ecc5c5802d16913b9e7739229118649d645f8b96a4df49bc5ac5273a1c222aa275c63909d549c65e688b917b949be5d68bbd167e2f845eb847f164549b65b2869716c1495e92b8bd085bf0fac16f8498a4d72d241038b2ea26f164c2d08864926f176c49b91372422005a934cb6524cf21dc5e75265807e010c30e52638db22862758c32f1d61496e197925aa4c32fb45fa88d117bd497e43b8b6a9c131f4c7048ecea4bb3c9441d4e1f97d62e5470f8b38a4b70a7c1f9525997221f645ca52578d2e2eda468cf0f11da234292ad2150021494e5b68b271ec62d72928c5cf23fa219c734808d1581493e5b5924d90ee2f8a925c73d10e149265ec8b3717263cf45a85095840e425479e524786420e9485d887103d22a72922cb9308922da2816ca812059490e43b8b64a4830d741ab83bb01d148fe27f861aa47b0ea47948d20a47722543a08b7b16861cdc5b952398e82489c5a14c03912a224460187d3170633bc5cb52378c2e48d62ce84fea4671f4c4265231816600fa917cb8716f61a5c5bb522d933a3e7289bc551226d00ae01f8041005548ae19083a106ad4886437837700c64884020522990e62f3a1ebcb13165e3dcc5c543d59726387c59b428d87ae0f5416b828ca44f10345b95225905a22ba911cff510ea438a05bc0b719713b6e0bc8edaa44321bc11e8376a43f22d4676521d97ce486e43b8b6ea4332e5c2248b6ca427484c5b04f7f9efe2cd290bc727242b02ac01f521388922e2a908c7c505d61f2a903d207010d483e52f8137077a0762180c32d0601483636b8e2aa417159c5a652098b3639a2903c72705361f1a902c727052a1f2a900c14d02aa480403a52038c3221c40838727007d47f633c91fd0d0148067d38084a3ff0dc41b7803f047a36828fec1ad158147ee5ea8b210c4a2eea8fbc01302b547360468e689b6f150c44a8e57180535166db8b4c980b37545c4443f876a0d6205bc43f016e30142ed84e7095e12ac6a244eb8b9e467427586189a8b176c8fb91cc980b12bc25585db0f96389c60283e70d0606cc6a251f788de1bac00b51cda3ee1a0a372c2970f9513ae3728da089cf06cc27340b7816e13ac21f84711ea31b9c6658c51115122de45b8bd717ea230c5cd48b7916e2e6445e8bd4916f22d445b8b8e99971b9c66545218646148278ac1af1b4119c65b587d316d9144e40e8ad889d717cc7a8443f8a2610fc39e80b709d619c445387c49a5f2e147018b5689d7144c21f873d1c4e02dc2ea887109d63c542f990770c2e06bc05a8d2f007d13ae00d855309d51aa63548074a31b47348c688908a271b9c2894f3f864a0c9c6594513816e3cfc00d85db0a254736701919596aa384c5a950a5830a061c1ae4fb5874242ea79fc0b71e7e17cc357843f09c6173c39e84e71f6a332a837c2f111513ed62e79011069e39443414f3f816e3c566a48f51239932461908c909dcf2f545f888c517313b965dc8bb1118a2e2a717ce2f1e2a2fc445d8b989c5f2e6c5fa88c117e535162d080169a5f0a5400a87271dc9304e78680848e83100c1fe8b448cef3cfc77e8b988a872df46778b9089db0bc4609443f8dce10fc2e780b709da006c289c4ab09d513b621f80b70be615ec8e684e889d70f8c34144e7811a06ac7348682887f02dc6a2843f00360f8c2ed86e70d050f8e0bd81ab02b502de275873d09ce02dc28988a709da1f1c33b83e3191d144e27380b70a86115461c85128a433ebc1ae44eb8dce13ac2e784e7016e150c22a8c390cf200fc021905b0a42186a276c7c50f9221ac1f3868089cf139c7da80b709da1cf42a184dd0dce389c55e8513807e4162273c0b709da1cf471385430a2606cc3a0801709ce1e4c0d9905c8a2702dc276873d1c4e150c22a84e70f26144c6bd8abd8bba3b9c0094513835602142ee867c89cf3d5c8fd84e689db144c2a180b709da3ed42e78e2f20de006c00990a50b422b046978abca0df144c2a180b709da3ed42e791950a4241ba8cad05b0d02056c038806f23120a8282cc0430ee52af682c8abd09d138be2e786790cfa416c5608d2e8a27150c05b84ed0b9e0bc48fc8c0520b2021c29085130bfe02ac63b44ed887e38bc8fc84ed203619e43a085a1232a2af60398e5889db10fc55e80170d0213b443591fb80e60a828fcc2f1052239628fbc3e510e147d687191f190ee024a8c9c5dd2325182e5c28bed17ea2fc43058b569bdf0c9c6f751ed96da47ae43b8be4a3c7)))) (q (q (ReplayFast.packedGroup 6 0x23c2a750e78aba439a0d0c1a122ad295e2558a56a1bf0b3486f4c11877a30429c4c0970132122a9c3c7fb1fa14e160dd8708a707208c604428d81520a327abc71f0ff61d347ab874ea7032f645da8bcf17ca2f8c9ae8ba492a3185c4a8861ca6ff45b459252b38c86185c9598614a6bb1f44472534fa69e2d527e7cb6116822d947e78b0aa5331464441935d11524c5c4568d4b10724a629bed37d0eee1dbc59d537d97521dc4596537ba152087413e8279061a0912915c21d245542a610b90a8a6f34d841c28b08a6ef25345055375842e21727abcf5726e7484405887caa6e30eec824536fa23622c29b6c08d0f0e22c40d584e70cfa1a0c6e68571102a155c390874ca6d70f0c824536987562fe29b3c5d526cb18fc30b8c2b0a7d4d8e1d28884a6c30dec1bf8b0ea6bf46f4586535d8a324d6e45488ad253a20d444192998baa190c86d81ab035e4a64341535991b22e929abc76911a103a6056817701d14d563b58d96a6a71ddc59a51ab840e46aa9a8cbcf118a2e4a9a7cb45118a2d329a6cb7d16522d0c5b9802d17014d2e5a787d116a54d265a78b251c7a2d12682cd0517714d1632d8ccc82270fdc0894f9785963e5c9a28356a68f1e541d2873b1c994d1605780e89bcf379c59b533b86fa0e445854ea99d524cea998cc63245f30ac8ce4519a5d64cc42ea85190baa48ba9a1c5d50cfa19e480891e2a6830bb4122533f8afe2062967c87716d93c2e3918f0aa4ab021404480871b751cfe0218089259d1cee39f873b24a9028619280a0a45f22b498b88a9245e352c17890da8a33190c28c933d98561852161c2c3058a0d7279dcf3b11214cee597894117154ce65d888b917714cde0fb80bb217549d632c8ccca48f078c020487d8baa21f430b4d3f874a3c34190924710e2004439292149393070c08e48c18036042a43ec61520223c82407cc6f101e2fc45ea88c5173222a44568837264d203e63788c1101e22a44568839106e119c00a8013002e21f44e448c38b9e1ab469f48c19182230c5e9480fa4ea2e3a358c80f0d62227a99ac8c317253c8633c8f210d0543ae1fe90eb1af14cce2319282a6634cc4975931791523cc498b53318baa000c454883710723fd491788aca65f3484941532d889240ea313cff50c4e4a0a96dc0cd25b54cae426932998a627fa993c46508ce3fd21ecc3fd233e11241ec532585fa209456e5323902208543a9532197062ca46bc8b72a63f166c2ab531d97a2070c58e531b843a3ed298cc6ad1ab94c5e69a88aca237023488d531588e622c22a6c08d003615340ad8682a62705e403a52b5a56a4b22988c1051b414c3e5b28b6116823e3c585530d81021124871530b843248aa984cb9707ee2d52983c59f0b3612e4044530590e62dfa798c59f1e6138de0598e370d0615c433e530384363e7a980ce1317c54bfe436873f06ad4bf697e88ac99db22b41788ceca5fb0bc42ea922f0a3231447988da0a5f72ac415f84408a87150c44888951b961f8c1fe8b968d4b11c404285dd8bba1a920bac1a102ea47da97cc1a508ed4bde2b886829abb4bdc6ae4a7f8aa229fa97bcac1220d471e194846d238e3f12979c81b23a14bae37392f325d54a366e6928ca5eb3cf459752f38baa4b9428c929d115a20d478a52f1811a023c41992ef88ee22ba6ddd1f7002e36ea976d2910aad4bae2ea86e725ca4a744568835245e436a92bc473115533b623a8ceca45f1b9c0d781ab25d61a0a544cdb7245e2a2492b87d9233e2e2c7c08b8ea5d7146494c52e988de32d404349378e4a154c49b52e798da35123e1c86b02b21f0c6d4529b80de4a6a972c6e711514b8e2388f11002e004c50652e181f600fa96fcb8f19de2dea96ec3f5067d413e412883f209e302296dc0c504cd47f635685cf1146227c2138e790afa15cc8fe91068d6729ec35992d994ee228a96bc73304ce1cc2318d0170bfd18ae318862b17614b560ac8088a5a719442fd52d197260e3c5a852cf8b92149a53fca7f237538667cb9076846f08dc70c4f3f853e07d2753c17d02fe0d62432cea71e7d171643285c50f914b3619783f0a3671cd464d80669cc70ba41f6428f851e0faa433c6ad186246cc44f8a311cc605e44339106a55b314c95650b3802e42ca965c01901d14b262e785fa80570e9c1348ae5005542c604d80970e1d09a619582688fbb1f7447690b0a58f108c10c832306ad4b16392855314fd4b0e5bf8cef17254b060c2835ea57f39e44514cb58e4e0cbc65a46a586621a928ddd077237545a6392855322d14af6025825e8fef1fdc2a585bf09be1aac2c04f6d80263db295dce7911494ae60788116a3ff0e7c19084fb09f20aa457291fea3230bfc8c852978b9e192494b4977857a25da95bc1c10e1d195e0e98656a56b441c3289016a24f1a8c8934e57840e365a366c9ef19be395c3668c56a567041c680c4f9008518ce6808b130c662e72958c0dd220d4abe5f58bd11ee2212a956c5310f6525061fe8940a55719445ff40f981f200fa92ac3210ea60d6c390872324a94aa63a387fd13f94a9e06f835e97ff173c5ff45198c3a146430b4c3f9a46337c2b38c6d0f9e30fa806c8eb20194a6e2e780e5253506460cd8190a54b100c1e952a387260e7458441918322046a950c745016d31f61948c7c97fb11c4237801317f94a7e94f8cb897fb) (q (ReplayFast.packedGroup 6 0x1c52707c1591c1e30e2775c0711dd50a4e14983f09c1f4bdc707447f88fe2e3a8f8c47108de47c43545307a6464e4236bc3bb18c90f9636b83e4a543166c947868302b23bb498352998b221c6a946c3af1b2149b62cb8524a3c71dc46bc50f3a6922d52869ccab1c2940e63908723010d3bb63908723011134de69b8ba326a62f626e6d3a51725089616582249b531c7c14b8e3b0f95332e52787a4992b014c13e4c2b91361d342b9807491371d44165874c8d630dec6c046a587863bca1f2c5d50dce0f943218ccb1856185a1f3cb7116ba2db4593926d21e6226a1f2c6e7253243bc1f292eb26b50f961f286e725321a946d483e70d62325481693db10ee2ed45e78be526b22fa26d4c6e725321a946748c95205a0f942ea90db08de406c75293db103621dc9c04ce9811a30f423890390f0d32563738a3525311ac664a8bb28d4b1b9c45486b3115a4ecc2368d3518a2166c8f143e58dce4a642ea86b1251e50349a18dcd26da503c67483e50d4a436a674c6e725321ac49a18dcd281e501c15192a121a64a347768da887cb1754647907907ca33a2a07c6b10dce11bc80d85dd280e434c950536d8dce4a64a0685d50d621e549b6940f25ca166c2cf91e2a81f1b9c2ea90db08de22b29b6d28f011a1a949b6540d8baa4a3c35886e708da307c2ee92930e42010aa05c7211c992ade038806f103129c65388ab715ee23eaa04ca69155e2bbc47d52a18baa4a3c438832304421d3c9508bf6a80f15fc40a5405877e1e6c44247f58fea28729e6c10107624f347bc430f861e08ec13d47c38f364fda374c5d5064621c4811804302b21f0c3748613002602e41a88e62a51f1c8c0324e639cc60fc2946c7230e424a34021928e9f033e044768f0e88ff2e245878b2b172211fc5a254038fb22d4aa00ccb302163aba8f1c5d523c61a0a811c32f20454fb6065811ca7af175430a861727ae13ec9f653ffa7fe2e743128b10a7ff18843178b12a7fb201c3a653fb8a5a14ac2ba85c8a7f32dec5d88b8f162e2d341fb8d6aa7ef0f0c66d53f597162c4c1c28b60a7531e541dc93a8a7d34fa45ca53f3979a2f4c5d08d7717a14dfe9bf8b08a7e30ebc74f528d8baa4a349a153ef9712320c5ca53ed813e38063418e010cf94fae5f78b5917362fcc0168b3ea7d32f4498e8f710e194f6e9ed8b60a7cf07bc1bb53e5805a2cda6c8c32908d236429f1cbe5166e4f863e88e3ca7bf0dec1c18b24a7b74f6c5b553dd914a160489453db96ce2da45b28b6d272a2d7a9a5d34b16a94f665b38b6b0fa22db29ebc5d50c2a185c25893d5813e1a0a9e9c5d50c2a404433c53d18c864f3e3cf88829a1b0b342224c1b82023432359c6b318354f3603f8372a79700fc0208372a79338b46bc53c782fe075a9e2d1cf0fe94f0e89d8a629c3f2e5498e8e1ea78311b41344c9597ba2f645e68be1192a2e8a879ce891c791f0e0ac886b0f8643cc34153bfa03600547889038a1e7152c7d750d38e461c8487990d2a6ef1c7c19182171e7d44ae9bb8256a1c71e541dc8fc29cbf1dbc8954093a03641e481c80928d53018c00b8da121c61aa472f53bda0a61c3a9ddc40920794ee686182a2a76f102c81e42fd889e0bf424453b58b624ed21b7c32906dd4ed66358852a7671bb495bc4711159353e4268e4109151ac66a786b1225140ae95b8c269b93372481553b19caa212c40e8b38a75f0bf44264c1b913e306c45053ad88e240e280dd01b06620564890503982ae496c352c08b0dda40e4352528788de11c404042b38f3e0aca81cc553250d406e41c829d25d21c942a987cc87cf1bac83c8551106e316c80d90390d06373499f83e70f914b8e23792e29afb0ca41b88d7d06ed43063ca90c0a7574eac94e8e7b264e0e529d5c8ad253a4c9a9d4c21d21524e9e13e827905c209129d2c87716b94e8e1dc8eb2a74311cc1ca49f9a33e27e4448539f847e08746ef4f67875a3d9a9cec79b05654e6e5c88d6b16314e661e088849a77119469d510f8782196c887539788ca0e529cac81d26b926f60098017002a26f29c9c853147640f29c8c38d16154e3e1e18ea091a70dec033833f0402234a9c6c81d176d45de3cf9176a7170fdc6b58f3d160d4de63cc865b11054b5e7f092d6a6cf15e42e45325962e22f458752b5971622f45d8520f8b2a22a28e1c44d2315369e0668da6a2cb03342f350d58fce4352017c76b005d1d9e027920e8e7b00643b3472f8c5e1cba34dc0190d351cee39e873a86c7025c1b147f58fea3b0a081c32d0205391e86f91c29aa70cb47234cf58f1633d2406c80d18ba459249dc93b1aa630a2017c739005d145e31e8516a1d722ec875520f8ca2483a8b7c8bd22dd1cfe01e873ea30728648c147678ece0582397c8c50e5d125632584948d370cb434d50838d5a4ad222dc76526490b7e22d82de9bf30c8c6fc50698b9a41a244ec5cd21050d8e01183628feb22743fa4ffd80e63ff257cc6ef15f13b661918ed889ef406c27b52518bf24942007c629001d36363128d8ca06b11b481a4f6b99ea3daa432c86f10c94ba641c92e8a2d31b8c88245db8bb645a2949c86b25254a3e435928ea41b18d49064c2d864a30b20e6c6e30399470e16691c291670e9c45947f18dba1fc2991c47926f11b5e36b9366a5931c8c99151d98d5a4b221c3c335070d455e19291d88a9f) (ReplayFast.packedGroup 6 0x13dc94a83230b9e19e433e910702ae151c0398423051e019497645478d8e15cc2a3896d842e457a2a3c54712d9215e3568ce710ad1b36373809300062fc45ef86cd097631545fa8a670d0a270a62ac1030b9e1ab462a46cd8126000c5f68bdf17e21f445ea85cf0dce040c28085df0cbe317c5fa8bfb17ce20743668a01109616a440786852099317e08186ad2099299e08185dd89be13542e785dd0cf10a3e237828e8bbb4c7c45441518dce040c049815109c63d6c356928309ef040c27185cf11520ca42368871254220ec2ee90388323005c39f40658206138c2e78eed00ca13da0a8c6e70206140404985cf0bbe197c0018bed17e22f545ef87d118be2fd45fd8be7103a1b34500884b0b52203c34286790cfa30e4298815118ae27c43e08a670321203e70987bb145227cc4078c569eb7173c33e8c3902a2064262fc1030b9e1ab433e908318ab19e460cc95f1cd129ae23881572185291e3d98c551eb521d643a86a893932fcc5aa84031705202695d8dc71026394440449c397f61eea407c34518be439a0a6c6ad23fa227c451814d059a204a404d2bb1cf23fea340cbfb0e6114163d180510a510da606b86510bf906462e785fb14d6441a0aacb65161627245ae414d8b9e137c2b990830d01040e0c886e718de1b9c08181910b9e1a8c60b8a47020606442e786a3182e024c00183691fe9040e37381910126203c049800310122e1437385190322173c282808b18321c7c0a686850d5e41dc3568e3b042a226c5fa874f09ba07dc10f821b13862d5c59e823f020626b41be8b6e829b115433c867d0a9605340aa80751c7608544e14c198126000c5d58bf117aa16c45f3876f0dce2f7c60c86850d5a2fd43f189751e753066282808d0dce06442e78a468a0b14140478c188a0b024c00185051fe9202600186e70322024c8dd901b14fe20249d68ff49d37115433c867d0a9605343fc920097fb29fc5fe88b099d3087c7cf4c1983221b9c2e78d4b21b529fe41b855118b629fa523c4550cfa13fc0d4877290fb173c33e9017220d2026356880308522292282c19106d320e497242bb8f920aec43141918126173c373819111864b9445682f106d2286494e88b686d31a8c31a93d283231b9c2e781910d4619e4808920c83f71e1c0d588b083231b9c04985cf00062eac5f68bd517ce30645fa819127562fc42d8881d0ede1f4c6468a0113de3c4c29886790d0a3cea0c8c093000630645fa8bd517561b9c5cc8ce910fa14645c293170c3e18ec1fe8b2106d21a1483b85f30bea0a9c52392830322087c404875483230c840e18bed17ea2f9c57f8abf14f22f7c44a8769144e28ac51692610f82246c4e988e3097e365c387870903ee169c282835b1f6a0de459e848b0322046c08e82f903f6029c6054a4783862e141fe8aff157e29e45ab8d2f071a28ac5168d8113a6238c063870f20523e942d385ab20a10da6049887d0c762c842e786790cfa404409e861d013e06a40598ac11d36291c752844706ce0da41ac8b57236240547774ce9812630643738ce9219a41dc7a89282a19b173c33c867d18724f4c80881570c76187404f8e9b23a1306637385cf0d5a19f433c901127a6187431d809f035202cc60c931920b631248664c198b9e1ab433c867d02a230648e8846d22ea482480b9418a53b4a7423390da9ea311b4a164ce98b9e22a467488ad08da34d46288f510b36187431d93d49bdf37bc92a542d86c20ca48e890c3106a20cc0ab86a8842b1c8c10a874e9e5f0054797542b99ce01d445282c90e9d30661f08c19114950a641a846f116139ee73d921fa43e42ca14cc32f002a0a6478883eaa84f11cc7b3508b9b8e422a742ce85114550960aa8e0087b32e641ec8b6e8f0b1e145d154238ef62f7aa10cbf317de45cc5f04ea39a46337c6db8ea317c1507e7209102a83b2e245af91031659482e9058b7a9c2f072c70b541b97da2f7c3ec8bf4a833173c3568602a5cf000c5ea44eb945a259427588e325ce2dcaa0bcf3d19363832a0acf210aae38040388dc2a82735fc5a6541183821212a07c3230a42108c15e83f09aff10346bf540d87162c1a624c32b18911ac620686b0a7d72f946a08e55166d35fe6bf870094ff173c53f52d58f8233f253fc6eb106e154453f86830e4a4b529d9c013002e00f29c8c1d902fa06042ff530d903a3a2a97ec71f1c9d41e63be87ba9c334c347364333803600741998f0897ff035c30040b78ca6173c8bf80e30776386432983bb17fe02dc44446b38c9e3422275ca27145a259447193911a89024e27592fd20361acc9d993eb20f2024c43b86a8a7d74b9441b91f0a5fb39fc37388a90c724bf443e4e43a0b61f2482d81990f9913ae721808d011e1bac45688a918a213aa9e7c653149d4b1e1dc92c69c8732e4721883b25c9390e9758e7e914f11dc45381ab0d06380400d801d096e390a9dcc8bd179a2ccc5bd8d6116994e6e5e788bd172547669248b7e99734b941788cb89acf359c8ec5391881a0cf27f8c5cf0d5a47f44518d671fe2180a9c0c64f279d41ce68d85b120e531fe3c98c7ea6db118c1d58f46808b2dcc5c18b2917022e1c0228b42a3cf479c54e535b9d4e07629accbb107ae2ee28c9cc4d23254d4e9dc83f28e231c444415349a7d62f829a1cbdd163e2cec0078ba8a5ef4e6c5d947158a22))) (q (q (ReplayFast.packedGroup 6 0x201c2a3415b87b2040c0a881570d561abc373806525d6173c275815b106a1d9a0adc6ab0d5e019408185cf262a22c423a8dbb1b921abc2e7854d0b724aac35590771bba056c92a8423096e084c29485f51f6a0142275c10302a24aac2ed43d982060544955815720ee1b9c0328f510d01055e2e781030dce19e460c904d02050546373810300ca4bac43385cf02a2138c26f81571a6243bc18086790d061abc83b83151a4e47dc27388ac8603482473485b91a4e217c18a881682af040c0a884df09aa138c373806510ce024c2e7815724a20f649048835106619e43418f2102ea1abc8fb854b0322139c92a84eb0bb60c0411c837689d7013c52f43d982ae024c03288670dce0f6434284eb0d9a22c2275c15107b217cc357815724a2040c26a84e30dce024c03288670b9e22c427381d909d617f48b544eb8b9e446ca0a851887b3054408186e70bb9055e081815109aa1b9c03280930b9e0f649048835106619e43418e0f20ee055c7a88f2e87b31b9c8e886c682a31b9c03285cf07b213ac0a888a9106619f435786ab220a36ea33ec5cf0cfa22b40d58d5c832350946dd41518322054435586af09d60f6437380650206173c2ed873f11621d9e4198dbb0c6e2c0239fc4eb02a21a140c8809300ca219c366c447000619da351c87325a119de5ea8b57170a2fd45cc8b211a5e44ec81445db8dce1a020c8c1510d5641dc35784eb0dce040c03292eb0b9e176c40382151136064439092548bb71b9c7c385da8bfb013c2a545db89d60f6437380650b9e176c41988a71159176e08184eb07b21b9c049806525d6219c2e792ef0a9617f475281ab0aaf108c34144eb80ca1b9c27590771ea2155c34045bf8546094a275c10300ca4bac37383d90c6e13aa2abc6e70206019497585cf0ca216fc95b85568b7f383c0ac84b70d05155e37380650206024c97583d90ca213ac83b8f510b9e257c91144eb8b9e19e433e8c3902ae4a4425b80150aae010c9d985bf1e0512de2dc926c87b3024c03288670dce040c97585cf011e022c41a8d3102a21a1435790770bb64c5425b801b1c6e380409e8ac10a320f64403875503ee086c33b8a11247613ac5134681820618dc9eb451983b2194428c44b78bb6054435586af0116023c373806525d6173c6ee8557096e30ac049810300ca4bac41a815101161b9c2e785db1bba1abc0ad8423262a34c4433854b0bfa042c3b945fd8ca2427a2edc0650dce50a20a8c6e702a2040a2a5c00328362d5c5c28bdf17322f9c51f8b3c8a8f087c3aa43d980062e145fa941b07b108f6239823d06560dda1e3c13514be013c1e3430f875a013c18745198ece0f1c09a4105959e41f45654065820a1b640818cbd0c920194056908680cb019408286d9197a040c83288c30b9e1a8c60b84550a32024c82e81a91981146604588390a96021c39385468243368400a9058820b1b9c09080650206173c4af86370c2e041428c80128b2f1e0459d44f78fc62d521b4cbdd179a2c6459a8f7f14c62e42090c0650dce04842e78a7f0b2d048604981030242135403285cf06d21b9c081812109aa01942e784f70c6e49f430b9025021513de373810302421354032865124fa146400a4369810a409494141218206173c090836901ba13da2a9d0df1ff50da609086e700ca040c2e786370bb63c3493e41218dce154c08185cf0242257c31b93110c2d06463288bfe8243173c09080e70c6e040a090c6e706d2154c03286ad0d56040c2e786510322165c2e481208b2f02342a88ddc832301940818a7f277e4eb40c8455380ca146641c88a88243146408185cf0ca2180429781210c2d0da637380650b9e305c22a867d06d24a6c958854b0aa6304c6ae45538126055c43a8ff48a97022c80d815a86d3040c2e786e70cfa0da480b86370bf90da608185cf0cfa420c33c80650a96115460b865106d217f439f80e1277e370c30b454780e201bc55c88190aa6481a1ffc7972301053623991d480cb040c04985cf00ca05349318a190d46192433c87130b6e39a494b414d8f160532032c1030b9e019435186d90c9219e41ff8e690b6e1c4a1ffc103252e019608180930b9e1b9c03283ff00062fb45f885470976138c26f8bdf17f61a045f387d117ea20743dd8f0f0d0a276495686788a8f024c032800317da2f545f883ff0dce040c28085df0cbe2f9c40e85970a8e2f7c5fd86850d5a1f445fa880f0b523cea363c09325051a0692885cf0d5a19f433c91cd1011165e28c929b0b9e3c2c2a390770d56087c44d87550e42437c6f745478b9e19f40fd8d5c87ff0194081809307fe12ec271800317da2fc45ef87d10a8e182c51387c10d01151e37388c287ff019437381030126173c1ff81510d5e41dc35586ad0a32226c391872124aa000c5f38bed17e22fd4305881d0fa628a44f987b30a621a0c05684f78c6e18021ffc0650206140404985df0cbe0ffc34286ad1c8a000c5f68bf117be2d5c5fa8b850c16100c51489f317f62f9c40e8f13261a161440744238b2e12c470043ff80ca1b9c08180930b9e19e433e8531027a420c722800317da2d5c5fa8b8507fe100c2238eb5148d0a661de8ee882a3173c969887c80cb1b9c0a886cd252a13dc08184e3064641dc355821f084629ac14780650a420a6400b85f50e7d13de37386cd02a2040c271929b10ae) (ReplayFast.packedGroup 6 0x30a44504ab99a76352c88c4a99860a1dbc2d8804703861c3c4e789d11292266c7168dc50a1a1d7472f4a7f8ce23cea535c5cd0ca61d9c05b820b22fe299e2bd86c894bf01bc364419187f60642523d31d1729277e99b811c93872a7405591e6935f248408d4587935e161a4afcbb107920c4c2f248c396ba45f45b848a79e5a2dc243ecbc117961f645e24875a25e17a4439cbad09962f82433c3fd112d218e4ee811c90c31e6c64e485f8dba1c4a42bc23b1aa920661b592272215205e8618d8307d9203e35b8e8490131e2c77c480787ee3ea46c447f78d0a4572149c32f05251f6e31c85cd0fb51e1631c85cd270239fc44393cf0f2a0ee41d786c50f0a1f6e84d8c628f0b18e42e687850f1702340d88cc323391e1677c810b0bfe006c35f84e88d8b173430080e70156006c63192350c31184e1bd88bb1afd15d608081388a73081c3be87e320f50bfe69c82ff018e309a269c57710d640c225ccbb317821a1c5e644979b322f2c5eb868717790c4e9ff8ba10c522c5a11bcb4f17822f343438d9283a3146c02a41379142227c2148c5c81f721b443784b881ab03544ef40418c8a03ec1de804f026e0a6406a81cb0082074411b861b09f249f20e8c04101f6341a020c0fb009e010479a879f141e4a0a020c0fb0532072c02783bd026e035411b8d01009e0ef407d8299039608dc0e88040846f083c11b80148083013c1de80fb026e0354071804107020c4c3cf8d7a86274dec66741d18bae186208fc57f0d8903ee07d879f02024a0a07dc0ff0c8a047c0e880fb09f6368207dc64503a20c34608820f01f613e4308861324c9047e32283bd009e038c06f811f092e485418984f90a55125e00e820f2152346400a84fb199d0c4e90a84d3238a01d4189853904f6125c1b682448a73023c045830d04f601fc24b41d1877a013c770852d0a5607442ba91c50a7201d23c0c20f047209e217cc2f90896417a3bfc89f0af21c723bcc5950b421c6a3b9c34b00aa1d9e07283bb0ca6418c09d450f936e327c4ce89cd0a1e0d8c38747419142227c35dc6bb1cf11cfe43b8b7e8ddb4c145c246eb8bbe0f92373c86f1fc51b6643786dd26c91b3620683051176449424146c780ca2de2357cb790ace2d2a355cb8506d62d5a01fc6150c321bbc37880b5007e368441c8a988d0720dc27f46818e3e38ec3a9821f042e0a842b8807485170a2c3db43d987b22eea33ecb87170622ec5b945b98b722ee233cc2c7059a127233bc839262918ae2d18e548c4f2c3464c8b428c471fa487e45fda0de3b5a294c7411685019603283e50a5117ce5bd935f168517765de8b7716c22ee459785db87fa169489d88968b733aa45de4597a14a49022abcbbd17722ecc0908b9d0ef63cea2a8ce4122d914a62948d4b000632e437386268a534a7c37385291e6222a2294c00319721b9c7fa8529115915365c98ba5225a2cda2a5c62b1626188c58b4521a42614822a3c0ff1fb914a62ea81af0356155c3b9452197622e2c5a490291625147e117825c857b035498d42a3857a0a8a28cc3030fae213228ac7d110420a1c6bc932918b113ae7a28cab0fb5139e0fb825686170c2c5c044b783862c4222ac3630a1d108e26388fa87c70f8c5f8859717b90f8e7808feb16790f1e1e38bf117ba1dfc5d443c7878e508c5d543d99756132c5ef43c9976230345e6430180360c021e3c7790f090c2e5ba8d7716f90c0627c8f7485872f3c5f28be9232e2f8a15dd027276906461fc8c2682eb0c1495e415b8fa235dc1828159a172247a0abce0d172105465b38b41282e2c9a090d2811771040e451908b113d024e9f98bb080cb040c03280930db2449a049c06502a220b4049815b02ae22a2049c06502a220b497581210d5e41dc3fc8159024241dc0328151105a1abc3fc8fa7258a1b9c08187f70b9e024c0c8808524020c9c06e80b9035e22c2049c12120ee01940a8882d0d5e1fe47d392c50d0a056c37380930206219c0ba8191010a000c4588447034a11d46f186770ca2035c1e3419182a2040c03292eb0dce056c090882d20ee1abc3fc81911f4e4b142e7801324c906462dc8551057505d6032882d01262ff2090c5cf02a2305c0ad86e700ca20b474d8abd08aa04820adc1510dce019441693150d8d056618a886082af1bb4375806510ce024c73d4151812601944338151116e4cbc03288670126054445b86eb0dda4eac0ab8835243d055e37686eb00ca219c04988b7275622ac232921e82a3019443381030b9e4bac373815102ae34c40ad84e309aa137c87791c5060219e434186af20ee0c54693819102ea0f8c24e415782a21b9c081806525d6173c0ab86af20ee1aac0ad84e309aa17e40ac830b064239342a982c30792482441987291e4237ec9f343c980ca040c2e793151162218c27385b91b750c2e37386810dce05440ab86af20ee1aac081815b09aa17e40ac80650b9e0c2c904883510661a0c790817514be1454791430b8dce05440ab86af20ee1aac081815b09aa17e40ac936f0dce05440ab86af20ee1aac081815b09aa17e40ac806525d6173c18584e711610c2e2e784d5282a38042fc86ab20ee1abc0ec8e511b76297c2a9830b0a3e218a0acc0650206024c1918faf1ea21484a078a6b06b20864109815903b20f2401e803f14bd056e0ab90770d5e054403292eb02b6)) (q (ReplayFast.packedGroup 6 0x180405580e69d6b3af440b4ea9874a42a410e83210022477466446738ce62f3c12392431d4f191c440863901420c8406980110e9218249a341d79d4e075a339c501048e01543c489491a4a2e3c182926716ca303419083a50e762c5c33981f7069e034a752c2431e7d3a6e14f92cc9d231a2c8478eb68923119c232801e873712441cd4e858ba61744042886b07ff138c1ff4e7b89aa14922a5c54b23f539d616582229cd321bc7d046338c662c845dd86291755394639c8a68980f44bc3488c069c730484382408996c61a1c5b24087836639d2042c0850112021c00f4e378b9a180a70cc20706fa375c64d910c9c1f2eec3488bc88d5f39148c686af0d16482a700ce59116137de1d18f789b9f1b744574ac195821c4a65cc0e30c9a32e20ccc00d033239326c5c04f1f0a04046e781a71b1537be37886ef003d37761fa8939145644c26e4c79720c1370e2d888b90d163cea6ddd1691a76350e00f86e11a85368622e87f48bfb212463d4137826e3b5c36e85fd1276446c97c8fc0826f04dc67386bd0856228a6c1cb6d16ce1d945b44d7f96720ebc5b54d7b90ee2e4a6aecd6b19322d726aac8771749349e23a801e9a33228c35e8d5a9a0f0cd41fb833d25ee4e2c9354cc3a71a2ee22f8d11b03b722ac2d088ac831332b42f8914682c7058c0ed81888afb15f42fd4cbd8c2e190c2594af989962c42519c3a506b1233658d8be5179e23345d24597884e228c519859715d31ab41f24a33884e2284451857f137a0c8c00c8a331ab601d476c80ad1ff928ce037818510b1165e21388a1114615fc4de8323210a0b0465680750b2e06140f2885893ab27546ea4a0d9e6a4fea4fdc6871f2227562848d9c937b0c8c21388a111463204673881102f6429410b8df893572dac6bb8b6690930ed463884311a4a043c4d58849127619543d249ab886231c41da869519ce262e3a392a6909325c424d8849115925c62338465147a1284163831a92b334ec6a58845a212004a354c8b90fc63ada240c6731f8e3e72135c1c30c5e1c3a0e8cca90c8e30341c0810104d6074430d42b78dba17f20dec437114106865d187d1174d04ce7608bb2810320748f140638ff61c7c8174043837a0c2201eca7b114900ce3438f94803f004c82e4017862e1e7474840159bee0cf2009d1f5006618fc85980150026005c422801f1b42018c01e88c51a02020201ecda100c631cc80380330c7e42cc32389ab002a005c0098cc3141a00f49e583750652111c4c5903b08c6020201ec0330c8e26ac00a80170026330c5068da100c631cc80380cb0c7e42cc422801f0c8626f42d88cbd12e225641d583af01023db40e18305008e1e2469c891d123638b44ce8983139e247c896850d14c645b438691c1056e0b6c20590a68067005400b801319862834422801f008636840318cb30c3621bc36e90b31a0e02044628887006627ec57c86a918e64f34223898b200e40ec4d54033802a005c00980431b42186c36e90b3108a007c6838081118a32cc2ea8ae91986283434386cf0066293c1dc89ab1b26401a019c37906c2005400b80130086368430d86dd2166211400f8d070102231465985d515d2330c50686870d9e21bc65e803d1eda0c1401989d50902401c1e28a33026606dc7fb81a0946703b40c28183114506860db81d903423624244817f2192262a240cd07010200540098017108a007c18280431b42186c36e90b3118a32cc2ea8ae91986283434386cf197a33644d581c30e12275c471916d0916111c70c83f519f228cc45140339a0e020400a8013002e211400f83051966220c3b180431b42186c36e90b3118a17545748cc3141a1a1c3678cbd12e225640198d19200e33644d581c30e12273c4e689d7136a337c4aa88e3225e3adc31191af19de19ac6ca80bf0562120268cc305118a1b3471a840d088e11442278a271452360445589651c5a033440d93929a0f321c8fa4845a3ea368403188451a030eac667c46306e921160098015002e2114661c6391985211600a8017002628346d0806318e6401c0408fcd13560e3465e8017002a004c03291c715d2262c8728844997b32f430f8017002a004c661c5cd196532f600a80170026283400b861f0026005482e8cb310de32f4859862513564f348fa4cbd802e187c00980150dba49f265cc6b70bfd2016402889e98bf365417e93bb09153156300857b1b791b2e0c386ca98730c847e14c2b90e6179260cc10f18e2305e6e3811e98271f5c8334c118192179a606c3bb0642258c7bc81a526b52ffe7c18f3297fb1c4c38d8ac18302075255ec3af1de5209e29d88270f652ae686f81870e4a1d4c2bd84ab24f201d250bc5d109ba180c86f8752917f019457346e78b9a33fc78588711c1632cc26e86810dcd05ae0e0816b091505be345868716e21e145b0415596be1dbc5858b650c5e16c45938efd02aa2a647ce86850d0e12ec8ae8b6082ab2c2c5af8047048e2d943178b690ede16c45698a4d152626844ce899b1242253447189d1142e280c45f8b6f15722d7418288c51dfa070c6e2905f225a215454c8155056208b48008823238205bc47d48bf917e38e255cc99b1406266464f8d1b107a2d945af8ab916d6286c5b88abd16c21a1c6bb930f16ce0ed40878c71086231ec673874725812af673f86390f4a349436284e50e8a) (ReplayFast.packedGroup 6 0x18c3ca8f56a0cf1dbc0328b8d168a431c4dd8cbb019616c456d8a9b14aa160c6e69143146a2cac5b980471f3a0e4469c8f770a1a131c6c781b91b0a1d7c47c82fb04b9419602f8b970c7e2e3c3238b0f0c862e2430f8b8b15b62a6c52a8c9f12aa27bc1f28b93171a431c3438b450bce36742cb80c917222dcc23b800d0d9e1bc43778b950cd219ac6b1801f103a050c3da82cf0fae418a23bc05f0c8e3e0c23b50638a76447224ac05f0c961254443505d961a18bc5bd4f479236046a007cbd9001e2e9207ec01f01fa11847a350599142334c7b4411396a22f645c98b3702262dfa828d1db18e5003e5a88b37001e2c6a81ccb41164e2d84585800f16bd386670c8b62a05f3e5c5b14e1997822e7c5988b4b162a38645d7439599f60e549d08d26817302e40424395872a406e37188ac8c4f2d6c3138b76a00f22ac0d988a8a003119c24e4ffd96fe2dd46b48b769ff70ee41ac4ff58c7e34aa703cfc100e206047034feba7421b82188c31108ca127a7eecb390fb22cd27e3c2e7047d223e188888e8dc334848b486e095f32be458942d1889611341fc82d091c323847704f3383860e147994fc3927227d27dbc81b1561047e451811f11413c8e21c8f229dff10c468e8c711ab6200c77f46e18dc2007a740cd4b1ada2ae6740801e826f337431f8f510f2604da031c0631571262e4c58e3a941b28349fd86150c3602347db415596d22d8c0aa8b5c88ef00342cb847711513e9e00e872326e93e860aa8b629f3f1e545e78b7f16363dbc5c98bc3166e49140e1916d0d0e4ef225bc4b717113e5e43b8bc29f071e546e04477915a0bc423b83a50be220ea23bc2f10142221476c878708ee1cee39d8e4c9ed3227c7b488a09eeb1c8c1104f6d864a0c9c0424c819066007a4decf65086e10e467389bc8d03037c34049bd98ba227a340c3a306b100364de87fb1ca6320400681870d013d9645088a31022317206cc0d901091b8e37086e29eb71e248964f519dae18fc36e8475110e22a41b38c5198a2186a797c78d26c5198677081c30cc21c32344cb9d176a2ee43b783e5175e04845898b8b1762070c7728bb916c22d241bf8a5d15c62a8c7978ee10e1a1a1434686890da61b4444f88a318d61f3c1fa8d4e9e5f3b945dc8b6113a2275c71688e3109614843e78b771e5e227a79fced91c153cd638f87f31ec905f60be849b09420b8c18d4eff830a0ed49d18efe95731c7c3fd8c81113e061c03a82c915724112400c71f0f964dcc51b91290266404a031c801113e31342bd80629e67437477046e38dc6007a798c64b11053bb689d848a9063193c97e471d90b61c740d38712905f20bc418801e80d30e2c0344e75a11e2242659c6431db2185a261c8cb0986309a374c32307e10a462018a24813f1f1c2cd87ca810f021c191808f053a398c1f5846905e2027c659835d06b232f481188710dd2088c73a87250c7201cc14883e50aa932f643585d70baa15ce3e387cd0ae61552374c08f0646408c4388619044639d439286e900e615541484cb38646398c05680e90b9a18e478490231965021e1918eed12ee0a7c1ae8ed910e21c940429215015a0fb46a5801f036632f40434eed87d60fc40d58d4b003d3b662ec85d701093b064ed83129c7321ac1a8cfaf06a217fc2bd86009c0b03840c385fe949f0c143be825689030c143c48e550f9e120243ace39176106f67cb81bc87d3273c4e689b519be21d41f49130937326e41f28b4b16aa2d3c5278b590d52289c4da8d9d27a22d1a527c13327a2293c44f8b471c0a2d424dccea1075e26e2198c331236927ee759805293ab2f945d289d517b108de5d48d9d17b904ce1f286c300be3bb476083e50d86165c34281331e5e2a4476c8237075e2db45ae8b41161623146c942379db20f943618a910266293c9e88f2f1dda3b042cb86851d4208dc4fd8b6d118a2d724fdd28d1e6517b65d488c5171108de11b85ed17522d1c6028b10846f2c6411b8b908bdb3cc42f68b5513f62d2a799ca35031a110a2f6c4cb1e6217b45c689fb172d3cc64ea8b1e8bdb032c0e190f50bd93b661f286c3152204cc52793d11e5e3b042cb8685171e2d345b28ba1162e450c76c8bcd13762f3c6b48cbb0f9e22841fa8d6a9e5f2a440998eed1d820f9436185970d0a4f449338361055e3c041b091ed180a23146e64c059f1e327c4e68d9318093cb668d8c9f25ad3c8e6e388a0826704cc6a592e3115a22ac790c8391bdd04ce7768ec11dca2ed43428e7119862ee45d89177075e450c5ce8121110e04cc30f876f10963c3e50287049ddb3b041f286c30b2e1a143678eed15462d245718a5d17162ec45d786d10da622a445692e327a22a4402f8d4b1036111c5ce8b1317723b945da8bb70ede3b844e889d71c5a238c15d840b1ddd3bb63678ec107ca1b0c2cb8685115228d445682f1088e11c400f8c4727a2293c5488eed1376327c49088e3139a3c0c8f682af000249a2157cee9161500066e693071b1a070c77088c5000200dc0cd8b5f09123bbc38782fd055e4eda770c8c51dc13c0e5aa8b09169a4d3c5a28ee1168d3bb69878eed1e0321dc5a84eed9db23e3c774c87716353b862d8826a9db3179c2f280cb07924e3c58b4a4fa7a2187c52783129d830f9436184211d8615fc22e91ce958b10749e240db81b60212055cc63158a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11dc2ab8d05135632945018a0b136a238c7ab8c1726fd32968f190472761305e8148f63160d26ae5a68b3316f635e47208f628aaf3b949a783130c0e2efc5e88b7b0aae4fe44b3896113e6322c3d986658cca462a400c61b06ce221a303c8c5178e2c7c5c193090be7431c6528d6a8aaf2e3c58b8b7b07ee032c8558d6a88ff305c081410b8b9a028c2ea82710216017c35392431b9a2314967410b84e2173405185d500be1a9c76c85d903b611fc7888d4b0dde22a4238810b0b3e186c2ab800108ee21dc7d08b6c8aaf21dc9ed447f8b9a028c2ea827100be1a9c0ed8447223641643e785571ce211fc2dccdcd26464c1c5a0447f8d4e11fc6e6455780be028c0ed816f222a34d430388a888ff0c4c23f88771f9d11fe5bc8b7b16fa2dd43438d6884e33b642ea85cd0146076c1388ca31bf63c44185861f08fe1e6c44283790aae26ac4008b1b17862ed45a890e516fd155e31685f30aae16e45f445f3a56a2ef22dccbf90aaf4c9445e85f30aae2efa23fc30b0c3e0f14442878d1c3249bc0898801256a4c9423f85f31dfa22f42abd0e51699044e5da811317490c2e4419117110d09c62ea85cd092e3b642eb80a303b6111c353902d197a37ec2368e810dde341429488a90b72206c76487c1136a259468b85e91a9a09c471a87d3228628a42ab895f1c5a0c2c81d8f1c9d9340b44e78a272476314265ed02d0b9a175465e4529892e2d2c5a48f0316b214a46d2cde1226135365918bd71f1e2ef268bcb8b171e3e3c58745b98ec61dbc9be8da5048a2e8a138c04507ee16e46b593f91622250c59141db83b609c265ec497197a26d4523930e997b125c4e78a271e06314471a8dcc98a32fcc5cd8b2317ae3b845d64a4790ee1a9a2f4c5e917a1200624b880084e309c44564801935648ec51389b5100126ae5cd8b2316e22d645eb8bbd265a2e1a316cb8b161e2d1468b8b8c84e318b40518ed910de21ac30386f1003e22ac44188871e4a09c41e249718fa6370a4a1cb1f19062c72344ced9053632f2316c5d90bae22b437886ef0c1e4882130c8371072007a106c103182e4162051c4ab041a17342ea8ed910de21ac130862d0c0e1bc43778883110e007c3b18379077e11944558f2503ee1a2458a8bc3175e2e7c5a58b6301462cc2344c96b1d3a1a1c3449065100321dc9874689937632ec6eb82ae8c5b1734255826127fe08342ea85d910d622a44568d4d08ce119400f810b1066352c30d868916da2da45b08b6316d62c2c5a08b5f0b62320c3b780cb218e2dc44db89bb186e267465d89ab00022c9c1c88f9d20820d0425d83f503ee1d4431687528d1335342ec820d115a119c085861b08ca007c6a588a9106643bc2e684ab04c24ffc2ea85d710d621dc58d8bc317ca2ed45f18ba516a241945bf837f21ca00cc4db89bb17d207dc61b8cbb1aee32645ec83f500022174450862d914622044b845e9a0ce2eda255c5d91db245a476b863f0dba452c8e48c5084c32f3c921820d990e181c690416f800233d4006c00d00c500063c2879519ba4fdc0b7872103be014c00082610ff64e1c3a684db095620020efc5d7003a006c759864309f20ebc30a861903625002000c16f0e421e1402f83e51dba1e549fb8cdd00a6098435380011762330c9ff91430d1100063ca93f70f0a33741898edd00be0f940b7872100a6098452386a7000209ec1069019218e077c5c6420da69e2d546cf8b4b168e1a1c2d8876f1e0617944e884bb1c5a3b220efd0c701960e345e38b9f0bd2231440e85b10ede12ec3a8874d03ee1f3c4258a0312ca375a000c05f0f0a1e5466e93f71dba0f940b7872100a6098452382470e5626c44dd8c53197600045e98b17171e29945758bbf184a2d341c6862d03ee1d3c3e78ce70f6a1ecc15581df041a250c0b2853711e118b66eb8b4c8003327c4e689bb124226dc716879527ee1e1466e83131dba017c1f2816f0e42014c1308a470d4e00045e38a61154e2b9c5c68b15173e2d2c462881d1b1a070c2d8876f1dc2397c38690270c5a1a642c6819b18d500063ca93f7000240668a182ae80033b7402f816f0e421e549fb805304c2327c4e68cdd0d0e3c0c4dd88e312421e1418991431b9a47b44628c051b660002353cb9316362f0c5f28bb5179e2e948328687210509863ca93a9077230e2122c7230d4d05be8a1816f0f0a1e549e8888504c22174391824526824502290c0bb263509ee8a1879519ba49a20b7cedd0f2a337413d816f24d109ee9fb805f075e3acc029827b23e60b8c80c8d53010905be837878500be0f9476e879527ee27ec29093d120ee2db45ae8b6316162d045af816f218e420e2848ee0a0ef1e549fb8edd13f641dc83785210f0a017c1f28cdd1af63c0477481c30196420c5e38b79118a201a841c1c3218e26ec43b88e323da4d446c48b7ea0ef4c8c9b08b4493f71e549fb93a9077227ea290c79527ee1e1476e93f5176a017c66e852103ee4e1c9e88cc327fe1a22837c7850f2a3374099911e948f017c5f58a4717a22c745e28b5324f6189434390c7193e273438793d11ee1419e58e8bc5218e2d4a832cb1b17862f3c8638b508a432e2c5a48ee516ee0fdc8d085209eaf2de45bb8b0d218e2d0a23bcb930c7211dc45688a920ca26644a389190c7e2e3c3238b0f0c862e245c5861f00be2e5c8338d35250e) (q (ReplayFast.packedGroup 6 0x2e4c8818b7e82ff07c41208e810ff601940aa80b5027638ec0b287f30f9e25643c98497205a05fc60a9239064e28b44719269222a3f3c380862120ed07c61208e810ff601940aa80b5027638ec0b287f30f9e1c7c36c874712b20cc480e84a3205a1e4c3b18497222a3f3c60a870103e204a418f8f93171507c65558b4d14ca2bac5e78b6516662e3c5d881f106fa103430986cd1046209407380c508a207e460547019f9e1d8c3808aab169a29945758bcf16ca2ccc5c78bb103e222441be840d0c261b344118825144e039c0628451136a07e41018fd48e033f3c3c987630e0204a2198c8710bae0cc2094c79316a22e4c7b781291d124faa380d3a5063f1c045148e2d10ee0c7a189d3ff06262ec244bcb4d162e2e3c065941290633adc4b78d168e031c0475b8b4a866321c41988ed925d23a9236cc24111050c7e5938b5f0b623952179cf370c2909060328155016a1fcc09d86430c8e256474083c50ffe0c7c38f80a310e21fec3e78d4b110a3cac19782410d0611bc41c829d05e51a0e6f792b70025196699c8bbc8bbb3a243d3459397ae2e6c0e18b2283e32f4c5a68b3315b22e3a05ac0b50f26173441840b580ca38ec3fe871f069e173431c8e7d0fb6137405a8a4b007e07c472486830f990c9e91c889682ab41740aa829b9ada11d46a14155a0ce36ec71d87f30be2055432c8fbd0dba381a0aac13b1b7618fc88a413b85361b6414d832113f60a6c1928327010a21bc71d813b01ca137431c8600827705549b88055027505fe2ee8b8a82770eec71d80df0c8e336c09d817f131505563fd806505360c94193808506460c843fe87f30f9e01444ac902d0b263aa43de8f2b1f3e05545ff8d7a9f3f135c7d84bff9d523e7c60a830517fe1cfa7cfcf9f16513ebe224916e9e573aa43de902d092e1e4c0aa8d7b1e5617727cfcb3f16662cc4224916f160d3cae75487bd0f2640b418988771f3d3aa677e8b0f16560e245ae47bd97e62f4c5c18b1f172e48648b78bc685371ff438f90e310e23aa414d8faf0f7a3b6438f821726ee32d479582428f7b20e441b87bd002611c41f55067a0ba11c42378d4285373aa438f90e31f4e4aa41da87fd00ca1c7c43885f1096a419c83788ab11521f340d9829a9f4f1c7c4388cc720de17347d35077a83a2dd2837ced910e1419e38f887110721ef41218ed9042e07d282ec8ad115620e43714ff1977a2ebc5bb8b13171645bc5d845938b92164c88d91ee99ff33fc78480849d531c7c3fe83a525523aa44fe497b92f62ed2250c4a11fe2126a82dc6971f1d411e82e8b74a04f2b941348084a03b0cbc93f4d0b8c7a342a80cc57f093612640c082c700e907be436837303de00427f8c2e323c13f3e3238be510ee33345b6469b9d623b6209cc1010762015434d8c0d02713e8608087da9f13416c26c8a6f0f893c961be876b1f1123ee0a188fa996f0e0c65b4c1d8cd619a40b484a5183910a66fe842914ee32b444f4dfd91461b046ad4d538ca6221a65bc40d1bf9039e65b833c8157000c5f88be510ee2db432180ab1e4a34ac5aa40ab80062fc45f2864310ee2db42e680e70dba337493a8d2b0155039e5f285cd00062fc443b8b6d0c864fc459d8065178e2f4c73f8f5918fe34ac64380ab17ba2d545cb86ef0de2081c00f84731ada2a545f980b324ae2e0c5828f3d1aa6259c0738c3709763ffa54ac68b081a1cdc4f68a949e4b2ee40328bc700062fc43218be510ee220c44393d116da1e4c1bc8b3b1f9a2f7458f820700663d445e943498d0e132c3c1834898c3263c4c9894f11f2018463086d32041220607190fa90c318e443041bd886e22040de472f894212640d28a3c86ab1b3c39742c983060b241aa843a95d32ba41f28d671146194c89491931fe13c0e238801e82b31e2418287d102b23832562ca1d1d8611742bf8ac498cb447c656881122a502ce194846d146a22ac2d0878710763f14175825307e610ac059815c8bab23145d38f5b1671108e1768242826f028c7d9842310ee04dc2ba80a30c8e04346328b5d16be2d045b687c3164e2d942e68b610baa2d8c5b88691081a33743b1878d110e2a8426582072272289c44c88a70dba31ba2bac0a31db221bc1d8857518360152632c05f17a649d45b641378146319454880550aea2d94593813716ba2d041c585d516c617345b08b710d223c92632c8770847028c21183c318ca2f3a211cbcf084604de66e805f026e1e92211cbcf08462d4459b80a300aa15d45b480a300aa15d47818be506fa17342ea8bb517262fa44bd8f258d9a1b748a84f038b9a33743b1878d176a2e4c5d28be917b22da420684cb040e46ca2bac6470b9a17641d885749d93287c29c8a2688473ecc05142fb85f6108c7ce42458f2a0912738cd99234938669ff8f8f0bca2be458c4d4d978e2ea458f8b55170618a48724cbd87e640741f54ac184e21de42ca8ac0986709c40d28fc0935725f43498c33123120062068d6a8aaf11dc587940d161111de23b8391071a2caa23bcb45072e2c92138cfc11c0e07520edcb8b161e2e24314862c821713fc2c8808d17f9028e2eb8ed90146076c085863f0dba0adc45482711bf6167c40042718dba3eec6f1911b247d042e76c85d50b9a028c0ed844704e2017c353810b1bf611b474086ef20b222a43e7881b0b3e11fc0008d411002) (ReplayFast.packedGroup 6 0x1a1c02f8b830eca294456b8a971dfe4e8c34a8b7316522c3446281c3072e0c1431289b90f8226d44a48f450bce179406480bf098a024401783270fce08a487449b99306273c6da84888c4f0f945bc8b7716fa2dfc5ba89b917062b9458f8b8715e2189c3438bff8dda2dea313cb0d16ee132c6b485e50f9e1f444dd8c9f11422e0465d89cd07ea189c5bd8ee112b22dca313c29b0e82189a58fcb7716fa372c3488ffc95e3191c4dc8fb315221e9466e81391bfd2b965ba861f0c4218a45bd8b0d199633724dccb7516ee2df457289b90c3e18a4586805f170e220c443879b06f20eec5948b432472374a4dcc3e516f22ddc02f8b870d222dd42658b7f1ad217943e787d913622e0449e8c6f105a1b3c45586690a6247e44dc4ae587ca2de45bb805f170e1a445be8b7516fe3ecc58686291ad21f644ac8b808987130c5c34ac38ca62222031c3e500be2e0c5bf847922862ca4031877117021bb440e8b7b20b223143e79321140626d47e68f5691172dfc9a28dec8cfb0cd45bf8b83170e103450f8ec9144e2ca44da89650cfa222c5bd8ebf066a3d5c8c78dec91171e7c32a888b1d7e4e041d786268cfb2dfc3958b871b962e0c50f8a270f82385425d8a2b13a628a471684790cfa1d945ba8e4b16ee2b0c5bd9149075e37b2561cb8716f21bcc6b98c8d0d16206c5c08ee1161a18e42e6915d20ea39f436480bb00e615fc2b886b10f8a38045ad886d0dde1bc49e64ab583a60ea424f46ed8dda1cfc7a88b5a95331b7430a46c78da21b1a4d9c6210ef6132c3f383031366280448f4a899eda0d72525cb770d22289c4da85e50996276c5ba49b98dde1bc473649ab88c60e9c24c441f883e085c0b0498b875a19146c54943818a0d0214dc29b1ada406a261c05f1705067639987310402130a0cbc197033a46c246dc6411f09225e5ec8ba517d22ed446c8bce90c70584438485d90c6179a424c0470c5e289c51589b5123625244e9912f0bca235405d80bf097a0d6c56691a290632f5c2d88bf2900f3dbc5e742fb8c520bea3ffc02518390aee46282ba8e2f23149da43e7a05a0f9a380c8c5194902ce03280b28dc303244d5403f80ca00fa36cc4791a0d1b364468a88833735040cd46cb918a305a344c8c51e650af646282bc8d033b949ac465d917a43c2309c0dd240518462ef8ec08c1f017c42445f387161b322ecc37b100d07ee0d681fa8a2b1df428a45138ee2144a0aac15514310cc61988a1885e7175c1794245803a0912180c5d706010cae1958c1a8ba723147ad452d8eca4352294c3210d01114676c92b2887b019481a442f864237da196c5d11fc505862e8832c81bb0cac0b0408581ba02120a7c14f0109054e0a98084820f041c04240d781ae0212057c0af01090cb62e98084815b02b40424161865a0212052c0a50109006e00d816082bb006c0ae4019803205720cdcb3716362e945f28cc5172506364a18b1680ff0c84076818d0de21bbc03f842e831b0c84076818d033610be1b88ae5251239321b6c6331de20c4a193c39711b50af61cb8a98833711d403f418d831a0284190808f033613ec21782bd189d066e047818d01420c849cf819a857b087411f419b831a0234050832101da0dc450786170c3a11b42c88011263638c47508321043a0d5c032865d137a19fc3658718831b0c840768df702020e0423a84731cca3c2c11f82bd010903b6435886f0b9a176476c85d703360dcc1b8823d0472491c2318dfb031a03b4734831d00aa11447788c0c863b13ec322861a81db3b64437819b06e60dc46fd832708ea176423684630472173418e80ed06da076421e8131026a191402a436d8bb2175c9238ed90b9a21ac67d8d0b06d910f6032800317922eec5ab8b99170a2f5459083f70be50c9e437819b06e2176423683731db208f40c68dfb08c6111c2eb92470b9a21ac21e8357064d114642e8ca31e4d10f6437819b06e63b6411e818d06e237ec2368463088e17642eb92470b9a21ac0c1835b064f311c001831d17762d5c5c2832706db3c9c42e43279732342c27d8bd51dce186c81d864516410c7677a85748337000c3048ed90b9a0404050819b0c22183c08480f10bae1764437886b16422eec5ab832701962e1418e86330a96049c5cc838d07ee0cfc4b08c8b115a111c1b68dfb07a616dc13f81f50422014429687490a4d0c7618e8d2117310c9e032836108da2ad465e431d871a032c0328bc907ee0cfc4b48caf1a2a431c2f3811717aa1a140db871683372a0c2ba417f8c36186437886ef0d11058e343938482ab35b437040eb816a05fc3ca813b00ca38ec0b287ff0ff61fcc3e7871f27ee0554198819b064e2af43218959092e05949fb819b0aea307c4488a2712ca014c1d786c30d4e10f4294923910e20cb49fc80eb02c6114404584750de20c74458827d103607dc073838d063e2c4458a876f1b85066e24b8a7d17e62b0c5818b5917962ef45eb8b230c4a431c4dd8c9f1242238c4e689591736164c628838d1b1a364c387864327e2066c36885af16e231ac62f43319dba40b2193c7fb00ca02d40aa849702fe1e549fb813b0fe61f3c4ac902d0b720c9c44b8331169626e475b913b1a890cc62dc889708a20cc4578445190622e32198d1bd18690c9e05a8e9c863f3f3c58f4241a0ca2ed20bfc24102fe220a0f8cb69166e))) (q (ReplayFast.packedGroup 6 0x2234032887d0a0221a492c8b0d0d8a0e341ce80cb0d2218a489790ad136a0084513873704262c7e36e8a34954318e41d883a50d89229e31c8d2490d32234001941b0cf63bea422cd250d891f6618b85c310d119ee9cb8ca3108917de74986e31151117e44685f7073a0f9422f887c8bef1f6492c85f71eaa2c322fbc10d111a19ec0248efb0bee1e647ee87630fb2496419a86390d8a321c25d88a71d1a2aa464d8c4488bf3bec2fb87990732223433d80491fba100c3108dd321ca117c58645f78fb24964446867b00924e64586806510fa17dc55083988fb3223433d80491fba100c45e806510fa1a2c64b80e7144e081c4b287d9111a012422f8e7f0db11f6633d8fdd08060f344468049117a019443e868b01ce081c5ed87df15de2abc64b8a2712ca11e419a8ea3139a26040138efb0f320e6422f8b0d038640a4135862f05f240dc2c490568e5b2f643ec8be28cf73bec33d940524b119ee446806510fa1cb433d838d161919ee77d879b0cf60e643968b0d154318bc8728e7f07391cb63e18efa8cf73bec34584030bee496445e8d810cf60e7406587c3161919ee6898efa8bef3bec8878d13161a0e7431290e48beb21dc45345b592523872247c0cb10b9117e5ec810d10ee2a84668421384262f32216c7e10fb25022109c7d917a1012615482131f6601221cecbb70fb22eca1cccba70fb22e8a154c0032835088e22f8461003d084e0248213167e2e6c1cc838b283633645ac421380923f7411182131721088e7ee80490fb22e54109c3990716506c66c831480930aa47ee8b0d072e496458f88a705522c347ee8391062a0e74a0d83791c8a1f3c111848f00e610b40248212891f0aa47ee8b0d073a506c7228391163e229c1bc83150f9e088c8578c87237218e40694315a8062d3a111c45f08c2007c643832104450aa658f88a706f239143e78b3f16460e441cb839d16b22e6ca0d83211a562ca415484610447084c1118da321da3244069848f0b6a17d42fb867b0b01088e1908223237207a48284213864201cc216831519221cb410981d70022425c4e14b2996462cfc1cb8b9b1c8a0e445ac8379165210b48914b29963e229c59f8b23073a506c1c88b5919e242bc6958379064246e431c8dde963f2c7c59f838916452c7e7ee8389161b2c743ec8b1883532c340d48018961b48c40d4815c95e3073c8004ae584260d7241fc823107e40ac82749b98c82300246ec40d226120062488def1159189e0658e708a433c3404243278f123952022c79322210086010804500c71e4c66340458c4e2dcc1938dff0c4e2dcc02283e516f22ddc01085210d221a1c5c38b7b1fea018a290c8dd170637fc3138b7316ea01141f2802116fe20045bd8521152204e632381388a432ddc3108b0d1dc20af44e78b29136a3d5c29085e6900337fc7fa8dff0c4e2dcc0228b7700422d0c0318b871c6a289c4b2880124ea2c3246ec0210f1a237466e8b7a91bb00843c68dff26c62dd40228b770c421bcc1f28b7900be2e1c010878d1bfe189c5b98b431ce2032c7a58b0c8c4f00845bf862717063fcc6f6462796fe2dd446e8b7b0c7e189a46ecb7f12b22e0446e83ab1bd923765bf804516ee320c5c383e516f200847d98b0d0c421a1c41e8ea11652011c2fe8b431eae0e4406589bb10ba24840db887702322d6c0788463199e23749b640459bfe0114376c639190d06663c99060808b2dfc3768b29004237fc0cc864b1a5a2e0c3b88f591a56125414d8b81103a01120cccb731bfe008457281990f1a18e4664419980ca2e0c5bd89b903322e1c376805516ea2ca45bf8b790d1629ac5869047057906666ff8021083e4d8c0cc934695cb26e46ff80210b9a18e47ac8c490d8a13745284a97836e258a528c1070fb5292e0838930937337fc376802115aa193c271879300a23324297852b0b22344c445c4e326ce1724830875500e63dd2269c52f0a5616449b385c909a6418239fcc39263642a4261c7210109008601084c30ddb3f9c6ff46958d5219566f08ee08987130c5bd80210dba48bc66044c389862ca40328b7900422df432a8b730d2a017c5c3868b0dda194c7ac8ce316b632dc5a146ed80ca2de434a805f170e1a2c0108d1316ea19545b986f309862ca45869047072e070c02385cd0c721bb43678709139e246c08d811d01e202ec3ed86008ddb31bc6318db701e23d1c513469580421a54363c7a51cfd1a5632a80210c9e2e0c2618b7f110e1a547408dec8cfb37f48c28e528cab2dfc01086390c4f321c6f644c3804218e439f8b5b190e2dcc193cbff117a2314261409189761b12017c6cf18c5008631380210c86321c6ff40218c4e45645b983e5005e189c5be809116f6195444180210cfa2d0c1d28516812300bc3138b7d16fe0c9c5b98b87117a1bcc1f28b7916ee1a445a1923b0cfa4de43088a4a805f189c1f28b7f00be2e0c3768b7b005e02445b988c522b21a549d1820c8d2b2e0440e934d064f21dc1d28b5a81232e045bd805f17062df460c8b4302ca3d5c4db8c371c1a3ee4594402f96fa189c01789590121059632d8f4e81232d0c5bb83e516f22dfc3768b7b0d0e017c5c1876514a22b5c54b8b7320b2231444587cf14f62c347ab81650c4a032c1c681c31b2626d46ba86d30d8e26e42668c6a805f2ddc1f28b7916fe2df431386ed16f6) (q (ReplayFast.packedGroup 6 0x19560518cd7112d14fe7228695161a2b0429f8655103a2f6c58e80a30786309446c8d531985195658686951c8a2b0429f8b1b01460f0c6a988968a7f14fc5e18b930146309475b868b0ca914fe40e80a30a7e309234acba5103a2e9a29fcbdb1e2e2f1434a8b9484a32c34102876310363f3c18f8beb17522f9403280a3178e2f4c345862f23da4554010825117ba14fc8168b970a863f6c1fe8a27177223443e084bb1b2e18e42e686c522ba39f40fb8da30cfe1b2229fc81b226509468f6881b2266081440d8b0d23da45540518065205a14fc12883a516a914fe3ca8b3b01da312439d8065063e2f945cb83971f9e367c6a687110a7d081605587931c8a2c343cf8763040a2f6c5f18b3900ca028c5e28c250d52289c51687c111c61ccc77b81f716a6493c19083a5163e321c507864f0cb6377a58fcda307ea22e43cf8b39172a0c145319345163908163c98e45161a1e7c3b1881d10422f6459b806501462f0c61286a9144e28a451687c11c5a238c72b8d971b3e07dc1028b1f16d22ca43218d24965322e459b8ab314da2e4c1c183051caa365481e81c108220f5258fc06517861e4c5ec86a9145a238c45c879f166e368c1fa86431a4a2e4c1828a63268a2c6a586cbe917e620745f74b0196723dc45d3901f16392ad623183a903a62ad424d82c50636438492b4ac181a238ba540c13d0cdd205e80b88168f7b0194128c31f00422e5c0518bd3237a2ee40e1840d066a223457d8a751f9e0de40688bc70f7a325c345916f075e289c5158a2d135a36042258b3b24ee173431c899b13a6238c0fb82030176031c5318d1f0c02093c1288ba9097618bc135850b20ae16ac85347118c721734446871115020cb490a85fe8e231c4427187da8e23173431c86170bf639f455688890e221b24039857f0aee2fdc3aa893104de0882556c6390f261b12540c5cd1502180473e91cb24292a0634284dd020e37344b584e31c6a28a471691ed0146286c43b8bcf16362d445f18ba50c5e16c40e187d30cb9285e50b821f19e618041ac84dd1ed9285e1ad8a1706bd0a364258855055a0b5447740d181462a02002c0d1000a0a32445c4e30f26193c297852b0b22222a519c3211465285e4368a171ed92576656843712b9130e39184c292bb1b046568ce7043e25741ae886d1eda13743a9495d995a087c3608ce70bf21d4c96484c2929f2c9c5af85d316b921a645488ab08de37ba42dc6e30be91de65e3831f218e2d522eacb390ee20c145d385d50f4e208c41287e90fd629c236bc87716d62b5409c453f9772144c5db44938e42041a138cef9118213a430041af9db23c1c06a41378d221eea092c1770351028e379863f035e34b444188870f26028c36b8137197e049436e861525323f02051c0a30dba36ec31f81af110e34b445488ad1a6a124c3bc40a3835e18fc44187931a5a028c833905d053603ac38f911b1c4e1b8c61940a3835e18fc44187931a5a1b7442d80a310d21e1c56040a38dba06bc31f88830f26221c69683a501460aa429f82710b222ff242dc63f163e3eea289c7d30a251c6e41293828a2f0fd420183eb004112ae1788f14835f2b8431f86dd110e216c0d7808d09f616dc68587790c2a04942558bfc835f216c36e8cdd035e32fc65988ad09563c446fd8516835f337431f8ae10e3606bc15b801e835f1e1c0d7905c90b718fc5708cdd0e36221c36e86f30f4a0ee409b93648e371b7441a883310b6007c38d81a51dad21a6457911b1865212643b8b628eff3b1c8039257003d04ae095877e8fef1f4c040472d8d2222ec677471d96a22f0c5da90e516351b7e99d8b0907122d02366cb2516622cbc8728b068b832e7c5a38b9d21ca2c42148cbc5176e2c745a98b39072243920d1cb1501962eba017c39916ce00bc0d18b2705171e6c73f41a396d218e408588a7110e00845a08379052100be5b384ef16160e645ae85c119ae0de41458b2703462d9445e81c3005e344c5af402f96ca011c31782d31232273408d80f100ca2d8c345802f0e111a0e41985f59e0622b20d1c64b1106344c0858cc10dba4bc48ce84ff118234f40d18dcf10b61c6a184c6cf23390b4e68d8cdf0e62224425d87f68517335c1bc85c116ba13bc5858a93149a2b4c5b58b67107a0e64123879b07722d041458f3116c90a2e20688bd03861f746078a27145228b43e0896520f627cc47187312012080477783090916256c4ae82d3129e308c0ce84a51b1e0a2a2e0cb671a262d7c3b48b6889df344c7ac8b670ca604341cc8b5f1aa60f041e183bb16ba2c9c55687831ac242f4206869d0042289c45e889916ca220c34285f71d261c746404399911a000ca0d8efb0092276c1cc445f89f239ea1f4c6db0a690aa636f8b008093223402482a8873b15ec8c443158746433a109d1991129042e7498ca30d050126396888d0bea14040248d2b165215d40858f8521323002085c869009214045948efb161a0c54109839d09de1b74085439d80e217042bd90b682174674254810a862b01246958315111a019443e886924b222f434581c30c5e117c39b80211456274c38486cf14690126446806510fa140443492590e5a340c77d861f0c72191c31f839d161a084c6cc88bd0386189c18a8321074a0fa438490b10d9e1b441528fdd009234dc51a88490d992ca66668d2b062a) (ReplayFast.packedGroup 6 0x242c0024ad99a46100c4468335079a0194051888711060de41e0878d0f260cfc5798ad90cb2310c45c8d4c95b3348c201888706f20cfc05d8cdf16862b6444c4b438146220c3c68af31653256458fc67110ee2c365e788b917c92bce6918403110e0de419f80bb0146019466f888d112a1a146de8496951b0cd436f8b2706fe2c1a375c3791d89173e66f800315fe173c56d88bf0146017457545cf8dd62b8c0018aff1a46173c5468c6d03ee2c34565820715de3fcc5798ad2961b00c43cd83bf062e194c3278c9495e701ec03c807700b6015c02c88771f19173e2e780bb00062bfc57d8af3160322e449b4af38dd62b8c0018aff19be100c44a8ad98d0a36f249bc0a315d5173e3758ae300062bfc6918cdf08060cfc5468afb0b9e2b4c1bf8f55158d173e201909715d622e464b8567112a3b3c57387cf0fc61a1457b85cf15de1c7c49b881e951b3d54a028ac707222b2a50bc8b5192d1bae37589c380062bfa375ccdf1386380c64f83350dd6028c57588b920b622f43bc8ac715b60f048878adf1b3a3eb457749c38bbe1a44573800307ca2bfa495c2891255267e31191bf1b890d96190838106ca3de24bfc4d5239618024bec5a90da21c124bcc86f23523b62293c1610c6e082c82686011cfa0144042807509f2149a48ac4a509a1058e3698162922321b46204897a5b2227a20bc8d711e224a446784a51c3905d647a88f112f223ac0ba84169103035c3004845803a1c9c2cd481f81ba21c2407c77917a51ebe07584d78e3e1d3c26b874c89c3384c5e844d7946e138426b859a81631c7c9c387fb26e61d3452b84e109ae023c058859a8b1b16343544773a03a21c21a8c5cd06a2021a293c5770a4d163696a8a2685b3475c4e1412381c6285a053c1230fb501b61cb81c3008e18bc48c8947130226644e6897d0236047446a850b1f3a1c2405380f70b1a16ac4888915184e23cc03682d92321046e0e1839702351d9e31c884484e3173431c919d0c3206c4138472f83ee3982388c0d70bfd06ae0d580188daf0c8c3938e39010a0d7234ac32319fe0a7c5588e9a8b371f1c3e5859b0aa9192e5e58b8d16621f8c56c446987d611ac234801e8b4b1694010460f8c8e220a303c643199114fe1dc8ef2892b0144445412d8f26138c66a812d20e906463148190840b1f4c102439d872e011c3c481c30c5e16c468a899f13a604747ce8ee1017636e2184c3b115850b1e5ca8ba717a23b8458e41f1a05a327c4da89cd144e2244628419f8b9a18e46de839d0c0106460659100825704ac40d88a9032237bc92b872e832303d44418647025603d4441861f103622ac22388a90d9e22140518c251636067c0c8935103e20ee459b916d0c86261c4e988cc83e3206c4348d9f0256028c40d80f5184a067c9a881911636220c30f88ab088e22a436780211a1e40ec4c38bb513a6193c388419f915622a42328dee825703d440d812b26c647b2095cb551156111c45480a317a601947e788691bde39fc2328bb9172e181c68241298c96221c35b880f23361254302812b2251043e05180650c1e0ee47c18c19021e31c49e782c681eb177407a872f259d03d607a87930d2a04a4000881b115622a46f78465032221a401085dd088e1b3c0518be517c62f3c9a8880716d22cdc0cf8d9f19b22c6c31781c30a7e45b20cfc30507ee3d8c54689850f5e38b419340f5903622ac4548def08ca064443480210bba0c2407a8fcf152233646cf924f0e5e505c59b4191972e2e5440e8b9281eb04a440d88ab115237bc23282cf10d200842ee84470d9e028c03287630dae1e7c3218887078a3c8c0f891870f9e391c45186850ee62f945f18a6d15e62acc5e18bcf26a22c6c5b48b37103e070c182916d145e26044bf85af12aa1d9c0c88c09028603d40cf47679ac62a320f8c767023e0fd43b98be517862f3c9a88b1b03e21a1c0e186251fed1dce055872f903a493a36bc129103622ac4548def05c60bb423288690d9e028c032876300a61e943c283130dae0ee413981f70e5e1d9e6618bb48e5f1a541848c6913c232bc4e98711178e2f4c11bc687046d1c4661288c5119a20749f446958d2a2ea20a8cb6b02a22d7236bc0a300ca0832163ccad21be0b1c39745dd9036175645492571bdd056e5e28b9f16622f045c6815b175d14fe658898686132f645ed881d17b909465c6868b173508162ee8e1282db0eec3298767110104a61028763161a094434a853f0f2a015403280a30612309481685b10baa2f8c59b8bc317261f4c40f88210d160c14470812902da1c4458d45d580aa207459c8b951e2e195458e85d516a61c4436b45d596720c1439b840d071628a45168e2d11c6122c0e081bb0ba91c4632983bb0ee6220232ac62f05790c2629f8795040a094434a8b0d0ec619545f18b371786028c40f8821184a201c45c868b02da3d5458d80470c5e384c5138a2b1336274c286870509e20c220b6cbc30d1622e43e98bb515ea18845138a29145631d44da8e2d13a6131c8978c131baa1c3c369816d1f1919563ca86951036207405188df184a3c5c0108655176e18847d982911a4a3a9c92f46558146309445c881b11be008440e86951eaa2c7431786391a4a367c3628e030976289c4cd8b008a7f08141288695161a1e94032853f077e195440e8bdb0146309446c8cd71985)))) (q (q (ReplayFast.packedGroup 6 0x2684002894d15ae0df456983ab1fe611641b79409044e09521bec07700f2016403d805700b63e3404c809506fa147a216c07700f2016403d805700b63e3430f8c8707250d9603b807900b201ec02b805b1f1a0d941c9c87715a509660fb825886cb045456d84631fe60c841da8247215e33c421788a705b1045604c80970a220e4c5678115072e0e0c5638ad31eb22b8c1f28ae706ca44c451688e3090e111c217436587062b4c1cb8ac706f2091c1fa8da306ca078c1c041158a2204549c483fd02162b5a08ac39300ee01e402c807b00ae016c7c68983022a1ddc4ed8ade822b252448d8acf00ee01e402c807b00ae016c7c68099012a025c7e5825d03ee089c1178ad306420e94639835b01e202ec08a8381158d0e4e288807700f2016403d805700b63e341238335071610349c4898312920e4ca04876b02090e4e1c98af7081a0e2c2889389130625947568f34872710341c585112712260c4cd894900ee01e402c807b00ae016c7c68099012a0e4c3e7842d0f1a276c56f87771f9609740fb822f0e9e351c56987210e4612ec849861f1495159e26a85fa829301ec03c807700b6015c02c940920fa05247064393881a0e2c1c98511917a24da1c9d13d27110e1e4628936860f0fd4218938915b50a3676d81a884ab081c04c809504aa09641c5839307221e0c56d8aff158e443c56f41cd95d618843178ae314d62b1a09fc4d50c0102de156828d060e256c4d188f90a8204fc369866c80630f0c07190cf22fe02dc3008e0514cd00160018031000a111c0e6400599be100c02e888d000a1444717889500ca160a0e6c0050a222e64018844916de337c201805d111a38bc44a80651c1e1a141bc838d11922c82018ccdf00ba223400285111c5e01942b38bf10fc62f7c19a83cd0c161c7c5cc87cf006224fc952894b04fe04f43e387cb106e20e452b801f187e0e341c381cd16411446002805d000600c466f840317e2019436e8dbb17da1f4c44c86851c1e18d42e6861510be17ec28885910b8d0c4618886e28b07383c34280311a460cfc05d90d680bb00c4002805d106620d400f928308ea3b5a2b6cabf14f2302a02ecae100630014973800500ca01742f7888d116e3c7c0188cdf08060cd445a868b17be22643e7856d0b062fb438f882d0f8e28dc3c8917a8b07337c201800500ca01742f7868b113222d444688b71e3e1f7c3f0862d000a019402e85ef1e3e160c41985cf088e19622e7c00514f22afc2e7893f254a252c143814111f515b666f8403000a019402e85ef0d16226445a8a79157e223445b8f1f0b9e24fc2b68bed0fbe18b42c186eb088e4a944a582870282050c94546eb9066196637788ae8c5b4c9c2ccc8ad115620d47e9456d99be100c002806500ba17bc34588990f9e00c445a8bdf111a22dc78f871f0ada20b491287c50b32295c3a945ef979222d45df403180ca001401884ed80062f22018c06500621cac0028cdf0806223402e88b709da22d43458899073220b4455856d800a328c99344ed800a4b9a02ec065000a337c201889500063ce2018c00519be100c4468a190ace22543f18f3917a6285c5e3400599be100c00284ed11320e642b68737006225645c84031800a337c20184ed11320e6402e803112b20342018c4ed19be15b439b8005080622641cc803112b218e473f8e810b9a2d745c9879b1e4a2caa2b6c00519be100c27688990732028c0188bcd0fc62f4c31c8e7f1d0217345e7879b16ca3c9459944ed8062348c20186850c7236f4375888683672efc45c8bc680bb001466f856707320194051893f0062100c44a86850346256447a87e317222f3402e8bc08347344c41688ab088e4a9413f8e4322b900c60d18065000a24fc6918cdf193e100c44683350146125c44c8e030f9e0e6401885ef18de20b4455844703664a9413f87c70f921c942cc80130aaa15b427645efa4e21f8c407403181464ce495a8bb3105a00c48998b2f16c20df455441a380ca001466f8403111a028c24b88991c060e640d189592569068e002806519be100c44680a3092e22641cc8e031a4625643238e811aba4c92002c065000a028c446862d0f7a17bc66f840311321f3c70180050146068c69183350c8e2a3432c8c6d03ee1d3c3c68b288f7b17bc66f8e030806226400280a303460cd438f86470cb219ec58f465981a20f147d645ef99be380c20180050146068c6918edd271e4c946ae86392569068e0028cdf0806223419a80a3034620f432c80d10ace225476787cf092e3c5c329871f0bde30fc3a687950aad17be26e85ef103d196641e80a31a46337c44683ab1d421ef445c8b331f6618e458b90410cb11ef6051888d112a18b631c84968347028c0028cdf193e100c19a81a31fe62f4c5e38779192e18e499c41a3814600146918cdf066a0f3447a878d110a3d2c1bc81a30c724fe20d1c0050c3e223419a83cd034618e431641a39a46100c19f800519be017431c81a2800b337c00280650146321c441878d0f7a23d65cb8bd300ba2f1a3dec00519be100c64388830f1a034444a8685014622340328497065a03747678f170ad31c7c1a74005800a220a209c0a3092d0016032888d0146337c2018ad90f1a034444a84970bbe159c2b485cf127e348c19a83cd110e44541bc87bd021a322419f8ed11d9e104c47a88d712a6) (q (ReplayFast.packedGroup 6 0x2b9c343837d15be188404d90b115de273c4e68001136a337c581912f19de44c439b80bb15ae0fd456783231ff50df60018aff007a3acc565436f8006028c57f409b899601dc03c805900f6015c02d8f8d0ed20c1c01e809b0d0e18842878d9c86cb01dc03c805900f6015c02d8f8d00062bfc01e8acb077e22fc0518ea115d650247598adf0ed2335c57184cb0d0e188472d9092860f00f4565800315fe0c1c581805f15f60e1c56d83bf110a0d94567810f92b2043a1b2c03d1596000c57f83071606017c57d838715b60efc442879f15be01dc03c805900f6015c02d8ea12812221c3b187850c8e25645718ac714e21f440c8430780062bfc01e8acb0a222c0456d940515f5097631b84e31d0a39f212cc5bb1dc61c4a12ac5bb003d08664ae860309ca137473c8a8883b31e742e18ce10dc6005c3ec83171066007c0e78af121be1c620e8c5f71d2620cc42d41cd89861d420d3c14f00e9059673e897e8293377c30a820f1db104561d087970e7d04160828a43041e0582082c0e3148608648ef409786523e2a048c3210ee900f64e1807700f2016403d805700b63e3412381151606017c57d8771020a2b7c01e8ae307ca2b9c0488adb070e028c57586210d0e19548588ac7139e04e466c894915a60df45674091822a2c0c01e8ae307ca2b9c0828adf00ee01e402c807b00ae016c7c6805f048e025c04d80a30bfa2bac56786210d0e21dc5698c871a420d9436789cf0e0d00f649b810515be01dc03c805900f6015c02d8f8d022a2c0c02f8afb0ee2026404d809119b22b1c0a486390b9a349456d83870caa0e743428a09130e36f4429830701ca00f4095414987120e5c56986ed15b502465678149158e0e4404841498de6091c082805500ee01e402c807b00ae016c7c68fb3072602562e686531f0e258c0d393908123041456f807700f2016403d805700b63e3408a8b0300be2bec3b88095012e2b1c31786390d8a02443ed89a101e226ba082c07700f2016403d805700b63e3408a8b0300be2bec3b8824701462bac45f8105118a2b6c0b285fd158e2b3c1c881cd18fe35440a48a70839b025404b8ae30d0e18942474105822a2c0c03288bf01462bac03b807900b201ec02b805b1f1a017c57d87710132025c04d8105103604ac45588a90d9e07345718687145e1f3c4508f6900e631343e483db1cb1073608a8b03020a206c455844700be04ac04c807b00f201dc02d805700b2193c63f8d510cfa37f4443940915b62b3c1fa83792355041608a8b03117e028c575807700f2016403d805700b63e3402f8afb0ee2091c83f8a03141225244e9806310ee2b4c9a28ac7039a2b8c3278d2b190e11dc08241cd812e026c31286870e1d04560518aeb03b22b3c08a8afb160201dc03c805900f6015c02d8f8d0ee222341238099013622fc34581d1039a42c44e88e2d10a604ac12c825483a32bac45f868b03a2252412e81d9159e045457d8b0100ee01e402c807b00ae016c7c687710136190c77a8d2528122b6c3f182591e7509760ec8acf00ee01e402c807b00ae016c7c6811515f61dc404c809506f20e9412e822f15a5096645f8aeb03a2266c4a481d9159e045457d8b0100ee01e402c807b00ae016c7c68771111a091c04c80950136206c09584d7139a274466f8e2d0d52215457787cf0e3e0dbc56f81cd2126143425d875d04b21d4a1b7c1d11292045457d8b0100ee01e402c807b00ae016c7c687711dea1e4c1bc836f03ee3f2a26bcaeb117e1a2c0328b01111a026404b809b0e1e1c2c36788b1088e073426b88551402282c66f88e30d522bd42448aef06f22a1226bc7cf0fc62bbc38f937103322b1c3128ae2839b2b7c02a81cc83a30764567811515f62c0403b807900b201ec02b805b1f1a1dc404c80970136260c4e78a0310a6206c09588bf014625645758adb0d161c2c36788b1088e45b42448ac70706074456941d9822a2bec580807700f2016403d805700b63e343b88099013607645018a2710a604ac45f80a315d61a2c39b825592b22b6a0ecc24704aa045457d807700f2016403d805700b63e343b8894906fa2b4c1b284d703b2028c643813883b301dc03c805900f6015c02d8f8d022a2bec3b8894906fa2b4c26b83b104aa0d94123805515be2c0419a8099012e026c2ba8df11f423e140518963020240442fd8e7d0d9e167457581a703de1a140ec8a2f01fa08143e7921115ed135e03b807900b201ec02b805b1f1a045457d877104aa0d944cd891b15be0cd404b8ac7085a2b8c048862f126d02460489092885b032c3148d3886cb246c04a80970c3e191c31c8ac715c60e449f642558c86045457d8b0104aa2bbc3c9807700f2016403d805700b63e343b8836503ee0dbc5018a0b1292238c1be8ad315060de41d58adb081a4e221b7cafb0132026c42a88530f9e3f440954365822a2bec580825515de1e4c19a807700f2016403d805700b63e343b882470132026c1b289491406215442987cf0256019426b43659f960de4444425580ee01e402c807b00ae016c7c687710132026c10387e319fa42e442a4115822a2b6c03b807900b201ec02b805b1f1a025c1b28acf085a276c56f877704aa424c25d8fb30ece2b1c57183e501962b9c69c89dd225d095603b807900b201ec02b805b1f1a045456d8365159e276c56f87771332) (ReplayFast.packedGroup 6 0x11245b191bd1e5e2d2a2b1c0211d261a0c45442ff83621e3430741b1905604ac5e3805d01462efc3e48b8d115a111c5e181b1162a018c43b8b9f16c6450c598897b22d906c65e188771f9a2d8a02ed02f17861b3c4158bc50f922e348a18b3100ba008423688ab0b4206b45e380b30f0e2f2c5828513215e2d2a0d6c46d115616849d091c7036206b46be405da2862cc40518bbf0f922e3443d8a61128a017c3c688831e5e2f2c7a5861f1696155c45e83fd00ba2c548de8919130227340e18baf1f4a0be453185630e1a399c17f85a70b8525168a18b311056028c5df87c9171a2f1c09588c500c63f345cf8b150b62174c0e1862f1d9520ae740902e8f933e5c5b1867988c6348464388ab1bde18341778d008b371e243e890731c1910ee44f88a1030e334c21d8f69057e0ccc2cd43db99ea20aa07dc0fb20390c6e410879083030c6c45188a126663b5c80c857f07b62f7c67388110302127494183a724e50f6e5f3872b1b8e204c33c923d24350c6e45188a11ab6200c0c09333093612749418d6d074e0c6a1b6c3db06d91aee72986bb1ab508d62dd894504690f7e8a787c8823b070c1cb811b07be0472538c28705061e42404cdbd10121f6a533c0611325297e06e810700211e2e3c587da94af15ec8448270949736f48ae80bb25721f6a521c12301ae1c845fb41238ca60eec0914a05940a35ca4ffc5f713fd011602286390b9a1b1473f924b0fb61e2c6ac40458f0a017c022888b025a014251bca3709ba2a8251bc5cd154231245284a2f929e2db250bc1c103761e424eec1c103760aea12ec0dd06ed026e3cb825d19ce026a330c5b10cc106260c481608a6b1bbc29a49c38b9a412a0f7c5cd1c9903e639080f903dd26be0398a5e93432814770499f93a238b42e9497b9c82174a107c20f1f690c56190831492c702142ff412381c6048c8ab816092a72c5c58788c5063d24de051902c91fb16c47878d72825b04b444545778aee2cd247dc8fb0efa2a9247dcb3b0ed62f922bbc77117b109be271857f0aee09bc7f748f99212144247ac4731a4d23ce435915b02c123c610e87971fdd23be38f93730ea5235e271904c91a70b243a948cf83623562465c1bb0cb123263288604918f137c82648bf8e4e1f2a45ac79701363a1446348af8732224242fc101284e3f4a42dc825275d20fe205941090573dac3ca800c903f1afc6568c2910222282407c5c709ad1ffe5ee805f17c102de2c884d6807b144405e85ce806b00d401e80b68adb00f42b647e1807a267a20bc035007a105a0bac03d02e901b601e803500d91f7e01e8035107d1c6e01a803d0e351ef601a803d18c11e4601e803520c50bee01e803505f5067601e803503391dd601a803d0ffd0b4601a82d08ecf00d401e8f2c8ebb00f401a8fe48e7f00f401a882a85ff00f417f4717806a00f48744713806a00f47cc42bb806a00f415d4707806a00f438b46ed806a234a34fc03d11dd196601a803d18d5195e01e803525b5114e01e803508a5072601a803d0391101e01e8035080d106601e84188c5b00f47f645f7806a00f47a64267806a00f41334589806a16220e2c035038917be01a803d1fa917b601a903c801700d400545dd806a232a2e7c035119d171e01a8c228b8700d401e8c088b7700d401e88fc8b2300f401a88f88b0700d401e88f280fb00d401e807c8a3f00f446b4061807a0182288c03d11e1142e01e8c2689af00f46c244cf807a2b32247c035007a358a23bc4cf0ae2211220dc8351b9d0fb635c90d687b7017c9a88be4873b17b45d04393979a2f744628b9087132d945ae88c5117a2db402f8b70870f2d8c5b38b65164e0d245af436d979e4cd45f343658c9e1e92188c885110e190c3d2423397262e445959355172908ae0328c18806f328c01b41358352186206ac0d525c204d209fc22b04662cda01dc1d30622195a01ccf6d10de038c09f40379a62007a01acab3007200ec1b288771526028c7e68aab150e0db40319143153e2a2c3178777006a22143c68abb1ea6265c4f285dd0ec100d61b2836d00c62a7c43b8a9322862a2c3bb80a315563f34543862f00ca2a9c01a803700760e941d58a8f1536046c48c891d193e2674863850b154612ec5568e7e86db0d9443b8a931f9a2a1c0518aab00ca2a9c557836d15161dac1c38379074a2a3c10390810066251c55186391bd10e1e1b68a8b0ed60d940518aab00ca2a9c66b88871546190c3438a9f1b3a32841c3436d86ca028c5558065154e21dc5498fcd007645e41d791771576335c1b68a9f0b622a8c3438e5c870f0d9401a803b19ae221c551861f1fad0df669093a11bdd0dbe4168d4b092222aa16fc41b064643bc16f8dee86570eb4195436580062afa183cab1053e4bea0a5c07f1481026e7f7821b195902663a9808390d61c8c390888080f71904710407997d225ec961407788e20fb475881530e4a41ba02dc29f052e054c0a5854900e901665e3805f1791015e5b8808316cd013634f8f42804700f40119055009900f603b807900b201ec02b805b1f1a000c57f803d159602641d7839281330d9456d800315fe0c1c01e8acb013201ec03c807700b6015c02c836f15d6026c66a87851d661d8c3ca879b16062b7ca048afb0fc622fc48f8e891d6d026e1b78aeb06ca2b6c183800315fe00f45658ae307ca))) (q (q (ReplayFast.packedGroup 6 0x18bc2798b3f008e2fa408c936919ad046659f839101462f5c0328039092e2ef486380cb17f226ec42e8463075624840db8119093e126c07882c514e60dd2279c79527ee2c8c2798bbd0146019424b8edd17362f5c01c8f8316b2431c4dd8c9f19762734628917902162dc401083f7193113ce3ca8cd5075e3052276cbf517da2fc45f3881d1c11136e39085d71c15125619291a888b305e40d443658e3e03ac3a7412587ea0ff4519802108da245c0928cf082ef0c8c6fc835907d605dc056847102b9047606280cd101d03d602382f901ea04721a2ce4909fe167c3e2430789fa3a6214ac6c114610a4e35f8cad0d5a44a439e829283d31cd425d888082b71afc65686ad052a211207ac9130b7501b640e8f130f6a3e6c42687bd06890166276803980ba2f0402c8b3101462efc07a806d178e00e45e587c9171a2314182882b178a04ac3e8802d109a2d2c5058f2311c607a40ad811f07ea298c58a865b19c507a64158bc500da2f1c02e8bc100b22cc43e48b8d01462efc462812b005a2d2c8178d2b06ca4d8a0d9d07b1306280c6fa41a3a68a1e947a540df9142371c08f4039834625640368bc700b22cc45c6830500ba2f043f180a30366223407a8bbf14c200e45d7849715ea28a45158a2d1c5a274c4718d791caa16bc0d780df162906be1cb8dd9049e147482f840f0a160b6c2c440df81462efc0368bc700ba2f043f1803915ea28b44718a270f8201645988b8d1d922d2c1dd8bc319fa07dc06f8da306ae2d8c19185a481bf0164598805d17822e340368bc71d922d2c5e180df0642212206fc0a3177e01b45e3805d17821f8c01c8af5144e1f0402c8b31171a3b245a583bb036622345e18cfd03ee03d45148e2d1af2206c0d1835b01be06bc0b6c727060d00e602c8b3100ba2f045c6806d178e3b245a581a3111a028c22c816d01c60eec3298055158600e429190d106b62a74302897703d2319a22cc059166201745e0806d178e3b245a5830503461f8c05181b3177e2c5412783f507fa021c010424fa786224a126c3231e120fd439981f706ae0d7436b80e5010a1a540d58eb0834701b45e3805d17821f8c05181b301ea2efc02c8b310256068c5c68d791402337c1698af48347068c5a5806d02562f145e3805d17821f8c05181b3111a03d45df805916622984692861f08b22ebc24b8af526ba101c5138a2914562e7c3e0891b1c5a274c32d8d9724662c54126824f11a911660d188a716950b7e1da82de834701b40958bc5178e01745e087e3014606cc44680f5177e016459883351c1a192c2cd89d9186e2e7c6298a2918b21abc7678af5115e09fc22e83f50a2e193c7aa868507de21bc318406d81ea028c5df8059166201745e0805f179601b45a5867b171a22f40d1887d0d39068e02c8b3100da2d2c33d8b8d00ba2f0402f8bcb01462efc41688ab03460084236902e83470e2c45e8207155226b44b086851d9a322c0d1406d8cf601745e0805f179603d40518bbf00b22cc45308b8d117a11643cc8b9f021600847cb8b631a56336458a8639175e125c2658cef19be01b222ccbc326c62122146c3ab124a11641468c7c88271f8c182913e821f0fd42128fb722c503d602c8b3100ba2f043b58bc280b3136c5e1879f173e028c5df80f5082621ec02e8bc1092a2ebc2658059171a043c34288c5272a2f147298b4b113e228c3e783f51c2a278c5488cbb1ad62c5207ac41300be21ec02c8495175e043c342824700ba2f045308479077e221c4428a1d1a3a1d8c3cf8021178a03d45cf8d770fa2276468d8c53140218fc3d98c59177e157c14382830b621a6434f884e88271254209810e89b345746de87db1f12136490b44959fce40ba145c80922b9043e24a810f175e0a2c5c683b7877e335a145c10f175e4f3c58a9381173e18bc26d828b178e0edc5a5805d071a3b840e189cf12364f3c9c0863919ae1b1452583af14ad136e44283af205d0a2e087828b175d114e2e6863922ba39f436443b7821e2ebc1dc8cd6821f043c5488b14821f0edc5a583b9021e3bc45df410f9786114c4e784db1796017c43d8059076e2d2c1dc8eb3173e3b845c6810f18f5114e43d84db1796016402e8bc10eca0edc5a5859700420ee453087c1136a266c7598b9f099631a47df8dad1c2a07dc05d80c909e61f3c3f287e706be42ec2858c7107ea2d8c22986891719136e1db8b4b09b64e8c5cf44db876e2d2c26d82a5178d136e02e8bc1076e2d2c26d87e31ad22f0a26dc61f0c5234245cf449581462efa1dbc0cb00ba2f0443d93d1173e3efc4db89bb193e30dc65d89cd092a2e341c683b7179601646bb8ee1178a2efc96e8d18876f26d4513805d17820edc206879b22262f1a24ac05d1782032c9e88b9f1f7e26dc61b9405178e35dc4ac8bc4876f26ec4da8cbb144e0edca028b8d081a32648bc8b62876f223402e8bc1178e1f8c4488ce5126d04ee44d874d0a5e04ec6ab881482771d34297852b0ffa40ca097c795048a0ee410e853f04f2014c09783b70dfe0d7c7b690c10ea20b3426d813b10290bfe56a8647157a015404a813881f31c8c07c42e18a16162213cc21d0f2a0ee413c827d05c2294c6d193a6842717344ae903083632b5424a405d8f922e340518bbf00ba06c402f878d1796221445e837905fe2c540e1856307fa39fc5d784970426) (ReplayFast.packedGroup 6 0x2ccc1f28bcf1b32034c9338b65074a02445c78937024a0c144488add144e206c61287c11a7e33f443581f71b460afc212810f02da3f1c2214091874a0c84507809103460b62069c5df07ca2f345e78d9901a6490a097cbcd0bbe0f945e792430bbe3664024860701a7024c5e987e300922d340978a27143e22645c7840301a504be3218b4d0f823bdc9f88b3281a7025c010409393b601260248fb3025d01262ef81d700922f4c09785df0d22256404980d324d1024e0498cab12bd012609783ab169a177c1898ba104922f341f28bcf1b3235a41b78048875704bc33d8b1701960cd42ef8313025e2f4c032843f0072366489789b1137626d449e8cbb144e119401088df012e11748778b650d9e326433583f51bde04f417583ee812f237c1d58a35012e24942d08d7088cb2f4c4468403113241043f18b3306622f320ebc3e5007104be2ef8b8f025e2d340eb8b170626310c1c6840d0bbe01946cc8e22835b06b451a41d78bbe04bc0eb8bd30c8e4e7409c9268825f11942ef83e5179e00e40978bd31e5e490a232cb8f0bbe0f945e780391b3204bc5d08bcd17a61da42ef83c914ca0a945998cd9162e0c4c4af8047072e35a44db86e10fda1fbc4ce80610b0d075e5c78b4d03ae2f3450f8a270f8211920ebc1d705fe49a2232cba1179a392c5e7412f907a223449b86911742177c0978bcd0792255a097c1d7107a22343488ba10bbe04bc59983bb107a223449b8ca90ce6289c44a92df07ea0c8c97f8357042e3cfa0ebc83d111a24dc2ef8b170626119c5998465179d034e2ef8313162e223441e80d316660cc423341b7911a324c56040d3962e2e8402382470bbe0c4c5e783e51b322efc0698b8f0756221c649895908c63a9c5e88b4d1886075c3e9839110ba289c0db90711131034e2ef83e5177e2e841898b171176189c0698b4c887f177c189843e88cf01945df85df1b322e846df8bcd111a20f40018bd51dba2e3c09786271699119697380650bbe0c4c6cc8ba11b7e2f3421f80d3248510fe58b8065177e177c6cc8b4d1886189c2f38b8f136a256451384e081a7091c58b80651b320e9403f80d30122110c0fb8b8f25be288c8d341d79dba018c7d985df06261a444da88770bce2d946218d2b1d4e4d8a06cc3b5110a028476c8465087e0d5c0be87490942087c06c921503ae3ca403a808d12a2172c3a3858088cb0ed41b08f6d02fa0d7c10f849908ca119c4608e64893322ac870849882fb45c4037817c8ae711241c2916f0232162400085728b130e14224916f0232017c8f545739aaa1a1c77089cf136a3674746456ba0a645b22b1c0bb0d0e33bc898802107ea0c8c7fd835d03ee21dc0cd455f969a2d545848b4716922d3c29fc68721063672295d3f916664f244b3447b8146046402f88c512a64d3c772839d08f64fe4599887908590a3657484210519148e34784c70b5a14dc2b545178a7a14dc28b451d8a7a14dc14485178506203a287cfff0bc601a2279c4cd20d912d619083af1f6a368c0c18e69259645c44c444238c9e3a7a1b2c6fb08590aae1918723042e3c441b2925d1161077e051806503be173429a8c3d203a408c00f846f053a44841f580ad029e3bac3648dbc83eb032c653411983ea331c08c41f597d20aac5fc40d580ca30f4191935b01aa0074393829f196a316c2b987c70846151455b8d1103e9035676c80d50e4a382a155c1190f321e7c3c982ab07560c42220c1e3047d0afe435832100ca368c1ad81830cfe4bec22089fd106e0afc25a87ca86eb11b465a42ab82321e643cf87930c8634ac740893702564d2208dc0470235046608c82ab106620d46f78ced18290aae08c8be9194622ac47a8bf882332eb40518bd700ca0aac59181190c5e2f845f4837512b2391426c84971ad22ef226cccd71cfe0efc3d2437580ca028c155811909e6164c49b8b9b17e62eb45f0877b17ae2c8c31788310072173424d80851096280450489ef13a63b8438686610d0a1b3ca10828b22ba467481284a914a102162e68639014601943e78e45010a20dc41c801f1bde1e2c8ce915d0d8a404425989af1e1a382c15040859c8a1f3c051806509b20dd42e68639010913ce5eb8bad164618bc24b8bbd18a21424615449b814604ac40d80650c72173426c89af267e126c042c57b0ae21b1430087c51e1a1c94042449b814604ac40d806506eb114c8c48f8885570aac7d98b9a85572fcc5d680a317ae019453e88c517d20aac24b8bbd0c42126c1ba8be1185635a44d98c9f0fca27343ef449b97d22eb40518bd717e601941558bbd092e20c424d8bad0c421dbc4628be1185621cc6b489b3136e1f9471685d30a1d126e23c80a309e50aae5f4849b175a2fcc3b78479014620c415584f385fe2fe2155cbef0256028c5eb8bf3118a019401c8a7d17c239144258a03140228243e089ef13a6508462c90030e6612ec155915d0d0a13cc3678def0e160b3c50b44f38b9a194c7c28bf889370dd40cfc49b033e1c9439380d68937126c7c4878b04c1126e051806508a645740398571267e1f1490888371bde007c07f8c6286eb11e405182ff182904662798b3f01462c8c08c8b9b0b260e5c0518bd7175a18bc5f98789106201945f482bd0d0a125c525915d123a12ec916411989e604645ac8c7b1a4a2fa47538bf88233028c5eb8bad1646)) (q (ReplayFast.packedGroup 6 0x288449e8669144e26d42f284a512062434005814703fe07e2089c4a509a2263c4c989a30b2201842a0882105021fac3da40798092008445c80a100ca00e42ef888d0e5a4e9403c410f939e27344da8cdf12aa17944488c030a8619a425d87cf0a6223ba048c9db001e0a940508065007201240858cd900421844087895918de20b46a58ea91bde22ac22382e305d217143e7809110ee044c58d410f801e0a940508065007201240878399070e21dc5ec8b3706922e92087c10b0042003c66c82a50142019401c804904923aa40878b1b248a044e8b78b92821f003c1528cd901420924754861102160084032803900921a5c446887707122d7458588c3038645bc6d98de481230284754802100ca00e40248697111a0e245ae8b2716162d7c46189f9038645bc6f28a27145a1134368891b11c603d2007c0a112d6003c05080650072012434b809116d229b4089939b17261cdc206837b0d6246f45148a2b145a039c0668b1b1c5a274c47186471a5a1a947e78b3707aa17cc18282030376113c2f6820f021e2f8c09587d310a1083e5c98b37060a1a5c5d28d410a9a1884102897d0e7d044e00780a100ca00e402485df111a3ecc4ac8edd00c64ffc8328b1b151a26d48728a270042042c58682c28123003c0508065007201242ef887701223ecc4ac8edd00c64ffc5468b0b16d62d7c8728c830042042c5b640918142293400780490d2e0e2457e809116ba191c5138a291456103469686a5136a259471689d316da37ac593833d0ee2144c182820316d6043c5af894f0c4246b43ef891e801f003c1078065007201240898bd917ca1aa446c87e3144e2e943e093d111f6379a089c0a100ca00e4024887716ce2db446c858d16be081c9e88b26801f028403289db02263ecc4ac94050732003c43b83868227042c10780490d2e02844ed8113136a289c39b8d7b0121044e2ef80931c3221dc3e18112848b3a4c6518def0be9083e050896a836f188c33484a514ce13420d7cb1111b22c620d1c697117236946ea418d863e37645cb40a186c2019401c80491f9a06dc64380a122f2220c0d687990c2234ac0d18020814306dc6438fcd014206349f88d2b035d07e65cb8b910b1a2e4a0d7c065007201240d78b9717222e4c5a28b2b040e16320d7c88d1582019401c80490d2e07e45138a29145628b44da8e2d13a6238c3bc9065035e10348de83690a722c1a0d7c69716122c945248b4f0c4a070c3b883050fc6013438781af109907e64468ac11d6e225439b84f71ff106360db8c87111a2b047e680a100ca00e402486970bbe4ffc0f8818d03f2157c70c896f11b907e61d7888900ca00e40248697024a44c451389b50bce02ec7da820f04c631cc857810711ea11cc27e82f2831b06dc643888d15823f3405087a5199206320f8cb97172223645c4418d80ca00e42ef818d0abe2d120c6c0490d2e177c70c818d268626ec3f188e31ff20da20d1c5df111a155c0d141b7836e075e9d08ca3157106de0508e810732190c30f8fcd00ca00e402486970bbe2234095818d036e07c456082370bce22bc8b080bb144e28a41d290bb26c61f0471681f70ec635cc3998ba2836f190c6498d210f4a37bc306848c831b019402486970bbe223419a8e19136a07c4513809711322bd44e440a181423ecc17f40a183ae019401c8049014206343c98ef5036e324c1d283af172e2c3c5a2810f218e2e544da8a27232d063674080a103ae01240c68edd02da2e4a0c6c1d70256019401c80491a8206345f28ba512e22f8a0c6c0490bbe4ffc05081d700ca06340b68c93012e321c7538021052207e445c8c8322c22cb41c885c083f32d546a68391167505b69f78b968143177c0b6837901da09147c180a103f109160b684792286155a0b6c1d70092177c122816d0c3e18941898abd16120c7c58d8b07021e144c58e42458bbe3e0c1d280a101da07e6a058a5e82db012445e847903ae1a5c2ef888d02da0ca42368eb503b601440fc87930c86043c122886b027612ec2f289b5144e1cdc8ca424588da0ca4032803900921a5c9478c1f08a21c843678def020e02e41bb813d05ce19ac6ee825283f30ca402488bd08f2075c03280390bbe1a9c2ba8c8f22c2189c0c6c18d1621076e2368329075e3acc12280ed06e2124c60f416d809222f423c81d706c2019434b923b144e26d43bc914308f2012445e869700ca48ec51688e3144e26d42ef80210e3a48e401c86cd02da3dcc0878b090a2617a20ebc36100ca00e402485df111a45e46968f2f0f1a3fcc4ed88851f9a187c1bc81ad0042068e0ed88bd02db177c36685c1111a076c91c86972476289c5158a2d136a246c4e988e302da240c2f291ad02c61b4425e80f5161226b47f08da70eb905b634b816d1fb237920b6c6970bbe23742068d931ce2289c51080e7160e2c4406289b5127a080c0fc91ad0eea17920a3ca27144228ac4da893d13a6179c3358dd9208602a4067412f968e032c58840d3815205a40a3409396be36745b3409196821cdc5ae404981a62d3404880930092177c4468065007236640978edd26d60cc45c78b171886189c358861f27e22d92097c0d3169a0124048879301262f4c5998bcf021e2f44934851319262e3a087c0650f261eba069d26900920d1c048c09317a601242ef888d179a1f8c09787630f3e) (ReplayFast.packedGroup 6 0x1a5c2ef888d00c207c43d28ca91d520c4c0d7805703863ebc010808707ea22540678a2d11c60da2030c95901d61c7c03080d51db221c47b680d90c3a18543238e771ab1036680884a911dd035638f801d042e0c94786904500e219fc57683bb06ad018638f8f3f053e4ddc3e382ef04850136050924f012204ac00480491172003c050806500721f4c8cb8a291c5a286c43b8ba511b2370c5ec89fb1a81002600780a10c8634946e6800f0c86349400586cf10ca342402488b90122028434b8009112a28a45168e2d11c601349b887931d523e9c70f80611636070c1ea40618fa622e40408c78809b012434b88b90012225451389b5145a238c4a4800f0c86349400586cf10ca342404880a100c2179c05d804d06d22f645b38f7f166a0eec3b88383045e139c1ad404d8d2e22e444a8a27145238b43e087e311f6013437c80cf06f233dc1ad40cf91721a5c44a8a291c5a01343f18a2d11c6177c446848b07aa210443b83e6813b00a401285ea80c322e434b8895145a238c5148e2d0dee1bd40268b671efe2cd41c1848a809b22e43f188fb1caa38fa004c00f00161b3c32188651a12012403280390da61b4445c8091014222341fa83fd0822103c0108ed500c2002435487e311f6289c5148a2d0f8226d471688e31ca2013431286f52122035478c404d8fc622e434b85e7009a02ec26b865906b2164442a884d06f21be416d848880130284007809100161b3c1fe80210c8621941fa8ed500c2342402488b9111a2d9c59a8383013a29a4004409d8d9e190c4328ed500c22d9c5ec8d09166a08bc3b88d251efe189437a8b1901aa0eec1ab885303ee44aa030c6431a124dc426d879300a2283427d801f055638446594009801e002c367864310ca0fd41fe80211daa02440248697111a002403085e70bca02ec25d835d06b20eec85f8b190f26125410f813b013a32cc78a8eb880c300242078411001e190c6928d090a020124032803900161b4c36888b9014226dc4dd89b519d6238c513862309ae1644030847d1d0e4dc45858b1b160e04fc3b887e080c3033c1dd8060819f2c2c75482fc80130ff4010840f08220fd400786431a4a002c36788651a12012403280390da622e404880a10d2e04340e18ea9001226ec64f89b511c62734513870f112217b442382fd09122d9c33884470d36323a004c643001e342469280a1021a3aa402880490386103c20883fd0a02019401c800b0da61b4445c86970bce179405f84bb001227144aa88e3139a1c3c2d185ed1f620bf43c98b66801322e434b8009145228ac4f989d30e1e16bc28f81130b69002645c86970c46465c28f84d7082e24a44d180090a823872005c0491172019401c869701b218940058501019e37640e189cf139a37944da8cdf12aa104420789030bca1aa40db400b81b20434007800b06460b7c024809100ca00e42ef810f17262e240f8816d0346323c1fa8ed912f203a474d410f80920364312810d001e002c19182df11720244050806500721a5c6ec81c3139e27346f289b51292337c1fa85e70176158c7fd8b69164e19545af40d981b2028415740d58776191c16f881b01aa04aa06cccd9001d033e007800b05be02846e6407983560fc2005c0491172024400783350142019401c86970042002c30f86210c4a349403c87e30fd61fa41578ca9019e1cb42a193711711033e5138a210f8226d449e810f0cd219ac81081450a3e14444858991019e24542f54079801e002c30f8d250092189401088b901421a5c2ef807927fe2c2c5878d090bb62c1a03cc0650072008402486970bbe2bd4510893d0cd6050c0a290211456274c5148e2d144e26d43e088b91d22002c3128621001e0cd46548763021e051c0ff80d900f2424438588550cb20b540e241ff8d2e22e40a3855d0b5e17ac79d8855019e0b5448485ba828f16142c58f3a821f28e452c40d9801e32a43b183bb00ca01242ef8af5145227cc51389b511720cd40508697022617ac06789051216241c2c8851f05ee101474780610e362e9203cc00b009222e403280391d2216142d780210d2e177c57a8a21127a19ac0a181452042289c3e086250e7201e426b85ed13461eec2528541104217da03cc0650092177c57a8a270f821ce44da88b90122003c19a8697080a01e448280cf0bd6129439982ad03fe3a3c2e7812b134e1eac2a040798e721eec39984a503fe171a005c021009222e4048800f066a019401c86970bbe002c0868fb31952043c3b18dd50e0a25f42d7807915ea3a445138a2914421f044da89f3127a240c2f385e50cd6408425281450286033c08989051216171c28f81ff0e6501e6024869711721c142d78dd5001e0eec7d983350142019401c87e30fd601845c48a590e5a051c82188f880c34124743400b809222e4048800f0142019401c888d0bbe1b0c34b800b12b231ec69283b502561d8c3218e97034623f41fa87cf073219c497f90c101b1002e010804911720244007833500ca00e434b810f1baa1c144be85af00f2289c5148a21136a27cc49e89030bca19a43359021094a05140a181130fc6083c09587ab0a8226a40058060841f1a5c510893d0cd2289c4da85e5094a4084481820f09ae268c2fb8540841f1a5c510893d0cd605143348a27136a17942528903080a002c4d48541091e43da005c72b0d2e))))) (q (q (q (ReplayFast.packedGroup 6 0x2dac095802c823b00543298d6700ba2d7c5b48fbd16ce338c5a093cf164e081c7aa8b5d11061e645b680a30ec62d6c0a88a3f1e7a0ccc3e78967113e10ec61b815b10d607a202ec0a316ca00547aa865319c62d049e7888706f2220c02e8b711ace2d8c5938b5d00be2db4182850100d229343d28cf516d604ac4a78a01141625544f788e318ca4cc45ad86cf24a60fdc225844d0916070408e915d0e8a227a08ec685195a0a9c3c887b907a219b202ec50101462d9400a865319c62d049e78f55110604743c68b6d00d22c9c5ae806500ba1a2c71a85f31452111c7168df3145d04760518b65002a194c6718b41279e2c9c7aa8b5d16ce019454a8b6280d3028c1c4401599a22d840048b7100be2db40518b65149a0de41dd83c107862d045ae8389164e0c141f28b63011200545b38fbd001a2d7c09587890c4228bc5018a0916d226d44a489d31fc217946d3816312fa131c25e875d099e095a00acb6100122dc41f283c116ba017c5b683c3164e0c14051838907762d041bc82070efa00545ad83f703661f3c82c40158e562d840048b710786017c00a87a50c1d00565b0800916e2017c5b683c3164e1df41dd8b41040e0f94051808907822d74182838906f22d940868a4d0a022da400a80690e6a27844f18d1b195e253450088690bd6097c40d80cd009621347cd88e90fce142a034c77d040e0c1426284cd00d2251c4c0825f0096239c47585c7128603144b38969186e14b4288816b0382102c47f4069899a131468d80690a5a047200ac77d040e08a452789471a36348c00a873281c30cb42ff85fb01ae03842728723285502a63358669015214f429b875c827f1cac5af8b5d00122d84446883d0fc61dec0328b630d161aa46e18a2b0256274c770819f161501260328b6301462d945b3800916c2344c5b686a9144224f451489f31c5a289c4f487c10fc6193c2808b5d16160e245268b691b06216c2c68e15097604ec59386b30f3e2d042068209040201b45b58049103620e441b8e8b003e168c2d4818b0a4a08d4278876080db209c036404980122d8435985b91682193c0518389111a17340ef80490c0104ee0328b6301462d940048b611a262db43548a2d11c628a47168a270f821f8c327838916ba22347648e3d1ee62d0440d812b049a230a096c599195a0b1414a928311ea44dc6234123a1fe42d2089d28303ae3b9a087c483031e122a06cc42f1691019e5da8009021a03545ec8b9317ca33645488fcd0c8e0c445a88b3711f62da444183790f4a140403389831406036440d8df310d21eb206ccb93060a2d445da800917d2028c032802d17c638f43e788a11ed20fd4669848310d23c848a8406796a22cdc5ec8207172629b43e0894912ca281c924806714763e8c0ba40d597262f940518bcf00ca2f0c53680d5176a00243438be907b604ac06c8b1b271e3ef459b8d41174a0c142e98621140628244da894912ca274c17f8cd90bce17940b1897d16d22d4406280cd098e12f41bd862d0eba170c09f825681b3002403280a317d20f6c0958bc3179e1a1c5f2806300022e9459b899f1dc103565c98be501462f3c06c8b1b01aa33d463f812b174a043c77089d11c5a174c0008b36821f1a1444f8e47114503560518bcf00ca2f0c5f4868b01a903665c98be501462f3c0328bc302460d2c5a88b37060a044c5f480d9021e1a2c39b85f3174a35045148a2b040a16c471689d30e0a174c4be86d305b61cfa089c34b166e048c5a88b9317ca028c5e78fbd18ca33d46a08f5916fe04ac5b483f7283e1532087cb9302462d441a58b370716194c5f280a3179e01945e18be90d161cdc2068a27145228b44b28e2d11c60f5438180d9174a4fac2e987cf02561c7c02b8911069d03660518123069604b206ac0a3179e01945f48009176a035430f862f174a3d842e688892062138c97e903f1c9e39f44d786c90e46130ca03826f04423fba06ac0a3179e070c5f28009176a0354384870f1dc21b3c2d18807174a18e42e68c6308be40fc7278723242903565f28009176a273c4e689d11292266c66f8e2d1c6a2d4498080a3179e1c7c075819921822e9459b85b10901033e5ec8009176a354c9e784ef07762cdc65b8b50816b14dc34786688143262c048c32b1db1018640b85ff00c21802043c21b1fdd01862bd86c902f630ea01cc009171618e401a8039165634b44438b9106f2081c030823313c632ec554810b004101865c98e81274900e601a879b110500d65c98a5501462e3c4468ac1172e019401c8251010e01845c881f90d521f8c3b287bb040e28a45108b2b1c5a24f40488b890b62370c3d384c9097e32344128823006902469f893a480c3028c043800917160cd46e68abd0362028c5c780871b9a00245c5833500c20bfc3624087801218e45c5406180ca00e45cb8b9300122e2c2718b890ede015c5ca812b12e1015e27284dd09c6173403280b50e3e21c41a2803e809b0a7c7588eeb1089012605d881880871034513896520120e343e08ef7145a238c3b48731214203cc25f82090402171c4ad804309ad00260518008801f0d7c1ab817d1ed9002e00f86db17f90026050809123da003c05080490d2e223445c800900163e0c026862111b23a3402b404d97462d7c46c8d54801701344ac800900161b3c02488b90122003c05080650072) (q (ReplayFast.packedGroup 6 0x364194821908da025c678821f06e108860d6846d065208841bb823d1d7635f40bc81fb0031088610c846d012e0364194816b088642bc10fc3b103b7205c6de416b83d605ac75d415382c2194c388414f8232017c47d85770ffd04962e683291e12408c083411b968a2c945848b4701df18bc08d40d981de046400483e503b6028c04b846d092e2e2c95a81ad1772053c51688e302a62d2406c81250d01054e00492b517162ec45978ec9081a2ecc17f83d6829f002471a8895024a2d22077c0ef02de085a08fcb8b165e2ee45d88b9d057a2c4a077c21701de190c1f2811f029e307c8118725020e184c27d821f011611ac0a98d7c843f35b4009414f9db20a7c23b8218823f29dc08f8ed9053e094a08fca7714f60ca460f90230e4a1efc0a783f081df085c08f85970aea307c0ed80a3051a04e41f2832920461c9408388a11ed210ac62680ef01720f741f083df06ed047e2cb8575183e028c02f83e50652086486f80df023e1efc86241db83b6028c0998219912e085a0edc1ad0146046400481db17662ee43f18e95126e0f9424b8891144e28ac3e089d3023200245d883e5092e076c5d987e31d2a2e2c1d7832908da2ed470a8eb320162e747708af8805b2f4c5c78bcd169a2f440168b3280f301e41f5421780be02ca109c25b2396083e3948862840b00845c241ff8892362480a918a83f3130c0f441f58a7a14dc4074069995a01a20f8c9dd0e1d0046190837323ae00420f4c603043213943a592ba83bf1fcc38f87c712e61f142c78318839b102c6cd900901ed071631b903e836f10bc47a81010dde0c720d9c4db246106c619183a308da14a448b81a906e106be27d801e8357352c69d8800834f160c4e341a3903e10d20ccc30125c1063e3288068806f00dc9cb8dee806f441401b418b8d820a4a048c09111b505f6084861c80d305842b38068810f1e5c043404982c2159c0244175874633e4074887e82db0ca4234816b88b20fca0a8d23106ed016e14e829700b6007c2a2854f034d04fe3998337112504ee429884d056a1594285412380ca016206dc06517850226004811880fb1c8c1ff406982c217ec2ff84df01b601d2024c16112c5011603e8456805f048c6184015811218e40a88b71008a028c5b2806516c62da45b3808900922c9c00a8d251682081c2c68b6d06de00ba00ac06516c6028c5b2815116e21a2c0228b6900922c9c5b3876b011200545858b5d00d204ec09f81c316be2db4317802f0616221c63783510d9e230c6f2415181462d945b48049164e01145b3876b011200545858a4d00be2db40a8864f110e0de499886cf02d62d7403483c5060a070c2cb867d230e2d6c09593d91c8e38f46a788a31412282c34289d311c63c6c168916c82d72da404493311bde1bc40a885350c9e221c1bc805f014601145b38049164e00546a88d2509224f645a088ab144a0b941fa849d147a228a0a8c05f008a022402486c6823b33542e686390d8a18041a981cc808b022400a804900a2028c0228b5f0f26193c2718d1309a501160228089023a051e3c68e7e823b01245938b690eee2dc40518b6500ca2d8c345801516162db408e85b10caa2d744ac812b14fd01160448015009201440a3828b12ba01120a3c0a300be084c445408996d2051c0248b6100122dc40a88b5d001a2dac02f812b164e2db43b880151616028c5b2862507ca02245b18a4d0bfa2b145a086df261e2d6c06589b1136e26ec7118e2d12420fd445080630f9e2d7c2fb83651ae505460a38b61002a2c2c00480a316ca18945b8805f16da0f940448b6900922c9c15e806316bd051e0a88b6716c200245b8805f16da0f94051808900922c9c00a864302d62dac09593d9028e2d746928b41261e32ac706414780922c9c5b48b6100122dc402f8b6d0ee2005458580a316ca18941f2808916c629344628efd03860c140b68e3d1a9e051c2cb8a090da62d6c4e9851507f60fe42f6870e82d72da40248b2716c200245b8805f16da1dc400a8b0b01462d9431283e501122d8c526816b08f223140b68597028e1b3c36986d11b5622a44ba844705e2378c8b6861b130613c44da89e90bca179c3b084c5017e133a0b6c049002a3bf45938b611616028c1f2808916824c3c10381f482d725645ae415196ce2d840048b7100be2db41f280a301122d945b48049164e00545858b5f0f4a40e432a8c7b16b9051e5b18b6500922c9c00a8b0b0112364c6ec8b41139a275c2cb895511c62d6c335916d079e3dca08ec8b902390126024811d81462d92024c14702d618e408e86f302a205ac0248b71028e27ec4308b67027e2db2024c1470b9a18e45b8801508461e7c03280491fd2138c137845282d70edc0a3411d9682047444141518f0a051e0a393d116bd051e5b083e50012028c044814716ba024c5b8805f16da2d9400a8b0b1dc2273c6e089b5261d024e0048b7100be2db40518b65002a2c2c3ca879f16be420c049414796c20054585800901462d9431283e501122dc402f8b69077e3b744428b670f3e2d7c6b4895927b104763cf8b5f0f362db43ca8b67002a2c2c5ae806901462d9409f81c30c5e16c45b880650f0a2d8406584cb01121bf202ec3bf110d005600a86531eaa4f3c671888316ba2c9c5a0806900ba2d7c3cc8fbd16da2d9c0a38ec916e210a408e414796da) (ReplayFast.packedGroup 6 0xe44c1898512ca38b4924854d1952206c58d8355115100e6182803100423d8c82f8b5119522c6a009c05f023200240098039028e2ed201cc05f023200e40a3801280730024051803100422e2c5d892b5165e0f945ce8ecd0eee33bc5138a2b145a246c4cd89d311c621dc00a813916260c4c1cb80471cde235407a401380be04640048055014600c4010801317162ec495a8b2f07ca2ed45ce8bb31d9a33bc513891b12ca3cf443b8b49002a30341d28011162603c4077401380be046402a80a30062008431c801314d600e45c98bcf166e2c6c1cb80db1f5e34ac00a403999ae01e4009c01300be04640518031247200e45a68b5100ca016443b8c97002a335c51383b11542246c3ed80f1023500e666b805f023200e40098089002a0f14053868510ee015c06740898062008402f8119000a246401c80131a6e028c1d88aa109761f6c0788089021603ac59b8b1b01de2e92085cb35163203bc5d140eb86c2017c08c80312472008446890951d0235fa044cbcf166642545e6401380be046405180312736335c43b8015074a2a843ed878b06ce1bac0098d6d0732022401c88bd27722e82044cb45117a2d3203cc3a502f1015e0518065006225642e6863900f202243c280d9051626bc02b821f267e06142fc86c90d8a15c478685210e4a0a8202bc6390f2a015c08e40d98f0a0d2c0cf40a78c7217342ff915d014e0a2a057c12b0146019402c8b95172e00e459587d3168a3e0c11040898062173431c80890e3e03ac02b834f1cfa18043a981e70dce0ccc05740898c7201e43d2888280f3028c637882d1a96077c45585cd0c7237bc17482e31c86171473e87f880bb0794151404d976a2f64004821701a900c6085804d002a017403c8031126e04a4030403180ba013400a8d7b011205ac095803100ba036408c859700f2013400a8cd7078a3f3c43b8be327ca2d42044c089009a3a3400a40d9814602240268015024a03647464125809a49a206cc16b011201e401888fb07320b4c500806500b2223405186390b9a0174095804d002a1a2c75b8a270f821cc425d915d0c0226bc05d80d9026614d409290f300ca0c8c1a7852703e605ea099c8fb07320884957887727c501e6051805d00620224026801500f23b7c00481190b2e0f141884079809a0054121805d0465018643b836c80bb05ac09580310112017431c863f0c860f9469b80610232391424b800917724ce40908f3a80c30f940b5842101bd0176018808902d6017403285971f66108450e87f51d86028c06f8cad1a7a371c2e684d9058201844bf8079041d017602680150232002402e8ede80c317340268323203a356430c84f909521b1202ec5cd011201348778f5509b21bc402e901d1ab23aba02ec8df21de37bc1758f5508ba0b7c2e683f307d6405c04b841c806304cc31c805d0146013400a9267011204cc3c280a3021605ac0328059023204ac03083990c7217340bb93f705663f3c3b18dc3168e0c8c018417782661e1408c810b01a202240b5806500b201841cc804d002a3adc7808a2d11c628a44f98e2d011204cc3c280a3021605ac03280590232034409583990c72013400a83231a124b1c64e8221043e1d8c95787b51e3a09fc1c281c302ee0fd4242844702f70fcc0fd90ca82ef0ee40b58c2d02ed018608581330c720174044816b00ca04cc3c28119009a005419a83990c721734068803906f6103488580bb0c0201849e7821e80c304cc05187850c72173429a8ebf09aa049480e8060826706b40b5804d002a49340048119014604cc50e816b00be04ac044817b179e2f645f2836d26ba4f445d240898452076c1248e9500020222124c1db049200246d08118849308a40d641db8146093412481db0452042c1f2804d002a047c2cb8a46823f0c4c08c84970012047c5da424d845201341268014849308a4026801504920936000824284933bd40ed8229009a00541e28597048704640048ede83b7028c0ed82291f66017c119c04d002a21dc1b68066845f35ec00a41db8232076c114c5cd0c7208a400e84dd065a39f411780a30486319411942438c0201cc0a98a4284670194364422f8c7208a42e684dd0c0239f426d91ca8453173494785cd0452485431c8601203a492c73f42298c72173463186190b3a31fc27f41579656055c5ca422197222e245c78b970ef6370a10fc6390b9a025c30084e9095209c210cc7050e1216c425b421780be04620edc009035b01340d4cedf002905ae434816b1e4222b20c3cb8b0d0e2e3a0bdc04d02f321dc00a416b906e049209ac29707d60fbc436901d0dca3084258813482a715fc2be412588e211bc00940d98d6200e204bc63918a90136032832908da01341d7928d27820dc404b9353035201bc0bc85be812f11b4194804d075e0dc409280d8809b03640268429042d01360a9804d08da025c0518329135e05ac0c381db215e33c40d48fc707e505ae236832904a6245c0bd81a91f8e0dda0a9c04d035a11b404b80a301b20ca40c589af02a605ac0ed891703f605ec00c41db830e11120b5c46d065242bc0b58cf082a73ac4393829f18cd013623680970652086410f815306ea3ac492d829f04c205e44d28cf11a1a01320a9c0d90652087c784821908da025c0b08153191e34fc0ed421f81b20ca41108863043e041c257915c843f))) (q (ReplayFast.packedGroup 6 0x39cc5ee409d813a036c7398b1914d23b844e789d1136a38b42f380c90e0d027604e8b1114b22e9c5d1873313b227846298caf1822046a04ec8c511ca35cc4d08b18812701645c98b891716061c5ca8b91172e1f446b44089809a004403c80610092019401693ff011237043b180590256028c04e86850d0e227c772812116262ee43e7884b038628244e98092813b0134008807900c20124032802d27fe37043b180590256028c0188021016202741ce8953118a15cc5ee801509961cbc25a409d814600b4024801100f204ac03093ff009a0ee403280891b821d8c05888871e4606f403a855b00b200c401089d5017e036c04e818d0a1208da04ec5b11baa273c4e689d1136a2554716809d1b3a19ac334902110a62f6c0a1853b0cb1036e0d08ba8817f02fc5888a59174e37642fb89ca817f35a447e8bdc81633b945ce8bb717662ee43e888fc8113016401680a3023224dc7228497001247944e6887480f30a940264061809a0ee400880530f2a42a413c404d802200e4008808902f10046008879326c605e4008802d172601345f288c501a9013602f81190012344c5da4011809200b4018802100222e4c5ec8b1b009a0054922838527462cdc030805f02323ebc06d406197c604ac5f288c50aa24f82026c01116360e94759804c80af1f442fb404d97b22e4c024802d0062008459b804d023200241cc88bd07fa093c5da83051a262f92026cb3700922f8c5c9802d0146017c1b6812b17ca01e49f1401180ca016402b80090232017c0bc804d0021015e32f817900c2015c3278d2a80af0e94024802d01462edc5c58b1317662cbc02b805f02562ee477287d11c7a01e6720807880c305e4026c3a51d6501260248e81002a3b7c66c8e81002a00b402686251dd1013602483e5023e336474080d10162005405193a300c20f94068888d029e016402f8031002a17c409286cf1b5622a44ba8447095621dc36783e500b200b43438b93166e29b40268be5163632cc8b681dd130626144da8e2d0bce17946bc80c9017e1f9c38b4125805a1a1c018802102f22e4c59b8be5163649142b58dd8823f3a0400a8d7b19b201241f280591d020054774811f002a00c4010802d0ae621dc01c411f80923a040d440d18232034400493f4816300c43c980b080af028c01880210232125c00492b517160ff46778a2d11c63acc6ed87990d01012602b85cd023e012402b811f0d6634fa08fc64f0f264bf2024ccd900ae193c0248f6d10ca13e44678c768093015c32785cd1e1a01240518f090a4219f408f8065135d047e0188fab10b1015e31c8d2b00ad04760e088ca82371ed453887b281a3046400480a3006200849098ff081271c343848687250100b6051812517a6047c08d8b8f01262ccc1cb810d006200840948b4d078a0fdc5e7806500b200b449b80d11d022f44a0b8bcd00c628dc5d893f9062603d423d8c43023900b608f80930236043409483c5014604945e98b8f16660e5c0778e8100c604ac0164129823e0e9400a80a324cd0496051809300be04640048bb11a26004a08fccd70146024c5998b8f1762002408c805f17a6221c08f811b072e04343218bcf10ee005400880ee823f335c44288870c3e190c0518bb10012046402f8bd300620084032805902362e3c0498b33072e04345e787a502de2f4443b801500222d3407a93f9188611ec1fb811d8f9e259c4b08e2313e6322c3328f128127047413d811b01462e3c049811d014604640048cd71761024e018802100ca01645e6810d14ca017c3c293d117a62ec44428ba106260f245e78763012644046b48e15188602fc064868513b2394c6298bd102561ed428e8f1281271e145d8805f17a61f3c3e8889f17a21a1474088770125047605183af24ce005208dc0a324d2028c7e68b16814f00e443b80a70029042e00980a306f2155c17f81390f4a2b0a077c0a700ca00e40098d41014600c409c811f06263a0409580f50f9e14ac3808e4101dd03d6051803120b1029e00980a681df022407580cf00ca016401c8013014604e4740812b01de2c945a38b0916921a1c15e40ef80ca0164018802107ee1b2c1eb84470d0e388c6d580cb025e08644cf8b0681d7033c03280590072004c6a080a314aa2e5c5958b89168a16c47e68e81014e3d742ab812b06262e2c0c38047218e032c0198c0510ba26dc10186d10da606fc716899d05f6397a067c06500b2004c0518031004221ec49b839d269e3f34740855712a604ac31780a71dca291486380cb0d0e26c44dd8c9f1c4624844e683f507ee4c2416388a116561f3c21686fb0bed029e66b8e7f146e1e92044c055014630340098011874a335c443936306220044304873a80f30c148b68a63088e0fd48578da32282110201cc01300aa028c018802117262f3c59b8be526a22e942d88305007202240538b51181a01e458d89cf14060e5c8b681c30c5e09ac53182f9064e113415891c1119a05c406d86d11f19029e0519351166e2f3c5c9803100420fdc1c58f7307aa2a5c58d40898146004c5f29351179e35040188021130626044c289651c5a1534095807916a24764002816f023101e64a4891b00722e9459b80a3179e2e4c0098055181a0e9458d819b072e070c317804713bd00e65d280a300262f949a88b37179e2e4c6a080310042491406a87a517b2) (q (ReplayFast.packedGroup 6 0x4600986f30c72004428080011eaa25646438e7f0d8a0054145876314ae21dc34281a3100e34b45f1811917ca2c340958f488027003400080a317622f3c31c8877190e0052006c00d014600045e786792485003600481190022188402c86870002017c05185df001a25647d9867901be00541fa88771dd22d44065837f1c45003600481190bbe000476e800d00b2017c0188679002a3c0409580110c421a1c051802110ee3ecc5368b1b166e09045f18a8d008e032c4d88e2310ba314c1fa8401037222843e7811a802300446aa80010cf20052008c011002a00043218c86802300047d98643110e018c6638799000225643218d250f3e019402c837910ee04ac018802114da2f945ec8b1b16a22cdc5f182071c1a27644f18c53197645cc62c8f770682363c29e8537051200f2000c001002a21dc01680350026004405183e517ca1a9c9a88066805b010c000801510ee000400a80310042112431c8035002600b40308be500722314352805680c300445a88035007200b4030806b118a000400a837b006200841fb84490b9a18e42ef80350f0a04640028981159220fc03280590d16325c3588a271442009405d89651916025c300894b09d2051425186ed17b101ae01a8001002a004c016803100423f3c18f8b3b043e070c3c280bb126e1762030c035048e00e201ac0110062000400a8013005a00849e88035008611249ef8cd700c60f147e788c500c22d445ec8d6f166d01860008178808700041174035800200546bd93d10c86000400a8013002200b444383c51f9e21dc46280668003000401a85df07ca002408c80130022028c01880631d020832000c061005a0044000810b008603bc0754043806a177c01680a3000204e49ff801102160f9402c8687002600c40218020800300d400481190002177c1f280130022028c018807880c300d401685df07ca016434380090232004c00880a306da3f344a980f50c4a1f3c030839d019e35a4000839280c300d4009801101464d3c2ef83e500b200b47e68953218e26ec65d89b7186e3a0401880210c864fc403185570db2055c5cb4043863e2d549848e24806b00d45da8043006a004c008802d014600c40108b5117264d4406a83f700c22c6c0e1838d00d60ebc8c78cd5174a1d8c049406b87aa34a48ec406180260c2404480610f49015e0088b510026028c01880211a1e260c4c08965000a04643c280510072222c8ec4043806a004c5f24035802600440168031004200d4280805700ca0164030806b172e0c7c5aa930914ea2ee431c8785157a046449b808517ba010c64b406b80ae00d4008876f01262d240358b8a81271404030806500b2004c01686390f0a2af408c80850936370a035c02d006a1404008805700c22c4c0e193ff0b62019400980a30062450c5d9806b00f303d4740847e80d700b40518119092e1f8c32e4061875e334202bc0350a0200440858013005a033c07580ef014e2ee201ac013002200b405180310042019402c809300f202ac01a89371dca4d3c462806314aa2e449988e810d9e04ac02b40358026024c03c80ab00ca016400880a3006200840308535011223d40288557111601ac52a8b45172200d408c8df31d0236ac02bc10302ae2e54342805713b10186009809300f202ac321801100c101ae321806500b2004c00880a3006200842e68535011223d4028888b012a04640a78df31d02064c6d581030d0a1b044bf80dd0426180425d809d169e2c6459a8bdb07ee01ac4c1898112ca255419e833f1b1e02a204ec09d0e6227644f185f719762d4c79e8b38813b4d2c3e89095167102560098011005a028c018802124721a2c64b8a2d11c60da43b287e30f7612ec30080bb06d62c940248b0880f3004c00880a317120e7403c409380ca01640098011005a028c0188021075e3acc5a38b9d17120e745d48a5907ee18e43c28cd5157a04643b18ba30d16001450f845b0b1a1f8c3dd8a01145228841008209097627cc49e806d0d8a03645d3408981460c2404a851b1be101e65d4810b01dd01ae5c883f706d1018644187931d0204ac914404d844e1d82024c8c51ee5004e02486390092344c441879b0025012602f811900120044051803100422d241f28497256a2e2c6778a2712ca01240688b13071a0134696806b0db1013602f811900122e2c051801116924ad41f28497006200846778a2712ca0124068864322f2004a024c64700be04640048031004234b49ce92f51765004666c8049005a028c01880210022013412383b900f204ac030806500b202242ef878519aa046449b80850ec602bc34583fd10ce289c5148a21145628b43e089e91c5a27cc49e89d311c6394456892af0f661ed46d8853b05060a241438093174a2ea45d1806d1c29024e0e1868b1b8609ac3178be517ba1c249ab86d30a0608d43b04089809201e4030806500b204ac008802d014600c401093ff0126022436886d3013a1a1c25c868d176a2e745db8a5d17721da43e882bb2652046a04ec0a30092004403c806100ca00b49ff8093025602747728bb5173a04845db8b1317662ee413587690fa2281204ec02d009a012403c806100ca0164051801127fe024c04486d30da21b3c1dc812b006200840048119115236ac7918dc1110e037c3c382f1037a01d43b1826d0ab612d40fb809d1752) (ReplayFast.packedGroup 6 0x16c44e68a0112fa07c2054c02d0093348423185d5137e059a022c12300d6022402f809d012e018c022813918e210840338877040a431c04589b11a4224f4124404580c602742d8812300d61a1c02f8095000209ac32a89cf014626d4863814b0059001e10c81230126017c11a80890fae1f5404e806b0d0e20741018085012e1f3c280802d10ee01140528063023202a46908095000201240e186d30da202cc07885e7136226dc4dd8c9f13ca33ac4908cbb11c62734003870e81e3048c36886d300c601ac34380970192094426b85111302248c2c8899113de034c268853d0cdd02ce091806b0d0e27044e289b511c609442f340a980d6048c04e8093012e1b3c0248c710166019c10290c71e820922024c09d00d61a1c04b80950002012411589cd12aa05a2052c09d02461a1c049805f01122074322810103321b3c6f7812f03ca08f423980a300ce3b643b8861909e213e401c80a501ba089c80282290ec202544f389eb060a348c4aa894d1f4619a412b853d032d011601681230126017c11a80890fae027403586870406021402280f1033204043228123103a37bc09781e5047a11cc05180671db21dc430c84f109f200e406e8227200a08a43b0809513ce27ac1828c9f1a4625544a685eb1f4602a412b40f1813a048c0358687012e018c08c85e51362327c49e89cd0cd604f40248d21142a09241024049813a02540008dd8808b017c43b802d0a0208640918093046a02243eb87d5013a01ac3438203012e1b3c36986d11a420254000819900c604640e185e5136226dc4dd8c9f19d6248465d88e3139a1c3c12889e5000f211c4218007046e01142058d6a808b018c0e1805f10ee00b402b806702960c840518397009245b408b83f507f6111c02280f1040a0ddc1678013047d001e08c8063000202540428093103a015c04e890f0b22001c0e6806702960c8405182f9072e45b4116820504ae111c07481f702e9001e2c88995121e094403181c3024601ac343824f1b1a0e346eb80f710ba001c011824b09ea1d82127c063012e052c12780a284a3018c0358097019603240a584d701461644127c2f9083201220ccc6450202066418e823d107623d445840d38cce44d406941698cd219ac29e84d102d2299a126cdf1246a3e1a096c805025a386a11ac05f03ae08d2124c1230d0e1b3c6f7866b0cd2408416781430f2107fe0e190290d1207fc4c386631961091e1fa83f72456019a121c7231895090639084dd0e9905de0bb81610c76307c0808930846b21dc04540e998ca109c1ac835701d208d20a5c05700ce08741d0814a80e7173431b84e3209a25b473e895d0a4e01cc0e241999db23e1430b8547033108de3eb87d509ad08d63748e6300b908ce30f8f84845f109c8ba8cf901d20d641ae83a112ed08ae343909d1bb108a61bc83911ef2018a110c39100c5087e34c8c10816f07040dd80b684331cac106821783ae00b2107c1d7041d084e0018088841f3a04001820d812602243e880568407024c3e9808883e71c3c8e0868d0cb107a6001806683cf37bc08481070c2a13f400f41498c7a1b8c00f84fb029107961c082ed085d077e3718090837323140dc41a5883e06920edc06f1b51071632f86c88037197c00d40198cbe00620aec65f02b906fe32f8558837b197c2aa415f8cbe057a09dc76f103a25c40914025804a105a054c0250151009e013813a837318bc33041b19176104a0d6c7831d05067639c819c807f21bc01f41a98ba225fa07ec3a901f906964ae81e880cb01940d841a18faa148a0cfc8bb0fed066e0b08880832f009c3ae402980521c5a0c9c6e3113906363928306831717342b0418787421e020c2c6871b3906063ce830e82f717340e2405b853e016a0bcc6bf118d05de197818a82e3000c04b4125824a037a0b7d2d100bd05b60d2839a82d7000c051415582020cac76c88db13721b8c11d8f6702aa0ba4178886d01ba12c43e6415796b202141c78b9a82ab04041d68372829f022404e805f1cbe01e20a3c7210e46041a089c1011ecd00060008112825b0004096414580020f8a09cc001030104ce00084ec825f000442f412b800215b2094c001032d04960008154824300041e3411f800218ca08cc0010a95042e00086aa820700041ec40f580023b9a077c0010a0903ae000928481bf000471740db8002460a06cc0010c1503560008d2e81a3000445b40cf8002286205fc0011e3d02c6000906a815f000478240ab80023d7a053c0010795028e0008b3c813b00045ea4097800229e204ac0011731024e0008bec811700045b7408980022fc2042c00117e901e60008baa80d700045dd406780022d5a031c0011641018600087a880bf00045f3405980021e8202bc00117bd011e00087a2808700045fd403da1b223b433a403989f613e447a825c806b00045ea8bf5170a45bc590403180023a04941402d80024a0a010d19f1d6e2dea00ac00124390046008808b011e11b4194806522aa3f14175816c8027245c0748494802337bc51a400f80022842006cdcf0dd620d400f400980022f545cc8b2116ae2fd41c6916e8003000400688a700123ecc0004009800200341da80130012046402f8c7b0862004476e800f0e8e31c2008c0a30002003400980090232017c4ac822a801b0194006801100272ed4000867902f1)))) (q (q (ReplayFast.packedGroup 6 0x1c7c1a780d3005e038438f834f0b9a045c08e8003012a04b4044809f024608143fd806701160ccc07f863b00ea1afc0ad803f25c248da03ac11d0006025408b8067024600bc096808901c2027c102808b01fe18ec199871f069e17343fd90131386334c06b8075007e4044902409f8e3e1fec2e6877309ba09040c680610b96027c9ee90130a9244a2070c00300f20474017812d0112048c04e811700ce0254003809301c208141fb805f0ede20746b98a01127e27bc03788271e261ed407b853d0a6e0a1c141828903821a340a080b902e503fe22483f7013a01e42d88063015e07fa070c123000601e408e802f025a022402f876f01fe173431d80e102ee00b2069c0dd09ba09040698060813f1c7c3fd8123195a1afc14b81db2606027c26e81bc805f00b40eb802d0006045c0f48095005e0e2c090c38d0146011403140f7812e001c049881d023500be0168e81005d01be0a191c2805f000c0448043005a015c02f811703d20254017820507ee048c08e809d012e001c0498a3f103a028c2e6804500c603fc0e181790c6e353c07b830300de06a406e834f0e52077412d860109761cc44ec89e318a632ec7898d8f214607d207dc44b211901a60ce85c2805f173401781790c6e14d407d912923e2408c034806f100604d2017c429005d041e05b870f0e1a1a34083402f800601e401781210112047404e8057012a045c0f481230126056405180ff008a00b2083c50b020d03ee0bc91290a6a18dc017812301ee06fc0ae901d09aa13e407d415f834e1b520a9c7090e0a25f42d780b6829b14f429d812a827f1c5430a411d8b9a18d436e815e81c317ec07084e50e8a451208bc13f029a045c35b919b257e04740c4413f827e053408b86b70cfa202c0a98741257e3c8c2bc818282a7054c3a041899cf21afc21c86490b7a42da0a6c0030299054e071864d1972062c302414d8cfa053208ec0e3023905360168321012a001c0a686850d6e32b435f818912ba027421b930b062a028c031880b0112051418288e100f221c418a930b00a20c8431b85350b92011c87c8a130bf22b94394414d829a466c73c85cd0c6a054c3a0414d8296053445181791cf105364058123027e05320c5c4ad14dd060e31a90b682bf4cf430b415d8a6a0a3c8f88def1a65053609080fe829717342f0413f92ba107c0d281f918ca039467392bb114a1394469411d89be232208bc80b01e90436029805904f9041e36985c281ff027404a80890126001c02f806300f220746b98a01141227bc4e981b91e2503de409807580ea32b42ff8183114903c63d58007012e1ecc28b87b4818309cc13a879d00a5026e0e5809a809f013c3ce91b7059609f205cc0970b2204ac06084d6815b346c66f813e813703fc3228298811b072c70b80ff059a4c4c0da407d8ee21db4051401d9d0a18dc03e817b0f2e062c39092150c2e21b46f7814d0059001e3e780070136080c042801d229a01aa00ec5df013608341018085005a001c3e780b90db603c4949808d015a007430e8e331dad007676c801d042203dc3a940ad8c7a02b2046c007005a026c1068203010a02e4047808d020e16dc31e8d0b020224ec0054107800e3b5c04d820d000e02e436d802d01e24a4c083801d1db238cc30e41078136083400380b90db600b4101808501e24a4c2ef87cf00c21d3407bcd49113d03c62cf877e8173001c054802c815b1e5c1218ed90c32051c7558106815323d476b40a78c7a01e204dc007072a00b2043c8f5083501367f5802c802b057405640078f9e086402b823504060214003804d00f2005427181a300e61e5c478808700fa026c45a8dc904821d54452818f202e21b490a82c9029a11b402e83f280e7068c27181230b9a18dc0398c491cfa02a405381a914bd02a631b8df109f2066a026c2350406021410c8057000e068c00080950126017c044881d02461f3c280804d1402282450589ef13a6238c01680a9049a01140308240815302742d885010faa1f5c04b87cf00c602bc0e1826b03721c34342868d0f721b4c36888a509ae07cc1fa859105ae121a026c1a3012a0274049805f011220742e980a3005a1734624804d09e202a439084dd01a502a606e8107029a37bc30e404d8a02068c04a809d0126017c044881d0ba6028c016804500a602bc2e68001029e0bd42d8876f015202e425d84dd0a0e03744cb8871249627943a1804d04ed02e6016804500c6173462481a300020254091809d01a621b43908147252600442598205011a167c12388b1088e03c471b80b90d82057a078c0bb0986019c1c68fa92051034e2e68753183e086c65688a50592180a054c1a3012a011403181c30b9a1b3c6f7870d08e6273c8f489651336019c283838d097602a44388147029902a6194891107ee0812022c12f1f0d001e049805f046a022440e87d50fae086410180850246015c04e80970f9e01ac343800700f21dbc2d88621008a04340548095000200b408080b3193e17942f384bb0176034c4e789d1133638b42e980a3025e0cac98d8ed900ce18746d384f1201a1442069c81d0d0e1dbc31080b313de25542d887d50fae1f3c4be81631baa1c3c36781c113ba02dc08e84d71406282c491899b13d2034c33787b101e214343b0822d06c503c6278875f2526187416e874d10de111c6d780608167) (q (ReplayFast.packedGroup 6 0x1ac031868707223e52025c003002610c409c4025842e00b40128013024e00b201fc1cf08c2127a01cc17b00f100be03189b1218d00960098d2108c622ac2d08e810f0e20ec089830d11664f1c4d540238866004a00ac101002a026c24681ae802b0cac3228ed91801004e10b80130c3e0054091802f005a000c0358025013a0464310810100f2028401c87fb0e3e008a01cc003012a0224009802f004a0464016806b013a188403c80a101460c1402f807d01ea048c049819900b61b3c0528a0112aa02d2012c02d00ca004a011c04b09f200e427d8a5b03d6078c45f85b30ade06f2009c217005a3a04091802f000601ac0168077013a1a1c07a8089012a025c00981e9000e024c011820507ee00fc01283030506022c4c089cd140201fc245897d1c4603ec24181c30b8603142238063013e17740fe85330679027e25180dd013d022e141830307ee327c49f89ef05723f841e981fd089605343db403f82c601bc64589ca804b004c0f48003012a008c10283f70126001c091802f00d600b403b809d0d0e03d40448097007e26044e6897d015201fc71180fb004a032c2f681530512018c08386cf0116314c0cc81a100f101fe091809d0d0e025404b81e901620e340b5806300be207405080790ede02ca012c68712fa0fdc04b8e2301f603143c885ed0e2604ac0128106807f048c04e8687012e327c4f780731fc200fc2258791014d008e001802f005a01dc04e80f50112025400a801303d2008c500807f08da0ca404a81e9071a030a03fc02f0246004c0f48003012a01ac044802d00ee027400a80f500462804343807f08da0ca471180cb0187018c04fc093000e017c040809e8153048c0498007013a1a1c0e08073019a410c4d889bb18a6240433380a79e26017a012c4c10049008e395806b0246327c86380630046348c23683291476027e80580a28047048c3438c9f0bce179403989ef12aa01fc2368329079a024c00380970046077404f86d30376058c05a866b13a2275c0b4813d032a38b447185b1064e4d4c24280a306f2364204fc123011609fc14283f30f222a0203fc1230126001c343809707ea102c204891704a604f413f807f139a058c04589f113ea27dc4da89391fc2179c337809f06761e44496823100bd027e0fa866f1f861eda045c7b506361eda03fc12312aa27bc33586cf25e61ed203bc02f000601ac04a8015002607a47b2877f07ea1b7476b87f10152018c0b68595071a032c38c86851c4500fe1fb8687193e24fc4aa806f07a60a0c1448287091e1b443894025936a24ca011cc9f0bce17947f0895500463f240124023993e25547f085e70b9e07d44938e1c802b004c01780150006008c10b809d00d6188403c81190c3e000402b809503d2022402f8043007e251c500802d0142040405180b1040e0c1412b805b044e00e4025c17f1e42186a01fc05f013a01ac3108079023202540f48d1b005a028401f80a28047085c001805700be048c00a809d005e01ac3438001012a004c0f48089008600b404f802301620e340b58063009626644e680a100f216c403f870e8097000c00981e9012a008c1c68063016205ac017812300ae005404e802d00d6327c014c185014201e2011c02f0246004c0f48003012a015c00a809d008600b403586870052251c4c089cd1402022c04e808902461a1c000897d012a058c02f809f012e196403b80230a22142c03188eb0e361c1c0a7804b0142028c103825e813f1f9426690d309e501de2968209081239aa011c6870386032c019853f10ba361c103802280b7001c8078092805300bc091801303d2000c04a8057002a02740448043005a017c03586871a36327c691852d00e63f842f2876704ce00a43e78007067a07741fa83f7040a0ca4236891704a601dc02d827f04c21f140f08725044e0542045c0cd0816388a03fc4cb035a16c44d98454802b000c02b802d072a010c14d8007072a1dfc3c3802f00d6004c0f486dd0fe202a403185950322029c5fe4013802600bc001806b005a005408c809d020210bc0f2862111ea37bc18e8078802b004c032802c802700b47408003005e0054016805d0146017c0eb8089024601ac4de809d0d0e000404a8097000e024c009881d010208145018a0100fe26d44f786d10da6179c3da87b301ee0a24143853d018604aa00ac02f000601ac02b8015005a075c107808b00860814740801982460274343805f1ad201e40448001012a025c049881d09d600640e083fb013e018c0f28def033100663438019139a272c4f785f70da6046a00cc68702c625f400c409f8d0e050410f80c9136a23da00cc11b0cb24caa00ac00300ae00bc035880d0e821b7476b8ae1056e006479187cf002a1fc4054847500be16540ea800b0e3218f43428d6900f1005600c801480ff20744ff808080cb187c0178ed70fe202a415b8475023e16dc0054015901a3b5c5708f23002a17c469a405d8742087403f83811481004e190802f084e11b40328253122e004c074817500ba0b9c0d9837681170c84017842708da019411740198d761af472940158e82048c213832311463174160855322ea1ba42388019002901d60c081de80e71a4c8b2403f840e143a017c02f023a0002017c003023a00bc01f805f003a21dc0458073102232b446b403f800600bc09680e10ff6) (ReplayFast.packedGroup 6 0x262006c003013a00cc091868b000200ec00d808900ce015c02187e30f7602b425d8a010006019c02b80010112048c019805f0b1a081c05181f70fc6010c00b801b005a0de4004802100f200340864021803600b42318379204e09a40b0863702c9006e0168127005a000c02f8123000202240338097006600ec04e868b0062080c04980111d6e042c40e82051452288420189f30bee015478988270da60a1c14182890a6e14f405c40158246000c019809d0d16000401d84630012059c802834d05ce07b433b883914b61b3c3e685310f9e39d2006c2f50f4d002e75b88910d222ec2004c46302460ef40008015020232140b38113005639946f78fdf23a612a40e581b503f6005c8088ebd003623bc098807104ca0232003d2a30442019a000c009005a07a40008007000602541c6804a800f0134000c009005a00c400881e902460de400580370d4601940b780b1012a03ac0008097013a024c003820501460e3464b868b00c6289c5148a21136a27cc645882700de028403c812f008a03b4119806b1fc2301c03985e50672046c25e875b105204ac144892e801707a4004802d002e00dc35180b102420252004c02d072a000c00581e9001a018c0198031005a00441028005139a26042018007012e048c04e868b1132289c4da89651f1e0cf419f8ed300d602ec0bd8079015e00dc04a80010012070c135844b1bca361c017400d805a1fc4001802d06fa025401980310022081400289810806017c0038093012e048c000809d0042442c3458fa5144e28a451080bb01ce26d44b289f3104e00340358fa3018a046c3ac88290b8600d4051832b014204bc76c8079046617948d684bd0a1607f409540358b7603144958a3b0b9e17bc3c885e3094d003683a8f87001a42646f8402f8b560b82006c78f09c6173431d80831cfa4ff2005c017005200b42e686350fe20aa4006846308e609540054029806a000403480170006019c01a803b013a00cc091868b00ae00c40498007024600cc04b85cd048a08142018077113202ec5138a210f822594014907b127a1cc410084bb20ea00bc03186371da602f403c81f501e612fc0e4866e806b000c04e803302461a2c0338057002e00d401888af144e28a4510896513e6322c034809501d62a5407380a30402024c00381230066017c01688270eae004402287b518ae081403182870a7a01bc804812a80d300dc0214035800600cc0338057002e01b404a80eb006200cc04e81230d16039c1048093000e00cc04e81230d161cdc51489f3144e25943e08a950146017c0168827008a00440318035040a4024769844b089a01a2036c003013a00cc091868b00ae005c01888af144e28a451087c11c5a27cc49e80670062001c39982010e6200cc04987dd0bbe00dc0448093000e048c019809700be00b409d881d002201b43da82870409004e00981c480cb004c0ab4035802600d2004c013001101560098132809f004c06f40498026036a01fc01301b1003e009800e8077004c067403380260212017c5fb0c021a1405d8076802f004c00b8003012e021402b806700d602243f1804300be048c348802f005a00cc45c81250126004440e8205080622645148a2113e6322c2fb882718b204a4143815e8067004c1bc808500d6048c348805700be1f8c3dd88910206289c3e089b519fa3bdc19c80a3225e00cc04a838d00c604bc04880a08067187c231801504d2409c08c8ed909f22a62017c06b0112019c017802d0026021405f81230d2202243f18011040a100c0198076805f004c042806b02461a4402f87e300ce1eec4488a270f8233f432b810b002200b2014c20920f5005e00980170006021402b806700d6027434b802f005a00dc068809501620e3471a80a30246018c51389b5005100be0098003010a01ac00b809d0d2e019c02b8097006e034404a80eb006238d40498a2913e6048c0118d8101ce031432b820104123e040fa8c570eae017a012c0a10145005e0018067009e00bc1bc802d002e047c01280b10146077c0478086804b074c6e8888f03be015200bc02f005a000c0338017012a02c41c680a300ea018a00bc02f06f2000c033801701460e4401d8062802f00bc0168379009e187c3ce80250fb2005c18b8065007e0894165882f04d230bc12c8222805f013c001805f00ce015c02480a300fe00bc08f407f8026019c0188007010a01ac091869103b203ac03b80cb00c601d40164049802600c40038085144a100c0244077867e27b444c4065862e005c1d3803f018208ec11c8b050dc63b647144025804a1f62027c013000601ac0338085024600c4003802d002208142018c070196012e3f880628093074410240338196018c017c7f10059009618b83bd009d008e20a86a1019a3602009c2170096004c01181a30046000c0338217012e004c035802d024610d449d807708c606ac2ea8685013a08146d580070126012440d85f7005d008e0018067004a028c02b82070046018c10b8003004a004c0168ab500ca0122011c00300ae019c01280a30722008c03580250006028c10382170112004c09c80ab07ea39ac70640238006019c01280a300ae081c10b81451abe001c011800300ce00940518391013a00cc09140778026108401b813880cb004c690846311561684091809d004a028c6b68d5101fa))) (q (q (ReplayFast.packedGroup 5 0x47c025400b809a085c001804300ae017c0d58093103a00b40018217001e01340b880330046024c1018123004a00440158857003a0814084806b008a1a4404e803b0016101c51086d30bed00160768004804f38ec35c80270c09013610b82128097003c3488d64803b008431b801c8037006c00f400180ba000200cc019000101264798000808b0524000404199d2000201fc1ef000100e608a8000806f04140004035830e0002019c041000100c68ff8000805f47a4000402b941e0002014c39f0001009e0728000804b0c84000402387660002010c3a10001007600085cd064214d447a826923d2079c1b8401b8002052468540178002190436e80e31982082c0a58e2b07da12a435a8f6d25c213a4082855300c2085200ac1d30dba190403d920f1f81004e32486dd19821734084904d21ae38c409f400d8002138c0718651207e18140b088f321be1252004c1b7000100167268001805a000c02f8001011200cc00280eb012a07a4091804f0012005c03588dd144e259400686dd002a004c1bc838d01da236c03140158dba01f40488d6b00c5004e0008005009e000c01981e9012a048c004806b11ba28a44f98e2d00be022407580970026080c049801100aa042c40e8f130a32008c1028289018a07d2009c00d0dba1bcc0008005009e000c01981e9012a048c004806b11ba28b44718a291c5a289c4b28691011203ac0118d6b01ce018c0aa80a3060a17cc245810f088e071c45889351036009a006c001000a013c001803303d20254091800900d623745148e2d144e26d402f8089013a3a048638203012601240318081004900260028003012a07a400480b102410026001805f00020224019800501d607a4091804f001210f436e82051f0e018c00682030126015401f810b103a0a2451480bd018e27cc078400d8dba330408485cd0cee40940c940098006017c00080890066001407581e90246013c04e80291d021a2c0498d81027602ec01c4005805a049c00240078dba18d41549068800b003400d802d08c60de4001800101da00140358013001203e400380150091004e001809d0066048c3458001007600b40338063218e26d40088a2701a9001e7bc8645180213e406e4005803600b4006837901da000c04e803302461a2c02f8001007602240338011040a00144cc89cd000e01e42d8876f0276024c38f8c8f1892037426e80130012018c0578f910e1e1b3c08888a90a1a0984278817c802700040308f7c800f000c019800100760274091868b003600b4006837901da004406a8a2712ca019c102840302f6138c31b801d0176413473e80a30686004c00381f70afe) (ReplayFast.packedGroup 4 0xc002804f0086015c09180090026001c051800b0fc6025436e843d002e081403183fd12820e5c0d8881b1ef5004e001800f009a015c0358103026d001e10b80150016002402c8025006e17340298035000d002e007804d0006002403c805f013a04ec74080928013085c001800f009a002c0518019008e048c02b87e30086001404a804f001218f4028801300d61a4444887bb145212ec716862b0a5d004e10b800f009a000c00580a300321b7431e800900ae1f8c0218005012a017c21e85cd07d2004c10282a911ea1a14875801f103a459c0494019842e01340b88003001e001404a83050246017c02b87e30086013c04e868b0d5200f45148a2d1c5a238c8f1885b1caa206c41185af1156455405b8447040a0ff4243400b8016005401080250012007400d847513190056239802e8017003c02682170006001402b87e30086002400e8e8100d60464008801904090016016800b005200ac0a380048017003c02682170006010c02f81ab012620741018123002a00b4005802b0012042401881270006013400782170146010c02b805f0356024c40e82030246027401d868b1e7641e42d184bb01dd002e007804d0006085c021805f0356024c40e82030246002c00ac0791b86027400a811d042e000c02180570356024c091806b0206)) (q (ReplayFast.packedGroup 3 0x25402f8205001201ac3968a291c5a3a04049819f0002028a004c00f009a000c004807900be002c049813b013a001c6608147007d002e00380250ad10026007821700060134091800900d61a44002804f001622445148e2d000e025402f80011d02028c03e830500b5002e10b8003001e3a041014009842e01340078003000e00940028095009e017c01c800d09c6028c03e8063060a0e5c004800b0c92004c02d8a0119be00448cf82048027323c02080270091002e00780030246025404e868b0386002c00882048017085c001800f012a013c1fe8eed10cd00260018217001e1f3c1018049191d001e10b800f009a) (ReplayFast.packedGroup 0 0xb4008800f009a000c0918007000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2464782 : (runProg 6 (evenMask 217) (s2464782,get4 s2464782 0) p2464782).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z527 := (m.sepC 11 (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1597 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1603 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2599 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2611 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2612 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h58 h59 h107 h115 h122 h125 h127 h128
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2464782 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2787,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z854,Z3827,Z854,Z854⟩,Z1487,(R Z2167 u122 122)⟩,⟨⟨(R u71 Z302 71),Z3098,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1008,Z3940,Z1008,Z1008⟩,Z1608,(R Z2327 u125 125)⟩,⟨⟨(R u107 Z510 107),Z3388,(R u107 Z510 107),(R u107 Z510 107)⟩,⟨Z1176,Z4010,Z1176,Z1176⟩,Z1799,Z2451⟩,⟨⟨(R u70 Z674 70),Z3615,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1379,Z4085,Z1379,Z1379⟩,Z1952,Z2662⟩⟩,⟨⟨⟨Z35,Z2810,Z35,Z35⟩,⟨Z892,Z3873,Z892,Z892⟩,Z1511,Z2234⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R (R (R Z3206 u122 122) u125 125) u128 128),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1051 u69 69),Z3956,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1639 u128 128),Z2348⟩,⟨⟨Z555,Z3439,Z555,Z555⟩,⟨(R u121 Z1246 121),Z4029,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1839,(R u121 Z2522 121)⟩,⟨⟨(R u71 Z714 71),Z3660,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1403,Z4105,Z1403,Z1403⟩,(R u71 Z2004 71),(R Z2694 u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2869,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z948 u115 115),Z3903,(R Z948 u115 115),(R Z948 u115 115)⟩,Z1531,(R u107 Z2256 107)⟩,⟨⟨Z427,Z3282,Z427,Z427⟩,⟨(R u70 Z1093 70),Z3974,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1698,Z2374⟩,⟨⟨Z590,Z3489,Z590,Z590⟩,⟨(R (R Z1293 u25 25) u58 58),Z4048,(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,(R Z1875 u5 5),Z2573⟩,⟨⟨Z755,Z3737,Z755,Z755⟩,⟨Z1420,Z4133,Z1420,Z1420⟩,Z2051,Z2738⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z2907 u128 128),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z979,Z3921,Z979,Z979⟩,Z1566,Z2278⟩,⟨⟨Z460,Z3337,Z460,Z460⟩,⟨(R u71 Z1142 71),Z3992,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1731,(R u127 Z2416 127)⟩,⟨⟨(R Z631 u69 69),Z3563,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1322,Z4066,Z1322,Z1322⟩,(R u6 Z1918 6),(R Z2617 u49 49)⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3782,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,⟨Z1462,Z4151,Z1462,Z1462⟩,Z2130,Z2762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2792,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z863,Z3831,Z863,Z863⟩,Z1492,(R u107 Z2200 107)⟩,⟨⟨(R u71 Z310 71),(R (R Z3102 u122 122) u123 123),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1022,Z3944,Z1022,Z1022⟩,Z1612,Z2331⟩,⟨⟨(R u107 Z519 107),Z3415,(R u107 Z519 107),(R u107 Z519 107)⟩,⟨Z1186,Z4016,Z1186,Z1186⟩,Z1821,Z2458⟩,⟨⟨Z682,Z3619,Z682,Z682⟩,⟨Z1383,Z4090,Z1383,Z1383⟩,(R u7 Z1967 7),Z2666⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2819,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z902,Z3877,Z902,Z902⟩,Z1516,Z2238⟩,⟨⟨(R u1 Z373 1),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1060 6),Z3962,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u65 Z1670 65),Z2359⟩,⟨⟨Z563,Z3446,Z563,Z563⟩,⟨(R u121 Z1255 121),Z4034,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1848,(R Z2537 u115 115)⟩,⟨⟨(R u71 Z723 71),Z3670,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1407,Z4109,Z1407,Z1407⟩,Z2019,(R Z2698 u115 115)⟩⟩,⟨⟨⟨Z162,Z2878,Z162,Z162⟩,⟨Z952,Z3907,Z952,Z952⟩,Z1535,Z2260⟩,⟨⟨Z434,Z3318,Z434,Z434⟩,⟨(R u70 Z1100 70),Z3980,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1705,Z2379⟩,⟨⟨(R Z602 u5 5),Z3510,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1300,Z4052,Z1300,Z1300⟩,Z1884,Z2583⟩,⟨⟨Z768,Z3756,Z768,Z768⟩,⟨Z1426,Z4137,Z1426,Z1426⟩,Z2061,(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z2911 u128 128),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z986,Z3925,Z986,Z986⟩,Z1571,(R (R Z2297 u41 41) u61 61)⟩,⟨⟨Z469,Z3352,Z469,Z469⟩,⟨(R u71 Z1150 71),Z3998,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1742,(R u107 Z2421 107)⟩,⟨⟨(R u6 Z638 6),Z3569,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1360,(R Z4071 u115 115),Z1360,Z1360⟩,(R u6 Z1925 6),Z2650⟩,⟨⟨(R u65 Z828 65),Z3787,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1471,(R Z4156 u115 115),Z1471,Z1471⟩,(R (R Z2141 u41 41) u58 58),Z2767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2797,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z875,Z3859,Z875,Z875⟩,Z1497,(R u107 Z2211 107)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R (R Z3179 u58 58) u61 61),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1034,Z3948,Z1034,Z1034⟩,Z1616,Z2335⟩,⟨⟨Z544,Z3424,Z544,Z544⟩,⟨Z1198,Z4020,Z1198,Z1198⟩,Z1826,Z2462⟩,⟨⟨(R u7 Z695 7),Z3635,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1389,Z4095,Z1389,Z1389⟩,(R u71 Z1991 71),Z2686⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2836,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z911,Z3895,Z911,Z911⟩,Z1520,Z2242⟩,⟨⟨(R u65 Z403 65),(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u6 Z1073 6),Z3966,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u65 Z1679 65),Z2363⟩,⟨⟨Z574,Z3458,Z574,Z574⟩,⟨(R u121 Z1261 121),Z4039,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1852,(R (R Z2562 u49 49) u58 58)⟩,⟨⟨(R u71 Z730 71),Z3707,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1411,Z4115,Z1411,Z1411⟩,Z2028,Z2710⟩⟩,⟨⟨⟨Z188,Z2883,Z188,Z188⟩,⟨Z964,Z3911,Z964,Z964⟩,Z1540,Z2264⟩,⟨⟨Z443,Z3322,Z443,Z443⟩,⟨(R u7 Z1113 7),Z3984,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1716,Z2384⟩,⟨⟨Z616,Z3519,Z616,Z616⟩,⟨Z1307,(R Z4057 u115 115),Z1307,Z1307⟩,Z1892,(R Z2591 u122 122)⟩,⟨⟨Z777,Z3761,Z777,Z777⟩,⟨Z1442,Z4142,Z1442,Z1442⟩,(R u121 Z2098 121),Z2754⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z992,Z3929,Z992,Z992⟩,(R u127 Z1576 127),Z2304⟩,⟨⟨Z474,Z3375,Z474,Z474⟩,⟨(R u71 Z1156 71),Z4002,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1746,(R u127 (R u107 Z2427 107) 127)⟩,⟨⟨(R u6 Z653 6),Z3591,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R Z1371 u123 123),Z4075,(R Z1371 u123 123),(R Z1371 u123 123)⟩,(R u70 Z1940 70),Z2654⟩,⟨⟨(R u65 Z835 65),Z3805,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨(R Z1479 u125 125),Z4162,(R Z1479 u125 125),(R Z1479 u125 125)⟩,Z2150,Z2778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2805,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z882,Z3863,Z882,Z882⟩,Z1506,(R (R u107 Z2220 107) u123 123)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R Z3183 u58 58) u61 61),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1041,Z3952,Z1041,Z1041⟩,(R Z1635 u128 128),Z2342⟩,⟨⟨Z551,Z3433,Z551,Z551⟩,⟨Z1210,Z4025,Z1210,Z1210⟩,Z1833,(R Z2485 u128 128)⟩,⟨⟨(R u7 Z703 7),Z3653,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1393,Z4099,Z1393,Z1393⟩,(R u71 Z1999 71),Z2690⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u127 Z2847 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z926,Z3899,Z926,Z926⟩,Z1526,(R u107 Z2252 107)⟩,⟨⟨Z417,Z3278,Z417,Z417⟩,⟨Z1079,Z3970,Z1079,Z1079⟩,Z1687,Z2368⟩,⟨⟨Z578,Z3477,Z578,Z578⟩,⟨Z1283,Z4043,Z1283,Z1283⟩,Z1863,(R Z2567 u58 58)⟩,⟨⟨Z746,Z3713,Z746,Z746⟩,⟨Z1416,Z4119,Z1416,Z1416⟩,Z2043,(R (R Z2726 u49 49) u61 61)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2888,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z974,Z3915,Z974,Z974⟩,Z1561,Z2268⟩,⟨⟨Z453,Z3328,Z453,Z453⟩,⟨(R u7 Z1127 7),Z3988,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1724,(R u127 Z2411 127)⟩,⟨⟨Z625,Z3543,Z625,Z625⟩,⟨(R Z1318 u122 122),Z4061,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R Z1902 u69 69),(R u59 Z2611 59)⟩,⟨⟨Z789,Z3775,Z789,Z789⟩,⟨Z1455,(R Z4147 u115 115),Z1455,Z1455⟩,(R u121 (R u107 Z2106 107) 121),Z2758⟩⟩,⟨⟨⟨(R u7 Z286 7),(R (R u59 (R Z3024 u43 43) 59) u63 63),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1001,Z3933,Z1001,Z1001⟩,Z1587,(R Z2323 u125 125)⟩,⟨⟨Z503,Z3382,Z503,Z503⟩,⟨Z1168,Z4006,Z1168,Z1168⟩,(R u107 Z1774 107),Z2444⟩,⟨⟨(R u70 Z667 70),Z3603,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1375,Z4081,Z1375,Z1375⟩,(R u70 Z1947 70),Z2658⟩,⟨⟨Z847,Z3816,Z847,Z847⟩,Z1483,Z2161,Z2783⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2788,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z856,Z3828,Z856,Z856⟩,Z1488,(R Z2168 u122 122)⟩,⟨⟨(R u71 Z303 71),(R (R (R Z3099 u122 122) u123 123) u128 128),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1013,Z3941,Z1013,Z1013⟩,Z1609,(R Z2328 u125 125)⟩,⟨⟨Z512,Z3390,Z512,Z512⟩,⟨Z1178,Z4011,Z1178,Z1178⟩,Z1800,Z2453⟩,⟨⟨(R u70 Z676 70),Z3616,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1380,Z4086,Z1380,Z1380⟩,Z1958,Z2663⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2812,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z894,Z3874,Z894,Z894⟩,Z1512,Z2235⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R (R (R Z3207 u122 122) u125 125) u128 128),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1053 u69 69),Z3957,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1640,Z2356⟩,⟨⟨Z556,Z3441,Z556,Z556⟩,⟨(R u121 Z1249 121),Z4030,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1841,(R u121 Z2523 121)⟩,⟨⟨(R u71 Z717 71),Z3661,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1404,Z4106,Z1404,Z1404⟩,Z2011,(R Z2695 u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2871,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z949 u115 115),Z3904,(R Z949 u115 115),(R Z949 u115 115)⟩,Z1532,(R u107 Z2257 107)⟩,⟨⟨Z428,Z3283,Z428,Z428⟩,⟨(R u70 Z1095 70),Z3975,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1699,Z2376⟩,⟨⟨Z596,Z3491,Z596,Z596⟩,⟨(R (R Z1294 u25 25) u58 58),Z4049,(R (R Z1294 u25 25) u58 58),(R (R Z1294 u25 25) u58 58)⟩,Z1880,Z2577⟩,⟨⟨Z758,Z3739,Z758,Z758⟩,⟨Z1421,(R Z4134 u115 115),Z1421,Z1421⟩,Z2054,Z2745⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2908,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z981,Z3922,Z981,Z981⟩,(R u127 Z1567 127),Z2280⟩,⟨⟨Z463,Z3339,Z463,Z463⟩,⟨(R u71 Z1144 71),Z3993,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1733,(R u127 Z2418 127)⟩,⟨⟨(R Z632 u69 69),Z3564,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨(R Z1343 u25 25),Z4068,(R Z1343 u25 25),(R Z1343 u25 25)⟩,(R u6 Z1920 6),Z2647⟩,⟨⟨(R u65 Z821 65),Z3783,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1465,(R Z4153 u115 115),Z1465,Z1465⟩,Z2132,Z2764⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2793,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z866,Z3832,Z866,Z866⟩,Z1493,(R u107 Z2201 107)⟩,⟨⟨(R u71 Z311 71),(R (R Z3103 u123 123) u128 128),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1025 u5 5),Z3945,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1613,Z2332⟩,⟨⟨Z521,Z3417,Z521,Z521⟩,⟨Z1193,Z4017,Z1193,Z1193⟩,Z1823,Z2459⟩,⟨⟨Z686,Z3620,Z686,Z686⟩,⟨Z1386,Z4091,Z1386,Z1386⟩,(R u7 Z1974 7),Z2667⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z2832 u63 63),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z903,Z3878,Z903,Z903⟩,Z1517,Z2239⟩,⟨⟨(R u65 Z396 65),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1063 6),Z3963,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u65 Z1673 65),Z2360⟩,⟨⟨Z565,Z3452,Z565,Z565⟩,⟨(R u121 Z1257 121),Z4035,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1849,Z2541⟩,⟨⟨(R u71 Z726 71),Z3671,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1408,Z4110,Z1408,Z1408⟩,Z2022,Z2700⟩⟩,⟨⟨⟨Z163,Z2880,Z163,Z163⟩,⟨Z954,Z3908,Z954,Z954⟩,Z1536,Z2261⟩,⟨⟨Z437,Z3319,Z437,Z437⟩,⟨(R u70 Z1102 70),Z3981,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1707,Z2380⟩,⟨⟨Z609,Z3512,Z609,Z609⟩,⟨Z1301,Z4054,Z1301,Z1301⟩,Z1886,Z2586⟩,⟨⟨Z771,Z3758,Z771,Z771⟩,⟨Z1427,Z4138,Z1427,Z1427⟩,Z2062,(R Z2751 u125 125)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u121 Z2942 121),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z987,Z3926,Z987,Z987⟩,Z1572,(R (R Z2299 u41 41) u61 61)⟩,⟨⟨Z471,Z3353,Z471,Z471⟩,⟨(R u71 Z1152 71),Z3999,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1743,(R u127 Z2422 127)⟩,⟨⟨(R u6 Z641 6),Z3570,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1362,Z4072,Z1362,Z1362⟩,Z1926,Z2651⟩,⟨⟨(R u65 Z830 65),Z3792,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨(R Z1476 u125 125),Z4158,(R Z1476 u125 125),(R Z1476 u125 125)⟩,(R (R Z2142 u41 41) u58 58),Z2768⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2802,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z876,Z3860,Z876,Z876⟩,Z1499,(R u107 Z2214 107)⟩,⟨⟨Z315,(R (R Z3180 u58 58) u61 61),Z315,Z315⟩,⟨Z1035,Z3949,Z1035,Z1035⟩,Z1619,Z2336⟩,⟨⟨Z545,Z3425,Z545,Z545⟩,⟨Z1200,Z4021,Z1200,Z1200⟩,Z1828,(R Z2482 u128 128)⟩,⟨⟨(R u7 Z697 7),Z3641,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1390,(R Z4096 u115 115),Z1390,Z1390⟩,(R u71 Z1993 71),Z2687⟩⟩,⟨⟨⟨Z88,(R u127 Z2840 127),Z88,Z88⟩,⟨Z916,Z3896,Z916,Z916⟩,Z1522,Z2243⟩,⟨⟨(R u65 Z405 65),Z3275,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1074 6),(R Z3967 u115 115),(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u65 Z1682 65),Z2365⟩,⟨⟨Z575,Z3460,Z575,Z575⟩,⟨Z1263,Z4040,Z1263,Z1263⟩,Z1854,(R (R Z2563 u49 49) u58 58)⟩,⟨⟨(R u71 Z732 71),Z3708,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1412,Z4116,Z1412,Z1412⟩,Z2035,(R (R Z2721 u49 49) u61 61)⟩⟩,⟨⟨⟨Z189,Z2884,Z189,Z189⟩,⟨Z967,Z3912,Z967,Z967⟩,Z1545,Z2265⟩,⟨⟨Z446,Z3323,Z446,Z446⟩,⟨(R u7 Z1118 7),Z3985,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1720,Z2386⟩,⟨⟨Z618,Z3524,Z618,Z618⟩,⟨Z1309,Z4058,Z1309,Z1309⟩,Z1895,(R Z2592 u122 122)⟩,⟨⟨Z784,Z3762,Z784,Z784⟩,⟨(R (R Z1450 u25 25) u61 61),Z4143,(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩,(R u121 Z2100 121),Z2755⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u59 (R u57 Z3001 57) 59),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z998,Z3930,Z998,Z998⟩,(R u127 Z1578 127),Z2307⟩,⟨⟨Z477,Z3376,Z477,Z477⟩,⟨Z1158,(R Z4003 u115 115),Z1158,Z1158⟩,Z1752,Z2435⟩,⟨⟨Z656,Z3593,Z656,Z656⟩,⟨(R Z1372 u123 123),Z4077,(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R u70 Z1941 70),Z2655⟩,⟨⟨(R u65 Z837 65),Z3806,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨(R Z1480 u125 125),Z4163,(R Z1480 u125 125),(R Z1480 u125 125)⟩,Z2154,Z2780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2806,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z884,Z3864,Z884,Z884⟩,Z1508,(R (R u107 Z2221 107) u123 123)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z3184 u58 58),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1043,Z3953,Z1043,Z1043⟩,(R Z1636 u128 128),Z2343⟩,⟨⟨Z552,Z3434,Z552,Z552⟩,⟨Z1212,(R Z4026 u115 115),Z1212,Z1212⟩,Z1835,(R Z2486 u128 128)⟩,⟨⟨(R u7 Z704 7),Z3654,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1394,Z4100,Z1394,Z1394⟩,(R u71 Z2000 71),Z2691⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z2855 u115 115),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z929,Z3900,Z929,Z929⟩,Z1528,(R u107 Z2253 107)⟩,⟨⟨Z421,Z3279,Z421,Z421⟩,⟨(R u70 Z1086 70),Z3971,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1693,Z2369⟩,⟨⟨Z579,Z3479,Z579,Z579⟩,⟨Z1286,Z4044,Z1286,Z1286⟩,Z1866,Z2568⟩,⟨⟨Z749,Z3715,Z749,Z749⟩,⟨Z1417,Z4120,Z1417,Z1417⟩,Z2045,Z2727⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2891,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z975,Z3916,Z975,Z975⟩,Z1562,Z2269⟩,⟨⟨Z454,Z3331,Z454,Z454⟩,⟨(R u7 Z1130 7),Z3989,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1725,(R u107 Z2413 107)⟩,⟨⟨(R Z627 u69 69),Z3545,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1319 u122 122),Z4063,(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z1905,(R u59 Z2612 59)⟩,⟨⟨Z790,Z3776,Z790,Z790⟩,⟨Z1456,Z4148,Z1456,Z1456⟩,(R u121 Z2107 121),Z2759⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3052,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1002,Z3934,Z1002,Z1002⟩,Z1597,Z2324⟩,⟨⟨(R u107 Z504 107),Z3384,(R u107 Z504 107),(R u107 Z504 107)⟩,⟨Z1170,Z4007,Z1170,Z1170⟩,(R u107 Z1777 107),Z2445⟩,⟨⟨(R u70 Z668 70),Z3611,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1376,Z4082,Z1376,Z1376⟩,(R u70 Z1949 70),Z2659⟩,⟨⟨Z849,Z3823,Z849,Z849⟩,Z1484,(R Z2164 u122 122),Z2784⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2790,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z858,Z3829,Z858,Z858⟩,Z1490,(R Z2169 u122 122)⟩,⟨⟨(R u71 Z308 71),(R (R (R Z3100 u122 122) u123 123) u128 128),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1017,Z3942,Z1017,Z1017⟩,Z1610,Z2329⟩,⟨⟨(R u107 Z513 107),Z3412,(R u107 Z513 107),(R u107 Z513 107)⟩,⟨Z1181,Z4012,Z1181,Z1181⟩,Z1812,Z2456⟩,⟨⟨(R u70 Z677 70),Z3617,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1381,Z4087,Z1381,Z1381⟩,(R u7 Z1962 7),Z2664⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2813,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z896,Z3875,Z896,Z896⟩,Z1513,Z2236⟩,⟨⟨Z368,(R (R Z3209 u122 122) u125 125),Z368,Z368⟩,⟨(R Z1054 u69 69),Z3958,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u1 Z1647 1),Z2357⟩,⟨⟨Z559,Z3443,Z559,Z559⟩,⟨(R u121 Z1251 121),Z4032,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1846,(R u121 Z2531 121)⟩,⟨⟨(R u71 Z720 71),Z3663,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1405,(R Z4107 u115 115),Z1405,Z1405⟩,Z2013,(R Z2696 u115 115)⟩⟩,⟨⟨⟨Z141,Z2874,Z141,Z141⟩,⟨(R Z950 u115 115),Z3905,(R Z950 u115 115),(R Z950 u115 115)⟩,Z1533,(R u107 Z2258 107)⟩,⟨⟨Z431,Z3284,Z431,Z431⟩,⟨(R u70 Z1097 70),Z3976,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1701,Z2377⟩,⟨⟨Z599,Z3501,Z599,Z599⟩,⟨(R Z1295 u58 58),Z4050,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1881,Z2579⟩,⟨⟨Z760,Z3741,Z760,Z760⟩,⟨Z1422,Z4135,Z1422,Z1422⟩,Z2059,(R Z2747 u125 125)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z2909 u128 128),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z983,Z3923,Z983,Z983⟩,(R u127 Z1569 127),Z2285⟩,⟨⟨Z466,Z3341,Z466,Z466⟩,⟨(R u71 Z1146 71),Z3994,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1736,(R u107 Z2419 107)⟩,⟨⟨Z633,Z3566,Z633,Z633⟩,⟨Z1349,Z4069,Z1349,Z1349⟩,(R u6 Z1921 6),Z2648⟩,⟨⟨(R u65 Z824 65),Z3784,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1466,(R Z4154 u115 115),Z1466,Z1466⟩,(R (R Z2138 u41 41) u58 58),Z2765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2794,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z868,Z3854,Z868,Z868⟩,Z1494,(R u107 Z2203 107)⟩,⟨⟨(R u71 Z312 71),Z3158,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1027 u5 5),Z3946,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1614,Z2333⟩,⟨⟨Z527,Z3420,Z527,Z527⟩,⟨Z1194,Z4018,Z1194,Z1194⟩,Z1824,Z2460⟩,⟨⟨(R u7 Z688 7),Z3627,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1387,Z4093,Z1387,Z1387⟩,(R u7 Z1976 7),Z2684⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u127 Z2834 127),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z905,Z3879,Z905,Z905⟩,Z1518,Z2240⟩,⟨⟨(R u65 Z399 65),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1069 6),Z3964,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u65 Z1675 65),Z2361⟩,⟨⟨Z567,Z3454,Z567,Z567⟩,⟨(R u121 Z1258 121),Z4036,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1850,Z2557⟩,⟨⟨(R u71 Z727 71),Z3674,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1409,Z4111,Z1409,Z1409⟩,Z2023,Z2703⟩⟩,⟨⟨⟨Z164,Z2881,Z164,Z164⟩,⟨Z962,Z3909,Z962,Z962⟩,Z1537,Z2262⟩,⟨⟨Z440,Z3320,Z440,Z440⟩,⟨(R u70 Z1103 70),Z3982,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1710,Z2381⟩,⟨⟨Z610,Z3515,Z610,Z610⟩,⟨Z1303,Z4055,Z1303,Z1303⟩,Z1889,(R Z2588 u122 122)⟩,⟨⟨Z772,Z3759,Z772,Z772⟩,⟨Z1428,Z4140,Z1428,Z1428⟩,(R u121 (R u107 Z2093 107) 121),(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u121 Z2943 121),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z988,(R Z3927 u115 115),Z988,Z988⟩,(R u127 Z1573 127),(R Z2300 u61 61)⟩,⟨⟨Z472,Z3372,Z472,Z472⟩,⟨(R u71 Z1153 71),Z4000,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1744,(R u127 Z2424 127)⟩,⟨⟨(R u6 Z644 6),Z3575,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1365,Z4073,Z1365,Z1365⟩,(R u70 Z1935 70),Z2652⟩,⟨⟨(R u65 Z832 65),Z3801,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨(R Z1477 u125 125),Z4159,(R Z1477 u125 125),(R Z1477 u125 125)⟩,(R Z2143 u58 58),Z2770⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2803,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z878,Z3861,Z878,Z878⟩,Z1500,(R (R u107 Z2217 107) u123 123)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R Z3181 u58 58) u61 61),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1037,Z3950,Z1037,Z1037⟩,Z1625,Z2340⟩,⟨⟨Z548,Z3427,Z548,Z548⟩,⟨Z1204,Z4023,Z1204,Z1204⟩,Z1829,Z2483⟩,⟨⟨(R u7 Z700 7),Z3642,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1391,Z4097,Z1391,Z1391⟩,(R u71 Z1994 71),Z2688⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u127 Z2841 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z919,Z3897,Z919,Z919⟩,Z1523,(R u107 Z2250 107)⟩,⟨⟨(R u65 Z408 65),Z3276,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u6 Z1076 6),(R Z3968 u115 115),(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u65 Z1684 65),Z2366⟩,⟨⟨Z576,Z3470,Z576,Z576⟩,⟨Z1269,Z4041,Z1269,Z1269⟩,Z1857,(R (R Z2565 u49 49) u58 58)⟩,⟨⟨Z735,Z3710,Z735,Z735⟩,⟨Z1414,(R Z4117 u115 115),Z1414,Z1414⟩,Z2040,(R (R Z2722 u49 49) u61 61)⟩⟩,⟨⟨⟨Z190,Z2885,Z190,Z190⟩,⟨Z972,Z3913,Z972,Z972⟩,Z1546,Z2266⟩,⟨⟨Z450,Z3326,Z450,Z450⟩,⟨(R u7 Z1120 7),Z3986,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1721,(R (R Z2407 u43 43) u63 63)⟩,⟨⟨Z619,Z3528,Z619,Z619⟩,⟨Z1312,Z4059,Z1312,Z1312⟩,(R Z1900 u69 69),(R Z2593 u122 122)⟩,⟨⟨Z786,Z3763,Z786,Z786⟩,⟨(R (R Z1451 u25 25) u61 61),Z4144,(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩,(R u121 (R u107 Z2102 107) 121),Z2756⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u59 (R u57 Z3003 57) 59),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z999,Z3931,Z999,Z999⟩,(R u127 Z1579 127),Z2309⟩,⟨⟨Z480,Z3378,Z480,Z480⟩,⟨Z1163,(R Z4004 u115 115),Z1163,Z1163⟩,(R Z1768 u43 43),Z2440⟩,⟨⟨(R u70 Z661 70),Z3596,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1373 u123 123),Z4078,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u70 Z1944 70),Z2656⟩,⟨⟨Z840,Z3808,Z840,Z840⟩,⟨Z1481,Z4165,Z1481,Z1481⟩,Z2156,Z2781⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2807,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z886,Z3866,Z886,Z886⟩,Z1509,(R (R u107 Z2222 107) u123 123)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3204,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1045,Z3954,Z1045,Z1045⟩,(R Z1637 u128 128),Z2345⟩,⟨⟨Z553,Z3436,Z553,Z553⟩,⟨Z1213,Z4027,Z1213,Z1213⟩,Z1837,(R Z2487 u128 128)⟩,⟨⟨(R u7 Z706 7),Z3656,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1395,Z4102,Z1395,Z1395⟩,(R u71 Z2002 71),Z2692⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2859,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z935,Z3901,Z935,Z935⟩,Z1529,(R u107 Z2254 107)⟩,⟨⟨Z424,Z3280,Z424,Z424⟩,⟨(R u70 Z1089 70),Z3972,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1695,Z2371⟩,⟨⟨Z580,Z3481,Z580,Z580⟩,⟨(R (R Z1291 u25 25) u58 58),Z4045,(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,Z1869,Z2570⟩,⟨⟨Z751,Z3733,Z751,Z751⟩,⟨Z1418,Z4121,Z1418,Z1418⟩,Z2048,Z2730⟩⟩,⟨⟨⟨(R u6 Z258 6),Z2897,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z976,Z3917,Z976,Z976⟩,(R u127 Z1564 127),Z2275⟩,⟨⟨Z457,Z3333,Z457,Z457⟩,⟨Z1132,Z3990,Z1132,Z1132⟩,Z1727,(R u127 (R u107 Z2414 107) 127)⟩,⟨⟨(R Z628 u69 69),Z3546,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1320 u122 122),Z4064,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u6 Z1912 6),Z2613⟩,⟨⟨Z792,Z3778,Z792,Z792⟩,⟨Z1457,Z4149,Z1457,Z1457⟩,(R u121 Z2109 121),Z2760⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R u59 Z3061 59),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1003,Z3935,Z1003,Z1003⟩,Z1599,(R Z2325 u125 125)⟩,⟨⟨Z506,Z3385,Z506,Z506⟩,⟨Z1172,Z4008,Z1172,Z1172⟩,(R u107 Z1783 107),Z2449⟩,⟨⟨(R u70 Z670 70),Z3613,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1377,Z4083,Z1377,Z1377⟩,(R u70 Z1950 70),Z2660⟩,⟨⟨Z850,Z3825,Z850,Z850⟩,Z1485,Z2165,Z2785⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2791,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z860,Z3830,Z860,Z860⟩,Z1491,(R u107 Z2197 107)⟩,⟨⟨(R u71 Z309 71),(R (R (R Z3101 u122 122) u123 123) u128 128),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1019,Z3943,Z1019,Z1019⟩,Z1611,Z2330⟩,⟨⟨(R u107 Z516 107),Z3413,(R u107 Z516 107),(R u107 Z516 107)⟩,⟨Z1184,Z4015,Z1184,Z1184⟩,Z1820,Z2457⟩,⟨⟨(R u70 Z679 70),Z3618,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1382,Z4088,Z1382,Z1382⟩,(R u7 Z1965 7),Z2665⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2818,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z898,Z3876,Z898,Z898⟩,Z1514,Z2237⟩,⟨⟨(R u1 Z370 1),(R u127 Z3257 127),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1057,Z3961,Z1057,Z1057⟩,(R (R Z1661 u41 41) u49 49),Z2358⟩,⟨⟨Z560,Z3445,Z560,Z560⟩,⟨(R u121 Z1252 121),Z4033,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1847,(R u121 Z2532 121)⟩,⟨⟨(R u71 Z721 71),Z3665,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1406,Z4108,Z1406,Z1406⟩,Z2016,(R Z2697 u115 115)⟩⟩,⟨⟨⟨Z161,Z2875,Z161,Z161⟩,⟨Z951,Z3906,Z951,Z951⟩,Z1534,(R u107 Z2259 107)⟩,⟨⟨Z433,Z3317,Z433,Z433⟩,⟨(R u70 Z1099 70),Z3979,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1704,Z2378⟩,⟨⟨(R Z601 u5 5),Z3509,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1296,Z4051,Z1296,Z1296⟩,Z1883,Z2580⟩,⟨⟨Z761,Z3754,Z761,Z761⟩,⟨Z1423,Z4136,Z1423,Z1423⟩,Z2060,(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z2910 u128 128),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z984,Z3924,Z984,Z984⟩,(R u127 Z1570 127),Z2291⟩,⟨⟨Z468,Z3351,Z468,Z468⟩,⟨(R u71 Z1148 71),Z3997,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1741,(R u127 (R u107 Z2420 107) 127)⟩,⟨⟨(R u6 Z635 6),Z3568,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1354,Z4070,Z1354,Z1354⟩,(R u6 Z1923 6),Z2649⟩,⟨⟨(R u65 Z826 65),Z3786,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1468,(R Z4155 u115 115),Z1468,Z1468⟩,(R (R Z2140 u41 41) u58 58),Z2766⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2796,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z873,Z3856,Z873,Z873⟩,Z1496,(R u107 Z2209 107)⟩,⟨⟨(R u71 Z313 71),Z3178,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1032,Z3947,Z1032,Z1032⟩,Z1615,Z2334⟩,⟨⟨Z537,Z3422,Z537,Z537⟩,⟨Z1196,Z4019,Z1196,Z1196⟩,Z1825,Z2461⟩,⟨⟨(R u7 Z694 7),Z3632,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1388,Z4094,Z1388,Z1388⟩,(R u71 Z1988 71),Z2685⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2835,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z907,Z3881,Z907,Z907⟩,Z1519,Z2241⟩,⟨⟨(R u65 Z402 65),(R (R u127 (R Z3262 u123 123) 127) u128 128),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u6 Z1071 6),Z3965,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u65 Z1676 65),Z2362⟩,⟨⟨Z568,Z3456,Z568,Z568⟩,⟨(R u121 Z1260 121),Z4037,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1851,Z2560⟩,⟨⟨(R u71 Z729 71),Z3696,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1410,Z4114,Z1410,Z1410⟩,Z2025,Z2704⟩⟩,⟨⟨⟨Z187,Z2882,Z187,Z187⟩,⟨Z963,Z3910,Z963,Z963⟩,Z1539,Z2263⟩,⟨⟨Z442,Z3321,Z442,Z442⟩,⟨Z1110,Z3983,Z1110,Z1110⟩,Z1715,Z2382⟩,⟨⟨Z612,Z3517,Z612,Z612⟩,⟨Z1306,Z4056,Z1306,Z1306⟩,Z1890,(R Z2589 u122 122)⟩,⟨⟨Z775,Z3760,Z775,Z775⟩,⟨Z1431,(R Z4141 u115 115),Z1431,Z1431⟩,(R u121 Z2096 121),Z2753⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u121 Z2944 121),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z991,(R Z3928 u115 115),Z991,Z991⟩,(R u127 Z1575 127),(R (R Z2301 u41 41) u61 61)⟩,⟨⟨Z473,Z3373,Z473,Z473⟩,⟨(R u71 Z1155 71),Z4001,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1745,(R u127 (R u107 Z2425 107) 127)⟩,⟨⟨(R u6 Z651 6),Z3589,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R Z1370 u123 123),Z4074,(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R u70 Z1938 70),Z2653⟩,⟨⟨(R u65 Z834 65),Z3803,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨(R Z1478 u125 125),Z4160,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2145,Z2771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2804,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z880,Z3862,Z880,Z880⟩,Z1505,(R (R u107 Z2219 107) u123 123)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z3182 u61 61),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1039,Z3951,Z1039,Z1039⟩,Z1634,Z2341⟩,⟨⟨Z550,Z3428,Z550,Z550⟩,⟨Z1207,Z4024,Z1207,Z1207⟩,Z1831,(R Z2484 u128 128)⟩,⟨⟨(R u7 Z701 7),Z3652,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1392,Z4098,Z1392,Z1392⟩,(R u71 Z1997 71),Z2689⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u127 Z2846 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z925,Z3898,Z925,Z925⟩,Z1525,(R u107 Z2251 107)⟩,⟨⟨(R u65 Z411 65),Z3277,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u6 Z1077 6),Z3969,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u65 Z1685 65),Z2367⟩,⟨⟨Z577,Z3472,Z577,Z577⟩,⟨Z1280,(R Z4042 u115 115),Z1280,Z1280⟩,Z1860,(R (R Z2566 u49 49) u58 58)⟩,⟨⟨Z739,Z3712,Z739,Z739⟩,⟨Z1415,Z4118,Z1415,Z1415⟩,Z2042,(R (R Z2725 u49 49) u61 61)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2886,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z973,Z3914,Z973,Z973⟩,(R Z1560 u63 63),Z2267⟩,⟨⟨Z451,Z3327,Z451,Z451⟩,⟨(R u7 Z1124 7),Z3987,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1722,(R u107 Z2409 107)⟩,⟨⟨Z622,Z3530,Z622,Z622⟩,⟨(R Z1317 u122 122),Z4060,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R Z1901 u69 69),(R u59 Z2599 59)⟩,⟨⟨Z787,Z3764,Z787,Z787⟩,⟨(R (R Z1453 u25 25) u61 61),Z4145,(R (R Z1453 u25 25) u61 61),(R (R Z1453 u25 25) u61 61)⟩,(R u121 (R u107 Z2104 107) 121),Z2757⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u59 (R u57 Z3014 57) 59),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1000,Z3932,Z1000,Z1000⟩,Z1581,Z2313⟩,⟨⟨(R Z500 u43 43),Z3380,(R Z500 u43 43),(R Z500 u43 43)⟩,⟨Z1167,Z4005,Z1167,Z1167⟩,Z1773,Z2442⟩,⟨⟨(R u70 Z664 70),Z3602,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1374 u123 123),Z4079,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u70 Z1946 70),Z2657⟩,⟨⟨Z845,Z3809,Z845,Z845⟩,Z1482,Z2158,Z2782⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2809,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z889,Z3868,Z889,Z889⟩,Z1510,Z2223⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R (R Z3205 u122 122) u125 125) u128 128),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1048,Z3955,Z1048,Z1048⟩,(R Z1638 u128 128),Z2346⟩,⟨⟨Z554,Z3437,Z554,Z554⟩,⟨Z1215,Z4028,Z1215,Z1215⟩,Z1838,(R u121 Z2519 121)⟩,⟨⟨Z709,Z3658,Z709,Z709⟩,⟨Z1402,Z4104,Z1402,Z1402⟩,(R u71 Z2003 71),Z2693⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2862,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z947 u115 115),Z3902,(R Z947 u115 115),(R Z947 u115 115)⟩,Z1530,(R u107 Z2255 107)⟩,⟨⟨Z425,Z3281,Z425,Z425⟩,⟨(R u70 Z1091 70),Z3973,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1696,Z2372⟩,⟨⟨Z584,Z3486,Z584,Z584⟩,⟨(R (R Z1292 u25 25) u58 58),Z4046,(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,(R Z1874 u5 5),Z2571⟩,⟨⟨Z752,Z3735,Z752,Z752⟩,⟨Z1419,Z4132,Z1419,Z1419⟩,Z2049,Z2733⟩⟩,⟨⟨⟨(R u6 Z259 6),(R Z2906 u128 128),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z977,Z3918,Z977,Z977⟩,Z1565,Z2276⟩,⟨⟨Z459,Z3335,Z459,Z459⟩,⟨(R u71 Z1139 71),Z3991,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1730,(R u107 Z2415 107)⟩,⟨⟨(R Z630 u69 69),Z3550,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R Z1321 u122 122),Z4065,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u6 Z1914 6),(R u59 Z2614 59)⟩,⟨⟨(R u1 Z798 1),Z3780,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1460,Z4150,Z1460,Z1460⟩,Z2117,Z2761⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z3078 u58 58),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1004,Z3936,Z1004,Z1004⟩,Z1603,(R Z2326 u125 125)⟩,⟨⟨(R u107 Z507 107),Z3386,(R u107 Z507 107),(R u107 Z507 107)⟩,⟨Z1174,Z4009,Z1174,Z1174⟩,(R Z1795 u115 115),Z2450⟩,⟨⟨(R u70 Z673 70),Z3614,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1378,(R Z4084 u115 115),Z1378,Z1378⟩,(R u70 Z1951 70),Z2661⟩,⟨⟨Z852,Z3826,Z852,Z852⟩,Z1486,(R Z2166 u122 122),Z2786⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2464782 ok2464782)
