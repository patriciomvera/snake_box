import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2314786 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 141304291786944) (lf 286725) (lf 286725)) (node (lf 55528357437477) (lf 1187975) (lf 55528357437477) (lf 55528357437477)) (lf 69823350956091) (lf 15101305051)) (node (node (lf 9961593105864873607174) (lf 3408169) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 58827831861283) (lf 17046839422) (lf 58827831861283) (lf 58827831861283)) (lf 9445602263833815416992) (lf 1153045214430625952)) (node (node (lf 1253401) (lf 3211601) (lf 1253401) (lf 1253401)) (node (lf 35737416605737) (lf 12483264570) (lf 35737416605737) (lf 35737416605737)) (lf 129206509478091) (lf 131407411765419)) (node (node (lf 2214846487) (lf 3424633) (lf 2214846487) (lf 2214846487)) (lf 66524279136281) (lf 6107619411) (lf 141303419347121))) (node (node (node (lf 1597603) (lf 3383707) (lf 1597603) (lf 1597603)) (node (lf 56628540203047) (lf 14630838362) (lf 56628540203047) (lf 56628540203047)) (lf 106115691405495) (lf 69825364451415)) (node (node (lf 1187977) (lf 3391797) (lf 1187977) (lf 1187977)) (node (lf 1053944579064430763) (lf 11274715176) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 55530505150531) (lf 13134568226422340206660)) (node (node (lf 828750302635278484) (lf 3277149) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 8855301943827497287824) (lf 128657222615126) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 6241755205) (lf 132507057873101)) (node (node (lf 12819095703) (lf 3408255) (lf 12819095703) (lf 12819095703)) (lf 105565532897448) (lf 52232641470535) (lf 70926621024313))) (node (node (node (lf 1237127) (lf 3293455) (lf 1237127) (lf 1237127)) (node (lf 8486322021408760414342) (lf 17046757502) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 7084410014100092207262) (lf 140202699612375)) (node (node (lf 10403111059) (lf 3277117) (lf 10403111059) (lf 10403111059)) (node (lf 15906218155) (lf 12885426228) (lf 15906218155) (lf 15906218155)) (lf 14430101703) (lf 131407143297191)) (node (node (lf 120407060603027) (lf 3359079) (lf 120407060603027) (lf 120407060603027)) (node (lf 33538661720085) (lf 16107962464) (lf 33538661720085) (lf 33538661720085)) (lf 6376005711) (lf 132507192090855)) (node (node (lf 106113677910173) (lf 11274616837) (lf 106113677910173) (lf 106113677910173)) (lf 105015911211163) (lf 1794139) (lf 1720445434923434078))) (node (node (node (lf 1286277) (lf 3178785) (lf 1286277) (lf 1286277)) (node (lf 101716168335497) (lf 14630920282) (lf 101716168335497) (lf 101716168335497)) (lf 106115691323553) (lf 6510338081)) (node (node (lf 84022336846697872777953286) (lf 3195205) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4228243495) (lf 12214632502) (lf 4228243495) (lf 4228243495)) (lf 15637979273) (lf 15638257833)) (node (node (lf 4093878293) (lf 3342701) (lf 4093878293) (lf 4093878293)) (node (lf 105015642742935) (lf 15704457322) (lf 105015642742935) (lf 105015642742935)) (lf 14966972615) (lf 8855513644349823500462)) (node (node (lf 3422855203) (lf 819205) (lf 3422855203) (lf 3422855203)) (lf 68723839311925) (lf 122610245001371) (lf 70927023841401)))) (node (node (node (node (lf 286739) (lf 3187075) (lf 286739) (lf 286739)) (node (lf 88255274378863047984037892) (lf 11275395112) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 69823350956079) (lf 14832853149)) (node (node (lf 1302663) (lf 3195179) (lf 1302663) (lf 1302663)) (node (lf 96218878664867) (lf 102264782405656) (lf 96218878664867) (lf 96218878664867)) (lf 5570601027) (lf 6778806307)) (node (node (lf 1677910025) (lf 3342675) (lf 1677910025) (lf 1677910025)) (node (lf 106114751783085) (lf 123158187999296) (lf 106114751783085) (lf 106114751783085)) (lf 120410416439491) (lf 129758144315562)) (node (node (lf 4228112411) (lf 3539321) (lf 4228112411) (lf 4228112411)) (lf 31339638497305) (lf 6107586579) (lf 141303419117745))) (node (node (node (lf 172037) (lf 3260681) (lf 172037) (lf 172037)) (node (lf 96218610196643) (lf 1106020) (lf 96218610196643) (lf 96218610196643)) (lf 106115691372719) (lf 69825364418591)) (node (node (lf 1204243) (lf 3359031) (lf 1204243) (lf 1204243)) (node (lf 3020251173) (lf 117659019165736) (lf 3020251173) (lf 3020251173)) (lf 1614019) (lf 13134568226422339960868)) (node (node (lf 1269787) (lf 3375457) (lf 1269787) (lf 1269787)) (node (lf 3557187603) (lf 139652339056726) (lf 3557187603) (lf 3557187603)) (lf 14027432139) (lf 130307833036972)) (node (node (lf 1318945) (lf 3539327) (lf 1318945) (lf 1318945)) (lf 34638710399019) (lf 122609976533143) (lf 70926889492541))) (node (node (node (lf 11342651529) (lf 3195157) (lf 11342651529) (lf 11342651529)) (node (lf 26940786663461) (lf 11275477032) (lf 26940786663461) (lf 26940786663461)) (lf 1581121) (lf 140202699579599)) (node (node (lf 29139004497941) (lf 3277119) (lf 29139004497941) (lf 29139004497941)) (node (lf 12684992677) (lf 819252) (lf 12684992677) (lf 12684992677)) (lf 127007486173379) (lf 127558852591782)) (node (node (lf 120409073901723) (lf 3506535) (lf 120409073901723) (lf 120409073901723)) (node (lf 11363464594523139899412) (lf 15435874404) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 7449731147) (lf 140203907735783)) (node (node (lf 123708011454623) (lf 12214255621) (lf 123708011454623) (lf 123708011454623)) (lf 103366643761306) (lf 51133398278171) (lf 1720444884026638398))) (node (node (node (lf 1679517) (lf 3391779) (lf 1679517) (lf 1679517)) (node (lf 128105521160357) (lf 1187940) (lf 128105521160357) (lf 128105521160357)) (lf 141300197728441) (lf 141302345490653)) (node (node (lf 118207768879251) (lf 3162439) (lf 118207768879251) (lf 118207768879251)) (node (lf 11879702695) (lf 12214796342) (lf 11879702695) (lf 11879702695)) (lf 127557309087880) (lf 61030211084331)) (node (node (lf 10805813403) (lf 3309935) (lf 10805813403) (lf 10805813403)) (node (lf 855785096552431766) (lf 1966204) (lf 855785096552431766) (lf 855785096552431766)) (lf 1712209) (lf 132507192107241)) (node (node (lf 6644097059) (lf 15704342533) (lf 6644097059) (lf 6644097059)) (lf 68723570810909) (lf 120960977551514) (lf 70927023808577)))) (node (node (node (node (lf 1204357) (lf 3260675) (lf 1204357) (lf 1204357)) (node (lf 94569275629700) (lf 12214919222) (lf 94569275629700) (lf 94569275629700)) (lf 69823216705591) (lf 1826911)) (node (node (lf 1695903) (lf 3178801) (lf 1695903) (lf 1695903)) (node (lf 129204227498147) (lf 123155503644696) (lf 129204227498147) (lf 129204227498147)) (lf 5570650179) (lf 7181459523)) (node (node (lf 3825410069) (lf 3490135) (lf 3825410069) (lf 3825410069)) (node (lf 132504104607919) (lf 16107700288) (lf 132504104607919) (lf 132504104607919)) (lf 981897982156300482) (lf 59930565189709)) (node (node (lf 6375858207) (lf 3391869) (lf 6375858207) (lf 6375858207)) (lf 66524816023593) (lf 1810581) (lf 9445818464107209818288))) (node (node (node (lf 1220741) (lf 3244301) (lf 1220741) (lf 1220741)) (node (lf 127005338443943) (lf 15704580202) (lf 127005338443943) (lf 127005338443943)) (lf 140200686117023) (lf 140202833862875)) (node (node (lf 5570207763) (lf 3522871) (lf 5570207763) (lf 5570207763)) (node (lf 4094042157) (lf 126455112319016) (lf 4094042157) (lf 4094042157)) (lf 56630687883331) (lf 61029942616103)) (node (node (lf 50031738740763) (lf 3514795) (lf 50031738740763) (lf 50031738740763)) (node (lf 3959840787) (lf 128657491050586) (lf 3959840787) (lf 3959840787)) (lf 14027432133) (lf 61030076833871)) (node (node (lf 53330676293663) (lf 1089543) (lf 53330676293663) (lf 53330676293663)) (lf 34638576115739) (lf 122060220711062) (lf 1711438235534458940))) (node (node (node (lf 630801) (lf 3211543) (lf 630801) (lf 630801)) (node (lf 89464347826474012186542088) (lf 12215001142) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 35738221944865) (lf 9371954918371161194654)) (node (node (lf 10537345173) (lf 3408193) (lf 10537345173) (lf 10537345173)) (node (lf 1433647) (lf 983092) (lf 1433647) (lf 1433647)) (lf 14027382981) (lf 66527500755045)) (node (node (lf 1286173) (lf 3359083) (lf 1286173) (lf 1286173)) (node (lf 30239992635415) (lf 1015908) (lf 30239992635415) (lf 30239992635415)) (lf 100949364644900102929465414) (lf 140203907735727)) (node (node (lf 123708011454617) (lf 12885426181) (lf 123708011454617) (lf 123708011454617)) (lf 68723839311931) (lf 12765570287955625001034) (lf 140203773386943))) (node (node (node (lf 385041) (lf 3227941) (lf 385041) (lf 385041)) (node (lf 8560118009301034123428) (lf 15704662122) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 141300197695665) (lf 141302345490593)) (node (node (lf 100615985488019) (lf 3162443) (lf 100615985488019) (lf 100615985488019)) (node (lf 12819226795) (lf 117660227125306) (lf 12819226795) (lf 12819226795)) (lf 58829979623499) (lf 58830516477995)) (node (node (lf 10805813397) (lf 3391859) (lf 10805813397) (lf 10805813397)) (node (lf 31339772813353) (lf 17046683772) (lf 31339772813353) (lf 31339772813353)) (lf 15101206735) (lf 141303419363561)) (node (node (lf 11476967587) (lf 983045) (lf 11476967587) (lf 11476967587)) (lf 106115557187741) (lf 68725987057755) (lf 70926889394241)))) (node (node (node (node (lf 1335431) (lf 3416479) (lf 1335431) (lf 1335431)) (node (lf 56628003282983) (lf 12886007872) (lf 56628003282983) (lf 56628003282983)) (lf 69823216672799) (lf 53332690034719)) (node (node (lf 139273) (lf 3309873) (lf 139273) (lf 139273)) (node (lf 129205167055019) (lf 16107372568) (lf 129205167055019) (lf 129205167055019)) (lf 13624713411) (lf 57731139264549)) (node (node (lf 101715631349911) (lf 3440987) (lf 101715631349911) (lf 101715631349911)) (node (lf 132504104607913) (lf 119861129461846) (lf 132504104607913) (lf 132504104607913)) (lf 5167996997) (lf 68726792429645)) (node (node (lf 14966595743) (lf 3506557) (lf 14966595743) (lf 14966595743)) (lf 106115288719529) (lf 6376054867) (lf 811059))) (node (node (node (lf 188423) (lf 3162383) (lf 188423) (lf 188423)) (node (lf 127005875298467) (lf 1106040) (lf 127005875298467) (lf 127005875298467)) (lf 140200551866543) (lf 123710025162911)) (node (node (lf 5570256915) (lf 3391803) (lf 5570256915) (lf 5570256915)) (node (lf 7315365933) (lf 11275305000) (lf 7315365933) (lf 7315365933)) (lf 12027736550504384708614) (lf 13208337187768711561254)) (node (node (lf 87421711769747) (lf 3391845) (lf 87421711769747) (lf 87421711769747)) (node (lf 33538661834789) (lf 139652607492186) (lf 33538661834789) (lf 33538661834789)) (lf 15906611405) (lf 69826438291535)) (node (node (lf 53330676293657) (lf 1089553) (lf 53330676293657) (lf 53330676293657)) (lf 11584825526706189451290) (lf 8120885273) (lf 2089087))) (node (node (node (lf 9887797121271134814212) (lf 3195163) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128104447402149) (lf 12886089792) (lf 128104447402149) (lf 128104447402149)) (lf 96718788228421268019740704) (lf 1843297)) (node (node (lf 30238650343447) (lf 3547567) (lf 30238650343447) (lf 30238650343447)) (node (lf 7449485359) (lf 105565330604086) (lf 7449485359) (lf 7449485359)) (lf 14027382921) (lf 1621353597059760168)) (node (node (lf 6241361947) (lf 3506539) (lf 6241361947) (lf 6241361947)) (node (lf 11437260579666835849238) (lf 15436021862) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 16040730831) (lf 140203773485263)) (node (node (lf 8265006124671624741008) (lf 14630469637) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 68723570860077) (lf 12765570287405265141786) (lf 1153061708313116862))) (node (node (node (lf 647175) (lf 3227943) (lf 647175) (lf 647175)) (node (lf 8560118009301034107016) (lf 1187960) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 9445602264933595545776) (lf 1013431976714698912)) (node (node (lf 6715326495144419672198) (lf 3457357) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 16040583343) (lf 126456320278586) (lf 16040583343) (lf 16040583343)) (lf 58829979607107) (lf 13355929156955920744490)) (node (node (lf 14832607389) (lf 3539315) (lf 14832607389) (lf 14832607389)) (lf 35737953558553) (lf 16174948557) (lf 141303419347177)) (node (node (lf 29139809902627) (lf 17046683653) (lf 29139809902627) (lf 29139809902627)) (lf 105565801250972) (lf 68725987057741) (lf 141304358904001))))) (node (node (node (node (node (lf 155655) (lf 141304291655872) (lf 155655) (lf 155655)) (node (lf 55528894308389) (lf 10200743943) (lf 55528894308389) (lf 55528894308389)) (lf 35738356211759) (lf 123709890977997)) (node (node (lf 1302673) (lf 3457321) (lf 1302673) (lf 1302673)) (node (lf 10994520702001000833058) (lf 92369177608216) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1597507) (lf 6913040483)) (node (node (lf 18143619768341) (lf 3342673) (lf 18143619768341) (lf 18143619768341)) (node (lf 11215841098488869093392) (lf 139650460008506) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 120410282221763) (lf 130857723322570)) (node (node (lf 4228128799) (lf 3449251) (lf 4228128799) (lf 4228128799)) (lf 35737953542185) (lf 5839151171) (lf 132507057660081))) (node (node (node (lf 873787397950718084) (lf 3178761) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88858040197222780681601030) (lf 15033171975) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 106115691405487) (lf 69825364451407)) (node (node (lf 1319057) (lf 3424565) (lf 1319057) (lf 1319057)) (node (lf 1053944579064422562) (lf 100066832859176) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 1459208065340948484) (lf 13134568226422340206628)) (node (node (lf 828746454143238280) (lf 3342685) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 3691421747) (lf 16107880534) (lf 3691421747) (lf 3691421747)) (lf 7315497029) (lf 132507057873069)) (node (node (lf 14966579351) (lf 3441023) (lf 14966579351) (lf 14966579351)) (lf 105565532897432) (lf 52232641470487) (lf 8121032761))) (node (node (node (lf 1368199) (lf 3326223) (lf 1368199) (lf 1368199)) (node (lf 8486322024707362447494) (lf 10200743953) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 9371810785588751483038) (lf 122610245099679)) (node (node (lf 84672462880915) (lf 3309885) (lf 84672462880915) (lf 84672462880915)) (node (lf 11879686309) (lf 14362001460) (lf 11879686309) (lf 11879686309)) (lf 15503843527) (lf 130857454854342)) (node (node (lf 120409073885339) (lf 3408231) (lf 120409073885339) (lf 120409073885339)) (node (lf 11363464596172608782372) (lf 15033368672) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 7449747535) (lf 140203907735787)) (node (node (lf 123705863954589) (lf 11275378728) (lf 123705863954589) (lf 123705863954589)) (lf 104466222637226) (lf 52233044189259) (lf 1720445434923434046))) (node (node (node (lf 1417349) (lf 3211553) (lf 1417349) (lf 1417349)) (node (lf 128105521160359) (lf 15033171985) (lf 128105521160359) (lf 128105521160359)) (lf 141300197744817) (lf 6510321745)) (node (node (lf 84023517438318590189256710) (lf 3227973) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 7449468967) (lf 126456051843126) (lf 7449468967) (lf 7449468967)) (lf 127557309087940) (lf 16175145129)) (node (node (lf 6241361941) (lf 3162479) (lf 6241361941) (lf 6241361941)) (node (lf 104465954168998) (lf 15704490090) (lf 104465954168998) (lf 104465954168998)) (lf 16040714439) (lf 9372026984762365821102)) (node (node (lf 6644080675) (lf 1089636) (lf 6644080675) (lf 6644080675)) (lf 68723839311917) (lf 122060556427466) (lf 70927023841377)))) (node (node (node (node (lf 548883) (lf 3195139) (lf 548883) (lf 548883)) (node (lf 95119098552483) (lf 425991) (lf 95119098552483) (lf 95119098552483)) (lf 69823350956063) (lf 15101305037)) (node (node (lf 1433735) (lf 3244331) (lf 1433735) (lf 1433735)) (node (lf 102816082665643) (lf 105563317338136) (lf 102816082665643) (lf 102816082665643)) (lf 6644342851) (lf 7181492323)) (node (node (lf 18143619751945) (lf 3359063) (lf 18143619751945) (lf 18143619751945)) (node (lf 132503030849709) (lf 12885721152) (lf 132503030849709) (lf 132503030849709)) (lf 129206509461699) (lf 130857655943338)) (node (node (lf 6375596059) (lf 3187075) (lf 6375596059) (lf 6375596059)) (lf 66524279119913) (lf 12470404365078690807826) (lf 9445818464107210014928))) (node (node (node (lf 303109) (lf 3293449) (lf 303109) (lf 303109)) (node (lf 100616656707747) (lf 15435874311) (lf 100616656707747) (lf 100616656707747)) (lf 106115691372703) (lf 105784551419033653416149022)) (node (node (lf 1543675923) (lf 3408183) (lf 1543675923) (lf 1543675923)) (node (lf 4094009387) (lf 119858042454056) (lf 4094009387) (lf 4094009387)) (lf 1679557) (lf 1892455)) (node (node (lf 32437673631771) (lf 3408225) (lf 32437673631771) (lf 32437673631771)) (node (lf 3959873587) (lf 123159932829786) (lf 3959873587) (lf 3959873587)) (lf 13758980293) (lf 131957301805228)) (node (node (lf 53328528793629) (lf 3309953) (lf 53328528793629) (lf 53328528793629)) (lf 34638710399003) (lf 14899929286) (lf 70926889361469))) (node (node (node (lf 6198790635083801870468) (lf 3227925) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 57727649128485) (lf 426001) (lf 57727649128485) (lf 57727649128485)) (lf 35738356260913) (lf 140202699579551)) (node (node (lf 10182728842672787832836) (lf 3309887) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 15906218149) (lf 15435874356) (lf 15906218149) (lf 15906218149)) (lf 127008023044291) (lf 1071984270166769830)) (node (node (lf 120409073868947) (lf 3539303) (lf 120409073868947) (lf 120409073868947)) (node (lf 11363464596172608667668) (lf 15704342628) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 6375989319) (lf 132507192058063)) (node (node (lf 106113677893785) (lf 12214902838) (lf 106113677893785) (lf 106113677893785)) (lf 104466155389082) (lf 52232909905995) (lf 141304358887647))) (node (node (node (lf 1679533) (lf 3424547) (lf 1679533) (lf 1679533)) (node (lf 101716705222793) (lf 15435874321) (lf 101716705222793) (lf 101716705222793)) (lf 106115557105825) (lf 123710025212065)) (node (node (lf 100615985504407) (lf 3211591) (lf 100615985504407) (lf 100615985504407)) (node (lf 12819243183) (lf 12214829110) (lf 12819243183) (lf 12819243183)) (lf 127557309071496) (lf 59930565173323)) (node (node (lf 10537361557) (lf 3342703) (lf 10537361557) (lf 10537361557)) (node (lf 104465886920854) (lf 17047617662) (lf 104465886920854) (lf 104465886920854)) (lf 53331750412365) (lf 141303419363565)) (node (node (lf 6644129827) (lf 15704563818) (lf 6644129827) (lf 6644129827)) (lf 95507501207548606221221916) (lf 122060489179290) (lf 70927023611969)))) (node (node (node (node (lf 1335429) (lf 3293443) (lf 1335429) (lf 1335429)) (node (lf 1368103) (lf 12482723847) (lf 1368103) (lf 1368103)) (lf 69823216705583) (lf 53332690034775)) (node (node (lf 1695919) (lf 3211569) (lf 1695919) (lf 1695919)) (node (lf 129205167038635) (lf 10201366552) (lf 129205167038635) (lf 129205167038635)) (lf 6644392003) (lf 7181459491)) (node (node (lf 84122774184073) (lf 3178841) (lf 84122774184073) (lf 84122774184073)) (node (lf 106114751766697) (lf 12885884992) (lf 106114751766697) (lf 106114751766697)) (lf 1053955576194228418) (lf 59930565189677)) (node (node (lf 10805829787) (lf 3416479) (lf 10805829787) (lf 10805829787)) (lf 66524816023577) (lf 1613973) (lf 9445818464106941382832))) (node (node (node (lf 1351813) (lf 3260685) (lf 1351813) (lf 1351813)) (node (lf 127005875314855) (lf 1966087) (lf 127005875314855) (lf 127005875314855)) (lf 105015911309487) (lf 123710025195679)) (node (node (lf 1812127763) (lf 3211577) (lf 1812127763) (lf 1812127763)) (node (lf 7315267629) (lf 128654135607336) (lf 7315267629) (lf 7315267629)) (lf 56630687948871) (lf 61029808365607)) (node (node (lf 50031738707987) (lf 3309923) (lf 50031738707987) (lf 50031738707987)) (node (lf 92484965266054652776169490) (lf 16107913306) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 14832771277) (lf 61030076833839)) (node (node (lf 35736342732825) (lf 1106053) (lf 35736342732825) (lf 35736342732825)) (lf 11584834534455804051498) (lf 122060220711062) (lf 1711438235534327868))) (node (node (node (lf 368669) (lf 3227927) (lf 368669) (lf 368669)) (node (lf 89464347826477860678582280) (lf 12482723857) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 96716463925156082222497824) (lf 9371954918371161129118)) (node (node (lf 702645114753925252) (lf 3440961) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 3288719403) (lf 1015860) (lf 3288719403) (lf 3288719403)) (lf 15637995717) (lf 57731273498665)) (node (node (lf 2214830107) (lf 3391851) (lf 2214830107) (lf 2214830107)) (node (lf 11437260579666835947558) (lf 17046683748) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 14027448523) (lf 140203773485287)) (node (node (lf 7084274890716363292816) (lf 12885991488) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 33539064504365) (lf 12765570287955625000986) (lf 140754603065566))) (node (node (node (lf 647185) (lf 3309861) (lf 647185) (lf 647185)) (node (lf 8560081976655523119240) (lf 1966097) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 141300197695649) (lf 141302345474257)) (node (node (lf 118208171532435) (lf 3195211) (lf 118208171532435) (lf 118208171532435)) (node (lf 16040452267) (lf 119859250413626) (lf 16040452267) (lf 16040452267)) (lf 50033081278531) (lf 13355938164705535475786)) (node (node (lf 12684894365) (lf 3424627) (lf 12684894365) (lf 12684894365)) (lf 31339772813337) (lf 16174948559) (lf 132507192074449)) (node (node (lf 11476983971) (lf 1089656) (lf 11476983971) (lf 11476983971)) (lf 105565801365676) (lf 53332555816989) (lf 70926620958785)))) (node (node (node (node (lf 1597575) (lf 3449251) (lf 1597575) (lf 1597575)) (node (lf 56628540153895) (lf 14362001415) (lf 56628540153895) (lf 56628540153895)) (lf 96111964126363120197550110) (lf 69825498701911)) (node (node (lf 270353) (lf 3326257) (lf 270353) (lf 270353)) (node (lf 129205167022243) (lf 10201530392) (lf 129205167022243) (lf 129205167022243)) (lf 13624729795) (lf 59930162520101)) (node (node (lf 88520954912905) (lf 3490139) (lf 88520954912905) (lf 88520954912905)) (node (lf 7084346957107568115856) (lf 123159664394326) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 6241755211) (lf 68726792429613)) (node (node (lf 10671579287) (lf 3539325) (lf 10671579287) (lf 10671579287)) (lf 106115288719513) (lf 6376054855) (lf 679987))) (node (node (node (lf 319495) (lf 3211535) (lf 319495) (lf 319495)) (node (lf 127005875364007) (lf 1015815) (lf 127005875364007) (lf 127005875364007)) (lf 140200551866527) (lf 140202833862863)) (node (node (lf 82814444134824463330082835) (lf 3440955) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11879686315) (lf 139649252048936) (lf 11879686315) (lf 11879686315)) (lf 13893165251) (lf 13208364209916567142438)) (node (node (lf 102815008792731) (lf 3424613) (lf 102815008792731) (lf 102815008792731)) (node (lf 33538661834773) (lf 15033204832) (lf 33538661834773) (lf 33538661834773)) (lf 8707854109071898132676) (lf 69826438291503)) (node (node (lf 87045020344130017658339344) (lf 1187973) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 11584834533905444192282) (lf 8120967193) (lf 70927023726655))) (node (node (node (lf 1286289) (lf 3244315) (lf 1286289) (lf 1286289)) (node (lf 101716705222823) (lf 14362001425) (lf 101716705222823) (lf 101716705222823)) (lf 96718788228420168508112928) (lf 6510338141)) (node (node (lf 47832447000599) (lf 3490115) (lf 47832447000599) (lf 47832447000599)) (node (lf 3154468903) (lf 117659958689846) (lf 3154468903) (lf 3154468903)) (lf 15637995657) (lf 1621361843598311464)) (node (node (lf 2214830101) (lf 3178861) (lf 2214830101) (lf 2214830101)) (node (lf 105015777091751) (lf 15436054630) (lf 105015777091751) (lf 105015777091751)) (lf 13893198023) (lf 140203773485231)) (node (node (lf 1335331) (lf 14630821978) (lf 1335331) (lf 1335331)) (lf 68723570860061) (lf 122610379350219) (lf 1153061708313116862))) (node (node (node (lf 385055) (lf 3309863) (lf 385055) (lf 385055)) (node (lf 1400875) (lf 1015825) (lf 1400875) (lf 1400875)) (lf 9445602264933595545760) (lf 1153045214564941984)) (node (node (lf 7895918115861830975622) (lf 3408207) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8781505959783715651750) (lf 128655343566906) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 12175256455500821782594) (lf 13355938164155175485482)) (node (node (lf 8117414157133615939732) (lf 3252619) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 66524816023607) (lf 132506252353741) (lf 132507057856721)) (node (node (lf 55528088969251) (lf 17046741118) (lf 55528088969251) (lf 55528088969251)) (lf 1564735) (lf 68725987057693) (lf 141304358772929))))) (node (node (node (node (node (lf 286727) (lf 141303352131776) (lf 286727) (lf 286727)) (node (lf 55528894341157) (lf 10201653272) (lf 55528894341157) (lf 55528894341157)) (lf 35738356211743) (lf 123709890977949)) (node (node (lf 1433745) (lf 3522857) (lf 1433745) (lf 1433745)) (node (lf 10994736874783114616866) (lf 10200973336) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 4765294659) (lf 7181475939)) (node (node (lf 1677910037) (lf 3227987) (lf 1677910037) (lf 1677910037)) (node (lf 11215908654132681342992) (lf 117660629778496) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 129206375243971) (lf 130857723322538)) (node (node (lf 6375612447) (lf 3473785) (lf 6375612447) (lf 6375612447)) (lf 35737953542169) (lf 5839151123) (lf 141303419314385))) (node (node (node (lf 1089541) (lf 3211529) (lf 1089541) (lf 1089541)) (node (lf 88859811084653856798556166) (lf 15033491552) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 106115691405471) (lf 69825364451359)) (node (node (lf 1450129) (lf 3473717) (lf 1450129) (lf 1450129)) (node (lf 1417261) (lf 102265856147496) (lf 1417261) (lf 1417261)) (lf 1459221259480481796) (lf 13134550210374361710628)) (node (node (lf 828750302635278472) (lf 3318163) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 3959857203) (lf 14362280022) (lf 3959857203) (lf 3959857203)) (lf 7315628109) (lf 131957302051020)) (node (node (lf 14966841503) (lf 3473791) (lf 14966841503) (lf 14966841503)) (lf 105565532782744) (lf 47834326425623) (lf 1693423836756508728))) (node (node (node (lf 1630343) (lf 3522835) (lf 1630343) (lf 1630343)) (node (lf 8486322024707295297670) (lf 10201735192) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 9371810785588483047582) (lf 140202699612367)) (node (node (lf 1220629) (lf 3211583) (lf 1220629) (lf 1220629)) (node (lf 12685025453) (lf 14630469684) (lf 12685025453) (lf 12685025453)) (lf 15503909063) (lf 130857454854310)) (node (node (lf 102815008776339) (lf 3424615) (lf 102815008776339) (lf 102815008776339)) (node (lf 11363464596172608782356) (lf 15033401440) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 5302214727) (lf 132507192090831)) (node (node (lf 106113677910169) (lf 425989) (lf 106113677910169) (lf 106113677910169)) (lf 104466222637210) (lf 52233044189211) (lf 1720445434923302974))) (node (node (node (lf 1679493) (lf 3277089) (lf 1679493) (lf 1679493)) (node (lf 128104447402121) (lf 15033573472) (lf 128104447402121) (lf 128104447402121)) (lf 141300197744801) (lf 6510321697)) (node (node (lf 87421443301523) (lf 3293509) (lf 87421443301523) (lf 87421443301523)) (node (lf 7449600047) (lf 128655075131446) (lf 7449600047) (lf 7449600047)) (lf 114362498449544) (lf 131957033582760)) (node (node (lf 6241624093) (lf 3211631) (lf 6241624093) (lf 6241624093)) (node (lf 104465954168982) (lf 139653681234026) (lf 104465954168982) (lf 104465954168982)) (lf 16040845519) (lf 9372026984762097385646)) (node (node (lf 2886000675) (lf 15435874309) (lf 2886000675) (lf 2886000675)) (lf 68723839311901) (lf 999920078253801626) (lf 70927023841345)))) (node (node (node (node (lf 548899) (lf 3219847) (lf 548899) (lf 548899)) (node (lf 92370051022980) (lf 1105972) (lf 92370051022980) (lf 92370051022980)) (lf 34638576148527) (lf 15101304989)) (node (node (lf 1695879) (lf 3260715) (lf 1695879) (lf 1695879)) (node (lf 129204361732267) (lf 117657945423896) (lf 129204361732267) (lf 129204361732267)) (lf 5033746499) (lf 6913024067)) (node (node (lf 2214797333) (lf 3408215) (lf 2214797333) (lf 2214797333)) (node (lf 106114751783081) (lf 126456722931776) (lf 106114751783081) (lf 106114751783081)) (lf 129207314800843) (lf 1941613)) (node (node (lf 4228112407) (lf 3219847) (lf 4228112407) (lf 4228112407)) (lf 66524279119897) (lf 1810629) (lf 9445818464107210014896))) (node (node (node (lf 565253) (lf 3178765) (lf 565253) (lf 565253)) (node (lf 127004935774371) (lf 15436144742) (lf 127004935774371) (lf 127004935774371)) (lf 140200686117047) (lf 123710025195735)) (node (node (lf 1812111379) (lf 3424567) (lf 1812111379) (lf 1812111379)) (node (lf 7315234859) (lf 123156577386536) (lf 7315234859) (lf 7315234859)) (lf 1630279) (lf 61029942616163)) (node (node (lf 50029859676187) (lf 3440993) (lf 50029859676187) (lf 50029859676187)) (node (lf 3691405347) (lf 14630551642) (lf 3691405347) (lf 3691405347)) (lf 14832738507) (lf 1957999)) (node (node (lf 35736342749209) (lf 3342721) (lf 35736342749209) (lf 35736342749209)) (lf 33539064487963) (lf 14899929238) (lf 68726792364093))) (node (node (node (lf 237585) (lf 3277077) (lf 237585) (lf 237585)) (node (lf 89462576903014139050622984) (lf 1187892) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 35738356260897) (lf 9371954918371161194702)) (node (node (lf 10268876947) (lf 3350935) (lf 10268876947) (lf 10268876947)) (node (lf 15906349229) (lf 15704342580) (lf 15906349229) (lf 15906349229)) (lf 127008023109831) (lf 130857387475110)) (node (node (lf 837756402579759250) (lf 3178857) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1499191) (lf 1966180) (lf 1499191) (lf 1499191)) (lf 7449731143) (lf 132507192058031)) (node (node (lf 123705863938201) (lf 12482723845) (lf 123705863938201) (lf 123705863938201)) (lf 1548349) (lf 52232909905947) (lf 141304358887615))) (node (node (node (lf 918828892453732484) (lf 3178789) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128105521225897) (lf 15436226662) (lf 128105521225897) (lf 128105521225897)) (lf 141300197728433) (lf 141302345490641)) (node (node (lf 118208171548823) (lf 3227975) (lf 118208171548823) (lf 118208171548823)) (node (lf 16040468655) (lf 139650191573046) (lf 16040468655) (lf 16040468655)) (lf 1663051) (lf 59930565173291)) (node (node (lf 12684861595) (lf 3482023) (lf 12684861595) (lf 12684861595)) (node (lf 1515577) (lf 1015928) (lf 1515577) (lf 1515577)) (lf 1513254010252525584) (lf 132507192107217)) (node (node (lf 87650737709102135901454371) (lf 1966085) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 95509714830349899919622172) (lf 1810525) (lf 70926889590881)))) (node (node (node (node (lf 1597573) (lf 3326211) (lf 1597573) (lf 1597573)) (node (lf 30239321546787) (lf 12483354682) (lf 30239321546787) (lf 30239321546787)) (lf 69823216705567) (lf 53332690034767)) (node (node (lf 927837191354318982) (lf 3244337) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 102816082649251) (lf 126454038577176) (lf 102816082649251) (lf 102816082649251)) (lf 97322144410151951708749891) (lf 106993846205060452603936802)) (node (node (lf 101715094462613) (lf 3359067) (lf 101715094462613) (lf 101715094462613)) (node (lf 132503030833321) (lf 12885917760) (lf 132503030833321) (lf 132503030833321)) (lf 1679437) (lf 68726792478797)) (node (node (lf 10805829783) (lf 3441021) (lf 10805829783) (lf 10805829783)) (lf 66524279021593) (lf 14765555860) (lf 9445818463007429755056))) (node (node (node (lf 1613957) (lf 3293453) (lf 1613957) (lf 1613957)) (node (lf 100617059360931) (lf 1966215) (lf 100617059360931) (lf 100617059360931)) (lf 105015911309471) (lf 123710025162959)) (node (node (lf 5570224147) (lf 3277113) (lf 5570224147) (lf 5570224147)) (node (lf 4094009381) (lf 16107503656) (lf 4094009381) (lf 4094009381)) (lf 12027664488512300269574) (lf 13208364209916567371846)) (node (node (lf 10404224882845128286226) (lf 3342691) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 33538930286643) (lf 14630715482) (lf 33538930286643) (lf 33538930286643)) (lf 15906513101) (lf 69826438324303)) (node (node (lf 53328528777241) (lf 139269) (lf 53328528777241) (lf 53328528777241)) (lf 11584834534455804051482) (lf 8120967255) (lf 1711436585126035516))) (node (node (node (lf 630813) (lf 3277079) (lf 630813) (lf 630813)) (node (lf 89464347826477860678565896) (lf 12483436602) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 96718788228421268288241712) (lf 9371954918370892693662)) (node (node (lf 1237015) (lf 3473729) (lf 1237015) (lf 1237015)) (node (lf 3288719399) (lf 17046683700) (lf 3288719399) (lf 3288719399)) (lf 13356277897) (lf 66527500754985)) (node (node (lf 1946378261) (lf 3441003) (lf 1946378261) (lf 1946378261)) (node (lf 11437260579666835947542) (lf 128658296356966) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 14027448519) (lf 131407411994831)) (node (node (lf 8264866511433774596240) (lf 14362001413) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 33539064504349) (lf 12765570287955624935450) (lf 140754603065534))) (node (node (node (lf 253959) (lf 3162407) (lf 253959) (lf 253959)) (node (lf 8560118005452542083208) (lf 1966225) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 141300197630113) (lf 123709890896033)) (node (node (lf 118209782145171) (lf 3293515) (lf 118209782145171) (lf 118209782145171)) (node (lf 12819226791) (lf 123157785346106) (lf 12819226791) (lf 12819226791)) (lf 58829174300739) (lf 13355938164705535475754)) (node (node (lf 14832378013) (lf 3473779) (lf 14832378013) (lf 14832378013)) (lf 66524279136309) (lf 132506252353743) (lf 132507192074417)) (node (node (lf 93469629776035) (lf 1015813) (lf 93469629776035) (lf 93469629776035)) (lf 105565801365660) (lf 68725718605901) (lf 14167680482238421270592)))) (node (node (node (node (lf 1335443) (lf 3482023) (lf 1335443) (lf 1335443)) (node (lf 56628003266595) (lf 14362402902) (lf 56628003266595) (lf 56628003266595)) (lf 96114251527134608856825886) (lf 69825498701903)) (node (node (lf 401425) (lf 3309875) (lf 401425) (lf 401425)) (node (lf 837765199746654370) (lf 10201563160) (lf 837765199746654370) (lf 837765199746654370)) (lf 111063963566275) (lf 59930430971941)) (node (node (lf 101715094446217) (lf 3178845) (lf 101715094446217) (lf 101715094446217)) (node (lf 8855234388183685070992) (lf 14362116182) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 7315497035) (lf 13429720636300764741676)) (node (node (lf 12819095707) (lf 3359103) (lf 12819095707) (lf 12819095707)) (lf 101717107875993) (lf 6376054807) (lf 203416228479026))) (node (node (node (lf 581639) (lf 3244303) (lf 581639) (lf 581639)) (node (lf 6715398561535624495238) (lf 1106044) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 140200551833775) (lf 140202833862815)) (node (node (lf 10134659219) (lf 3522875) (lf 10134659219) (lf 10134659219)) (node (lf 11611234469) (lf 12214255668) (lf 11611234469) (lf 11611234469)) (lf 14430036163) (lf 13208364209366475784230)) (node (node (lf 120407194837147) (lf 3457381) (lf 120407194837147) (lf 120407194837147)) (node (lf 29140480991253) (lf 126458870415456) (lf 29140480991253) (lf 29140480991253)) (lf 1695823) (lf 13503516619794991923246)) (node (node (lf 87046200935750735069642768) (lf 10200743941) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 105016045559963) (lf 189122443132952) (lf 70927023595583))) (node (node (node (lf 1417361) (lf 3277083) (lf 1417361) (lf 1417361)) (node (lf 97318121824393) (lf 14362484822) (lf 97318121824393) (lf 97318121824393)) (lf 106115691389089) (lf 53332690051105)) (node (node (lf 47832446984211) (lf 3539267) (lf 47832446984211) (lf 47832446984211)) (node (lf 4228243499) (lf 119858981978166) (lf 4228243499) (lf 4228243499)) (lf 15638077637) (lf 16175145191)) (node (node (lf 4093911069) (lf 3195245) (lf 4093911069) (lf 4093911069)) (node (lf 105015777091735) (lf 139653412798566) (lf 105015777091735) (lf 105015777091735)) (lf 14966972619) (lf 140203773452495)) (node (node (lf 2617548835) (lf 15033171973) (lf 2617548835) (lf 2617548835)) (lf 35738221977645) (lf 122610379350171) (lf 140203706269886))) (node (node (node (lf 647199) (lf 3326247) (lf 647199) (lf 647199)) (node (lf 58827831877675) (lf 1187964) (lf 58827831877675) (lf 58827831877675)) (lf 9445602264933595480224) (lf 9445746397716005126304)) (node (node (lf 7896026205551489900678) (lf 3490127) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1450033) (lf 16107651130) (lf 1450033) (lf 1450033)) (lf 12175328513094859710530) (lf 131407546245323)) (node (node (lf 1302559) (lf 3375481) (lf 1302559) (lf 1302559)) (lf 31339772715033) (lf 16175079633) (lf 132507057856689)) (node (node (lf 55528894275619) (lf 139271) (lf 55528894275619) (lf 55528894275619)) (lf 35738356244535) (lf 12839366271999406604316) (lf 141303419248833))))) (node (node (node (node (node (lf 548871) (lf 3162371) (lf 548871) (lf 548871)) (node (lf 88253503491431971867082756) (lf 11274616839) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 69823350956087) (lf 14832853197)) (node (node (lf 1695889) (lf 3162411) (lf 1695889) (lf 1695889)) (node (lf 10994736881380318609451) (lf 100065759117336) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 5033730115) (lf 6778806339)) (node (node (lf 2214797335) (lf 3277139) (lf 2214797335) (lf 2214797335)) (node (lf 97318524526761) (lf 119859653066816) (lf 97318524526761) (lf 97318524526761)) (lf 129207314784459) (lf 1071986469458493610)) (node (node (lf 2080595991) (lf 3506553) (lf 2080595991) (lf 2080595991)) (lf 66524816023605) (lf 6107586627) (lf 141303419314353))) (node (node (node (lf 73733) (lf 3227913) (lf 73733) (lf 73733)) (node (lf 88859811120685952352403462) (lf 819207) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 140200686117051) (lf 69825364418639)) (node (node (lf 1712273) (lf 3522869) (lf 1712273) (lf 1712273)) (node (lf 3288703019) (lf 105564391079976) (lf 3288703019) (lf 3288703019)) (lf 1459221259950268420) (lf 13134568224772871192612)) (node (node (lf 828750302635262088) (lf 3342687) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 3557187619) (lf 14362312790) (lf 3557187619) (lf 3557187619)) (lf 100344827939109294114947140) (lf 131957302050988)) (node (node (lf 8191210140627843104918) (lf 3506559) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1531963) (lf 12617996332616565440534) (lf 70926889492573))) (node (node (node (lf 9739988966106397196292) (lf 3178773) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1384489) (lf 11274616849) (lf 1384489) (lf 1384489)) (lf 9371806279240076607646) (lf 140202699612319)) (node (node (lf 29138736029715) (lf 3244351) (lf 29138736029715) (lf 29138736029715)) (node (lf 15906250925) (lf 15033172020) (lf 15906250925) (lf 15906250925)) (lf 118211393151171) (lf 1071984270166769830)) (node (node (lf 120407194820755) (lf 3457383) (lf 120407194820755) (lf 120407194820755)) (node (lf 11363446580124630417428) (lf 139653010145376) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 6375989323) (lf 132507192090799)) (node (node (lf 123705863954585) (lf 1089588) (lf 123705863954585) (lf 123705863954585)) (lf 855787295844155546) (lf 51133398278219) (lf 14093889002892771967038))) (node (node (node (lf 1417373) (lf 3359011) (lf 1417373) (lf 1417373)) (node (lf 101716168319113) (lf 819217) (lf 101716168319113) (lf 101716168319113)) (lf 106115557171361) (lf 106390194929471084095471648)) (node (node (lf 100615582834835) (lf 3342661) (lf 100615582834835) (lf 100615582834835)) (node (lf 11879702699) (lf 16107618358) (lf 11879702699) (lf 11879702699)) (lf 127556637982856) (lf 1925227)) (node (node (lf 85837127663781805736280084) (lf 3285391) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 101167352037526) (lf 1966200) (lf 101167352037526) (lf 101167352037526)) (lf 8781650092566125297862) (lf 9372022478413690945710)) (node (node (lf 3422871587) (lf 15436128358) (lf 3422871587) (lf 3422871587)) (lf 68723570810925) (lf 122060556427418) (lf 70927023808609)))) (node (node (node (node (lf 9518817198302440767492) (lf 3227907) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 94569074278532) (lf 12214255623) (lf 94569074278532) (lf 94569074278532)) (lf 34638576148511) (lf 1008927827197264028)) (node (node (lf 1433759) (lf 3309867) (lf 1433759) (lf 1433759)) (node (lf 102815948431523) (lf 119856968712216) (lf 102815948431523) (lf 102815948431523)) (lf 5570617411) (lf 6913024035)) (node (node (lf 1677893641) (lf 3424599) (lf 1677893641) (lf 1677893641)) (node (lf 132503030849705) (lf 128655746220096) (lf 132503030849705) (lf 132503030849705)) (lf 129207314768067) (lf 68726792478821)) (node (node (lf 6375596055) (lf 3375485) (lf 6375596055) (lf 6375596055)) (lf 35737953443865) (lf 14832672917) (lf 8892402629997261095088))) (node (node (node (lf 1122437) (lf 3195149) (lf 1122437) (lf 1122437)) (node (lf 100617059377319) (lf 15704342535) (lf 100617059377319) (lf 100617059377319)) (lf 140200686117039) (lf 123710025195727)) (node (node (lf 3422724115) (lf 3473719) (lf 3422724115) (lf 3422724115)) (node (lf 3288703013) (lf 11275108392) (lf 3288703013) (lf 3288703013)) (lf 56630151012419) (lf 61029942616135)) (node (node (lf 50031738724379) (lf 3490145) (lf 50031738724379) (lf 50031738724379)) (node (lf 3691405331) (lf 126458467762266) (lf 3691405331) (lf 3691405331)) (lf 15906480331) (lf 69826438324327)) (node (node (lf 53328528793625) (lf 57349) (lf 53328528793625) (lf 53328528793625)) (lf 34638576115755) (lf 14430027926) (lf 1711438235534458972))) (node (node (node (lf 368657) (lf 3162391) (lf 368657) (lf 368657)) (node (lf 89464347826477860678582308) (lf 12214255633) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 35738356228129) (lf 8265145767599913156766)) (node (node (lf 10537312403) (lf 3375425) (lf 10537312403) (lf 10537312403)) (node (lf 8707709976289488486564) (lf 1966132) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 8486466157489704943750) (lf 1908841)) (node (node (lf 981871590655615122) (lf 3211625) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 34638307680295) (lf 983140) (lf 34638307680295) (lf 34638307680295)) (lf 7449862223) (lf 140203907735759)) (node (node (lf 123708011454621) (lf 12483338298) (lf 123708011454621) (lf 123708011454621)) (lf 35738222026805) (lf 50033349713947) (lf 141304358756543))) (node (node (node (lf 253969) (lf 3195173) (lf 253969) (lf 253969)) (node (lf 6789194545579406164104) (lf 15704342545) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 141300197728417) (lf 123710025113761)) (node (node (lf 118209782161559) (lf 3342663) (lf 118209782161559) (lf 118209782161559)) (node (lf 11745452199) (lf 105565599039546) (lf 11745452199) (lf 11745452199)) (lf 50032947060803) (lf 61030076801067)) (node (node (lf 14832345243) (lf 3359091) (lf 14832345243) (lf 14832345243)) (node (lf 35737953558581) (lf 17046683768) (lf 35737953558581) (lf 35737953558581)) (lf 14027448525) (lf 132507192107185)) (node (node (lf 11208532131) (lf 1966213) (lf 11208532131) (lf 11208532131)) (lf 106115557187757) (lf 53332555817037) (lf 70926889590849)))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 1204359) (lf 1204359)) (node (lf 56627600613411) (lf 12885426183) (lf 56627600613411) (lf 56627600613411)) (lf 69823216672815) (lf 69825498701915)) (node (node (lf 1187857) (lf 3260721) (lf 1187857) (lf 1187857)) (node (lf 129204361715875) (lf 128653061865496) (lf 129204361715875) (lf 129204361715875)) (lf 13356277955) (lf 59930430972003)) (node (node (lf 88520954929289) (lf 3391835) (lf 88520954929289) (lf 88520954929289)) (node (lf 132504104607917) (lf 139650862661696) (lf 132504104607917) (lf 132504104607917)) (lf 5436448843) (lf 68726792478765)) (node (node (lf 12819112095) (lf 3473789) (lf 12819112095) (lf 12819112095)) (lf 94300641436780481776779288) (lf 1761367) (lf 811091))) (node (node (node (lf 73735) (lf 3326221) (lf 73735) (lf 73735)) (node (lf 127005338427555) (lf 983047) (lf 127005338427555) (lf 127005338427555)) (lf 140200551866551) (lf 140202833862871)) (node (node (lf 3422773267) (lf 3359035) (lf 3422773267) (lf 3422773267)) (node (lf 7315234853) (lf 11275272232) (lf 7315234853) (lf 7315234853)) (lf 12027736546106338197510) (lf 13208364209916567371814)) (node (node (lf 10404368998033204142098) (lf 3375461) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 31339638579237) (lf 14630748250) (lf 31339638579237) (lf 31339638579237)) (lf 15906480325) (lf 69826438324271)) (node (node (lf 53330676293661) (lf 1187845) (lf 53330676293661) (lf 53330676293661)) (lf 11584834534455803985946) (lf 6510272537) (lf 14020102025498287898684))) (node (node (node (lf 630829) (lf 3162395) (lf 630829) (lf 630829)) (node (lf 101716168335525) (lf 12885426193) (lf 101716168335525) (lf 101716168335525)) (lf 96718788228421268288241696) (lf 9371950412022486253726)) (node (node (lf 30238247673875) (lf 3522881) (lf 30238247673875) (lf 30238247673875)) (node (lf 4228259887) (lf 102266795671606) (lf 4228259887) (lf 4228259887)) (lf 15638077639) (lf 66527500738601)) (node (node (lf 4093878299) (lf 3457387) (lf 4093878299) (lf 4093878299)) (node (lf 11437233557518980268054) (lf 16108011622) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 14966989007) (lf 131407411994799)) (node (node (lf 8265006124671624773776) (lf 14362386518) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 68723570860085) (lf 12765561280206010400794) (lf 140754602934462))) (node (node (node (lf 385031) (lf 3211559) (lf 385031) (lf 385031)) (node (lf 8560118009301034123400) (lf 983057) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 7121298999747529801888) (lf 1153045214564942032)) (node (node (lf 118209782210711) (lf 3342667) (lf 118209782210711) (lf 118209782210711)) (node (lf 16040452263) (lf 12483067962) (lf 16040452263) (lf 16040452263)) (lf 58829979639883) (lf 13355938164705535279146)) (node (node (lf 12684861589) (lf 3506547) (lf 12684861589) (lf 12684861589)) (lf 35737953558569) (lf 15101206733) (lf 141303419363537)) (node (node (lf 1351717) (lf 1089660) (lf 1351717) (lf 1351717)) (lf 103916332482716) (lf 68725718605853) (lf 141304358904033)))) (node (node (node (node (lf 1597587) (lf 3547567) (lf 1597587) (lf 1597587)) (node (lf 56628540137507) (lf 14630469639) (lf 56628540137507) (lf 56628540137507)) (lf 96114251522628260181950494) (lf 69825498701855)) (node (node (lf 663569) (lf 3375413) (lf 663569) (lf 663569)) (node (lf 1053937981860438178) (lf 139648178307096) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1613893) (lf 59930162274341)) (node (node (lf 720660063086346376) (lf 3195229) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 8855301943827497320592) (lf 126458199326806) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 7315529805) (lf 13429788191944845393964)) (node (node (lf 14966579355) (lf 3383707) (lf 14966579355) (lf 14966579355)) (lf 106115288604825) (lf 5839052823) (lf 8658034793))) (node (node (node (lf 1122439) (lf 3260687) (lf 1122439) (lf 1122439)) (node (lf 8486285992611741450374) (lf 17046683655) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 140200551833759) (lf 122610245099727)) (node (node (lf 10403094675) (lf 3178813) (lf 10403094675) (lf 10403094675)) (node (lf 12684992683) (lf 12482723892) (lf 12684992683) (lf 12684992683)) (lf 15503777987) (lf 131407277777063)) (node (node (lf 102814874558611) (lf 3539301) (lf 102814874558611) (lf 102814874558611)) (node (lf 33538930286629) (lf 128657893703776) (lf 33538930286629) (lf 33538930286629)) (lf 5436465227) (lf 13503584176538449985582)) (node (node (lf 88521357631641) (lf 10201636888) (lf 88521357631641) (lf 88521357631641)) (lf 103916399583387) (lf 189124053745688) (lf 69826438225983))) (node (node (node (lf 1679505) (lf 3522845) (lf 1679505) (lf 1679505)) (node (lf 128104984289447) (lf 14630469649) (lf 128104984289447) (lf 128104984289447)) (lf 141300197744825) (lf 6510338129)) (node (node (lf 47832447049751) (lf 3178821) (lf 47832447049751) (lf 47832447049751)) (node (lf 7449468971) (lf 123157516910646) (lf 7449468971) (lf 7449468971)) (lf 14027366537) (lf 132506789404841)) (node (node (lf 6241394717) (lf 3309933) (lf 6241394717) (lf 6241394717)) (node (lf 101717107859607) (lf 16108044394) (lf 101717107859607) (lf 101717107859607)) (lf 16040714443) (lf 140203773452463)) (node (node (lf 2885984291) (lf 15033475168) (lf 2885984291) (lf 2885984291)) (lf 35738221977629) (lf 121510733373595) (lf 2105473))) (node (node (node (lf 647215) (lf 3375401) (lf 647215) (lf 647215)) (node (lf 58827831894059) (lf 17046683665) (lf 58827831894059) (lf 58827831894059)) (lf 9445602264933327044768) (lf 1153045214564843680)) (node (node (lf 7896026205551422750854) (lf 3178833) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 35737416622121) (lf 12483231802) (lf 35737416622121) (lf 35737416622121)) (lf 120410416455883) (lf 130307900137643)) (node (node (lf 2214846491) (lf 3408249) (lf 2214846491) (lf 2214846491)) (lf 66524279136297) (lf 8855446076609906966672) (lf 141303419347153)) (node (node (lf 29140078370853) (lf 1187847) (lf 29140078370853) (lf 29140078370853)) (lf 35738356244527) (lf 12839492374438441746460) (lf 141304291786976))))))
set_option maxRecDepth 524288 in
private def p2314786 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x29c0528087010616345268d251a8e1e944be897f104220644ce89910f821f143d987af19921cb41fd83cd07ae1c3452c8a550f221ff41e285dd0ca5351e05380a10d9e13aa6a2c88504a9350e618892a9a83029c05180a1024a049c2d4858f09c934fe23e8a589a7b0c8c1a14d3b87f61f5268ac4ad1a29348605180a106da0dec1c98d2114a134e602d805f0c6e19043074d3784062fba646cc8d115134d610186a49a671c343504d3184361ada697c3531a5b268c456c983115934ae4d18d2993062512693c0ef07360492692c0a301420db41c68d209a471c0c5384d21948a347e07781249a3b0f1452a4d1b814602841b68393024a291268cc2030695345e25684e49a2b1cb435a4d138e5a1f4a66cc0a501420db41c08cd89a232f443514d0f84721b32686c2390d91342e28985ea9a13029405086cf0dae09e45244d079352235e22b881f903e235a682c72f0d69340e30d87c09a030cac1aa4cff8f6a2e2e5c5893a99fb1cbc35b4cfb8b06202267cc0db19ef0ff41aa4cf58fde33ce38787b099e30db41ab8cef86462932405c98d10152ece5d9808099db029c052805f00ba1d24394878e99d70ad4157845a99d30c8c1aa4ce78df61bd428e84fa99271cbc6494ce58362101422c4ccf814a028c1c38375199e2962671c0c9068933861e7845699bf0e1c19283cf068520b6416805899bb18443e44b8d971a260266dc42708f9336613b823314a1335e3fb8a7499ab2964669c7fd14e92ec61fd83c2901320245d84cd187f60f3423e4ccf94a23336216847e999702940518cc914b21ebc3da87e1079a0f5c540847d084e2952664c3e10fde1eca663c0810e7a2104492896891e309f414085d30ba204bc09984f909e22eb21fac98b11e10fce1fa806707e53316341868516b21d045b04cc38f66263c410899d173933061cc8cbf846609da65ec74d197708dc3624cb987320d8a64bc4cd192d32de29c8728996b132c65a86c30b661d343a580f7012932d601084cb0d861b243a6823c99671d343c94cb180ba017c05387290f2932be0ca81a108f932b62af85530f2525463da898f104225444b786f30b961e72655c42f0ea21f6a654c74f0ae61e4a653c42d0fad32961cf8ca383a20492650c4c30d85327e31a8676993b1b743624927930a1e92453c8a7124e1e9264dc57d0ced326626085ae992f1d2c3614c9593d21c3c4f04c93880e1f0a648c2130d89323e609898e991b267c49b4c8b87c23032644c4070f89321e4c1890e9217267c4854c85928224da464c9e5181627822a1c081083620fc4b388c88a8315042a14927903e2622421c927102f020440b884299070f5c1da4c8198e61f0263fc5810c26174a63ec14b0bd531ee39c87c098f30c8c1a34c77895a16ca63ac6110f89221640f888498e7304c49b4c7198de1eca605c02d0056302a637cb8b114531b634186b498d71a0c35c4c6988420d92633c2330d89319621b83c498c7186c3e24c6191a2116a62fc939110131763248c5b8eba1f4a62cc4c50d85315e109836a98ab0bd404a4c53914223422a1c5430f8122fe45f83ec9143264c4504939932624e2628cc490f49313e26285b0989b1cbc35e4c4b9152267c467481b9036260242bc98b10ad31264c0898311a5311e3e2854f0f85311631b87d69887020409b883b10b3263442c4c418f820b9420d4c3f982a1f1261ec31908fd220e1e887b2903b20744414c3b8f3a227c4cf896e987318fc28685ea986f1d243ea4c358f6630ce4bf8c3193262642617cc13113d30b6119836698572e9c44f4c298fce185c3e24c278c2216b2612c57d0cfd308e31b85ac98431cb43624c1f8a1e17aa60ec6010bcd306e40f88a6983325fc4c988a1068d305e49e88a4982b25f4609c99f133930464a0897c981f19042d94c0d8be21eca605c6830d4930261fd836a90f325ec43c4c078766301641088b698070c94600c02b00520d1a5ffc4c50b5d2ff631c867e97f7131436448ed92f623b25fcc68b0f392fde3fd86370cfd2f3e5e788a0911b259c4464bf5864a0f5c1a14bf38fc21e925f8c32306e2086c1a386b9113e25064cf894097df1a0c3514103864626744d188211036227c46788ad068a115c081835497db0b4c1414beb91e2262c46f4bd98ac62f625f4c75f0ac602525f3c29b0e152f963a0870a97c71f843e14be18d0a1c3c3794bdf8d0a1c3c5eb86f317bb263c5edc99f12a12f6617c809497af0f843f287b097ab1a1437d4bd38a5e0b040364bd192722f3e4c9897e979b0d4c35b8bcb915e2f264b68946978f087c1108b919722003a5e2c13b07892f0e21d864b0fb92f060a585e6927b207449e4bbf81b60d525dec21b06a52eee3a187d4977310e41e54bb78e0a1c2c166852f00d92ed617a81f4976720ec406c059101a20ba5d8c807001d2ebe2878708975b003c02c8807131620b25d5c353175325f45d3c99f11512e8e5d18838974b23c45d1c98b11fd2e862868b9f8c8a178a5cec4110f852e6e1f087b0973315842d48654972f13142d54b9589762e4e284849c97230204405898d10752e3e41d8080971b1ebc5c5c81b13292e2624c8702970f0e740924b8581de16ba5c1c4c5170308cc3644b7f870e2b625becad916f70e445514b7996ee2b641c38abc96ef0dd41bd8ac096eb2d9c5a686d116ad2dce58e85b51675) (q (ReplayFast.packedGroup 6 0x20c4471c97b11c5379e14c83c29bcb0f341e148e1931a23826f1c1f1041d37860f983c29bbf01240924ddd8be21eba6edc04909d526464c989910f61376639687dc9baf087c34786b69bab15dc33c4dd38e5e1f025d1c56d174602026e8c29b0785373e24f86a49b9b18442d54dcb8c821f726e4c19302d20752652c0491949371e1e687b09b8b142c24e4dc38ffa2ede2be87928e4f0f2c1e1816d176d1c96392806b0e4d23a64c588e89b831a8c3548687094536fe1198362928b260c4a286b69b7b08cc65c4dbb865610441da4db988022b626dbc23906d536d620c8db38c521f126a9c7991aa61f0a6d8c43517b136be5e783429b5b1b443d28c110d7136ae21580eb06c936a657d83d1161d369e3f88d649b4b0ddc6d1c32b1b430ff41a94d9f92e21e725e6c68b179931560218c549b3b1d4421c87d49b370c3c3a887929b330c941918ad69b2f10fc6cac64b0fad363e1018d8f1a6d364e51c80949b231a0c3428b549073262c41c4d8f982e0d0a6c6c4990a25362e35a8c850d4136263ee87d3084e20124c0c90f130229e42da88a892c7262c4b148558102038441f896710a9361e19283429b0b10dc1b54d818e1e1eba6bdc0a7014619fa6b9c7530fa524ee4c1893a915322a453c4d539af626926a7c4071a7f0c8c6b2836f1afd34d634186d31a6922a652e88a9121e20642d680ef148a16ec4c0c60114c922a66a78a8114fa29d42f68a511152354c6b98a6d130235f45f949818fc2029c05280a312fe26044c989831322268c3d787b30e1a0f343c8872d17c60fec2038d3e9aa7354c52848a9915235ce40c8b96915329446a98d4f150229f43f08a75103217b453688a9080e29643fe8a651afa1e944bf89851302264c4b689831322251c49687af0f6629a415c83cd14a2104452a840714b2105c20c83fb0fc227fc04b89b70d061c646b987390f7e020441d8839131a262c41788ff00b205742b686669ae70294051847714a21adc35a821b095a29242d9839f1ae533be345872f1a6122a645480d5103216b2454ca6d14a2353c5408a7d0fc2354c6be87a512fa267c4548cef06a935fe4ca88ad06a922c646c88b09af72f2435a4d4f94fa35ec53287ed1a9d35ee53a8819014e028c3fb867e9a9f29d440c8a651afe35ec4c2896d128e360439687491a9e29b435a84ad0b55360e00f80c11a15360640c8a7514fa29946bf8d7b12fa267c454897f132626442f687dd0fa60fec3fc8a591106348452a843714a216b452680d519d135fe53a86cf1afa29b43a48c589afb1b445344d7b8f4a16ec6a985ad1af329140778a509aef0fec23e4d758e5a1c126b9c083140203e406083c4982b30543e04d639ac61f126b5cd2b0f81243e40c80a70146016c02f860f0cfe243c6a3ca750ffa296453c83871499243e53c8d6b0d9e206405380a300b6017c307867f0fbe298453e8a69014217b46a386d10b1e29d453684e90fee12b42628a8114ba18842c08d710f5e26544c1890f0b4e16e406a811f148935c605380a50e1a1c3c3c7874114e135ae40c80a70146016c02f860f0cfe29f42f68a79149a1f7c6b587a49adf08b43624d6d98661e926b5c97f132626446b54d259aa634945284d6b99aa35961f087b29a3b0fec2008d1c9ac730543d24d3988021f0a66cc6850d4520f641e80808fb710b43ed4ccb872a3364524492f926224ba658c01f0296342a4cecbdd0de9206640c8a74916f0f343d9482187ae1eca40cc99d14ba20643348a650b6a29e240cc8b71a72267452e85ed104229646b18a5114f229f405288190e8629c46588d651995206605380a50f26332c4bf881913221ecc1e88a551ad310dc3ea4ccb8d9e1e941c88cca9ac717b44ce8a5d1a7222dc4108a5914fa029c0528a791ad21e4c6b1897f103226443d983e1149935a653e874314e2359c6b18d6592fe20644c88d650f5d359e0528cb09ac71b3c3d2837f19971b8c52448219996294453e80a7014a29346b187d1084e1e4452a870d07ae20843da4d639996294453e80a5014611f41e687b31043208453c4d4994e21d0c3c84821931e20846a48a610c6235862da8a6499970294051842d08fe0e6c6b18a78916f29f469c899d14ba17b43ef8a790fde1fb452c8a6514ea18045308581116e332c4108d4914a20e6c6b14d498b0235246b04ccb814e02944c78a4d19961c343c8874314e235963878a689ac716e45224d6192de33bc3ce4d499a92353e3a4874314da1a2c5384d49814e02943c98d418dba29b43418a68916f184405380a5014611fc24083fb0fa2109c21683cd0f222954528870d06561ed44c78821116e24544b783b30ba21e7413d86f109da1c2c5384d39933a021c04186550c02195a4cecd39150229f44ce87e114f1267653c8d411a92294469c8a7d150218442f68d5314ea029c0528d4f0d9e1e944be897f104220644ce89910f821ebc396870d0f21353e05380a51a9d357e4a0898e9abb1ecc1018d5b9336356660d83429a8329e469c8087010619a432985dd14ca35245288a7d150218444018d531a82117c2348d5917e616ec522839f1aae29226acc97d104226743e284111a39355e36b8a689a8316ec6a08a449aab0fec1e684769aa70dd45264d51991e1eca6a7c7950f261c343968d4d8f5e352e64787c09a9329d469c8a7d14f22a043f086110bda) (ReplayFast.packedGroup 6 0x2ab472cc5b51551395e572870f15c139565a385f11671394e5a986d7157507560cc81d49ca30bcc17b81f49c9f08dc3664e4d969e2d846c8870f0d4d392e5a78cf316c1392614d8e030e09391e70187029c8b024c2ae870b13260a72721c6dd0d8539062b0855d093938fe02280410b5d03f60d180fc9c7b06e43334e3b8ac2133a67ec68b19f938b659f85f1166136e66dc8e2c9c7310042088ad89b731f147138db89c6738cc71bcb650e1e2d4a71ac19f029938ce5b28e2b16a538c66c88e2f8e1e1a82716caef19122b5a715c6850d4138a65af870f1699389e20887c49c4b15943b28651811e1952326c65101221932711c08d011219526f1c7710ef21c0a6d8c1a301f5367e25584e49b1f12a42724a15943a2852520c1a301fd0e3e1c78aa306f22a0a1c7c38f06ee2a1a51ec9f314f201b251ccb3b0b762a4a51acb3b0be22cb2518c01d05de0a7402e8016945b2b844ed8abc94532a3c06d8adc943b287458d85b9152126ee40c86071375289607a836494430aec3824a1d8b6a16ec5464a1992ce16d44ba4a1596862c942db8a9a942300c401a8594941b2b1c56185b515a1282602280430d9928163418a018436241435c85a58b4a0d5a4f5c70313261caa4f3cae912ba07cc1b149db84062fd24ddc5db0c12264c03649b3864a0e0c4cfc2030685264e38182c10e1526360dc838f08b5262e1008bee93071b4c6c7497b8fc6340a011c9ef004525d64eb897492e7274c4b9496f939625ba4b6c9f712d9259e4ef896692bb27cc4ae493593f624d2499c9eb126524c64e38930924b26fc492491f93ce247a48dc9e31235245e4e18916922b273c48a491193b6244204ac9bb012923364dd88cc807f00bc01f49798066378a4bbc2e71c45012e017804a804f026401b8026812b26cc04a401b8036025200cc0190129005e00b8094804728d40114975943a008a4b9ca19004525be508802292db28f40114967944a008a4aeca39004524d65208022926728c40114931941a008a492ca050045247e5168022923728a401149179412008a48aca15004524465108022919b2804011408b8116008a044c0890045011602280228087010c011403f807e008a046c08d00450106020802280b3233402c400f919a003a44dc8cd113521f6466887c810324940404813924a204a47ac92511e920ae492882a9067259c419481592ce2052408c9671021225e4b388969053259c414485f92f6217a407c97b101d21c64bd887090a725ec429484b92f6212a413c97b104d24264c6895c920f263448f48f3931a23ca444c98d111121be4c6886e9093263442448879316221a43ac98b10e9213e4c5884e91b7260c46d483f930620fa482c9931b3d07b64c981ec91fb264c48b48b9932622e244ec99f113920de4cf883691b3267c48a416791b2059a05dc8d9017522f646c88bc8aa324c42a848419262210247dc931123523e649889108a4f25b4293479d92f21e7246ec9770f39236e4b9879c913b25bc3ce486b92ea1e7234ac9350d2921a649986948b17241c2c548679212162a42fc9050b15154647e8550908b23ec2a8452791f2149a24ac8dd0929210646d84948667227419941ed90d207b241fc86b03d920de43381ec82cf217c0b340bb908a02ea040c841010120ce41f808080b320dc02c48319062016240ac83300b1003e40a800e9027204c00748119022003a407c80f001d040e1b981029b171a0c6c54cb5803632d25e3c03b178d201e01588069b5b1a0c6d64c938fd2324a626c68b189936ae0228db09a6f0e6c6d54ccf8da634da655c7f919552fa61b68cce897301145f440e38072038a182c09d06090c0e04e83028377026c0dd41bd813606f2065c0290195081e0158206841300ac10440e180720382112c03b0449088e01d8222844f00ec11344b5807a12d225bc03d0971129601e84b6894700b42514047805a1292013c027008d15b604f856c894f00b42534de3857a378a711c0a51c45133e02284ce8aff029c2bf40d38062034a18ec0a506390c6e052831a8643029419041d38146074a0ecc0a303b1012e01f804a97db0a9c5f641d5814607525ecc04517b12e660d18b9881f3010407c40fb808203ea07ec04101f9090e0218242847b010c11e40ff808203fa18fc0a5063d0846019821083af028c0eb424180860902122c043048908fe021823e841f00cc107420d806608326e4c0a31b9136362958d8c900f1a0c346868f001e0824403898b10d9388e15d831e9c4306e41c284569c3f01ac1fc4e1d8a1a178a70dc4cd0d992fe60e8868092e3264c4b88bf89c3314343814e178aca155c3c94e158f1a15643ca4e138a1a1d543814e11809213a2707c50d0acd38361b98bbe92af25b44ab4e0b8d82138a704c5ed0c2219e2703c049024d37de1a188a39306228a4a9c99312a520ee0b4847a905f37ec39a8081107626344178df70e2e1c5402c4991932225fa702c19f0789380e390872300d920e641c80809c0314043814dff85820a7a6fec6310fad37ee2fd8df987d21eca6fbc7b10f5e0fa41f385f900b137d617282e306a537ce20c8df18c3e1f126f7c0c907d20d126f6c163068920d602c8925106914d63c685350f2537ae24786b49017202c00748e5924a23924a3c98512da251c4bf899312e21a0c35a879d091e12d26f4c0590946))) (q (q (ReplayFast.packedGroup 6 0x16ec2008413082a011c4068863171e06ec30e85278a82199a023c5bb0802104c20a832507ae011c3e084b70ad61cd43338ee51ce912de4198b8f109a3b9406580b1015a236c37783b8808f16ec2098415064a0f5c30e865f1066205c5c7884d11ce3b940658715001602c4056804711b60ee4378852683d3104c20a832507ae20846fd87b10bf21a540f488a3103630046c38eb1068a276c0fc880d106a2054475884d0cb6198c5a785bb0196002c05888db00062e3c5f985b50daa12dc434882f0dd61f042a889a68d2b0f5c53b88a714cd07a60f486950b7627c234ac1e90d2a16ec51b469583d2268c1eb88211bf6104c20a81010bf21ec42dd865b142a1f043968b4f0e362d9c4068b8f18f63bec5ac41e987ae1a540f48a9b114e2a4a34ac87d0d2a16d44f8487d8b6a28da34ac9a312f61cb430d88210bf20f5c3d88dfb0802104c20a85b5169e080c4ed871b114a203440e882511262e3c013830518f609541268b590d9e32420f5c1f9175907a61eb81e9164a229c58e41e9880210441fd81eb03d2285c75a8a0e83d7274475a89c883d3268c45d88210bf20f5c3d88dfb082610542e083251e0e196c3e0882f03d20ee41568835111e257c142871d03d630ec4ed41e98f8210042098411082a0c941eb8f0b114a227c40e889d1e1a07fc38d82b303d204dc004800b1e1e31ec4348695105621f41138f049e1f020441e8869104e1acc78241e990b621744138879106631ec78281e9044d3c364068835102a21dc4498b8f12be217463d8137060a1c7400482030d2e089c1274f0b864a3ac41a28815015a217409b4f07934622ec41085f907ae1ec46fd8413082a0c9432d87c1105e3c1c1dc82ad106a205444782851e130024006858a9e0f104c2088415017204dc42d885d104e21e442f8833102a003463d81ff1d620acc11388a5103a3c16013824c980f3ac41568c07113d3c0e7608b049e033acc5544eff850a0ee217fc2ff15a53bf63428acc9df71b7462c4ef9898a1b3277bc6890d0e202a17fc2ff16893bd63978b3e9de707cc14e4e81882a3a02613c8ab13420d543e280d5184d3bc658b83fd15d93bbe44e89370d453bb6286870a9dc7026404e82549d230b64171824e9cff0b7c5d9448b89162412601c66108ad2e661aa8df51cfe038a4fbc2910e09251e056813710ba225c18142ff864a300c2e08a3b14f627d455c8b7116da0e2c5a886d7114e1e941ea83d312fe24e417f86110c3e187430d8b27128e3b4c77142ff96da0e2c5a882030dae1e944bf897d1826261440e8939114e0f4c1ea83cd16e20bfc58a8a7d13ea27dc53d8a3b1d221f143e08e2707f61054209872d15d63b545ad8cc70a7a2e645cb8e9497332e6410982390476093c17e8ee91dd7066423e4ee98036005c0214b9986d62e643664ee7868a05541da49478dae2c9c4be8c1314f628ec3e18413102e23bc4a38ee29dcb21644448285077202b409b4e9d8426093a17fc38b14f628ec2008e9d18c61f0c3e28b270a9e184430f82ff0f4a1b54771cb9716b50bfe4bf8989114222e440f82fe9da7080c3418ccf0e763b4a749c6850e6e3a4a17fc32508020f3c17f48a784061b5c4538d869dc3080c3544e9d9352207c4d088b91346228c1928401079e3a72621c2df18850bfe1a283b508aa388422b80ad02a60bfc065884b10793b7e2ae8d8c9dbb23fc2b64edb898a1b7476cc7410d853b5e1c58eb1864a3ac2615cc2b13653b3e077812098072d146018ad29d9316244074ec388020e446b14c0396e23b2455c8b6d16a23b3c101838b064a1b5c3d2897f11420d0c1e983d5068e0314601897d182623f449c87c50f82105420983ab0e5a2cdc51d8a7b16c63b0c3cb85d30bb217bc2a48bb29d871a8c352870d093e1c0c2ca84ed1d853b561018683199e31ec769c6a5171e148c4064ed18e3e01644b04ecf8c2e2cda764cec915713b3614081ec9d9703bc5ff4ec996e22cdc5a886171d921b5c5b64ec993ea29ec51d8b6d1d23080c342838b0f4a25fc4be89391142304c3518e911b0d3b1e5358a2b17653b1618282549d8717b42ea4ec181de16b275fc6911d7b161c4824ebb8432085c5c84c15982a1e9275cc3870f493ade5cb8bff18b215940d186529d6b0e6c759c0ef06c93ac61e98eaf83fe0d0a756c25504a607741134eab8b12161c0988b909d5313f4753c3f510593a9645d891911e20eca751c81f13513a864568e689d3f0bfc5d94e9d868a0ed4710845702a602b40bf81370196212c42d4e9b88220d5274cc9a10f813a5e5a28b6d1d2b16d45934e938d462e3c388880c9d231f143e087350e221c4c1ea8e8f882a104c5d94e8d819620444264e8b8e1a333a744c13317593a1e42588309d0b25a439e4a6194c2006c00b801912213a0e19289049ce739cc09a44a58d1e1292740c41310a939fe429883c9cfb24144d04e7b837620544324e798d06241273bcac50c262b0a73ac863037539c63438e70985f10044d98c2f0f8939ce42c8b8e9ce31a245c84e6f9cde0e441c38aa09cdf2a9c1c58ac09cdb39b41bf838b157939b65508375154526ce1e789b29cd739ac7368b2b0c422c6a736c6170c362c62735cb471652184c59c4e6986560d4a733c28d0e0d39965a185f11669398e324864b003539862ab856109d1397e1fe83d108a9397614d87269cb7) (ReplayFast.packedGroup 6 0x3c8e7408ec101de16bc214842b0ac21542772cac7158a185c3e2840107f6389c55e8ad10b762b047728a849e430f643d882ad07653c7620a8413171d3b0e38d898a9d370cac74d4e71894a0bfc56a8ac715a239c44d1881b1d863c5e2dd8a849d872b1c5688f17154239d47618bf3158228341b68f1d1cd93c7e21485509e3b3a047608429085618fc2a84f179542184430d8ac31e2e3c6e36a8efe9e2f186c561861117e616ec7368ec1150939c62528ad105fe2b5456385bb1ce13c46067817a876f0ecc1db8331026d3bfe5cb8aca9ce32b445638a851ce230c477f86110c362b0c7608abd1cda0cac2088c269ce32a145638e710cb63bfe71387c5157a0fec2008ee5158139c65428ad1158e220c5608e711c4e1f1455e83fb1dcb0e6c740ceb3141939d636b8ac89ce32a1455086110c362b0c7608abd1cda0cac2088b9715961b5410d8bab17e50ec64ca898f11b2174c2e881330762152473888da9cab0f440dc84568aa3293400b801b003224c2252c2ff0aa2129455d8f111576395441089951146276c5a948698b6a2ca2252c55105fe21a42528aad15563c3c1fd841115462adc73a8aac894b21a42a882ff071612945a18f0f16691296434838b168621a41b6837107160e2417f855103d2104c20a83fb064a2cd473289f1146e29dc5748a9b104226544c78c8711b2304c3e08eb3164a160446d85d10ba615242498133171e20f4740880b11da12942d348698aa20bfc7728aad15563c3c1fd841108022a8c55b886915593b9617f8ee51dfd17164bf897d1172304c1da85c50f893b962a882ff1e2e3c3c4ec8a5f1dca2cd478ccbf30b6a1b3c36a8b191d6e2cba78bc4111e2617c441089951146206c4ed8b4f1e2b2fcc2da85bb0daa2a4c5708b1d1d962d22789cb3507ae229c5964f0f8be2185c4108c8f0f8915462a88abb1e1e3c461c58b6e8167061c05981369e1f154417f8abb1e0e2dba786c6830da61a92783c3d7114e2d4a2a8c2ff0aa23c1c5564f0b914622ea783ceff07162d0a77fc6ef1685310e2fe881512411bbe1eb88a7167515462e082ff0aa21bbc6218ab71dcf0db45248e6f1cda0e3454185b515523b0475986430c7e10a400d80171d63006448b4c439382291c19283d70d2a310c3e289a31342228c61888b91b0e0d1441083b507660aa40ef80ad0bf220c441a881510e2223c42e8209026e33cc03d828498871a545038a47064a0f5c30f861d1e0e26544c788a3180a304c1a283b507661f0c0568c429cff0c944bf897d114222e46098d8707661f0c15b8e7e8ddf0c941eb86ef06e20e2c1c481e90f8a268c4d088a311720ed41d98c31064a0f5c4108dfb0f6217e41568c0793e229dc418884b169e080c1a4888d815a032a42fc01912b907a657481e915351bbe0038695864a0f5c77340078b820c941eb8695132a263c4518c05182630046c38eb1068a0ed41d98c630f861f140fc80ad05be187c09b885b10ba212c44680cb050a1bbc46d885f000e3bfc2dd8a768d2b0c941eb88210f6217e460386951e0e1f144d189a1114622e4600834513b60ed440a80ad109a032c2dd8b4e9e0f196c4104ee79bf626544c788a3180a3b9a782cc31184d3bfe30e861f064a0f5c77f8995131e228c6028c13068a0ed41d987c3018e310a77fc61d0c3e0c941eb88210f6217e4603880d106a2e3c4af8eff0f86268c4d088a311723c2c1da4eff864a0f5c39b82df07661c7445d88a313b5301e1928c069ddb3a1c0654ee5864a0f5c4bf897d1862228445c8c13104237ec1da87c50bf2187c78545518aa2240c55b4e7586da0e3432f8a8292071044551840107f621a62dd8aa715060e6c32fc5b51e01154617f83a7008e0e241c5836d0802104c208841507f60c941eb89f314f228dc53b8ae916262a6c0f4865f132a263c4cc893b11463014609892f0f821cb44f385ed0c0e1824434806d00aa154440b8903169e080c1a48e4d82b615b4333486987120e2c54d8401162610445748413082a0e9c4348e7493cf2ba453c8b4f04060d240628595093e12a469b836506c6039c4f3895d047208d47268eed003139d60f48a77146e29e44f989f10c0e182403682a5101a15445c748698a2a015c1c5841115d20e2454d81e90f82228c2008b1314ee28dc53c89f3082610542e08325074e18240368551096e0d2410188688aa31f0439a8b6116ce1c8c2a844b7906612dc4268ba38012032a434c38b169d1bc618b87948cc71cbc5ac465f88222ba454d81e908022c4c53b8a3713e2104c20a832507ae0e9c4108dfb0f6217e43868b4f1c96080c679871b101a20544168b67171e213444385511346268445188b90692032c00480ad1dfd15463e08c7b0e5a2d6436e878d0d8a1c14174831704720a720f4c6110c363b045924047882207a44ca881b008e29dc5278bf30b6a16ec36a8a5b14863b2c535404787ae0c940f4899511460d144ed8999125e263c609881b0826104420a85c1169e2fcc2da85bb008e1b5402a85fb02b6154432f86670a822e8a32fc5bb0b6a18445708b1d1d822e5c54a456b81de048a023c995103610445f985b50b761b5402385519406283c50d8ecb1455011e1eb89951146361c0fc89db064a0d147588c01133224bc4c78c13180a265c2098415008e17e432d8f0b101a20b43e083b9171e221c39a8284808f)) (q (ReplayFast.packedGroup 6 0x1f0439e86d51daa2d426e7c97f11421f041c584010826104419287390a9a373c5a88203068e03145758b15164e3b3c54e4dcf87a60c944be890b12fe228449c838b1ec22d4410186d7068e03147b38dcf0156169a1a0c38b1e7a268c3e0895512320ea41d583d307aa104c20a832512fe25f449c88a11e6e0d0478e8e8f102e25ac79d87970b12161c40581f9106e3aec39e84f10df214942ea434193461f0448c83ab0a9217642ea87970bda3d9406283411ec53cde4bf893907a60f541c584010826104420a83251ed20314063834116a23cdc7b34f6992fe22847b24f67930a20744bf89391ec22d4436b8dcf120a3bdc34488771126089c182824e9b9f1e5c6e785949ecb0e2c192834704062d427b1c595093e2d4436b86a49ec3180459b4f5f9ea22ad27aecf5b07652f3e5e783449eb7077c15482849eb318b476041e383c608227a9c8bb13463d4a7abc68d11b53d560f2824e9ea70ecc37487c29ea33d445b44ecf83a23b3a7a8c3d716ce0e2c4538b4c9e9f263c46c85d09e9b22f44cd4f4b826604bc0654ecf87363b3a421c1d10cf518ae421862a9e9318e431a8ee89e8f24f44354037806e00ec513820304a13cd6771820314cd35ee0e8839b08f520666bd80a3014e20643404f1b83a2349a411c823004d3c560138f0784aa094416a83049dff0e2c1c18b129ceb2c345cb8b04996b17ec34ac3db0f650bfe7a38f0715aa2b1c17f88030ffe1a5473a86110c362b0c5688aa11e363c544be8ba718261f0c65a8abd1cda39a410d8efe996b1cb465a8acb0e5e2b342d585ad097a130407a80f71262154411a831108520a5c17d4f1b9e362a8273ac6950f8a268c40d8e751e2b2b445508bf306da39b41ca8f148d2b2b4456386950c362b0c79a8f169d030adc3d843d987b21ec265aca4d0dba131465a8d0d0b6603d4498469588222af41fd8aa11cea3a044be8c130d2a1f02740cad11d022fca34ac411157a0fec56886951d030db41ca8e8115091a562088abd082610541fd844915a2292c5058ac70f4a25fc4c28c31103a16ec542839b0d2a1ce441c88231122009c7a4825304a20abc1824f49950a2af4109836901de283234aca8508222af420984150892292c50589c515961a5441c883d1046224443c80271d5a0c1402980571e911a5636e872d149a271c29e86c504721a527a4c413082a205c747896b07b21cf438b87b09ceb2b4473a8aa09e8f3c1c5694f1f88563c7a79ac3fb08223ad455e4f29843639a2791c68f042e1ada78aca851e462832783c00715763c547838b6e9a87350c3334f19835224bc3334f0787163c1a78ac00716e13c4e0dc80ca9dcf02ac0714ea185ae094a432c865037939fe45183449c9b31bc4104e4b98de0d12603cec115cd28f63cb86a493cf1c6425144b788021f121d8c5550afd011e79a85e2800f011c55b8f29000e0dc4574838915360db453b8a3713e22d0c0f484b7166a3994787882107f61054209898f1d66304c59287c10b020ec45a744b7808e2adc794800716860e241eb8325096e268c4d088a3186222e44108dfb0bf2279c7908c070769279e02382ff1e52200c55b800706e20e2454d836d096e268461888210bda2d0c2fc83d70f6237ec4d188a3127629dc4f887ff064a0fec4f38b4f0406331438d8349120a20c405886ef9096032a25bc5c1008e2adc79482ff1006001c1b88b43071207a454d836d14ee28dc3ff83d7064a1f143e083fb082a104c39686ef104226544c789991276228c602892f13ce181c3048a3d054a2d3c10183491c9620e425b88ff00aa3932725c3170f821cb43e283fb14f227cc2a087350cce2d840d48e0308ee0afc382490384062d3a377c047156e3ca417f8803000e0dc45a1838903d21f0439687c507f62ba454d836d0ffe0f5c19285ed0bf217ec37789951276228c4f346ef969e29dc51b8a7913e627c43d88e4b0e1a1c6c4068f1d0a7a31ec5ac86dd0d8a1c140f98695847634dc774400796862adc0038e651042265445189db169d011e7948047155a0e2c3774047808e0e341c58a831cda0db4794890315561a54787490387163b9a34ac3fb0cbd011e79483d7008e268c4d088a3103630c45fa8bf30f621a745578f29008e268461888210be2268c40d80071e31011e7948047140e2704523890318c61f0c3e28c471552184430f86950b762fcc32d8a831d822e5c4108aa3156226543588ea08d2b1a541eb897f186220843d885f91cfd011e7948f150c2e3c4c003c0470d2a011c0034f1587ae229c71387c5008e3c4c2f88821132a206c78a4f45895a2e127a1cb611e831a145a74f3f879e3882794cf291346206c55c8b6d07163cf63d286d716a13ca67948b449e77174c28d85d89e533ca45b64f3981c2169a794cf291c4e0bfc4018aeb0b762a741cd8a9d1c4e2bac3e283fb0b6a3acc5934f378daa3b52749c7351d253cd60cf85e89e6706ec432c83310c93cc611d86cc9e5f13b43814f2d846a0d8a795c16b017e034a794cb6d0b76186c3088ab9153a2c9c1c58ec1172e2bac5ad84111e4f1b5410d87a5175239a2792c3251e493a4e10186d71d253c961ea8dec9dcb14944064e7183f20d1a671c32507aa338a252c27b0e090bfe17f84a515aa39c45638ac50be22a845688ee51346268440d8c3111062b0473a8bf3141a16ec1b68e6d150a) (ReplayFast.packedGroup 6 0x444ae83230066274c1b78ff913f61fa4310897512da3c146b24ff99fee277c4e58015002600444ae803313a625b43f78d3f01aa036c61189749fef005400980110b7625727e4c743004504160d4867a806700cc4f940bb9c961ec2019c9c7020a272c7e489fb002a004c0088033122e02ec4f14ff5879a3fce2f687b29fe31cd441c40bb802a004c00880bb12d9124e2a485d88177080c36b837506460e9c4dc80250fc22fcc4bf897d131224e461888a118262e9c7ba834706860fa47f4882d1062215c4718feb0926031c09a80bb0f2e3fbe3528fed8912128a7f5c41906aa063c3e24fe98e323b847f3c5210f5d124e1ba820306461b5c5f9897f11420d0c1f48347074e215c7e784931f6f02b409a44938fc20dd45f9897f18623dd4012832311420d0c1f489b90f5e1c64418884b12fa304c4c28bc913de005400980110e1e24cc7db870d079a0d1c5d380350062032c05880ab09260d5448883fb0e060f142ef85949fcb2444300859481770c8c4d88025120a3dcc343880901ae031c05d4fb18292179a06cc41901b20d52019c015002600440118015002600443718033073e3ec44924fe3806a00bc7d74fb1806a00bc2dd8fb09faf185c3e285d307f63f3609483c4830f0fb440a88c0820b04140c34cc3873e3d920c3c011002600544b64105939e3f244e58fcd138e27ec208832b137226c400a8013004a00441eb8fd712ba1f840828345113e228c6098ba7180a26545f18e27188e0d546fa83b51e4220843d8818f107214940ac882c820b0f5c208832b137226c47e78821198626544c788ad182630141aa8e27188e0ed40558105030e16745cc4fe18bda16527b2c031005e3d927ebc031005e0db41b98f65137d3f367e489fb139e272c00a8013002224c44ef87e31f9a20847e7c5ed14213f364ef8411065600540098011131e30c46098c6312ea3f5c6134fc99f9e3f242178431012a192431d89f30022004c00a8a189f93004400980151f923f343ea4fdf8a923f7624384fa916f22dc1e24fdb853202527ecc8b106ad3f5e1ba895c9f9f3f247e74fd188ba19ea7e7c013002200547e687d287d7205446083ea9f93005400980111f9210c47e889750c963f3a7e9c1491fa617aa7eac6470bc53f4e38083ca9fa33f242cb8015002600444ae84311fa21f5c31e8a189fa3005400980111f993f3e3eb8fcd8ff2008a7e5c7a5113a25f27e4cfc9002a0044009875100453f2604a8013002a00443a780229f8f10546f84fc588b2057422a4fc38e5a1f1a7e0c2311f7f0c3417d4fbd845e10a41b44fbb840a0f741a14fb9882e37d43e14fb793720054009802500221cb43a087c30f82247c20b8f710da231b27dac2990e093ece20383529f5710b461b4033805e00cc7d54fb193be3ebe2be84ea9a231b5c1018d110f493eb60cf83c69f570c6413c4fa98ea21d3c04a4fa78d0e1a244044f3784063cda7d2c031005e15aa7d1c127024606540eb43b189ce0ec42754fa1913a263a7cfc55d0bd13e760cc81d69f371c6c1f187b699b3081466c4f9984361a341ab80dd101d3e5e03480670e513e5625884b317213e4e458879c9f230fec1e24f8f828617a27c6c57d09d13e2e24b84ce9f130f2c15f83f89f0f0f1415f83ca9f0b064c33c42db85b607941414f8387c20e0c1018f809aff101c1918d7f17ad3e0649d88a31eff1a8c7bec79906853dee21b83c29e8f14642514ea99e8e1a82375ca650032005c4b3449391fa24142e985d709261bac311851d1d513de62f385eb02f214b40364f778d120c9c46d4f7587ce1c6c3d84f738d120c9c4824f71807a20347b54f6f8ff631127b6c19b01f13dae2a58191171d3da61aa82e106ad3d9e063832906893d8602484e69e771b5c3d24ebb8bda184433b4d7b8032006c02043419ebe0bfc1d383411af60fcc3fe83d708220fec79d88a71d762ba279dcf5f05fe0e9c1a08d7b07e61ff41eb841107f62b8475dcf3b1d763d8279dc3a7068235ec1f98f5f1e760bfa7b2c1d1024d3d8e3118c7a9ec32a6c54988a78716229a79ec7410d8935ee1a083d7080235ec77f8b13114e2c2a6bdc34107ae100420883fb1ebe0bfc3fe8d7b1e771ff440c81010096373e08087fd10320f5c2be8f3d132a268c41087b10bda1c3433b8681142218440e781c90f821cb43c88311062e01b42558d9f0b2a158400b80d29af7373c79d88a71af53cf61c488a31036276c5a78bf30d9e1b542dc84e91692131458e4d7b95d235ec54d4f3b86da0e2c23d81d11535327e2ba8c9e9e6f0d1c60b8f0c9dab188c3e04ebb83a20e6c23f82c507ee05e42be86809ce315ec3404dcf96162b846bd8a9286832db47af82ff06820e2c73886110716100420883fb064a0f341ea83d3147627d45a882030dae1e944bf89851272228440e83471dc62c546e787fd018e326c7b086231e3a3a3c77b86a30a461a921a0ca7b06813a4e4bf87a486830bfc1a0838b1ce3229c5a84dcf95d62c5454e87fd1af50eae18b879086830e2c51d89f50682206c79e434187163cf41a089a30f8224641d583d307aa0e2c192897f127222846e78e931e3a3a3c4248f3b0b12161c0658e7110153a4e1c585490bb217543cb85ed16a2080c1a380c51ec5373e1a089a31b9e0f4c209841507aa25fc49c89a30f823aec7498b509d77205c4b5897f1272)))) (q (q (q (ReplayFast.packedGroup 6 0x408614d8708976b1bf41658bb50e4d3f9621c875b0fb93f8e29c817900d93b262c38ec88d971b2c174878e9fb72ffc5cb81a30c6a3ca43a68efa9ce717642e8818902b239ca7e7c93b11463df43524fa58dbe3e7e11886c49ef310c43eb4f658ebe3d2621787d49e53294400c8017003625ba78dc3190f29300e601865b0f65300e4cd881f18053ba63e18c47030a0b645c74e5d9c922c543f48b709c931f843f78b169b432c545808da115d5391e2be87fd0d0138fe016802b0d51388e02c89610e39380e34d8f7c9bd33e7c2f34dcf948a006400d8017124936be191836f06a535ee0bb80d299871f5c6d8836a97a72c7c7948af0802300447bc4a1180223d22504c0111af527ee0088ee893e7004472449ef80223972045c0110115278e0088e2293bf004472349bb802226ea044c011011101060088040811b004404640438022010a4ebc0111c7d0116008804493a70044504472780221c9a4e7c0111c05271e0088bd280db004403649c3986224143d78dfb091217e46f449bf8c421f022b5c52b0a21025615e829c80cb0dd41918daf0f4901861f087b6806b086474886b680630e642108dbe805f0044021804106460c944b78d85122900960fe8327068d00561cc8368802703dc1b24011805e009400a8013002200c44df895d006a25d47d2839b13a61fbc4b64035802a004c008895d005e25b43f7806112e500c64f98011002600544b689cf005e00942dc87ef0fc225d44b9902f13f500be4e3803513e60db40128031005e00540098011070e0e2c1c68973138626fc2b58cc2806b27cc0088013002a25b450885ed13c600d43d7899510363cec4e180231fca273a01ac9cf13c627bc01a820313bd00d601a89d700c23f3c4e94061939e009400a8013002225742dc89bf07363d9201ac011002a004c508904b126625b403089fb13de1c344e78601004a00d401780651f9e25cc78d89251fc63f942be86dd122e13946e784c1122a025428890391fb61c227e7c9ef139e41344efcfe51385273e0128015002600444ef895d143216ec4df902101de0e6c7e740618bda27bc03089cf1c9b39345fa40618e86009421b87d50fba1fdc030504d802200540098a110bda278c4ae86d70f4a25fc6188d6512d9412e4f1801500260044387896c9f6b1d5c7da50498ea61f52823c19b01f541163b6867ca0871b7c633504187ba08141a54c5798ae36b281fc3010402093a81ec3cf064a260a81dc3e50bee1eca81cc0250026023c07b900ca06f18943e2503581ee0daa819c3e901920d2a313c62718f54016802823ea06305342f3502f885a3dba802c2f7200940b639787c2a0570bf43c74095804a10d42198094a05312b46d650278aea1e2a812c40b1765408e31087c4a0433e94012501f8a1a1d14381501d8bc615943814185830606143e2431f85d60c7a80dc43720331f743b887d6a02f0e6c0778c68a02b10dc3ee4fab8ff23eaa809c1d30cfd404617a823ea01f30c4468500d847e0daa803c7f9200d402e0c88542a013072433c5007885a1f52661c015002600444eb8a190b72330c4df42d585c20b520eec1e703ba0d0a16ac2d508a93fe60558bac80c30184032860f0bba191c3228bb901293abe2f08702804b00944e342af8342065c08f410387ba3aba019c3dd06860abc22a402580220054009803313ae00944ef85b512b9018e3a18804806700cc08189bf004a018c0768fcf80c200c401789cb823e3e742d64063804a277c08189bf0066274c4e58061006a00c40178015002600440eb806313f61fac2038595023e25b42f680d51a7d3ea636f86c480c70094031864100c200d401880650c1e16524dcc299079526c64188871041124462a586b480c700cc012806103ae018c00a8013002225b41fc8fcf0066274c1f0802513be1fc408189bf13960c8c1b78031005e00540098011023e03544ae8355115622b44588c311142234c4c4834308ae1e9433287b70d3a278a012c103137e00540098011122225d401289fb0c6e26e44d887df13de3ea43e949b180c6018401983f9004a27ec0088015002624444ba8637020626fc4dc89b11f9f00cc4e989cb00c60054009801107f60ff448a83c31ff21f724dcc031005e071c076811e9363272c01989d30022004c00a896d122225d401289fb184603547e78d3e804b00cc4e98011002600544b683e1020626fc48889cb06460dbc4dc89b1006200bc20387e5004a0d5406a811f0352115c46988cf1146304c1a287c3188e3fac0558b98804b1f941f089b91362009445588ad1862228446989a317ae35941a1900108ae1f143e18c47056e14940af82d9030a2eca802c2ef0e092ee614c8bb8a00717b433d500187c21f9422a41eb83fe07aa7ffc63b1ffb1fdc3e94ce186de0ff46704ff985e602543ac829e9fef22441814fe5806a00bc3718fae9223272c191803313a60dbc00a8013002225b41f08a110bda1804488858112ba278c3f78cc9132a228c40d88db06861a643d241039f9e040a782c7c5188e18aa081cff713be00540098011006a00c47f28ff713be0054009801112ba040c01989d31396101c4fd8011002a004c1fe891507f6040403180610b7225d46118f6d07f20f12081cf0502063fe44fd4103802a004c008895d139600cc4e987e91912040c7fdc3e112d93c164e580150026) (ReplayFast.packedGroup 6 0x1c3438790590f1d295653c805f15021b3c3688a6d14ea33b476c84c519ae297202dc05b0d9e332a02dca791032299453e87ed1a92021404180870aa2016c52c8a5512fe30c45cd4be9893e351a52ac81914ca1fb4669492787c23e0c051c9950f61017649e892680b7017c5408087010a020c2a88be91032299453e87ed1812291402d839f14922954749405b814a028c02e805b1ac2120252ac8a11862352402f8a8113b629543d84d6784560d8a680c3fd1a01355649c88a11efd332e6658a749a93017c5408d4914e935062f083c49a4b06e41f08d0988ae116c16b830299e31d0c3fc8cdb884e1f52604c81918122992665c05f1502029c05287930e86359a52aca55079a336a604c5bb14f12e0e191835694e310b465c48cd893e13aa050c7491939017e05280a1010a020c0438a790aa235044bf897d11422e9c02f86cf0dae1b444668b83149229b45288a4519960c8c5388343079a30241aa835707f610441098a5504e625e41e14c0981aa036c5ff8a5c94e3017c5c18a45119a294453c86d114da1b5c52486cf1a8225f45d380a7014a02840fb8d0904e6084c67880db1811017e53c881914ca017c74f49818e762f8c1708d7c80bf35044be8ba712fe228449c8087010a020c2a88a7900be296440c8a65014602842da898114ba349c6928a51064635541cf8a4904060d1c0628595093e29f43548f0d0e1e29b453a8edb14e1355605280a30142049409380d520fa35541aa4d41810e0214041855114f2206453287e70b7629145c187a50b6a349452e4b8394f2017c52c805d0d9e1b5c524839f17063422690c3231c19330600f80d2915335443e1405f9152017c40c8a650fd629e46608a6d0e5e16d42dd8a5d148a348404bc0ef012d26de15982b908b5025e3688cd312fe228449c86830146028404b8085010626dc043811f024a03141ce8551208229241018d111e1a0d2c29183df07c23b42660ca7900be330452e881914ca16ec7658a449a370ac418148a980be22a4466c8cd14ba33066608a78919b233453c4b839a82083a466c6cf0dae1b445248b8314d922a640c8a6514f216d440c8a650fd629e4669897d18261f0440c8a650fd6017c68d840114aa29e466983fb130a2f2452e88a9010a020c04386110c2e29842f385e3029623340778e9f8b7629126bec6830d6d23362d9836b095a126c10986bb119a36dc5364d798472356e10881f49a3729e468d8a7c99a720645328cd30f49346e40c8a6517c6268c40d8bf319a716d468d49ff8be236024a2c3911e75243e20386830da6086c82d86b680bf29444878a49080e206453287eb08921ee405380a514fa017c4ff870f14ea29c44a28a4d90061e424ffca5114fa243c5248d5b1499017e53e8a51121e29241bb8407103229943f589ff012e01744db805f0e1a1cac394894514f2334c4bf897d131230c4609881f0f5e1ec46f98c89188e05942fc865d07c63a7c22c4d5b86ee080c19183e11ab62f5a4a2c72d0e821f0c53689a30d061b4c10d89449a471fac2f88d23191e1eba6a0c0a5014209e40f7827699ab09e413b81ef041d243e53a890f0e5a11243dc86e319a9348e3f586171911335640c80a7014a200c3c94cd3903229943d286d10b6a29b477d8a5c921f294440c8a650fd6029c0508a7906f6243c4d1881b0f4a1b3c36885b514da302627484c514b9243e528840717c629f240cca790146243c05386791032020c0438cd3150235e432b8c091a423352604c90f0146029c33c8cd3010e020c5408d790cae29a453e8611103241d453a87fd14b2348c25685a9098a29b46be8dad17e6084c4be8c1319121f146048a509a47206453a890f014e334c0438a811af229a453e80a100be13946c784e9093e14443678d410ef21dc45f9897f12721a843878d22a0ff057c22b507d818a0d14526507b87c241e61918344a0ef0dec1ac50758fbe2062839c1f3079541c639d8be2a0df0f443d8506d8a1e178a835c4ed0bc535e605380a30cf218b46608a5c9a370dec68d83931af22972834c2b308a9098e1b5826306c9419e5e886a4a0cb052c1e450638e1e1a8a830c9010ad9417e8078456a0bb052c2f4505b9a561f0a6a4c0a7014a1c343878d48a0b31d0c5384cdb814a028c66d505586e2260a826c3250712260a6b8c90511562efa6b0c47f084e0fda6abc5811cfa408a66bcd6119822a04669ccd710313306051904d19a629b42dc85b5148a299440c8a691302330436787a31aae29d45248e4714b229f46b8905501aa41645288d7f1499416605280a120af08cc1ce8276a0ab028c05080850106021c092811f073a03142a88a5106460f8405d4d47818a165268ec127024a02f407f4cd38b6a29945348d47103133062cb904d1982334c526904d1a393abe3528799068d33062cb80a5014602840428083010e1e941b685b9148a049c09280cd0aa203fc1c3838b14b229243708cc09a8f3abc6a3490f8c02243a757d04d1d5e2932829c4e91f1613aa828c4cf209f126c3814eaf99a6165c68eca7d12fa304c4bf8c3114b21ee405380a30106017402d808707c22f5c6b28cf307f21c342f68a710cf2184432b87c10f8a1cb47578d1c9a8f413436887a50b6a29946a38818a09b1f7c3f3881914c9412e1e88ad6a0730c643c645a58f361692817c81f08a940461b3901106c9)) (q (ReplayFast.packedGroup 6 0x438c56a83fb215a2b448168acd0e0a2b24368805b0e1a42b48718ad5055e25f460983fb205a2b344bf8c3112722b2456986830d421ebc24f87c5159e17b42ca86110afa273c0b88678855f2b4485683ad0f4a1b3c1578a850b7616e487f8ac71586437c17c8ac918b21b4456542af9e3e2b4485683ad0f4a1b3c15790f5159644163688ac8a2070bac3c750df8aa2437c87cc1a10b5943d602d8c59172e2ffc17c81a521e90abe78f8ad1215a0eb43d286cf141a2b2479d86d1159e2a84565857d00923a7c27585510b260aba78fcad1215a0eb43d286cf1e3e4164506857115923cec3688aa11596012426184e89e3f2b4485683ad0f4a1b3c2b28e612176012456586d515410eb602d8f1f0122024c87183ad088a2b4473790ff150a0db464c8049141a15c456786e309d6164c2558127024607341b0806d062a09da1d6cad11e3e43fc542809106da0eb473690f9009213042d58e610dc62b3a880c6351d810eb62108abf15a23c7c87f8a8506da32645618a0d03a215c45648ad3220615841d683612201440e33f87fd159d0eb68718ad507f642b4308862f0aca1f1456286cd134216045658c3111fa1a0c6ab8acf1c8e17b43d983ad0ba544062b881d1024204941b380cd0b26164402484e30cf2391c3728e410472023264cc0ef193143fe2dd85b9158e2b0c87ec63520b13c7e5688f1f06da2b4487e81a1032e04940248e6f1a6e39b287ec36d15a2154453482eb21fe10a487e8e6ea1ff0bac1b68ad11cda43f67ca8acea1f71cbc5664f958dc63e5287cca0d03a243de0248d1ca1eb03a45044f1f950a0e4c1c08ac11e3e2af2879c381157943c60d2819d0bcd43be3fe9038a1c74364871863b0c922832875c2fd1f89439e024826ea1c743643e881a5215a2b4487590e30aa22af45608b7705e210e455f90ef159a1c143868ad320de265440d90e70f4943be56990d9034a154421c8abf21d62af456890e316ee2b0485683d121de1e944bf8c3119e62b22877d0d90fa2439e8738ac8a1db21d443650eb887e10f42a850d9a1b22b3a870c1d10cfd436686c82f90e9e1f342a8819721c2309456350e18cb2438286ccad30fa61fdc3fc90d921c32b1c56885bb141a16b454285ab01da13042a850d995822b1c1fd8ad1087a10e455e8abf16ee0cac86c88ab06aa03542d68a0ca1b30f448568c311172220c1da85ed0be204a486c4fb78bae17440c58fb6a15b2b443ef90e115aa2b4c3f787ed15822b3c56390ad086210bc2a8863b21d31d3c3e950e795a21b3c36890bb159543963718794a15b438456a87df0fae42b43ea50e3886210bc2a850e195a21f8456950df8c6a18e42a850dd81e6022286dc1c70cfd43662f38ac4a1af26845ce40e581ca022286ac2ff157d434e3a38acea1a3068c0d28364a19f0aec18d50cd80b619bc0e789cf0f21432e1178cb8a19302dc09a50c784f61bd2862cd39191e41ba861c0f3028e030a860c5ab158542fe11d86c4a17b24144d087c89a97352c6c050bb834a1b1436190b98ac229a27dfc1ef1f7e08425dac05b0296050c0a4850d0a0e143c2a8806d12620a5c5da870505f2394416483c2a16f20b44438282a16b18a43e2818d0b4d2ed602d850f0a0e050c0a5806d176a022a859d06f191e12da858cc1311b21f143e085d105ca152466350af846e07d2856c5650c7a1d442a84e2f8d0a38ba855cabf06562af2854c52d0a2533de1b78cf6a14f3e843d750a595ee080c5524a2d945a2a8a851c1a1088142862f585e302de053284fc4e30936133a84ec0c10299426e02d87d71f7a1f4a84cc37907fa395284bc05b002e282284ac4d509b214ea849c5530a5215fa848c22f06c5423e0eb81d902e20124091508d80b60a64393508b852642260bb83f8a10f10f484050858c92420e3ac87d2a1031d6c3ea507d85f21d8283ac64920b313042d5504780b6006400d801712d93f667ec8c44a07b1d3c5b44fd980b618dc2d687d30b563ef60d08bd89f4b012413c4f95809209da7bfc2f713f53db607b85ac93f7016c4fd4a058da62812787c7e31e1d38c63738e3099b31c4c66c4f6b80b605ac0364341848e0d027a3c03d1f29001e3dc80069aff0dbc6bf4d118716344272ac7f11ca93cce04d8f329d8f27947634ef3870640f2081c3830205262e369898a9c8b15947224d058d163412761c6d31d853a7e3a68fa49c1b00f47b54d618fca35926a4c7530d9934f61cc8fbc99db121c7a34cd785de3bca04ac1f10129332e0608f6c8aab139c2aa84ea9943016c00c80170036247a62ac05b0032005c00d89729813328453e4a818182411a53ec05b002e006c00c89d294f3068c1b54a75956e08cc5ac4a6d819a030a534c05b18a927ee00c89fa94cb0cac1ab4a5d882239a252cc3e114ab0dbc69e4a518652032a524cd8d0bc5291621b836290331f8c3d740a587ae02ea02dc05b14d1025e30e8c7a810f0f5c3d84085856a0ac412740839fb2252a02fc37104063b8460b8d8680b7016c53a8a7d014a017c5408ccb0e1e1fe452c80850106021c2a883e100be2a0402d8a750ff2296453c83870ee229543ef8c09148a206453285b514ba1b8c77d8a4914da080c032809714a1334e14d8704814b0294665c05f1502016c3fc8a5914aa1f7c53c80850106021c669897f1862029e5cd8550814b017c54080a7014a) (ReplayFast.packedGroup 6 0x39c1d251b3833e0f2c45f82bf053d427611d836b213a16a472751b1802e008a8d7c3d7010e46b67a683b4a35703bc2d88c450fa610fc5ec51a981de0e6c1b451a7913234228d2c22f06d5468e1178368a2631d7489851a184662fea8cfc0eb06d13ea63a48fa8a33b143c381519b81ee45aa84ed03506d642748b59197008140d621f9034a3330f8422b518da31246328cbc4cb0d99465621083c4a32708cc1cc86df23233ef46de518f85d61e428c6c1a50aca0be48c5c017003624d28c4c565034a0be400c51878eae1d5484b51858e961d3484b51838f261e2c163831aa30321c4418517f8e921fe43ec502fa05e266a8bec4cb099a005c022517b82e6074a8bcc01b002e00644ba5177802e45d600c8022a2e72c143f98b1aa2a71fbc5ad4e5587a239548a988d0a2e330c46ee516f8d8a08ec604516d8dc21b1a8b5c75d0ebe425a8b4c8050fa542b631990aca2cf1d1c187878ea2cb0e7c0e88120863b0ba418e4ff18e6e3fc28b1c39b18d1458621887d4a2bf1f9c00350ed9b3a1f543a790968643024c048806d029e14347fc83210e4a0b3a7fcc7870ef20b3a772c5e70bc6050c283806c84930f8416a8455068600cc124822521da0822359c7e5080e1acc3468ff885670f843f288d3132a268c800845717ae35941598ee902be3b928aec3e111a6265422b8d650352400a8adc99319ad314e22a8c53068545668ac8a8b06f62a1a8acc39307022b627fcc3e106de0c8c3e189a3134226a445188ad1862207c1a983551aca2e6c019834503ba058c2928ff8a2af071c21f80eb034d35ae3978d6b19f9455630689cea2a730c46064c3b93661a0c61d51518bee2eca661ccc306c5453e02584e4852f0a5c00c514d8ebe1f528a5c7850cf545261f883ef00d9451e2788bb2933b1a14679870f1339330e1cd8a150ff6330a8a2c42106c5331e3e18c47198d41a615c9068a2870ddc19682151f6545063a28747002d44fe381870905e61d14758513da27a2abc36a8b48a27b1b4436b8ab09fc72d4436b8ab880b7016c7f1401180b60042508c05b1421282602d8a0893e7016c4f949ef80b627ba4efc05b13bd006602d8018802f016c00b401b80b6006a6d5c05b1b551c9e02d8726939f016c4e744b980b612e24e3c05b138d012e02d804a97b3016c5ec406d80b601b289dc2b907d544e636a821b17572eac3d2513780b60f0c1e28293028601b289ac6d1040a2fbc15c8342a2671b743a5913189861b1a897c05b13f6005c00d8019008a1b1a896c6830da21a8268fc39d1a3d44ae02d86090c0e01b2894c36302320daa831c68520c5449e164820ea24b308c31b80f501ee1f742d58563212e381417983cb02da053a891c39d1d6544861c28f66a23f1fdc622485f80b6006c42f4d9380b619143238d929cc7016c731864b0c92005a731c05b0c96192400c8e6312b944763ea8f7f06d5446e5b584071621446656f821b1679403e807906ea08b2124431476b8ed64112758c05b00363ac27dec05b06ce1b247de86c4a22f157c2f58c0f0bc644560b78c9ca2272d9c3f68b40a2231fbc5884e0588720f0c17987dc917f069470242b186e2086c369868304061a9449b893f12822e9c4428c1b1afa1ae41a98357006a093c1a183470a9a0634158844b02c220e445f510f80b6182c306806ca21b1f1c885cd2b1af9442602d8019002e006c48a5107961e1fa45b04e5d9cba2db287fcaef0fd22bfa87ac55b09361442860c0210a160a7a856c05b0a0e01b4302813d0bcd2fee3708bfaa13b03d41b54f1f8ebe1f7264ec19b2139241e0fb82ce855f0eb4157897d182625fc61890e315aa0fec8568ad30f8a1844483870d0f5e17b464e8acd205a2b2c78f84cd0ab62b0c2f1902315893c7e56890e315aa0fec157897d18262b4c5f18c9d159a2b3c856902d15961cb47214c9da15a2b4c157897f1862438c56a89070e1a1ebc2f6897d18260fec3e28611075a327470e8ac4993b42b415790e315aa25f460983fb0f8a18441d6902320b22b0a483cad121c62b54157897d18260fec8568ad30f8a18445f1872d075a241c56687030a1a156c56290232181241e8718ad5055e25f460983fb215a1f1430883ad205a2b2c4838ac520462b0c5dac4cd0b55241e56890e315aa0fec157897d18262b4c5f18acf215a40b456587c50c221cb41d6897f18622b246c085ed0bc6156c72143ad855e25f460990e315aa0fec85683ad1586408c5628f1f158e43d430090ff033a154453482f1120e1c14566902d159632745674907855e25f460990e315aa0fec85683ad1586408c5628f1f158e180487f819d0aa20b445698c471416292c3e28629171e241c44486110bc604a4564897f117230c449c870d0f621ebc0b285fd00ae148488386e7176a2afc1e88ac108522af419583bb050a3d6c34486a6a20f14bc3928d8d0a2615f464d849b0ef2138a87fc5e7055e25f460990e315aa0fec8568c74a1eb0abc4be8c1321c62b541fd8ad10e5a2f8c56950df82860f2278fc2af12fa304c8718ad507f642b46314ef985261c121d6c3ad0aa2069487c43ad855e25f4609897f186224e456890e315aa0fec8568a4b138a282c16882f905ea0bc477c8acb205a0eb45668ac70e0a1c3456486d117de2b4c3d887af188e1f140b282b50bf2187c5d943ad85e20be4157897d1826))) (q (q (ReplayFast.packedGroup 6 0x320a92bc3fb05d610f43c8812923b62b3c6cc8afd16d238a48d7524fa38e0674910805f0bc63634295855f0932154c049855b011a0a8c27080c1028216ac03687d324aa493c22087fb08be11940938a14a49f0674910842d241219e40e9812306b6493a92ac7870dc61fe410683f3059d2dfe3178b7ea4a7083416752518fc225725bfc01b23612dde5bb8ae906de2c4a5bbcb7716fd483e456881b0f4a33a45745189a312491c3e289a310361e94907524b88be492a910c0bf2441493e1ce86cd0dc949360608ccb2442049a925c45d0d01492671487b0a48349045b352479c662dc291ed20b1b2239bc90987a512fe25f449c88a118261f0c902832104872c045698b1513662ae202fc05f21e200649138242a46f24ec35051fd9c522dac3e289a3134224ec61886a10f62241e58583e11591090e12191c7077a017c6c685e30c22050c8788019086610e421182eb05e20fec24f86cf1cba48f44839237095601b410582ce920f1b3c24f8e5d09561b8c036890723f948f6121805f21e2006421c84231cba36342f1861108660fec367923d03ee1b743708b6b16d21f1492389a31036485a923cb4f16de2d843e28c7320c5090e02f90f104860062922cb6716d249063f08b6a8487489c04782f505e207d40fb801d00be3634850824305d60fec24f86cf238e05340b6816900ce0844371826924821f7c2408e5ca48318449208b6aa487073c03652418f8a268c4d0893b18622da471486a9247f1ec457b83d71591090e913805f0486023c00e8d8d238e178c0a6922102d218c432080ff09c247fa91ec2f524770a540fa5239887210ec00c52379b222dac91887c5134624ec35092359c522da2919d1590f49479e8f38b68a4632abc5a48b4b15c240b46958ceea45f200433b522d95522514582522b9576251458b522985fe485c57f51f1a3e21f12913c2f905e21c12912c7fd0f21482e9058b6ea31324dc49e8c13130a1f143d28b6e848710fc21e801880bf127c121805f09a61374912850d0e0646242f152258122024c2238443003a0fec3678de9029a4884033816905420abc6bc8d91244e18fc3179224a44f364400e85ab0cf2489643491fb2416488c11583991c0e03ec1b35223800e2c045528af724222bea6bcc6e11af148860b5814ca41b0bfc57e520385fe2c0286cd1fb16de480c5b8405f8486024c048801d093e19145d085e31bd2156c2af8553029a019c0b5816909c216ac33c90d90fa6017c90688050dca117c7038a14a41b0a8437187f904224834220521f927222e41908af7243b0c94641405f8d9e1b743708d0f16be2bf45a68b69156a2b9c38783d700bd486e33b84650cf1486634586b6a23344645565209885a45a2903c4d30b55480e3f68b4686433644136c6a51c622b341018ab2848709b43718de90642157481086cf04da480c31f862f10d247ec2ab85650c22050c1e0809307f6482421087c51346206c12181f7240e485e73687a4848707d436e8242a42b048c50a520f96c22d3c7178b6ca413024c52684e10b26483a8fdd20923f62db2904c7e10fce2d12903cb61169e2db45928b4320c631cc631432184da37a41de920302860f0400e83fb093e1b3c2f184ff0ab614342af855309c21b7437192070cee1f7c3fe832103ee47f66c89213241639bc8fe8b5116c648245ad51fd9b222fcc4bf897d1272304c352920523f9484e5b78abb16ca2dc45a98ad524231c3c688520780da0e9c1fd849f0b5621a42c9920f08420c5c1588791059e1f7c0fb92072415483e0498091088a200c0eb8791058648360fa836123fd39768e18e5ca4172d845a78b5916da40b46398e30a4131a94639902ca40f364473687a512fe25f449c8c130d4a48145f146638cc62d82902cb4b0e5e2d22901cde9028602443228b9f0ab6154c27085ab24061fdc33b5203803a10dc07f842703ae48062c991ff823e28528fed1c30f8547de8fb8b70a3f71f8c5a151f996c238c45a74a4d863629328fbcb4716de2aec5a98e3715aa1fb468842b196a228ec53d8b5b15722bac5698323056147d65b88b270c362d128efd1df163947ce59e861b163d47c65b58b230c362d026c8cd9116961a2c5a451e796d61f8c5a0426d84da37a48f385e10aa647c433b867908ca20028f8c26d1bd2479c2ad85e10b5614341fd849f0d9e2da471491db16d62c8c5a0861b23c547be5b48e2923d547b6592861b168547ae5af8ab5169a2d9c56791e98d0a34428f3c26d093e40842f1862f16d20fec8ed86110d9e38a48f151e596e62d3a434cb4710d22dba8f1cb6b16be2d3434291e18f8a31cc35051df8c362cea8eec323227109b613683bd1bd109b613686450bc6157c3e951dba2262da2136c645084e10dc048801d100a178c27f855b0aa637a42d5859309c20f040a1867901fe01b40e98123074209b413482cea3b32f1c1a951d780da141c4ef51d58342066c1e551d38336030407f50e180d201ac1fb4c118ffa4382207c6d11afa30443d2440d881a103c5c751d18432473e39986b6a31700648c54e718ffa39c28e6c30d239710a423f51c986321b7c13b51c79bd236342f451c58e8a1d1c84b51c39c922c4c3f28b6ea3831d4c3ee51bf8ea631628dec5ab0b5a13348ddc0ed212d107e465841e9d1304bc744516d898a45b28dcc2f5047946de3fc87d4a36b) (ReplayFast.packedGroup 6 0x53400e820d05463fe2966caf708022c2a965c147002d49a636e8d910dc6134c92a8e5d093e1b3c2d5886924d2482a964cb0108022c52905ce5d15fe2c4c200920aa58f2bec2008b0ea58b2bfc574841124154aee1018ad2a4ab137495e925509a64a6437184e100be4aec3fc901925821d44961c3110f214b06322864724e94afe00b814ca57b18c43fb86010ced4aee80c86470b1a471c91091d307424852793cb0116da2ae45758b1506fe0ff4793525580be4064323864524aa401c3a88f7f256d4ae64fd92b7a12e0daa92ac05f203218c426992991d2e017c80c86450c62191c269929924ea017c36e86cf0dc6134c94c849f203218c42c691c709561d443ea92b7011603040a0836b00da0bbc92a52b7a53a3cb41b68a0d23ca0c8495b893f15f62acc60d89daa56f0c84387893d130a265c3d2808715fd4ad61fe8b0aa56749fc3d98d811b514ac65ab872f16bd017e2c6805ea4f3364493c52af85e20bac16752ad9276206c35287a525572b84954c37515914a9e1498708990b321467752a594da00fa951c7a516cd328e0d28ca2a4cf006493352a18c824a645ec87d2a53b4a745a28b6d0fe62c5294fc6450eb2383a94ed29b16261fc45a1529b8fda1fbc58452998c8216aa94bc3c10bd54a560d09096a52725ec578529195fe2084568528f86fe44e24bac01f0a1e25d2946c60500d949ee048927aa5170be43e9445d88ba117c33f528983ea022a943cacf10422bf2888d11116cd4a165b3911116d14a0e0d0819d01860222940c3d707a22b021c7ce6f071e2c4a793cb0115d62d6c5b68f27157149fe57b88831615463e17c918ea4fb49f45a287eb162949f63f287e3161149ee0498446a4f3265449d92778d422d3293acd9324e7006c925c01924e93f463668d909d2b3a545a24ca3812206746c685ea92eb029c2f5444392fe30c43d78b68814f05bc0ce814c80bf029c8788443194649cc124805f07f61b3c27084a9011a3f444ba8655124b24d44b68041011a184442f92510f8a268c40d8bf30b720db449281250aa207441c38c549fa309244eb40a7a1e2110c65192730492029c02f87d10c8219143188b8924ee2572651d0f10886029c02f906d17823b9414984dd19461c1402280410b62022c046885f143219e433b84650ee22002651c05f014e110c5e08ee50526328a7e4c37b0f49328e8368fc90e09278e70e8016888749cc02f80a721e249e4157844313c6391400b4443888e110c2f1850d14d2442400b9097208e462c42f83670fc20e647e8800693c749cc02f90f124f2110c27084dd0952499c046804113c645e4925885f0b72328c4925279a4e6017c05390f11742006c00b9097008a303c42f92790c62286293cc5e7029a13740b48679143149de00d9275802e2862939d227014d2dfe5e08b7f0bc5092600b855d20b907760ee8248a4e34914906526f96c62bac5ad8cef157146be19291aea4d70dd45735251a1b218bc8c5801b002e494482352638ec629f27e8c45f1fa12f4e56d8bd31551496e73787a4a4832bfc56883250769486e2dc8a88a3fb0f4458851e9864a0f3c1da435d823e0d7409351e3959e3d7c57e51e185fe2c0a641cb0f205a2c32524c0930881029e02f83fb093e1b3c8788a49238e052c5bf85e3014e108c2138c830c22127c8f1862f2316006c9354c838c2218b431f918b0036411c4b3893312361f8c8f040a79492017c8e3814b16fe178c878849f0d9e320c05384450952022a8f3c72f0f91029e2f186cf08722e7c318801b208e31544b3893312361fc4342870f0d4224f44cb80a6990718441fd849f086610dc641862f2316006c8238c551266246c3f291e09907127c72e8c8323c712a44f14c838c220fec31f8a69212e496a5bfcd8d09320232524d0f100be0fec64191fd23d22dfc2238a490c2248d424f86cf16d249048f14b7fa1e210a490d8b7f243643c493783fb093e479a8f8c2ff214b429455f51e7a3ce1b3c8f8926315f949be2149266a43749bc2f18d8d0aa6486a937c42921e20fec24f86cf24de49848f8cd9123ce482c43491f1134624ec5b48e290d422dca937cafd23ce498e37082fea1f743ec56551e9a1e2320c931844705f247a417591fd0ffa13743c8526d95da0dd456a5263a3d247f464190f100be0fec24f86cf0852498c308862f2316006c00b926ba08e246c42f89330fc24786342870f23c1498e8fe91e90ffa326a8f4cc8321e2498c22382f905d6292426e87910fbe18441fd849f0d9e47a4905918907f60abc8e38d9906ea04a45708ad715ca2bac38791aea3d31b7c8f45263a3fa320c878805f07f6127c21492630dba499c6c886cf21b221a490586e324d3488c50652678c7e499600d801713ad498e87883fb093e1b3c86c926310d21b746c8920b055e1b8c9115263885249862d6923d8b56425c07a84c7008947f664190f107f6110c17c82f51492184491e84d3093e1b3c72e8b690d9a36448fe525f89a612a42d780f50115497626986cca4b70d9c1b69188a47b320c24f86dd0d9e0fec72e86e3247929260498a48a4b3030407d51f98fc247e28f4c2ff15f62bdc5808aff154a2afc38791e8a4af2d8c927c72f16b5320e02f83fb093e1b3c8e38129033a493c32287d10f9e18c426e92570036005c88490471266246c38786850d4224dc60282af005e)) (q (ReplayFast.packedGroup 6 0x2b7c2da8adaa4e3082c0fa5263823e048c1cf81d6a4b3023c3b28de2a3ff04f40a08169231203fc8ff4c738b1a31ca926c75b241b0a343824e2f8d062d5a639c925075e134c94c84dd253e138402f85e70b261f743ad8c730326066c8ff4c7393c645d23e5c925075e1b94269805f18e649c470990490c8e1f2c6a4870505de29f2639c925075e1b948ed805f23824832492c3af246a017c24f86cf0b1a31cc92c924524c618445b489250c6618bc3168d8d0bd21b846c8918916d64b149588e2f0f82268c49d92d10d424aa28c4d2152571249624f925924c62da4922858d246a1b3c8e384e109a61b846c8892515fa479450686a11716021a492c19f0c2249142d7863f212e32740608169008208a48c48b6b258a249492651898c2249147968cb906da46245b55263a4b249142c69235093e1b3c90385e30bce138426e86e109da36346c880910126498c96a8679100211d40b48473193a05341b2801d16d6091496292b104de07dc9568955132a268c37992d315f6021c5665263a48a364491a886923ca283457e92b10d4224dc49e8bdb132e1bcc0438b62a4b316349058593238e191c31886412582138490a91d3142a047c0918169073e3e7290ac22f06c60dac1ce92589af308c43664c73875e134c27086e500be127c3679215238e4b8c308819f24e218bc639926304764b3c3668c9d01820bcc0338d7900814b8e26e84d30dca178c9388d8d1b324b5433c809101261b3440081cf08e632740a68365003a08f290ac5930956471c905863125324b043af86cd1c9e1f5417782e90476022c106880523a6050403682cf08d24852905c7dd1b32178a8c4d18924154b865bb8ace83ab0db40ea9159061a11fa934c087158d31ce9228c7316d536662af8d8c924b0db4717490f95de101c56b43af8b1a243c6cc849f0d9e0ebc37186dd124a490e0e48e46924b49548fc43af9b320ebc02f86cf24861d1c3b891410e8a3dfc8e280192316411c884895d06d6011401f87e112de1b8c2d782ff082245e449292d4a487243c6cc83af093e1b3c38185070dc6137436e91f92486495686c82fea3f32bfc57b8aa5214a2c0455f8af916060e2c8fc524787ae0ee2921c7fd1c8e0eac9215229852e1c12487c58d121d47e65e88bf2a1570a44384490f8dc636641d7805f0d9e137436e890f0b2640143968771215618443199228a157134c72e86cf0b564b548fc5005808e141c0478de30bce068c31980c3215629326f1c13d028e42ac036490f9cba378c396874722821d147bf91c5231600647588ca118aa246c1b5890f1e51378e72e87030e0a143428382970b2640141f991b51e4e378c04582e7051a1e4403688030282179c338817aa36b0dac1b191b5008148a672e82ff15fe2c0c907ce6f182947e617f8aff15e22bd45818e6f0c363052681cb17160a340c5844bd197a23c32894cde3208d32062f18c810bd136662c68d989bc7005c758910910be154448d9281114d36661d7874300be46dc6f1805f075e1b74269929909ba4af437184e10e86127c367929d1e4e1c0c80c86470bc2164c1f983a1225234740bd80fd23ae030c4fb89311b3225ca894c3a10352076409180d522522bfc55b8ae916262b441fe837719c2483c4695129990a39b490b897f12fa24e44508ba722522bdc55290a51e1a2be2894ca2d06aa0ff45858aa713b62b02855c9f70111378e02f83af0dba137495e86e317421d0c80390190faa191c6f187050bc2164c1f990ab23ae27dc1469005256d42ae033817b19ae44a40ec4d99922e246c48a83d1114e25726c5c3fd15d532166cc90aa9903067c91043afa4aa017c24f86cf24d2184491486010c5a137436e86e3075e32046c58b4f16c22adc5b68ae916b232147184d8b9902362c3ef8e5d0d0207449714d8b98e632066c88b5316062dbc5948b71248e38dc5ae8abb15da0cac49b821b06fe3aa42d2c941174e169435c43af9b2218b43008611093e4b8464087df1cba1a040e892e313e228dc53b8aff169e2d8455b8b6d16b22c948fc870f0e5e24dc6c58c1312822f6c25884b30f923c8c37a8f1d075e202c2c28ea8a5c71f84963cb27249f16e454e4c81893e180431692e10c22493c5a78b6116da2d64718872f1901493e30086330c5e18b497086110956493c3fe8e47039e01b41d5872d1efe1f044d1881b0f4a0db41b48c9d238d493e24f8e6f231346243d292c7259a25fc4be8939182638c492787c0a5c336445b78b2924261f7c72e868125bf074496ec5b9153d4b6e188922498e74b6c57f8b4f16c22db4574870f1c4e31cc71552db9cda38be8c487a525ae25fc49c8e2ea59f08ec1b55229a4d2184492a805f093e1b3c86c84d30dba1b8c6c892cf23ee4b6c91452cf9b2218448fb92cf21b24b7417f8afea5bb364486c922325b94b3e8fb92cf1e5b18fc32185af144a425c79689d6a5bb0db43d2897d182643ec3e052db92fe25f449c8c1325a638bc3e252d7960210445754e2fa5a210447175269a4aa49a436e86e325ae1ff430092d4a5af364496b52d98b46241296bc4d30b5621a4967d0d9259d4b5626e8676a5a72c045ad8b6315d61cbc5ce4e2f9c5e2bda968d2d115c138be7178afaa5a32b9472b8e2aa59f283417f922315fd49a693486010bc6179c6c6852b0aa61b8c0488093193619e40b483f300da) (ReplayFast.packedGroup 6 0x2644371838f03aa48bc76f85e902864c7c499805f0d9e4af46c892130c22127c1e692e126224cd45b0931316d94b8676f85e902860fbc935522f93224c7c1c781d5126636441d3805f093e1b3c2f185e7263a137437184ed1b3205240a1828f07860f3416482c507de484c3c888030cf2074c917932924b64cd476092e104264c8a99ad25b12fe24e46c8931104da4aec352532995a22d845b68b13169e2d643978bdea5c33644909897f130a24e45e4923119fa1ae42cd8b20a4632d6c1908b48a45f48c41589313264926461c79245263e0e3c0ea893300be1b3c4c88edf0bd2050c308849f16d248bc92483cd257b0f0c147926b895601b2917c995131e24ec6098e3324334ac43e0499189ba4c7414783c307de48bc5b386e50d9e481c43492b124e2084c115921925c230521c7c93303aa49ac0a489910dc64ca41c786450fbe367400c438f93220754499931f00be1b3c27084d309ba4a6499492bd24d6050c0a483a7093e4b043a8829507860f3496181d707f20c2c17d8213046a474c15893250b26047c9898b4f071e2b245708b1d1526485c06d897d26672e9c5c152c38ea21fe4961532980be482a4c8c1d512664c7c02f86cf0dca138493581492416191400c829507860f3411486310286127c8ed84ab00da082c183826f06da26445bfcb6116da4c4c5a74991a46a2da44c887a492674c7c0ea805f0d9e2dfc3088edf20ba011c4ae89310116247c4999329266624d4397925118294cce0ea8b7f1dbe417404586410c624b0298ec5e30bce14ac0a1806ca43349145bc87a5130a25f440d8bc918264c7495887c326364864998cae5080e2c3a98eca7f13f228fc5ae8ad516ca2dc498e9218a65f417401153298082010c1b6837506d225ba98fc1d500be4c7c7098fb50dba4ca414d8019265b05241e55329a63e07547da93290046052c12481a30b26030a995c38b18294ca65e08022a63f1b7498f532596c22d2c5668ab315ca080c032531f83aa017c8e3814902964c94370931ea64f15842b286cca64b482c32284d3004600643af83aea6470a3c0fa425984b20bea990c7e10c22305295dd2bb157137f63ef8dfd23b54c7e92291eea63b2dac3df82b316214c6e586840715c54c664a986f4a62f0a6c1e5523195c22c2c2039230a62b2c2c3878b0ea62738c45c58cf2a6172db455c8b5b162a1cbc9855311969e2abc5859205261548ee00c823524754c3e5b08b0f128a2aca986c9811765446e88d8ae6a47748ec00c530b87223052984c74323ad19460498650a60f08ec1b15305954234c455e53039902471c6c6809124414c065a48ab1161a26cc56552ff8f664a045818abf1ac22bba6d2c21b1b494bf63d9928115ea2afc6d38aee9ebf4a047af8abea5f703ac84b52f99a722b0297bc0db1d354bd61b1811506d54bce0af845aa5e30dd456752efa48a478a976c0c100813bc67788b02a5d72be42008b0ca5d3101c5775293a3da2dba681cd031a722c049498af48ee718cc2f38de303261dc43b9867ca03b143480e52e786120b3a972c29703e90056020804300294b8e56a8387162d4b462008afca53f0b141fb52898a1a18bc2f147658e0a3dfc9448764a01318cc804526b8bce17a43228d8ca4bf062409b520187720ed416e8284a1a704f40364f85802e05043e54f5f87c22bba796cc01138920ee0b6883a9c9f2bc456d8b0507fa2f4a639c23506d52f3e3f690468fff1c143ff80670282022c14e49258396047a23ad181040d11ce1958ae8875f29f472789d284d32f3c3d240bd817a01020eac1d50c0209a431985e709ba3e12134c3af124a0754639805f0d9e11cc308862f08ea1b94270917716ce491413487050e5a0bdc96887a506da0d8c93590d284d30bbc173897904de0db43d2897d1e5a304c65c82689c4b1c0c179870888eb24940ea8c7308e618bc26983af248a1b8423a8017003244247af893088eb1d5c38282ef0d9911ce1d7892503aa31cc922860100be127c36792d50bc6179c26e88010a1a141c33c816903a211cc237847500da327495f8365051a1c14167872d0eae07dc5b38e250f4a434c717c375071a2a1a712c97f12fa24e46098b6b173a38bc3524b9d95ee2e745704c738c0218c45d085e30bce13742838679032605a43ffd2bf0f97493403641d589c231cc0ea864303460664900426996d62c4425b8afc83ab0ebc49287cb0dc231cc94f81d51c4a386432a41d5875e24943e584d318e64a7c2558b670ffe18448ed805f0d9e18fc8bb85af04d201b414687050e5a0bdc96892710f4a022c92f80e903a909a61d787cb09a6476c639929f0ffe2d9c2d7863f22ee184402f86cf04d203d40748f2d0f4a48cc1b6830d08f205cc23f4f2d92fa304c5b58ae71c4e2bf2134c3af124a1f2c26991db18e64a7c5b385af0b2618fc8bb861100be1b3c04592291ca21cb41348f2d01f2381c0e592d125a72de43d252d192fa304c3e08b6aa58b082c13752b9851a4ae4045529f98e60ebc49287cb09ba134c270805f253e4a64323859322ee4934323875b24521c0c38287d50116083c2f08cd705ce2014061826f19720e7c07e52b9845207d292ccae124b22b22956cae7159e49661ba8344a3ff48a40454c73875e24943e586e109a6138402f84ab18e616342c985ab0bc6179c286925923fe32749318a14a553))))) (q (q (q (ReplayFast.packedGroup 6 0x5a40e94c8385b61bea124c6cf190611241248a3b14f62d6c5a88b631572495c569838b0f4a3054207898512fa086410d8bc918264e6c6824249990611246c886cf23be29bc5a58b55159a2acc688820307161c3438c8bf300be25fc4c28939114220745e4826d13b600d457d939916424e8c39682490b6a2cfa9d4c8e7094509263fe857d0c02490c7239225193616540e781d10622092406953a78ffa4e963008c9aa7472fcc4be8c13130a2f2460a86b517c6383424293a191c2128a9ccc20307162fcc4c28bc9103a00d44bf8c311a221c6438d870d13d229bc22492110e5a4e6459f8dfb273b20d44188899104e0c1412a85bb004d484660a93450d69477e6c8921123be0d346c885c10e5e4e7438793a1128626849c98d050f82166c5548d1115854e8649c8c3112a609b48318c0b1b0233cc5f08521056a059467688df11ce0fd402c80731fb94e4e3979392a73f1c3c49c8c3119b209b48318d8119e614840b283391386310a9cec72f14ce289c5578ac907162fcc60a898512fa2f246098d0523a24e6e816854b03220d042a153998ffa15f431683ab251a19da769c7391da548465588acb24222d229cbc57d18214e5621083c2a727250c4d08d050f824d162568dcca3bf485c4bf893923be2ac45658b492617080c83151dfa42e26145e4897f1cda36443978c150c2241ac5578d3115c1320e6c886cf0b82320c92d897f130a24e44a98bc923be29ec5ad8b5116c64b2458a8ab92616495c5698cfd1a0a4aec1d3840919b234442a58e0d0d4a1c4444488f3090a0b6c27d8bd4a3bf1b3c92d897f114230c449c8e6f1b22477c5a58b0f159a2acc9a2826d07c2080c2f6849f2723351c1a551df8d9e496c4c28bc912fe30c49c6872f1a0a483c25686110b5618449c791df20d7254c6188d8120d62f829c7cc1d0afa180464d914b0ef2064c0b4805f03a6139408d8594a71b2b2c5868b4927170f8467a538996ae33f45af52f9a5f22afa9c3c6330bcd4e164ab89a4900f201c482538381ce01029c0c68d0d694dfe1eb832507653e663478f98a6fb0e2c1ca8a849d430864750537ba29246529bcd1490bd21bfc1e4537787de4dd616083c2a6e7254c379513fa27e2dba9b8d12b0bcd217e21d84370872005c42f535582860fe289cc49d0115217e1fd8439084e10ec42f4b9fa6aa2e7a42fcf291942217c7588551208e31541bf832322714dbe32290e8a6db1d3c3c851398fde44e29b5c435086600629b4c3cb05f6052400c5367a44e06949af5365897a12729b1c5e70bc6050c281806ca0d717b4835536186da0d8a99bc14b266e2f02995c14900233e1c00883c4972b2e5404652518c22006400b855124a24cac48b535f802e217a946c60325194d76913935b8e8e4232994c42326514d661f387b2a6af20e4448830483f307e41938217106d4d56284808ca6a7142400d4c839cde496c4be881b1826320a9a8c3ab00d94d3e38b8bb29907320c3e190fb269e40b45358a2b13ca0acc5ad534f94de28bc4f482b316c547766f0931092df0b241fc491f926225bc48f895d122e0dfc8ee534d96b234145b0534b803605242f553498dc247aa69acb59156e2d3c69a8ad0a68f2c4c1f08ad0a6234c4411f4e399c723bc29a2cb65159a35845875343858a0bea6c5cd8b16014d0634586b8a67f1c3c58545b1808a01042d8533da2920a4c6e8820d062e4524167531185de4c4299dcd4b1599017e2c6805ea673177499bcf8722554cd614783caa65f18bc319801a9dc33b847158acc9dc338ac7708ab2a45f4524917806ca6530c4423e527da4fa2dc45a387f1162d4c8e18c839908ed452e8a58678a63f0e941b252b5a56a2bda98ed14907854c4617482cea5cf0fbc91752e1a2361f12917c28b25cd44fe574840716253f965858c8915c1356e11782fa96fb2df41bd837f154d017e254805e9a830a2c1e149918aae15943c84765961e3224572438f808e4074712801a83ab0c3495e405f80be1d940ea838e92cf491431891da871f37f492241d58eca0e3c0ea805f12ce264477283ef126639724c8c05f03aa0e3c3b289671fca14ac8a48e5d0c624a724b3cdd112ce2f044ae896d0fc224cc49a49679ba2350482e804712ba25b404587ed24a218c44b34765871e075402f87651322356c4c8805f03aa0e3c3b29005265e017c0ea8d410ec92646371913f00be07541c78765200a4c7c36784dd1321401681085e1262d264624f8fe50a5640143a18bd10e0a264414983f100d940167f285e107960a4c14c870100da0fc40bb8991200a092289fc38f03aa017c6e886e30eca0e3c0ea805f0d9e44fc3a18d410e0544fe308913f0a5644da6adcfe50a563f942f0931707960a4c14c806d02ee008c6ad8248a27f41740238703227e257449889350e5a4caa7f2c5e9077e1c226adc1a301852f46323814b177209223b2c38f263e075402f85e30bce3b94286829317a21b8c1e1829302922f04164876502923f948ba4bd1871e075477282930bce05242f1850d263e017c24f86cf07862f041f782c9132227bc728801893232574498891b123e245c92d820317a124ce3a187dc871f07549708edf0bd2050c023922f0fbe26441c7893300be436472e862f00320a5418883c307de01b429887911efe1b8c6ad52e1a45e1f7c1c792d521b14af611482faa45f) (q (ReplayFast.packedGroup 6 0x7fc180810306962634528465d8d9e05c45578ac907161e944be8c130492044c17f8af716a21dd4308865d24221cb45f183fb267a1df68958ee48cbb1b3c0b88aaf15920e2c3d28989103e25f4609897f1862206c124811305fe2bdc59d8b51144e299c4f08b0b27c62e6c6b084090cba17e44db93c68663143c9b2417184921dd436783310efa1c3439187790ef6273c895817105fe23fc5588b5b15962be44938827161923fe17f912b0e1a1b3c3419051104e23fa828cabf1a222a92413c14326f105c63868681039e05a40b881730bd2165437f849f21be496c8fc897f1272228489693008efb0cc412486cf00be044c4138ab116b60bfc5658af904060e2c3d2897f12fa30c44508c130f8a3b4c1fd8b0d0efa0f849c848278d9e09243ba8331022623fc41382ff154a452476989a31036485c21091369da71f141fd90d4904f1b3c12487750662044c47f82ff104e1e9490b838b26fa283480b8abe904f0bfc3ba88ff089226144be881d18264ee43e283fb20a243548528abf24060e2c4c28bc927861a0c9dd897f1272302c40e8c311fce3b0c7698dfb020220d44138830a1ab1dd47e9505195ea3f4e8a491369e0716ec5214ed3a7b23b162dd8a8891ff23fc4e08a07148e2ae45568aa724b639bc9078aa112fe206c39c873b056630c47f3840b07c637ec5d948ff8d060bfc92d8e6f241e25fc4c2897d130e262439c873b127230c440e8bc9182624bc40f8c0b27724eec47f8b0915822c541018dfb1fd23dd49ce48279132209c0138ec491ff1f141fd88a112721a0c373840b171e20e4424890911fe3b4c5a28b0115a64aec6888f0d27be148c19491370e3e0f340298301208226340654ed3914230c449c8fe71d8620349d983e5158e1ecc1018d0382c60d2a3bec5ed22561ecc1498de48227017c367857d0c02452c94485950c5a18cc089872d0e8e4cbc9284113a0a248a438184e50a1e1784025811325490cc612487750c22452c19891f30efa1c8c89593711ed6481c2ca477d8d9e09243ba833115624f2c4be8c130c22452c5ad877d1a06495457c4d038c221dd4908872d0e8a1d1c5f18ca107f63f4a3bec2490eea0cc45ad861122962cf45588b0d07221df457c92eb07a2300a3bec2490eea0cc45ad86cf15624f2c4bf8c31161a0f8c1c8897d182624e440d861122962cf44f28a2b14d64f8c20493c71fd22b2a3bac7210a0e15e425586070a750cc6124861122961b3c198870d0e461de43be89cf22564dc40b48ee502da1dd449e89850f4a0db4240925a8eeb1b3c8f88bee86630924308914b0d9e0cc4556861b15521dd42dd8a831d82485a3bacab9155a1dd430f861d148e281c4c2897d1792304c4c08081107a232c4768d0324aa2a92681cc1308921a0c1d392110e5a35f43e186b508364eac1a7889c8eeb291c50389c1154e496c1cac97f130a25f46188fe71792304c1f18981278d0cc6124861122961b3c19889a310361e941c5921726fa3b045064331849218448a586cf066225143d2836d06fe0e2c1ca8f0321aa4524908872d0ee21dd43e183fb08f10cc634182490c22452c36785c112fe26144be893918622f2460593bb2786340c22493a31da61efc79186b51a6212b48fa8ec31fce0cc4531861b0b56296a198c54b0322020441e88cb11da106c9d593d7113a18ac1988f469da71a0c4c28bc9277625fc49c8c0b103a30c43e182ff24064ee455f8af51d8637ec30f8ed2a7474524908872d27ca1f0a908d1490c2248447728317052627dc9295211a2924f72681c6cf130a2f249e18683277625fc49c8c0b18620924308914b1a062c545848a571d863f9c30e861f171e20346fd8ac09a0726145e48683049218448a586cf07224e8c9f487bf2422340a9f4c3910d0626145e493bb12fe24e46058989103e206c9f382ff24060acc55f53e78136027422c53a3930a207436793b927454f961fd9136a7470e44367898517924f0c34193bb12fe24e46058c3110360924308914b27c61efc35a84ad23ea3b0c7f393a3278e3c341018ac6a3eb18442d591f4a7c7092430887c30e5a4f8c8368bc11dca27dc49882b312d94f8e77c912aa7bb44ac14993dd0e0d452e3008c1d1936452c944906d0ef21dc43fe81690326017c9c781d3245216540668044a7c3005c75853df8d0634441c8894512fe24e4450834302063c341ef85231da14f762ef83c8a7b70bfc57a53d992fe25f449c8c311fce304c7618cb518f63a3c3e253d7996a3a3a9ead1491bcd4f4e0e78e46a7a3273c9a853cf8e8e0c4421190cd08f94f367488be305ae0b8412753cb8f4a0e2c5654ff59fea19f29dfc72100be4efa1f1c71b07c61ec2781c61116122b64545861b1e054f262d585ad098212f407a92290b614f1e30e861f171e20349e2c5fb07ca1eca9e1c2190e7635f29e0c5250d414efe39085070c0614ea9dec989103e25fc61883e520fe1eca7f3cc3112721c647f3912ca77700f401d86b8a773292c1c58f34a76f141c29d53b58d9e127c699805ea76720342b685fb036e199a9d8c28f08664da29d7c5471fb93a9e3e089a112a630c44d1893b1a96418c7188cf317c2148415a81650a8a3a9c7ee53ad92fe26144be893918622f2460990631c6236046798d05130240b415a852102ca3dc29d5c54b0b424e6e24784b4a733074461251df8326) (ReplayFast.packedGroup 6 0x17c5e4900d10d218fc32190c69a5730bc089877316de31f63168b290c024b7c7234c2f82262aec5b88b5316ba1a0c5b78b171cba34ac9158391132a25fc49c88a1276a2b541f082030696031449acfe119911dce37181130ee624d45d1d25516051dce9d38772926b4de4089877316a62d743418ba318fa2f0486f906d229224d43908c2e9747044c3b98b5316ba1a0c8958ba318fb1b8c9094ba387de1c8c149865118fa0f223b9c11316a634ac4ca877317460fca7d8c213081d2e8e5b88e5d079a33cc5b2877d0e4619445d18e5d1fe62dc263ec5df029642ac49a4ba3978224d47d890d48ee734ac4ca88d31176044c5b88e5d162e2d4c5b789f914fe1b3c63e920f16060f448378cf30e1a38dc38c871b0bce04a43b98b47196a20b4418880d110e212c4498ad525c6229c19282691a4a2e8c900477380be1dcc8f6520f822634ac4ca8c7d16e2397458b90df1c6e2e6c56a518b83be42da86fcbc120da24d414d8dd1079206740a189cf21a931f65b88e5d162e17b486f888318fa2c0a695ce5d02262dbc3678d2aa1bf2dc472e8b6f0d9e38dc3d789951a57206c97187a498fb34ac32890df21aa431c49a850d18f9437e0a4937105260f22863d0d5231624d414c9064a09b1a9460b8a549dd706947754769a1be050c1bec2f10789044e9b28b4f02261f7c86c8e5d16da0df49c786330c5e4d7c1e68b590dc615f455b90c716c21c3c3b48aff0c02391c0e88a9b209a2b42707c32511391da639783110d061b3c1f791491c1e4a345688ccf126e25045ed8cfd0de61bd410984ed04f60bec3b4805f0a75431e2be86330c5e4d7c9078747219a4f443028e4694a32f6c379437d8226397486c9365169e1f7c9c786330c5e4d7c3168b250c022db45ac86e30afa2adc34081d1153643345b0870f06fa294457f437d96b21cbc5b6870f15362adc34186cf06fa2b44667893707862f6c86350cd86221d1c866538f82264de686c87df27490df61fd842115d20df4677821b01b6252c4588358a6cb044c3f087df21b2397430093a50afa18b43408b2703a2493a8a7c1d1229d4d365ed89368dd7006c3754e67939e1d1c733533da292108c23e40158732359c5128014a6570f3c1c38454a61b2bc41928ac2a54b2bd41928ac6a33b1a94291871e9f1f057c684495d93de46744ae8723139e143c8958f8ea52f2afc25b8ac0a01b143c80681430c1217a2908c3e12421422e2ca91370e4e45248454821864a0f5c4bf897d1862228445c8fe7182620841ec87c51e3a3a3c444816302b20d24928c1fd24014846664840b1886469e040815f234d483e2bd93be82271b8c089520d99b22e2c7ba51f98bf21c643d751f59afa0b843e14249849217aa8f9cacd07ae2bea1ecc71b07b147c60468512a3db44ac9b885e30a0e47167b58594a2973dd441650d5a03e435400c514192e6315486ac74724514036287849d1a2a277a805caf510422b1a3b9c06700d6180460e906d0ee605348a0920d13c540161058291059d3b4e1cf81d1090134d628789929a571c8c3be4c2f8a0e4082526cdfb2619209e1fd83ca8ca3143c80f935d2695044e328877902262d3c36785c116da209c57f8a4d185e18449d282fe949b044c4138aff16da19443868723139e293417f8aff21662c4c94693d294a32b441eb904c949b2bfc308914b24a9209e0898b6d156e2d3c36788271a561124528482782262db4328870d156e2d3c5ac8723139e1c848958ad1104e333c5268b129203060c333465d92021972328c113156e2d3c36785c116da194461786111a5611245288aff274e4952528c5c1185e18445ac8b610e5e1a0c1d3906b128633bc5284d2b8b821b3c617861116c22d64397906b12864e4c9a691ed095a4e3a617cb5916c21cbc53b89f11d4e1f04695934c94a32d845ac8a77146e250c4d0934d23a240b42a5900a949b2e2c5eb465182262db402f8ab7169e2b441018a510ca2293457f925507ae0c9430091f10b2a268c06288a3069129363288113156e2d3c568820314a21dd45b68b590d0629dc4f886cf23ea45245a18ed31346268449d8c311a6a3b0c6fd8fe900b2239c251848911b60c8c89b842115d119460898ab7169e2b441018a5116da2c4c9a38eff185e435457f91f5238a47cc3288a4d0caa06940d1900520192936401850d0e8a15cc4c88707057629328f9d1f3266e46743a2874726564d7a8cec9ef233a25728f9c43508664d7c2868745252e1c1a8e2d1c50c8618fc8f951f58c02452c944863323e74d749af4a518eea2b445b6805f156e18448a582ff25262bfc52891c515d20dc48fa91491c1e37448f951f595a24d1c86a51c58b5a03dc8e293c8a3e70cc44ae8c3982964cdc61c83cb0c860a6400b51f18f8a47c41a08afea3e315f49df914927ca1f1286acb1314ee28dc4f88ae9227e295445182b289671ce425986b49c1f108c212935e94a31d142b984c11c1d23fe21a843326bd19765c7856d0362199a124d021029625720b8cec317160f8a089c6cf04921dd40b88aaf02261c3439189cf16a244ac564838b0f4a25fc6188b9b010e2c2c4138af6822705c45578b49144e299c12486e70d9e2d440898b3b15920bfc1c58af70f4a25fc4be898918622284609881f1bf6197460a8ed318f61f1439d8b0b08162e3c5cd83e11ac2212448485f90e3a))) (q (q (ReplayFast.packedGroup 6 0x9b49c68cf30e1e418c83590b7005a14840b286f9056a1ccc525918aa2bb496c4be8ba7130a2f244bf8c311cde45746188d81140b2d6c5698b2715d62ae41918a04a41f2d8c56691f7961e0f8499251ed9b96416442f43518d720d4444e50b799b24e347188cf30e1e2f848318c0b0a420fa41f086f90e6607f452b90b6a2bb2d445858d651591438e95f801b1a1525ce9b790e28d3f044c34f863112e64e928a0c751225310f43ea469f92e6044c805869f1d29438e3e990190ea2431e21f90468d3f1e1c089897320161dec2e0897f18621a7a828cb0b20de2bda805c64120324a8477cc64121f125ce08989730c821fdc3c3897f18623a5408989730c821dec3fb85c10d3f364436786e324b639bc4bf91e5114224e41368ef912624a04387869f1b0e2b3277cc93904da00b455f8a53273e2bea772caaf16163694570497382261dec3c3897f186222e44b985e702523b9458a8b0115a61ffc8f44ee58bce04a480c83fb21c6487457b8afb27162bba4b9c8a1186217b49598b51162a2c0456989b30dc62ae23ffc3fb20311e1e36786e324b51dee08987430f0e1de43bd89cf0ffe25cc31886051d63073c33e4973822625cc84587d30c8a3d249394bd3873e11fa4b6c01914311ffe3c389cf0ffe050c08987430e461c3436786090efa2e842f4864717a2143c48f8c55208e154400c891b0dc6249c758491f887227bc04547ff923e1e1c08987430ef21c343678ba10fa6191c371925b12fe30c44b689310ffe3c9a4b6caf715f21a0c8284931a5021ec248fc7870c12273a3ffd087208d1e1e3c390c702261d0c3c387f912e643543ff838f17421b8c48b8915208d245e3fc8f48922b005c88485511d62246c1eb88a68fff044c3fc915d0e8625cc86a860927a21b8c2b989bb12e6329c3ec83fb085e25d448f4787922e044c3ff8787122a0e3c32390d50c8a017c371912921aa08341c7808b12da24c4984496d87e61d0c95787d4922b1d0c4dd478782261ffc86f4259811625b43c38915051a09623ffc113122e0fcc02f87430dc61ffc322864721aa08344dd838f2252267e3ba808b122a25b60368931819e165248ac28d1ff11ffe3ba891702261d0c48a906d1742179c6f190d50ffd245608990192256044c48b83f30dc61d0c4fb820d1ff20a342f686cf24b625f45d3897f186239bc3fb83fb12ea245480f8017087e068479385ad201616d45e949178dc6044c367925b1cde3be44bf912b1dca22845e8838f1742191c8a090d51262246c48b896d07c2267a8aec06900d64c2286fc7430fa50e3e287838ea18f33c4089499f805e267a77cc1130e863be248fc017123d245648a896ca11719043e949738862191c3ec4915922a220c4b940e981d20102812c1810379341e683902c9e2f3c5c563500d957e0e34544500985de07cc1224e999d063a627f9cd2919f93dae16482c504dd354e586838715950e562bf84e48227044c1ca8b6a9387264c3be482198621ec419c89c2872b044c5a6882102262d9c1ca8d529d4f2cf42da8b1e9aa72d04504c5b516450e560898821072a49145b38a090dc930e65a285bb153930be59e8a4d8b762a52504cb41159e28245ab8b690d9e01245268c2f0f4a0dd45738ec101de349c0cc863f0b5e34f400b84bd00320112617cb570d062da451989ed14e625fc4be893918623f9c60993b51eea37ec3e092190f8a31ec747872d06620fec61c8afc949b28cc4f68a730c22187430f8ec115ce0dd43d2897f130a25f46188fe71792304c7ba8a4c980f2d04504c5bb153120860898b4d02262d5c0898b690d060e54089924516ce1b9436785c114e627b43008c0710421e941b68c2f0f82268c49d8d29276a35f435a859504263a9c5af8acf25120e341ba8a9915ce033469b8367197210a45044c2f86da180439692b11ed64a243168633164616e454c81d10092049468e9097085208bc18682fb12f209ba410c601146627b4539868312fe25f449c8c13276a1f046e992190f8a31ec396928907f62b3c4108afd211642342bb8ff320124cbc8bb4c078d061b3c3088c2f0f4a3dac7f98c071646166c2cc86b5128630c44828acf064a0cd46a98afd24920fec7e94ff38c0212ac2bb85950cf230740e88f2a9ed70db4300872d25624a248368c1d0bc6141c6038b230b722a640e88049024e04940b58f6b0336425c05e8c9d23a60c4c11493b0980f2b3c1c68375180e2a62617c6110c0227b453986830d9e25fc9d6893916be4ed4944906d0b2a30742f1816b017e3cac2838023073e0744024806d024a082c0cd8c2e987327bc61c80229a570dd46744801853607d21cac113248a2d9c4008b4d16ae2da43678a7313da28cc5888b41159e0e1c3d2897f130a25f440d839518623f9c5e48c13056631ec1f18dfb13024092400c113100249145b386e51a5618445ab8b4d0cb2091c36785c116d229cc4f68a3316222b3c1c387a5182a25fc4c4881b0e721cec6188fe7103e0acc1f192109a57180436792d50cf619dc2ca84d70ae2307406285ab03262da45888acf070e0f843d2826910360c8c8ae8ae707f6462263ec387150930be83692b922ed044e37181128ee702c4065411382261dcc5b78d2b160630bc63e92549a57044c55d877316a62d743418b6f0d9e30bc69590d915aa47dc1c58d110eea1e943869149130a) (ReplayFast.packedGroup 6 0x2b42915c25f0fbe3be288ac5e3222a17aa041c32b0105097e12f824916cd484e217843126bd46b619583d120de0ff48d6521191163d6a907cacd19be2c3a904c55f0a25481e5888ae71b4a2ad2524c091149147f621e87dca3db14849e051dd95921a0c56551bb870e2c428c5c091011e1d828aec7fb194d445e3fd8f78a1ef1d642868ff9251a178a70cc7591c31431e94690ad0bc542de0e686789b0703046c185eb0a5a179a80fd2291f0a022a7fcc50d1325119690487dc84bf097c2328ef98c02307496a867b03263fe2232c24908ca2da2380c7d705f2431a232c1130492097c3eb87d305f21b94367846509b610c40ce843f0bce17b438092d288cb3be43ac85590ac61c9402f84649df30be477c85ad17b2445c84b4d1798da2d3250ec19703420492380c97f18621ecc8fe8afc88bf46ec2d6425f88be0924089825f0e4a017c3808c1d1ff2023c0ce87610fb91c061248b690492097c392805f08be1b9408987010e5a1d840478a1d1a173f7c2f34a1d8e4a017c91a8d910d9e17b430486070f5e15fc4ca8d291a163a9c50e8d170d69342e2d69299193a12f468547018492117c089901f0fb90afe21787dc84df0dd4954425f88be09243728113057e1fec30085e30a0e097c1378b6884bf18042f1906d183a1bf4380805f1ff242b40a3808907e6082c0fa825f200909be60e826f1fab06743ee426f8c021b3c7fc805f09ba13843ee82af0e1a1cac33c83fb14d20b1c16581a904de0db43d2897f131230c440f808723322bba15fc11304921b9422f8805203e0afa1c0c31308ed0afe1c087dd0eb6136c15f906d0bce3f542678147027a424c28386fd0e020224036805f24e2099427242bf8fba1d6c26d912b0c0e0c4c2bf8a1d073e01240e2812708ee163c16682bf09ca2ebc267501f900a3e0e217843109b7006c8bb43818d9e16b49039299066212b426d8f831b961cb43ad909701da03cc07b819b0b62179c2f593710522082c2f686fd06260b3c1e684691ed6084c80f89950f662d6c5a88a9d15d60e04207501f9a521aec6174f83885e3be484b4d178092345a22fc2491f061c9402f80910dca044c7fc845f20b21f742ac856308cb13940248a1c88bf02447fc88050f9a482422f846520b23fe480dd0f714393fe63008c1d1fbf48842ca4f838492044c3ac850d1f0627ac29c85e29f07143408987590e0534fe80f8b58973f10f480c49c388764cdc044495d832605a495f469f8282005c27f806c84b314b42f5424984b21a7c08982491b2625743fc8d9c92bb1a7c08982590492364c4ae8b1316da2d3c5b0870f0d9e2b445cd89951f0624ca4aed35d139e050c5dc47879b261d4421c895d26722f42124c25902263f7c08982492031194649c8c3112a61e1a124c69f0226096421c843b26be09249b743c18a1a270a124c1130d3e096421c843b26be406c5748b6d169e2d6482c8b2504920ef61918ad0849310e421d935f0ef209245b0870f0a7a0fec80d86511782179c2f18b9f02860ef41e084ff00da3fe41058ad1268e2adc5bb89828ca31c3c34185ed1b02429c4ca899b0b06228c456881f16262ba453b89f115a24d1c5bb8d3f1b5e115c1a280ab03022f1a124c50d0ca2092212cc69f022609643fc90b7022609643fc869f0fff10c421787fea0ab0cac1eb9054940b1fdc50250b7a032364c835c7510fa9407e6d28ae88fff4dbc9af425984b21a7c5b68b4f15fe2c4c1e88cf3132a228c371906a84b31a7c57f811316c21d0c12c90df0ffe1f524cfc3d1186222e483783b30e1a12923ffc69f0226364c5898b59087a2ba43ff88ab1b4a24ce3718ab68fff1a7c089864516da30c4837870d26cd0966089869f16c209646c986e30ef2191c86a805f0e860fcc10689bb071e267a12cc1130d3e2d84499869f16262d843bc8113169e09644558aff16b21b8c55b901f1b4a2ba421f843d26bd09663bc874315fe2db458983d11862228445c88830bda0e3c3ff86470f9e364c86a825920d72adc3c2c9b315a109663c2877900be4edc1f982588fff179c09487ff24813f7e21390188ef71d4484b469f82261a7c3fc900b0ef628148f24c0b87f61f623bdc1130d3e1fe450286e302261a7c3fc900b0d9e1dec4bf87f9242e329c803936f0c8e1d44939477b82261a7c3fc900b1d2a044c34f87f90ef6402c60586450c8e49cc0898f498ff2344e3a88f489817344c835477b82261a7c3fc877b140b18c49d2477b8ef6044c34f87f92016457242fc38b13b51dc600c801b12351a7e089885f0c62044c3b8900b10be1a7c6ce92c090bf1b3c37181130d3e1dec85b874f10be4062500c71313151e1e6c08e3119e61c3c831802d0a420f340b282b5078620b413d83f50dea3f7c37c477182261dc43e786410ef2017c3c287f70d3e1dec6c886cf0b821e1c4bf898512fa24e46188bc9174e1b8c737915d231628048ae8e6f140a30c449c8d91271a418c6058a0d273e080c523518b8c8247943208e950c8e191467990631b020f340fb85ed078a3dec2f081430a7601b48ee828b256d457659f85b516411dc637181130d3e1dc43bd86cf216f4054907925b12fa2e9c4c28bc912fe39bc1d38d9123da42dc500cb49155e2c745648ae10646280285bd15d24b625f45d38985179225fc7378a050bda178c276925b12fe254c61889391b22)) (q (ReplayFast.packedGroup 6 0x51363fc8f648487228461892b304862d42a25c05f238e3e5c0a6544992622bbc57b8aa51f0a2afa934d26915e9511e61888b9288e2e6c8d78aeea88f2c048f48b14a88b19143238a7ca3ef47dc6c08acc97272e4c00d544388724ce28fbcd8123ed51065b08b4f0e1e2db292ccb51120e4962a1fc3e104d150f65748b6d15a24f249a380baa8772d0c5638d1115592a1e5438a88945b28b456b5439a22a144c8548069193950de3ee819d215217ac24d86c2a86b4fc4011543386460f84a1951b1a7e246c28a6c43d22990a8e1519252996342849a98cb123e13e2e7c5853095032a041b553f18c8a191c00d4e4b87c24fc2030c3e100c20c8c1b78e4aa867392c03043c18c8a1d641e05431802e006c01f539d86de0f4404380bb235a26540aa939ca85f0ff4a15542d8c8a191c26d542b86aa312c8cc5301a6022be27cfc7571f3d50a67de8dbea84f143c85054258eae1c2aa11c75f011612fc361542188723c7aa0fc8ad19d14e169c286faa83b023c9d74cbd997a0062337c66f267935466a887c0a8372c542038aeaa83315842b286c2a75f4ebc1e542e985da0ba4362541785de0bcc36254159592504e58e8ae11a422a4aa08c1492151503e14987230e0909660a582591781387e0348e1e9963157c2ad8d0e84b309646584bd9a81229a45ec86c48ec70be43b1540d8de64e143e14b9389922e4aa05cac906462b82996c6c5046e07cc996912ea8131b247bf86c2a80f157c2ad86c2a80b1b142b186c8a80705240d08010a803452423d53ff8bce17ac2c693698ab6138a9aad36907860f2c1629354a7fb1a2c37a4e7d864639f29fdc5750c5e1e4c18b8461251a19f299fc7c5191e1ec2998ce572662101c99f53f986360aec16283c2a6eb016c9ba53f78596083a6a0cd4100d94fd616093b90791353e3f28d4e86130c2499e53f3830a115a9f8c32306de4eda9f7c4270fad4fb657e83d7159d4fae03480670e554fa64f48a2f14de2eca9f2c9e1144e299c5d953e3842239429efc42326b54f7618793d9845e09da1bec37d07914f5e219935aa7a71c3c56653d181ee425a9e5d31b0f894f0e2d585ad278613049e5453189d2139c298857ea5d30d5474d92e8a797332c854c5eb2152179a933c63f0c86499a848c43321214f261b7837715414f1e5738acf19d30dbc67453c38b5616b424d8ccb0bd54f06219843513f60d9a9dfc3c327730b341fc4d2f9a5e1f0a9dbce4b0f654ece67686a69e530cbc40749c3923e006491c89c29b0b27ec84b8d851e514ec680a8ae6a75f3e1c14f538189624e02359c32306de1acc90353ad88761f5a5dcc43b1385247e48f814b1771270e0a49317011e191c4e1850f2695247e3ad8299123e143c38553a796aa4e7c65053a386463e829cfc4390eb642329cec8a324c54e4e3e287c107f61cb44f752078646101c1b79206a6df323c679506b83ae05cc3b447ff8ff21ffc9b78d93242641aa3ffc7f90ffe1f5a8d1c39d23451ace3598fb2a723012c829538f95f64204884538d934212da9bccccf156942062179080a4c70dbc52a834503fa3a328ecc95710d538462be8e10904300ac4104d258fe23492417c737105d330e2168cc2a2bf01249314e19828e38627dfcfbf041d3f9e3f08fe6a13b10f484e50cd8cb2457a845c1a521990f8e3f283e298bb1d4c845904918ba1f4c3258a690d9a29f4178870b244e14bc87a40df86aa037c06e91d8a6af1fac9e34d25870a3492417c7e3105d4b863dc92e0a4f338a493c46b380761aca72ac7f11ca93e1636b892698071fb46014ee9813a3ba26e0ce3f1b810e5601f83949c3338647c24fbf92f23efa1a0c7b90681453e337914ea42b02749ab41718fca05c28d9c08f242942763af909ca19b023c8d950b38fca42ca4c0c6d1130119c633890cca6cf1b4c9e153038b1e4c0a8e8c68b23a1449621b9124814b0c940524cf7864633da733c0671ccd247e3ad891ea22f18f488b4bd197a22f020fcc68f03f1491e192924692eb25d483651578c7a455a8e6c399239946ae31b91aa9c730e9c71c518d8a324eba860c09321813f7628c8fdc8ad71f448c64499893215aa02dc2cd00b53e961cf8fa4a6cb026c04e845aa65f102439d87c6a5bf186c6e952d3887e4422960c0ad24014ade7d092fca5631f741b287510e9e4bea954c55b09d14a661a28e0f113d34b66968e9a99f7161467d522b89d213ac7c5856314921f72543ca8b07fa2a1a67cc32b06f233e2818c751221136961958f931b4914b600b801b21424824034852d2061481e46d82b29cff39fc1594c2786de309a87bc6d320c530ae55a8afd16ae2d345678b111856481a86fc01f241217aa862c3fb1a41402e17a82449f070224046808b21c50e56022808d07292e765ce8b528ee3005c3b84ef98fca43126fed0fb15a925ce9028b5284bf044c12f89731df2476c87b92851f0637f277cc97304be1f7c86f811296e71fcc586497384be1f7c08992992456402c4b992a91df240649508b9f255e2dcc2da8b45155a2cfc387905514194abe59387ed16352e7e57587ed15bd25ce3ef89730fde2e7a954c6e324554a8658087ed15e9406659e87ed16b52e7e6538b9f20324dbc21f8c54a457097c91591daa533097c3ef811315fe2d645b08b6d16ce1b8c55b8b4f1df21c3c94e8ca715d24154568528186e2) (ReplayFast.packedGroup 6 0x50845c980d30a2615c4261811b8cf2046c27240d38c62508427f8577088629f2053cb67014e16343db80a7246a127c06985e31b1a41645b482a116ea49e49249269141a16d41eb8af08543034c2f180a71b1a156c6cc872500be1b0a053c2a10f6e034c053825f08ca424c2ef84e30d3f156c24d90a888cb0a8430487b701a617ac88a8465028e02fc2d6947a88cb1edc06985eb014e3f5485040a78542181c06980a70bd6424c34f801f08c91a7e15080d3014e17ac84986070d3e0084232c51308ca4ffa34fc2a101a6029c2f590930c0e47c425f846509c5029e0698f1f014e051c00b875d1812119637091ee814f0a842ef86090f6e32740698b972142029c0c987d7100a47bc6c48a148543034c2f387b705423f547ef42a181a6179c2f187b71e3e0a8403580670d3e2e4c95f814d2412156ca03801d08ca1b34370823c8d3f034c2f387b7054206740c987d7100a179c0338c9d246a16547958d8923d50a8606985e71e3e178c15081470d3d0a8606985e7238a1edc06985e30bce3c7c5ca82a1212601a427f814d193a25740ce87d70fba20142ca8f2b1b1208440fa86bf1c1536261cf8dde972b2e546c4806d23e204f400d4d8980d2140c044814c97bb006c1ca47b796ce034c5ee912b0c0e16346c4944f1cb61edc21b93370fae20148a487691ef61d841478b948f6f034c3db8de5a78628523dbc0d317ba181c2c68d892256513c72d8de50f6e1d8272dc75d0afe110a6f2c5630ab244e2661c5df02924d2c4b647b797ba17b4304860716ea44ac14584391b2248d43928b69198626546f287b6998724ec40d87a525562de435181f7245d2f7606985e30bce36246cc8bdd17d73cac2ca4bdd81a6179c0a48d890bc6157c7bf8d990e5a48d484984ed178216542218d9116ea1d8483e8e050fae4bd41e6880507de4d8c0458e5103ee12e45ee8acd00ca2b925eec6f317ba492225ccad300ca2baa221d42109720064a1884e485db4fb45b440d396ce191c32280d322ed09be6768beb1fb9034e069875f246a1c9432386451efe1f4432082ed0c0e15fc137805f1cb63e2a137c5ed16ea48d450a826f08864d843d242ed8c8e19041768a15019a11bc8e381410182457c8f742ed81a61d7c5ba8d910e4a1f4432386450c820bb424f84a90956471c02f808b198638d450a80671f1601249f14cc3a4724524661897f0f4a496c8c48b78998748d493b42ed81a61d7c32082ed142a165464090931cb244e2176c0d30ebe2dd46c882ed05e6191c3228f7f0fa21cb432083cb078617841e68a15141a3a9c2ca92f51986022c893849d095a1ad45e489850f4a485c1b690e699872dd472881f700ca2b9a183cb49274e19445ad40d381a648d439286450c0e15fc2ee912b0bda191c3208cc3002e510ca1a805f259e285450691ef060e08c4024827704e60db40fb8afd1c9a2da2a1aca15019a09bc07380c29987191c322943501a648d439286450c0e15fc3208cc30952017c0458cbb259f414c72dd4491429330e91a85ed287610f43ea8805259e36448f28a0d198634441178e5aa8fb16d455652cfa59e4c1c1cd8db0a8772854137d235141a47bc02484eb0d9e110c13787a481a7191c32280d322ed396624d8e3a81a7034c32386411cb250ec98191c702820304a3dd1ef22be2852a3cc36d1cde39b42178364a877396432084d6a6932d8c3428b509cb348d406986470c8a19049a484a92896022c65d8d911f1628548f28a0d0092344472c943aa69319049a48a14a8ef32042ca5475897e12729a4c0d30c8a19042ca8c81212648d49a4851309361394a24c04923d54d2684992350a06022ca09823726921b12a09ce3b2273138c27280490dc9425657092b528253efe618944881a7191c322917728ea10e406991490ed31da46a040d38872190425580d30bd2140c1e582950116135e50a846f819a1652069c43928ea01ac7df84ab0faa48d439286470c8217840a580d3093a44e404583bf03aa47aa069c4ab0a7601a491a84d7212a16540699477078611a4237909123d551de91a82ef05ce09cc8f5446f88d211bc68e5475887220143ea547393662adaa38c42f0eb61f6215fc2bf22d1511e3869446a8df270c0114de3a0da178c2f38507027a273c6f1477d8e86503c3be546d9b961f4c2188804a8d733ec482525fa4be0ee2a34c2e70e0946b65868b5b15f246b457154678e0e0aec3c751b1923e270c8d85153a2a62c32a32c7df27de4a7286fc7fb27dd3f568c58fd4978f10145e34115a02a10dc2af8d991efe0d8c8c4836b074a04542ca4d85886e3612832c14b04b2437c2f585530f1e0aec16290649b0b0d3480a8f870ea21d3c0a48d84a8c71fe43eb545d914230c46428f27048651243d6945ca8c31fe49f7545f8ea210e43ee545d96f249641a293d2a8b7364c5e7cbcf0dd544e63228647247210e41be814b078a0f0c2f09139053d516618a827905961e3a91cc019052a48e41e1545788f64a7c23f51a3887a468aa1ac019286949de49c9276a2ef4fc48bb5455a2920f12a29cb5115a6344455c5451828e42a2a27c43b02923e1a828d051286f1d4c3e991c122563fe478f8805086229f2828d1c10ea62e842f38f1f033a29f223bc091286d095e189847704ae0b3a6d4d2351862254c5b492491b522f848284f1f8ebe3c7c3e9842f1009)))) (q (q (q (ReplayFast.packedGroup 6 0x10c1208ad115fe2db4a208b771a8e0292021c0a707e61d44320843d0faa010c6d8816b263d010e2ca8c8101a24bd472c8235008608bc271820d0a061dfc988806c8483029c1248641142a16540628c811cb2139c024945d227a25fc92d423781421b7411b9422828f16540a38f2b1af60df20a3c43901a2051c7c4837c828f034406284390c8e191432080a70b82178407e82490482051c0458e3b2472139c1e6896f009248ec89e925b130a20744bf88a11b222de499282a1057e194495d84b8828f190421c80c5048217840108483028e1272120cb6115a22d3c5b69441268e2d6467989951276333c55b91b315d22ddc19180ba828f12b46c886410872191c32285c10482462497a913d1cde084c0a34241895a364432085e101a20314323906b0872029c3a886450b822de412f913d24b609041d0814712fe347488c88a109b20a84136876900da0efc9a1426d96f244f492d8985103a0afc4bf8d910a2a14ec386826d28a50a86a05925884db30c449c8d9104da38fc35191f7094617ec47182a0857f292c79a8a46854319444188acd03fe2aca12fcb791b22029c124864101a2031421c86470c8a1704187804920a615e43b483cd12de09cc109814704be47943688b550e1e2d6a12fcea71b5a2d44564940b0175051e3d2897f130a2f2435c8a6b060d03f6a3a80a1046e022a069c30f1ab502fea1e8b12814f029c06986010c6230745d085e30a0e02fc3ef92850cf603f4840895c81fb109c7e940bf814e034c31886010bc6141c60e8129174203f40a08bd1017e051c2ca92bf0eb611943ee83fb085e0abc21e83af16ce2ddc5ba87a5288e25fa08acee515ed03f605380d30c6230743008ba120da03f412f91751772431c04490f10326066c14891c10cf219ec6118b7516ce137c3fd85930fba047c39682a1074a0452150d271042608ac919898512fa2f245d38b571afa134a12fc0a701a618c460e8601174241b407e85951e5645d45dc9117033a066c8e08c2304be133c2738049023a04561b28c2a81fb023c3ad82a108dd034e8ed80d3014e045407e858d057e2e8496585e688cb3864926937081fb045406984ab014e190432286470afe005c48f875b0b2627ac2f080c301aa25d407e80e708ca1b949c840fd81aa12ac2bf80fd169a2d9c5ba8a0d1d4e1a0c51690530092259c5049118945b017c9da870d127a26144cb87a506ea2bac0438ad693a701248294975875e0f0439582c705820bec10982310476259e5b38e6d08e21e948f287b78dae2ad2238cc8512fe25f44508ba706ae28b457543c180be505c38243af94d249745ec411581a612ac254849f014e04541d78b75078216342c982bf0bc6179c8ba8bb901121afc878819303362d9c14887dd0fae16b439686fd100a28540908d371b120db42348471242e0b3c4bf898503ee24e44508bc916ae1c9457e8bf523ba4c12392cb511e1a2ae21e0c3c10f6d1afe869937089a7425456443af8952029ca1b91c10ea62e848788bd909a60eba08ac0d30952029c32086450c8e0e542c686bf0e4a50b43ad82a1022a1b940258f8a8e4b029c069849f09520e5435f859316ea191c322864109561c947c5803f0092006414b875b0e0a1c3439582cb16ce4b9411a921712fe24e46188b57225a48fc5a84725895612a402f86e50e560b2c03392b9212e457a27fc6470c8a13fc00c46bf8c8a51ba1cac6470c8a1d4c1d7944513a6134c65d433196a231b45ad40d3814e034c1ca94370c0e44ac35f85910662007c4dd825f0e4a1d642bf801709c6430c2674725814e45a43ee8ff90862005a198c0a701a60e54a1b8b750d7e181c89585ed0e4a097c3db857f09c613ac2568975066216c42d68019052203dc076946d00961cb4938896704262e4c5a78b6d16b24a446af8c6a97271e947178f1692eb0e5405380d3286e181c35f872504be1edc2bf84e3095a13ac5ba912b099e25d4a138d350fae1cb44028967142a012469b921716cd26ee1e08bb9002d259e4c28bc91a2e2d5a3dbc0910a1a4282392c0a70782270c5dc8bdc8d7f0afc05343a3874609c2237c08f123e05321cac0d30bce2fac2f385e32126029c283906d174211bc2ca839501a2270c64e90510b5a097c26784e2857f1d6c15f40d381a6029ca1684ff8eb626ea26dcb7716f22b42232c22f210e29c440244438c822852150c06900ce27ac395850f23fd045671a85e90a1e141c045806d041608a497240d3814e19040698115142a1654640850f2126504a0b5c43d2349046e71790f3150904560538753288a034c32386450c822854237859528ee0344287850713a601b414b9229059642ba069c6470c8a46c4053c0a70fbe259c8ed92850c02307442185e30cee15c46c68bea814f029c3008631183a178c39280d31b1a017c04885710ab619dc33c84e90ff605a40e9804923dd034e05386310c02178c2769235183a1654062816b1e56034c9108c9d011e071c88b8fd5033a19e43ee85770e5a48246d48021097e25fc08d8c85022a2b445b6934716ee02ea08dd2f506ca1afc08e84e6822b2de43d286cf0d92139c024823c81a7029c30086310bc6165460e8f2b0236052406990df16ea04541508b66822b3b0408a42a1a46a2da45bc87a512fe30c426d8dc71c09046e2b8855b0235034e3188c1d029218042ca8f2b0bc6) (ReplayFast.packedGroup 6 0x1914320828924e90c864e787ca8513010c1448442856305047884289814e165406889cf249a4c22136c78128d108de3228641014e010c3c3891f138626ec9f88a18828f191c322945a81f33aa42d289368087029c021929d0fbe03e43048607028e32aca3282370e9e177212ccb3b0fda2d4211bc0430a064a7207cc0a700864a743ef80f9028e32ac29687d2828f029c021929d0c8a191c3ff81470ea22f3a0a3c6470c8a029c94e87df0ffe1f542178bce81f3010ca3280a700864a743ef86450c8e1ffc6ce8bce817f44f43d240438086029c12480f9095602fc0a3858d0bc5051e3fc8d991b1a15cc654878b062e1ca205fc0f9095612a402180a7017e4c0c0a387491b321d443a785e30bd644544ae85ed0c124afc136844119463e0c0a6846504560daa0a6c049023d051e05f80f90956010c0a38609029a11948fe87dd1946135a0a6c0f9028e18242f680bf260612ac2548043014e09243ee8ca303ae053421e835d21c6135426f80490ace09b42ef913119620d84536414d949250e40a6414781f2010c2f18d8d20b2285402180f90bc6363482c80a70ae6024c04885e70252156c05f849f049213a40248c092416051c89e83fb055e39bc74a87a5243e25fa05fc0f90086029c05f8d990ea21d3c2f185eb04b2052425c40bf81f212ac05380430492405405f86092256163c2378237202a029c1448439212e41648e980ff27ea4192144d015266e372c07f40bf808640541d380f9093e029c12485e30bce36342ad94070292050c2b9905923a628540a684e9018a0124158828915a251045748323017d0a265bc913d0f4a25fc49c88a106420a8207cc043014e03e41df82890ff2140c3a7852d0c12181c2eecf7921c514b6053874f0bce518c0ce852c8a07029c270c7f90fa51106a2890e28513110414486070c120efc07c8043014e119427087dd0e9e438c7b68a1489c30efc144844108ca181c30480f9008610fc26bd0e320b2285223bc233226111960218de488830a2430386090bda0efc07c8043014e09242208ec108ca438c21f87dd0fae1d243bb89d304d911962b984eb09c60124261826c88830a2430386090bda0efc07c8043014e092422087490e9e09b48718f61009213ac3bb87d72136065c2c8811e88830a242f683bf01f2010c0538249088211dc1368f6108ca0674269c69f0bd5119602187dc888311043ee4289877e029c02182490bc6179c5f58595051203449108c9d033a16b43eb87dd0eee1d2484f43bf8086029ca308043014e0efc232912b1b0a3792232c0f90086029c1248464877f010c053824909a60efc0a4843b08de17ac3eb869f0eee138a269c25902960a242f543bf8086029c12480f908ca44ac6c286090bda12e42b9905909d6138c07f8a0d23ca0124261814d16ee03141df8e95227a1e9461991f68973006c9af8019215216c4661446f88761f72232c5e30bce2f040a49353051200642898045286215e46cf42898ae64da207cc0a70086024c047875119560a24304846523fa03e400f8d832152488411bcde5029b075c11b40f9814e09243a88289011e010c23290a10c12053434f86c323fa17b4655826d1ec203e46078a1484db09b40a34465814e010ca2f43bf95a22db4a208b1315d22ddca1942898086029c3a8808f0bce1f7421c8fde828f51041444043808616340a343afa8fa48b2167c23100bf01241394043814e19143238043002e1d4448b80a70c8a191c0218017028e471c0a0805f01823b7c64087510c823e741678a1484931b7412442cf895601b4185811f0242457c27084d509be0db41d08f310f1e36443868289227a514c0ea87a485132b4457f8b4f16262d647798ab683ab3efc4bf4147814e19143238043002e1d4448b8641142a010c0a385dd0b22030c06a801d0c8a191c00b801f2886029c1f9912b061617b432080e703aa028436e94171d3e084c1068243141a479416788ab12fe2ddc987870d17061a145748d11154507561248e3b09ce0124121826d11562bfc5898d3f156d051e32084d70085017e00f80a70296417421c83c50a2615e429792c31c3d010e32386450c8249d402184a9014e19043a8808b00be17b4304912b0bba163c1858289060e0ebc0a3944d0ff210bc0ea82491b221e3438683bf15a22bfc5a78b6d15d22adc82a8b58877f44f490b8b8d28a5051e7ce814714290ebe21c9334860f10f411a82fa80bf029c3a889170c82017c50a4241887a31ca02fc043238e04a4254808b014e1d4424f86470c82017c981944b1c6a32ec0338169028e097c11a821103ea09ec1208ab7169e2db49a38b590da62dfa120d13d24b625fc49c88b9246209041908ac9248e2bda120cb5125761c920a3ca4101fb048408f80490741017e05387510c8e191432084392472050c14a93b907f23e749aa805f061608d4114878f0742137c68e40438c8e191432080431b264fc44b64043814e1d4448b80a70086176c07e8d910492190430485ed0c8e051c12089f1146e2d845688aff169e2db4592944116262d646c08325256e160c2c28ef3132a2adc456830715d2097c50a4307864a33e49ce424181fa17b4136824104be36c40b5424184822852136d13d24b6090c4bf425f873a01249ee42419f3a29042c88237a2be0e840904147a886010e0538751122e029c11b8249028e)) (q (ReplayFast.packedGroup 6 0x3b24482491b870e0aca3b8c2bb04e516363f689fe805f15f437184e880470c643718dc280370c9461d4019880e0dbc1918768802f006c00c8017005e008a022c0d1039a047a01fc5771b3d00be9af80190036005c0229097005e16bc5d0402f97724d7c00d8019002e044c01789d7143100be00c801b002e011401f802f09cb15f4272402f8032006c00b802f1b9e16e44eb91788aa31c34896402f9942163424f801b0032005c2a88bc709ba1b8c48d93e10716080c786893f127a306c4c287710fbe4b54340865703a200bc62a8ffb06852f1e00c926497734d7c00c801b002e011401f909709d215f42d78a188ee31e9436887709743006400d8017008a00fc50c8b958afa1b742744b938b061a444824b8d964e16dc54e4b7f8c1637525bdcda116020cac5754b798b52068ca044a7da01e397a536cbff1df603b48c24a4186b622e445083fb19be0f3c19281f707660d1413d8a31818a07d49414a2d8cee19fc0ba81d2944313dc39886f2941330d43d24a0594be010c53f40a39f02028a4fdc0670c1d27de13f83b293c708e436249c39db21d0487a8702937744cc84b499f96362c9c2f88b1892eb322456d496f95b2412c575490f9de238e4487496d95ee2c0c5808afb21fe33ca4b3ce5715d5257671b8b70923f2cb459b870f1661245e56e8407160d0ba61748cb2922b18dc33b48659f0e42241e2485582e6064c0eb47ffa82e0ac23e5cc89080e507c4d147b7a2364f1c588478795da2d7410d8b828efb121425a47779d820d9c1b286390c6a29a23bacec910791da61f08e7e8cab068c327425780920e7c323831923923e944fd81c50caa0b2c15e82c9143a095a32ac04906320e7c8e48fa5045a083a144c39f00920a2413b464f8c9e010c32a46eb8396381a34fc4bb09c9044e02181128ca30c349ec464784620c3413b46459b7e08cc7de4641871a0ca406383468c6324e483181fd19b230c43428d8119e647b419c83e9120a17864188ec9188517762ac85650cfd176e18d82e705d60f0a2d8c8ad056516965798087158914b657f80a515a1060e1fd81d117a506060c1818106a9140e45f8a7c89ff0a0c37c437986f22a6a270c72314421e3226bc2c7059a11f225cc5711bb511c609b920088df1d6c8fe446582fe054c43244438e2a1c5c4184441886e1f5a1e0cc9106a50efe9458c44875f07145e9439586323e921aed2af16490c861098fa8860f04dc0ef83b880c71f7403187d6856307cc11e42978436094a144cfa503de0912136d2f115cd08de3a484e083b34ad457041d596ce1edc5a641478da23f2208bcaf515be0ff458440fd86f62dea079c03910a9039e23c847f22920b340b983f681830f3c45340a78b0a1e6c1bd8bc701bd02563428e0e8087029c50280a700861d0c04a87df0182051c3e940c1808602543ef90812539025605380430e8609240ea86092256273c04a87f9022d02560ea912b014e010c3a18609139e27dc69a80c1012a039c0ec808901fa03cc2d640fd8fba065c21f90a3142a033407e41d98086029c1248095018207543a1912b0c12273c0ec89f71a6a4d7c00b85b124e507662b9850d28cd07560218ba10182025405387431bc6425c4f1906d0032011460791790dd616d49af40e78efa029a060c0a700861dd4060860906410306021891f011e02542f3812920da029c3a191fd049207546558093190a039c24f823716f207642d58dcb0b5a13441fd82f505d60abc06a80c10f1e022c38692e5235a07dc13691af15ae2bdc1aa8c8d225909b65a88b01162a2bac34186d1079e413211bc0950bce04a4021906d014e1d0c8fe8cab123e023c049877515a22bfc5b68b1315d20ff48d7870d203d076605380950bce010c836874323fa09240ea8cab123e023c04987750642407c3e987dd00ce05040b4877f05ea022c91592e50422099c80d41d5811e024c5ec91c081cf010c48f808f1a16025602186410c8a191c04a80e724e9045e18b878c81cf029c3fc9080812b010c053809501ce44ac2ed8e66812b025425486470c8a19049258d9281cf029c11b83f3012a127c320824900861dd43a180e7210e321408b844301a21f541fd82f1244e0abc85d870b0e1a2ddc2f0817b0352075457f8b6d1626267c468919883ab4794753912d0da2017208bc9cf00da0c2c3c640e7814e08dc1f980950952191c32280430eea1d0c2c9832101ce0764158817b0116178414b870a81cf029c0218775064202542c9823707e612a432386450c8209243a1811715a22bfc5a78b6d16260c940ea90d5203e022c0bd8a6d035203540738b77285e2ba20eac70d0efe41bc4ca88a313662adc7cf89d2822f029c02187750642019c3a1826d012a08dc25486470c8a1904124811721aa1e3c80f87050782022c10784df14da28c406a80e704e62de489e921712fa11c45d391190b6a393a08bc0a700861dd419080670e8609b404a85930f9e08dc1f9864104921c340ea801d02820ac4061820f0bd2035408b811901ce1bfc13c8b7905f6084c23887a523ca1b5c1d741d58952029c32386450e860e540458297257a0c1c89e8f2703aa485a11bc0950952191432080a700861e1c48f89c31376286204ac6470c8a029c12480430e8608dc1448609225613fc2ed89cf1a6a399c3838d9313f6411ca188095057609cc48a42898c8e) (ReplayFast.packedGroup 6 0xc8c1018eee9abb0f841918d5c98e331c41a14df785660f846fb4bd9834a2f6277acb3d1dea2d1a809cd8d0aa60124954500f8e9a1b1a5c6cb8d16893fee560840715a93fe60758c2c9fbf132c3614fd38c6e1f4a324c64921d11d6e3ac875b002d3efe30b8dd29c8b08b45fd4d0f89ee451a5e3d0490ea635cc0d2864f178e39142b08d0e9f3b0c9446e4e3587fa38d27c9c1a321d93b3610b8ecc9f132ca42c08b389f0736444824f658122023c3b34f27960e100457940c38186022277ecefd15913c7e218847c81e32c0c1928ad4808303c40204f118822479a08acc85114604549804f01898a2e5c2b2877e9de3294c509808091eb151c141888f11ea0204312918c9ddb2c2c57b92cd24fe0f448174ee583a21ff42404ebd8a720b2c4e787289b5745045204bb7862210bc23f465f9b562edc6d58aa1071a2a0c7378e6d06da197c55282ff085a51f4780465f9b562ab4550838d150639bc736836d0842197a750cab30e1e2aba6efc53900b6377a73bc8450fa936ae550838d1cde39b41b68dab0ffa2ad218ec31d06c536ae55a8a8303a2360c6cb910f062e120423f805b0856005c2ba89910cfd365e0e88e469b070c448e54a41994e445c5204bb7955a1fb455c4a418c76005a518d085210e365c00b48bb958639dc30d804315a9173e31d85ce908b159432745cf8c7a005a2e6c5610346005a2b5c6df04663ac41ce8a9f0ad60dac5b786c50e9a03dc5db456b9d423ac41cc8b1716de0db45a98ad51b0a2d9434282330dbe0fec36486c5280a2f643968dab0ad606745818325079e290445d85cd19be0d140fb80c5250607d413d83b3117a266c67a8d828b9b12b45b2868514fe28fc4fc88a5113e255c60283b507660a0413e827f0b9a134c59c45cd9d56161c2e685cf108a3a2428f86f291770f3c19283fb11b6227445d889f0766337c1a2827b03ee28c2520c36d14813ac611986df28513a8636f8233097e1b2273fc39d233d39f64488d089cb71d143a380169cb342b40234e57832e06541b54e4f9e9e1eba71cc80b0942203271bc6e3074538d61958f931cd1386e3aa8e1a8a5f1c14385852f0a21386673e8c889c171f4c3ea8d9d1c0b069400b4de5873231a24dcc43313710f261e483c3033a11126f1c43b0872005a6a6c7e30c2e35326efc3c526ee05bc03640cf819e02225e0cbc10111376e4bf898512fa30c47f38bc918261ec43d989810e3645426eac29b0791372e2f88f4f1bb9371e3fe8eb09b2743d43834c738d1a3af25e2c431085e005a3b8c20b0ee249c2508c4bf138712a42714789953216e4591478389961e062d586350eff16bc5bc85aa8dfb065433c4673a8325022295c75318e63522281c52f21ea140a046c7550eae005a045c425002d0226044808d0116005a281c6fd0d85070e0e187411df621a214ec7410e421e3c294870283871b7c3a087830a56070c390857b0f1d070e5b787830a561b7c74f86730e46443c36f8f3d0a563a7c3398723139e1dfc3a086c31812364c0e18091045a1c2c14e86791422068c59485b90a062a7c0bb814c827b04f42f446738e821e3c339866d0aea005c6f189c28a571e243c0852a976f16e4594452b8e821b7c36283150e822edc03686df04ba1c0c29584ea976f0c5436f874100d22edc6e38702976f0c3c00b8e1300d21b7c4e147839b0a2bb436f8741178a2dbc5db82fd06320c541878b1706f6373c0368783002e11142ba878b0e1a2dc453e8b031b963754a0c867c9bab07348bd91df0789372e0ba8dca9b9f1c842bd878a8f072edc18a86df0e821e0c381878b0a52371a3c1c9cf0f06070c6e5d10f0d01371e6c98ed8976f1b7c3a08bb69b630f347c84bc5a48a1d0436f8bc50d8936a64bc8272978b491472e90d90fbe1d0436f9039139e1c8c18c85350f2615d41188017178a1b0a6d0d149084a11f25e2cd9317ca335c8a484251789364e85690f49b0b08cc36f8f3c8e9b1d343a580169b0708cc6c2836b1b0636146df839d153a08cc1b58b6d01ee16e45934d8595a62db4119872d07f63614215843f034210d458a8e5d16e20d9c58083870f860e7419283cf134626a454e88a3103e0d1408684569b0b0be400b874b16d1360e8c28b689af72af45508e6d043636b26afc74b0ff235cc678855d264e456c5f24d5b8986390a4b5cb8f102e20344b58fe70e7934fe91191e09a6b2bbc57b89451549347e5b68d5116dd345e23d847f10764a7a685c7fb1ec9330e324864b098a35e400b43a380be0e8a658caf106562b6a651c915184618dc30680f7202532863fb86370fb13246024802e979733bc5e589fe991b07f40048025068605847764c81962e010c5834477887a10fc23b801698e7335c3854c5591b2263a622c0491d8203bc68f8199211d30f60768bfe9877192c3248016986b00e401d8b83141d30ae3e082e50f89303e1cf8c3c97bb005c31d908297a72bb44df8ada97a31f545b74bcf887e005a4d9cb07155626cc5964115915a236c3418114978f29243ea85650fad2ee62c085d2877f18dc1df4ba18dae4c2a50cc71707ce1ec20c3c3470686058415c818693ff0dfc10d8a5c904731ec39c854b0d751efe3cd87970daa34c43df928e81bb25f45d3821b06fe26145e486d50d6e1e641ab8353031a1a3435d8f23103a036c06e8f471012208c75049d783fa))) (q (q (ReplayFast.packedGroup 6 0x2bd43f386d10f4a25f46098985179225fc6188249139a294c5098b011fce26046f98097171e152c4068dfb157d152e5808aff0fce3dd455f42358efe2be46ca8b0315fe08d41a68d3f0a962bbc87f8af70da23f244be8c13174e36e430885ad01aa32149744bfd83a21ff4607454b96021dfc57c8d95046a2afc57f8af70da234fc32c8b03139a294c50987e115fa2fcc3fe857d12fe24e43188e8b15f6396c0e48bfc846b2bfc11a836d228e403211acb010efe2be457f8ad715ee1b443418235089219646ca8b03139a294c50987e115fa2fcc4bf898512fa24e45e48c1313022afc3188afb1d161cb472d87c10f861ad40be854b0a853a2e2be87fd00461e2c7458aa48eef0e6c3bb42358efe2be46ca8b0315fe43fc57e823521361e92780c39d0eed08d63bf8af91b2a2c0c87f8aef15fe27345298a1312fa304c11a86110c5a31ec3e28af308162bdc5808f5f1bb508d63bf8af91b2a2c0c57f90590b5616b425684bd01ee03d488482351e02426e3688af69e0326145e4897f1272341457d92e51cb607dc914870d17de2bda6cacd950c6e16ac2d6917b2135365683a804315e62bfc57a82491a6a2c042f88d3f15ee1b443d28a0915fa25fc7af8c310ff22f142c68d95271d34d69508afe8eff1dfc57e4c599e0231623bfcd35098a325c3bf4781898a1e028a8c7e1160134fe57f8375157d34d68988d351a7e2bc457f85b91512074457e87fd22ee15f47239399221e069418b84d70f2944c65788aff0b6a2bd2874c7f9289a1d248b08c089a7f2bc457f8aef069a2c0455f8c8515ee3d7c3f78afd1a7e33d45cd8afb0e1a3cf476c87410e061c141098cd722a201ac02190f49a7f2bfc3f78995131e228c40d8c1314aa3f2434c88db0b0216645798c8921d134d65788ad70492461469f8afd157e2bfc5778387160244c43fb8b031a6a3ac41ce921aa30b2c048988af7157e196457f89cd14a6284c6de8aa507161b5c3d2897f0c622bec57e87fd22ee1d04270910f248545ee3fb8afca2f3184433f51778afa1ff4174874d181144c657f87df0fc244c45814dbd846636f41cc8fbca2eb3174824842d178d45a63088b96880b10140d684589a8b351449f515b839e32728a8cb0315ae27345298a1315de243c2d8514da13616aa8a3cad70eee09228a0c1d1073611fa89cc6e31b3544c68a685cf18b64b4c3eb512584660daa88ac54f05b220e2878ceeb08fa0be400b4d3fa22a2be456b8aff15de34fc58190ff15fa43c41248d351b0a410c3969131160625b44c78c13137e1f045798611274934d655f8af715de2a948528d3512fe4494898cf5f160144964508c3112721b5c1a58f7d018a1a9424f8b011fc2358288acaff15de34fc58190ff21e2092432c9115048e1b5492d898517921b5457b8683096625f46098db3123b26145e4897f12721b541238abf14a6284c57b90a50d064d9c66786a51072148c48e897f114230c44e68a5314262c041f08d611bb60d2c0b185fca22b2bfc5778d3f160643fc8788abf139a294c5098b0115ee0f8434186d114121e944bf898512fa26246188bc91826207c7ba8981096636cc8d38bb29cfb057c73e50f38e7643b2878c387157d2ece7f38981176536ce2058db2a1db10243e14d3f95fa315e1248ad72282173c3eb87d3087e1d3c884424995fe2bd42dd8b0115ea09242f88af300862bdc55f92a115ae2a242da8af101de3b2c7608b8515f2044c93384ad0d062bf412f8aa51a7e0e2c6888dad0e1a084c913836a84932c0456b90ed1512315c57b92a115ea16d45788ecb1d822e1457c84ad0da209248688d3706da32667af8a0884932bd42da8af11d962be457e8af70d061b4464c8abf2542194c00b824904be2a9469f838b1a2236b4504870d04263d7c91391a898af2bdc9508af50b6a2bc40778ecb19323b045c28af90c9612b400b843d02d651e462b50ed8b762bd2874c0431605439e1ce8c44a1c72f7484390df8b9e1f5a869c87b04493bde77b86a30d4207f471c4f4d8316064492049f7810e3d349bf440d8656203c405883d081a27da335c1a3230d0106020813901850c26305910f0cd219ac1844bad80522eb22d8c36f0b61029e2c180a6a18f0c8ca154f998f323e627eac19f1fa9430e3f7943ea12b42548ed452b8ea614aa5e5c6d5179528863458a20a15f0514a0e50ad8e82277a854c0432249053e3a98702827f068ca014089827e022209cc139011105160a2808881eb03d404440cd819a02220a5c14b011102a60548088803f007c0a7401d803a053a07dc01d01f503fe00e80fea14710fc53450a192e22d7a84fc7a50daa2ad2237c093011e193c2374a418ff6290284ac7df248a29068438a40970f01245c3417382e605a46ea5093a8362dc2847cffb1579420e61d907da75a005a836c1a908b541ae09d931697bb421c21f8bdca0cb3e7c82e4a25944a359c0444e59a51a39620a0c1410111417600b87551811415629c847b08f205d4163806c8a57264c295477781de1dda6a6c5f11a99208e369821b110222ac4a189a1049e3fac9b388232429414680d879d0f5235626d7c1311765357644a8d0886ef0ddc6ae45b18b6236ba80fc3770646407a5d6c5d30ba205542438baca09b167499f504b8b3a1f12823c07b00fa1cf2817c365024a048c50e80d103ad407e1018df6a037) (ReplayFast.packedGroup 6 0x41a44068863105a21d44d1881b1f921b3c456896d22f21aac386857d0f1e0bf420284591cbe1154812818109b20f3483b832d042608948998247002e0c2c2ed4bd9992a1fc498a87ef02724cc44b3837b00ee26a440f93e706b641a440688631346206c7e486cf12da45e4714870d230a14f40c791770b721b2e0de91992211063e2be84c5172e18e43a686cb002d01de3f8813926624c543f7835b188e01dc0378071230901de3f8813926624c544b387ef1912311c1bd835b00ee46140c2818f218e442203bc7f102724cc45f1931512ce325403b82e30b6244224b6ce290b7616d44b690ff22ee30f43a647f197b21fc48bc85bb0b6a43fc61e91768fe31fc48d84cbd8c7a45fa5ecce290e9a1c343f8902722f225b671485b51df645da3f8c6dd1c51136657d870f15ed0d6e38c871516950aee2b0855b0bc50a8e31a8639002d07ae36f82330d8d04e671481390e96356a09cc139235a45dca2085b522f238a436e857d142104e60f5813923cd090e21a90ae827338a465e82bb0dba34348d6917709b24544750870d06b60d941b5839b04764c541f99441002e1fbc8f8857d038e138c274811d048625fc79d84ab0186067c09c867f0cf201b43fb85ed0546257417e8eec8487090c2f68679033e030a1add1ad22ee136471486dd07f6451c72493151ebe45e43f8835b087e257463182ff134230c44b6435b8e9a29a436342bb85764f041b242bb8dba343415d836b047642bc00b42bb86b610d480741eb997a46b48bb84d922a23a8471486dd0e1a479c8fb857d28822f641cd91091c9236dc1b580a904761b0400b878b0f1e1fdc17e831b12ba0aec16281eb028a0f1a0f5d3150fde0f840f5870f114e2bea0f5d31507c22d2c51389e114ce2bdc9668eed0e2a0acc19290011146314c4688f25172607aa724ce29288215f426c86dd0e1a428c21a8e48a1471d3488180169c930fec98a87ef22120f848a88ea1038e069421f867912ba17b497f8a091152263c36b8c0516962bdc374937e97b338a48fb94410afa32f426c91511d421b74386836506ce451c3608a69214639243c78bd9038e10d44ae82fd0cf217b47768f5f0dae28228fbd1ad22ee45e42da9440a3cf43fc8d691f722ed32f68d691771c521b748f384c3097e32f487f91f78b72510265ec0eb197a4e0a8f8c5b522f1479e8d684d923ce03ac02590ff22ee38a436e8f8d0b6e45e28f3ce290e9a390a8d6ce290dba13146868bff01ee46b226cc4d9234245da26cce290e1a1364a20839d0b7243fa26cc23322661b746df8c2d0342005c3a682eb27ba35e426c878ea3c31fe49b651cb8f1a38543b351c996921c3c5aa51c5a2a245ec89e8a089e371b3c78d913ca3672c2c4b38a6713c2289c99885b0a3631c34714902703921ff48d487950d0246be18b910ea35315f471450278ffa1d3481391a8a2ff10c48bf51ad8e9a3f7c07a51a98e9a005c188878ca31b0e748c651a78b5e16ac0768672a33f1d343c7518d81de30b28c3c387221145e68bc8b3aa30b46145a5871b27d1461638b870f27c945ee12c87ed22f31c3c59f4a6f8e1e1c6c5378bb316a945de590870f163945468bb8ea122a244228bbcab915a645461c59440a28f10a42158016a2631d3c8db5109a7a62b2287fca970e1e2a4a852c5cf0fb1426e31a8bb4a0631b742b9878a99b71fe43a48cda9f973f2c0cd801c9f974bb40cd801e999b1fec6664f1f83923c7a778cc111d174b0c2e74ded862a43926cac0b11e25244663d87391221315e7de8362923b1b84089477f83fa1a923bbc37506463faa372c32306ea0fa46f68a088a971fe43a187d50fa61c0c2ae8bc48493101c48d4235846a09243bf8af884932afc11a8249154a1b8c57e4249846a1aac0898af30a961b3c57f838b0f4a25f46098d95069a092432c86e518ae2c0c7b18777123a376e312840b0f891dde5778b0115fe08d4367854b07161e944bf89390dca2bdc3418247214a1a9424f8ccf0e1a1aac0898af312fa304c6ca834d0492315c5818f63130a20745e480350afa22844e68a5314263b0c9858afb1bb62bc43bb8a89009640cc2728bb3098205f48848e5b25b5376e47e8581137e188481189050e5a0ca438184ed1ce51b9611a82470d561b926cac2350a962bfc1c586cf0f4a25f45d38ad7190a2ef410d8b83031a26145e4881d12fe228449c824714262bdc8528683226a103c6d68343006a093c2a6844b24291dfe36e8afc8a971f7c57f8b0125422bf43f787e115de1dfc581423595fe08d43ef854b16062c049508afd0fde2bbc3bfd1170efe46dc69fc7d30c762f123bfc74f2061152e11a915115fd08d655f8b010a961dfc57c8aff15fa15f457b86d1046a25f43d2838715de1ff46ca42358efe2be457f8af70da208d42a586591a7e2c0c57889cd14a6284c60989410c4e26047458aef1ebe0e1c6d98a090f4a376c7788817123a25fc4c48899124630c47f3881f0bfa3dd47c74e8b8a961dfc57c8aff15ee1b4432c8d3f15fa15f458189cd14a6284c3fe8d950f4a25fc49c86311d162bec3968e5b0f8207248bc4d9595fe0db4806838b03a22fe455285911c0d34fe57b823515e2010c57985810a961dfc57c8aff0d061b4455f8d3f15fa315e3fb8c569a7f2bfc69f83231f95152e89882358efe2be46ca8b03046a092469f8af715fe)) (q (ReplayFast.packedGroup 6 0x17b42fb8679123e30747e291de89eb091c27a91088bc30f942fd8a0889eb074c4be8c13069e4c543f78985179201dc6c8896d12224eec8798989103e25fc618881b192a0d6c1f08d6526ca246c20591851072014c73e44afa2a202fa24ad3830245074e3f887a300ee25b4368920514ce2d2c36a913d0d9e1ee41a781d3100628e48f290e70e2e1ee41a7931512da01dc64a835b1c521c344b39331192606044d4880d103e224c25791cb05fa1252257c34f262a0b441818495a00244220e9c7a312da1b4436a8077227a1b3c714857d1f8a43fc2dc9177094e19645a5871700ee48145338a27069e4c544b68c9506b61c3488489070bc23db487e801705a20c3c117878f05f23fd4205840106d612540e981f71ca203d2253c4bd1385074e87f8e290afa196438b834f262a1fbc4b68c9506b60d0c63881d3113e310c8c28c131ec5125687f8e290afa2d2c38b8077240a299c513834f262a1fbc4b68d91192a0d6c3cd83270652125410481d3230a20b402c88871012239c14184f5095e129c37d884112b1074e0a8903303a6227c4518c13132a374c70487b2892b21b44398871107220244728835112a13d425784a70366342440f84949feb1fbc48d8d070302228c0868831068a0d2c438832704113db631c8f6c9f8b38a42be865916960d3c98a87ef009213ac25484ab120e17841ce8fc501a20334036822b062a3e522f0c34f120e44245a5871700ee48145338a27262a1fbc4b68d91192a0d6c4b393312366481c4548181043e17827e2ce291c2201242be87b9069e4c544b680771c0e06a40e68d0700da4cc4a2c825f1e37158c3b347f18fe22fca78cc6b905c61ad2697c40b27e5349e61186370fee45323f8d4410d970d3c8c393148d2b417c3d944d98c92420a1a7d44106171a5403b896d069e1b444b98e29227a0c6436786cb22ee257418587f11a4e259c51c92ab05123e94024839f0126023c4bc940b04ee29a47bf92bd0426449c697841109b20f1c74592ed1ddb03340914e8b897a12a47b04d2792da0d3c3688077227a1b3c3659177061638a451c8a6f809229ba1a7c6cb22ee1a544ae830b22f238a41a78bf322a216ec37190ff009244241ba896714df3b04693825f1cc2066400b434f8d2a257418591790fe211244b680771b2232541ad897f130a25f46188bc918264eec04b8a6f1696299c38b8dd319fa40b4682861f05c23dc440b8cb511de150c9d5834f120929be18591790d2a25743f8896d012e30c4365917700ee32542dd90ff221237ec5378fc71be6136480b89668d970c2c8f84695861645e434a8e290ff21b2c3248e290ff22f143eb46cb861645e4021891f0be238a43fc87f100ee1c3430886cb0ad2155c5e285b522ee30ec18887510f1a1b3c3719151238a1e941e689871e3211f2365c30b22f238a438692c318761a562da9176861738a4386830b0afa3a2c3868e2900ee1ff42be8f1b0fe21f448a887a512fa304c365804b061618444ae87c10e5a48941d58311221e1a0492181cf002e01b42b08d9e86171a5471487fd0fe201dc386857d1e361f448a887a512fe30c4185831710e90c2e65587fd0616005c0e48ff51e3d1f463fe83191c151a5671487fd0fe211244b680771b221c344ae87d11d42454489e87a512fe26144be8c311792304c9dd89110afa3f1418b83ab0f2a1cb40898c150f861adc698891f1dda0864724804d0bee1a542a14fc59c521ff443a4eed8e1a064431287c3123e1cb4089878a9c9301dc6c8896d277632541ad918514de47445a54e0b8afa43923e8ce290afa1f426fcc399212130f62fb8df892db01dc8e447d19c520c643fe870d21c91b2e71487fd273238a438687d10d96173a3e8c70d1c5201dc3fe81d10fa218443f8895d12da454460a872d0afa1a045ecc3ab221d25b64ae870d1c5201dc3fe81d10fa218443f88319181e26441fd91470f8a259c4d1881b17e60dd488447d18d9e44f478d8c0f2072156417c87d10ecd235e88788428fe351043f0895d22f638a43f883110b9e0c5c3ef88758afa443c33b47f1a8821f844ae917b0fbe38a4386830b0d96173c00b81c90cfe51048d4917a8d9715f496143c1802e0c2e2ba91e0831f167c35c41398da60c8c1018343114a227c5e48ba701b734c43dd8bbc80ef510409c89671c521fc498a896d22f201dc4ae87490bb613641fe87f1262a38a44b6917900ee25743a485db09b204e44b3832b0fde0dec06d88d3115a206c7e486cf0781036e3868e29262a45e43fb8043123e063c2ed84d90fde0dec64a835b27ce41a4406886306161b3c3d2897f12fa30c45d392b30f5a340422b80d5204a036c61191768bb71fdc6ce84058b9e1f4a185ce290fee1c343c6878b05fa15d472f8e0b09b1063e3f7837b277a0f942fb8fc90f661b3c4cd878d103e43aa03bc96d22f21fc498a87ef0272259c1bd8e290e1a4cc403b93bd1f921b3c2be818f22ee0604396878f05fa3f1446988cf115a304c644859d19d244220c0c3e50fde2f8c45489a902be235a03bc7f102724cc44b69179262a1fbc4b38e290e1a01dc4d189a91036207c7e486cf03020c2c2dc9177031f426c0c7430b80f625b464a87f1262a1fbc09c896706f64f9c1ad9069101a218c36541819c522f640be874d192a1fc498a87ef02724cc44b3837b00ee26a440f93e706b6) (ReplayFast.packedGroup 6 0x2d0c87287b5050208146c383750f422e7c66c8bef085a38b48249018850330c41eb90e50f6a17d42fb89dd1446010c1df8953064a20c48418e2d0d0a24142e38ec905021be2841c9dd18620f5c87287b50bea17dc1df8831109620d4447882d1686288c85d929d0086428c45c88a1064a1b9c3a19007173e0dd45fa834503fa2e547648f672105439685d929d0086428c4508b4310be2ab43ef870d069e1d0c81cc6e32071433e74483b8a177010c85183bf114230c41eb8325010e1ecc7ba8c0d069e149473285f7144627743a1885f10622ab44eb8b090ff242ea4ebc8a107ae0c941c389d719bd42ee4ee8a230e1a2284803903915be1b3c1ba806513af380c4eb50a398620f5c8ed87b31cca2d0482d8b32a12f16044b850839f4e241283ecf75169941b615b918103c534b669687d2a03b1f541fd84a5894a4dfa696c7d507f606949bf864f04f615743834c9d86e634b47134c519862358445c8401243a05645eb85250fca0c9400389050cb217242fe46bf83c628cca358b22877f29dc028804d00e201cc027806f27ca027404d88a118620f5c19283bf010e1afc52b838719be116c34e8c508d7f0144026807100e6013c03793e518620c941df808714e60f5c3d985ed00ee1c34450885f148e22e43e88a630be2297c502901d0d7e005c72d92270e0a09ec17783b31972104452746bf94c60f5c02385070d7e16d452d46bf811e0e9c93386bf0bce019c0948c9d1b760aec52743bf80e601c40378051009a013c3ef87e10fde1fb453f8a0514ae298c5399117080a4fa434289050b02296c1df8649212e308a202d1171cb64204202505f8dbe40e282dc7ed1819078e34d81e289171224245503b8a4614843da502b8bee2822812c3110ffa0744772847f00b6463a807cd6d0f5d3fee1e88a089feb1b7c0894fc587aa48027b8c8bf034d3dae023864f0bc505de40a883110ba203c2438fb6827b05e40bb813d0a1e030a76ac0ef06d608ec7b680169d434c1c97d83648b6718040a493868abf00842af414182824dc215dc3991a7a0d949339147057616ca3a3c7470e0a0a348eb4e87a6ce1cec204905a9d03270c3824709839236820cec19d0039157e38287090abe144273ec3c3086a10cc00b4e518126023c32b4e498126023c32794209c6b1f5485d87d29c53330c5cb4e0b881606b48cc4e09960e17c458a4df18e821c126f6ce530da2070c5ae4dd987ce3a047be4d99970a3b042b091471d6532fe18e8b22992b451c00b8381045e3daa649c6e1197d0c760778f6d1d8234f431a8016858b10b41cd81d1228211ec162831c9907376c41c8ff11da93206795886498ef184c30d8c80972b032c00492c09387505c867878e92cf17c49ac46bb95a62a84568896715961b5455e8a8515824f243f7923315a2270c4be8c1315822b443f786bb0c222e546448ad48d772b444c28bc912fa2e9c64180d50daa086c35d83530f3231dc35c46bb87f63fec3ee872d18ee1aea641c6d504360d641ab83fb1ff61e645ca8dd91a612e5631b85bb158d259e5688a8512ce270e2dc8ac292db173c83e4967959e2b440258a850b762b1c2628b9492b317dc41848e585f24a52439c5811ae121b63e991290b9d1fc60e4801689eb086c71a44af8aca19521adc9a125bd0d3ea20807780ee0d3c98a87ef06b612bc4c4881f12fe30c48a881d312ba38a438684f522f215f43fb910907c235942f686770d02173c0d487510d97116c17e879089eb01dc1a793150fde0d6c257897f1862074c4ae8043123e17c46d3910886b713d40e9895d0086247c1a7931512da01dc6c88c9506b638a437186cb22f217c42dd85b521fe45dc22f91090fe2097c4b347f18fde35944ca83e106f60c8c7258a0911b631c405886d1056e032c5338e8688bf30ec82c845e8d97074c4ae8e290dc61fdc2be8d9b0b9e1c346f6887489eb074c4ae8043123e0d3c98a87ef00ee38a438683e50bee1ecc4ca899b1036207c25786e30d9613d42be87f71b36382c2e782fd20da19fa27ac34f262a1fbc0e9895d00860f9448f85f70f66265440d86cb12da13d43688e2900ee12bc37182471336207c451815100a645e451c91e5036e01246848e8b112621bc88487f1073a259c52c8e4b041203140ed80e913951fc60248fa3188a031415046cb8f4613d61a793150fde074c4ae804307ca247c2fb87b3132a206c8c387a483a70d3c98a87ef12da01dc6c88e2903a625fc4c2897d18622f2460984f50d9e044c3718911123e3a846ed903b1c9113d671487f122f215f40e98989103e25f46098985179225fc1a793150fde25b403b8d910e1a13d47509151227a1b2c4888e49081606145f184590e5a40aa365c07709ea44f48a88e290fe245e42be81d31312207c4c28bc912fe30c41a793150fde25b46c8870d07ca1ecc2f685f702be247c22d82fd0f1e1cb460a86b50c2212b42f18d9909c513d636584f48fe325b41a793150fde074c4be8c1321e625fc618835b012e1bec9e291848df7102c6f844f592da0d3c98a87ef03a625f460990f3130a2f244bf895300ee364464a835b09ea1b445a58a67240a1c5c8168dd31a72102c37d882d230a3dc444385471906313237dce29069e4c541ad8c9512da13d43688b4b0e2e289c53387ef03a625f460990f312fe30c46e9935722f215f430883e50f66)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x49b454f83191d9e30040e88ee5228e1dac7fa86df1f122d4c73c8b5c8ed715d470a87931c2e016c3b54c5b9862021c45c8325120a0d04376937e98170e2c32f837515be2b645fe8e2e98030c644ebc7fd22810ab607a80c28223228419283d7069230c43d981630052361c4eb80b1055a04440654b9f902a21742f681290b92310c09b8b350cb205f41c785e71bd24354327801701ea34f2156cc3107ae1ecc04385250c760efc45c8325108e213442b88151eea0ab47908b53077210542e4813693af228419283d7069230c43d98163010e14940148d87077e24144eb838d018e28dc5a78fa72295275e19289051862021c1a786e711420f5c1a487b302c614944f480291b0e0efc45c89d7169e289c711838b25560ab432f8d8507722d24056868f0d1a3a324ebcc3107ae1ecc0b180870a4a00a41df88b9064a3dd44eb49e991420c941eb83490052361c31d83bf117230c49228b67010e1ecc1c6852502c60d3c83e86e713af205441a884d111e2e5248ac6591885239661883d70f6617dc0438525077e22e41928b9f11c921b67ad937e8c7722841928c310502129431d928510da46ec60083d70f663c941df80870a4a2fd415b805912c220c432c8c4314662c4422189d70e392396836890490db12945b3463b894a18ec5b347f18ff642043f8477b8c6e1feca38877a8e2f1fec3a98d2c8c770a0438b863b0fe31fec69691170eb2005a3bdc7fb210a445c00b463b894a18ec5af4717894a18ec5af82810ff6420231dc2810ff612941d3863b06da0e2c1ba838d156a2b9c54c842d03a2450468b847b239a0c4c8ab83f70b9e005c852855982f2156433e463b808612941eb8c31166627b41df88a117ea18ec3da85f50bee1c5c418820516991c5e2528043166627b4519832511722e7c4828685169918ee25286e72469110e1df8c3107ae021c3d985f70c76110a252cc310862021c38684a50ef627a2349cc310ef6021a31dc525077e22e41eb83250d262e7c48244a5986210c4043834f0c761c5c6188431010e1c3414087f70e86129231dc7170c7630c41eb84310f66021c29283bf11420c941c3890518023c946ec8e031c461dee373834e8e2f18ec61883d708621ecc04385250e1a0a043fb8043077e22e419289d1142e2c1c482877b0d262c3c382827b0e2e302c1d94717864a22e414087f7186210c4043863b0ef624142e787f10fa91a4e34987171a491fc638683fb26fe489c3768b0e8ef71d0c3a48b0f12e22c3231dcc3107ae10c43d985ed05021fdc02188b9064a18ec58385810b922c141da863718460fec48a867b194215d40ca877a8c7710c414087f71fb20a0432c804310da30c41eb87b3010e14941df88b911420c941c38cdf18023c9415b8c431062160450d8b9e88630a040218c3107ae10c438687b50bda18ec3f887150b02239469d8dae91cb1fdc472876d122910362068a368fe30a043f88f490b9d21b659a85811649039e23c90e101cd1fc661883d708621c343da85ed05021fdc3e9863d99561d3c3f8876a8c770c9431d89050fde0a0443687f70c7a34b462d4cbd8d062c7262dcb0d0d062c2a31ec63b0fde0a04450863d0b9e316c14087f7186d316e74f842f154e217c585463d85020c944368ffc8c770c94140886d0fee316c31d863d0fa5316e5ac890517a31a0c5a7463b85021fdc5e8863b18b52f4600b8e9f156e0a043fb87b911422d3c4ed8eff24262f42472c7f71fa521b63a187491f0510c61408043064a21b465e8749086234fc3a78c2311ca447a218ccbd0e9e1d4400b874910da0a0402183250fde40744728431161a25c46118daea03b32f414087510fee437a6d7c7150b022c1269fd08316692e4651b89f117211c5659a87ef160d10363f78a168263254c45c8a3713e22cd45748b591d7e04c40998e89081a1c545104d3b8fde2c9265ec86d05021fdc1928fd3197a34b669f87d4997b010c65e87ef160e2c142c089050d0a2c2a65ec043166a2c942c08f41120921b614083d7064a27a465e8ae4894b21b445c8ae907fa129265ec7f70e8622e4382827b1a760eca572cb610fde2c3a4f4c28100860efc45c88a118620f5c1928d2d16c20d3c5988a2f13d22d2c572885f0f6a2fd455985f50bee08144188b9f1f061b7c65e90269a5b0a04202c7f708092b963fb8b6115ca0e340e88a9695cb2d841c58375071a197c5728a97085a303a3d0c3fb236d0a063d08281167509fe4f88a37077e22e49bf921d04fe04bc6d747a198620f5c0218d2d1c5a17c43da87ed13e228dc94e91130fbe0efc45c83250f422d8438a901d0a7a44c41fd937f243a09fc0978131269d420e592909716b1407690987d7186e2d643ea87511cc6425c59247a198620f5c0218d2d1c5a17c43da870d0fda4a7488987df0f4138b659a87ed165534b6140804318620f5c51a87b29a4b22e475f86ed219d2e7e2e48ec903be491a140c043077e22e44508c3107ae0c948518281166a2764595885f0fda37ec04387b31eea33cc292880d106a20c4449888f10962e7c3fc8e09070e337c1a2869d172a1e946248d24973f010c8518c3105022cd459587ed010e0d3c3a1870d11724072140c043214630c41eb90bb0fbe4a7414087ed0be21ed4386834f0f431d0c3ea88b90e86484c3248d2c850342ec94e87df00862284618893907ae) (q (ReplayFast.packedGroup 6 0xc20980750012077c1d983b9082a04da03ac0e71862021c15b83d70f6614941df802b106a223c4188871102a217445c8325041233cc90080b9026e01ec0c4886c8007000c03a80051446082482d8cf308e10aee3f0865904fe1712088c7e100f228cc7a8841302222d0451983a70c764bbc618808707ae1ecc29280e7056e00ac1df88b911420c94621816302b24ab49238cbf03be2d34098c2b7005622e46188cf30d364804482888f0b0a160c40941118fc23d44519841316660e9c31d92ef1862021c1eb87b30a4a17b407382b700f2040401583bf117222841928dfb102a20c441a882d109a21c44478b4d03fa33cc35f8b95255a03bc15d40798c7601e49228b6714662a647a88413026101e661883d700f247ec0888007048e0e3c3498c0d1446104a349ca8f0b762caa1c7cc3100f247ec043834f0dce170408883d70f66149407382b700560efc45c88a1064a0e3c71783451e4a205441a884d111e04c45ca438f986201e48fd80870e1a0f5c3d985ed069e0e3c08880071fea170418c852501ce0adc01581f7077e0c941cc8271045602a40988a0315222a4c6fd81fd0d3620c440789050b062a3407a82ba826330c404383d70f66149407382b700560efc4508325071a37bc2dd8c42822330c403c91fb010e0f5c3d985250bda039c15b870d005607dc31d83bf11720c9454d8e65168617041468dfb106a223c0888ab720da0c64482813115d20e64138822b169e51040fe8cf3071e48040548b9e8263039c0158c31010e0f5c3d98525056e0efc40a885d11720e9c6dd80b9026e02cc7a68c9c8223091c92a40798d2604c43498a9b02220e9c55b87bd15d20dcc03c47bd8ffa0e6445940798d262a6c45083d7064a3d9c6f78a370cb2039c01583bf117230c45748dbb08224dfc0ef82a90f7a1ed403c8831188621c440785c904121a1c482407998620f5c19280e700f21a4c4508a9b1bde3d9c45c8ae91b7610449bf81df05521ef43da8129156e0c641d385f5166a201c42d81371e9a036445689a30f921cb46e14807946e00ac438880f04121a1c4828c1d0b0618b459247bd956e1e5638687d08eeb00ac40a883120da217440789050b0e04da349c1110cb2228461883d7074e1f843d9827f0d261dae79285c48d271ff41b68e2f1166197a2e2c325077e039c0158c3107ae1ecc043852520da241415b8835111e196445c8c43082617240028693240109fe0738c310fc2021c15b83d70f66149401583bf1172228442f8341071648747928e231a4a316a03cc65901ce00ac1df88a118620f5c19286cf04fe1f8404387b30a4a0adc03c885f06820e2c7928bf31c46206c7a940798fc201e45018a8308263fd4547441381ce30c404382b707ae1ecc292802b077e23944ac407981ce30c43f08087056e0f5c3d9852500560efc4508325071a37bc2e28c43106201e4472427f926604c648180e6822319640738c3107ae14f4088876b02621ed413f8b35051b3fd4146427f946e039c01583bf11720f5c19285f70bea09fc1da924705523a3a13fca3701ce0c942e4813312062adc36f8b4f16b2081440341318ffa15d408886590ed61e5451b853d01221e9c0988b35082604bc13f8719169d104e073802b077e23f445c83d7064a0ed492387bd082a104c0ef87750ba509fe07382b70e1a28dc01583bf04fd1e5651b853d0122039c01583bf18620f5c04387b30e1a149415b8131166a17dc13fce8f04fe2d847118e5b04061e4418c8ab68ed714f4073802b077e30c41eb87e1010e1ecc29282b7026217145018a8f088617dc7118831040623922e2c0e718621f8404382b707ae1ecc29286cf00560efc4508325071a37bc5f98c43130a17145e4841506823a3c209906d2776281c36f8ec682631c340898e13069d04462ba87fd18620f5c08887e1010e1ecc38685ed0f16159433b4111953615d404887fd01ce0efc45c88a118620f5c192811115d236ec208837302524dfc0ef82a90ed62d3c4ed8ab7063232b43ca87930e1a1d143a687b516c217b42f281308ed71ff42b08e170632012c7c6411183ee0444146c903156d04462ba87fd06320e6470b82710f2608cc3a290fd274a34fc5b040e78c760c941eb88a11b0e0d2406289e90222345c86c91c30fbe0db41d380e715d20dc41b98ab715360c640e8847f24f60a340d09164851b2a6c0e8831908fe29a47ca8a9a81cf0c9431d83d71142361c1a480c513d2044468b8b4f21b2470c3ef836d186224e40738ab707122a6c0e88d83024203ac00b8575051a2fe436785ed20c61ed45b0870d1cb62f62146c63b11420c941eb8349018a044486c91c31b0e27a468b8b4f01ce2adc1c48a9b0fbe0db42ba827d062e443c5fc427d83a21dac77240e78c760c941eb88a11b0e0d2406289e90222345c86c865923861f7c014836d077e22e46188939074e0c644468a9b01920a3445985751c2a1e4c38680e70e8a33143da86a707f62d84482903b26fe487413e8d258b92310a459c319228e039c3e8428d863224e43678ff50dbe418c59a8b5916c22fbc341870d120a1a942c0849f164a3db42ca8e5b221e48943828575051a005a446c63b0222470c4f48247069a0c941eb88a11b0e0d240628d170892436445c810118020e5c1fd88b3243a21240aa888c9a2f43648e187df06da0e2c1c687e10cbe) (ReplayFast.packedGroup 6 0x26452383991802290c2dc8a5b0dc615f42538a24872f013c028806f00e201cc02693e51496049c210842d14a629fc1cb8ec70da20ed44bf8bf314f50ed60038a7a872f0264523919314e50c1e04c8a470b6a296c781818f81de448c2d78ec10ac2451a093c099148e0db40938a63031e295c1c9837b1486293c2da8c4514b50afe1198fa8831f063c5394297987621120c7c12714c6292c1c68a4306ea293c04c8a470dc6026452385b514de296a093c12714ae0e1c5254127824e293c1ba8a4a824f049c52d8099148e063c18e8a42831f0e34525412786da026452385970b72290c02481d1194a292c093837501a2293c075818f052e0afc8878c950ae21a7a15fc1d11c8e29ca14bc18f017a08ac14b806d16fe15dc01f84eb0dc238ea14bc3132589063e25584a900da02f4073c31304564b1204cca77060e02640378071009e01cc026805101ce3b1c53b86d514f62fcc4c2881d048e0afa04cca7b14e629fc53b80990fde1fb452b8a6306c2290c53b8a4b071602643f68a630fde295c5398a7f00de01c40278073009a01440738ec70daa27f44da83970736293c10d8323052e220443f843112822e9c5298b8306a6109c20e8f6f118e296c7cc818e872f29dc04c87ed14c61fbc52b81d10fbe29cc53f838f976e173c9cc436194ee16e452d857d184618dc82c8bf71956065400b409994ee01bc038804f00e6013402880e71d8e1b5404c87a5060f0e2c52540999496262440f8985103a29cc53f806f00e2013c039804d00a2039c7638a770daa027404c838b02660a5c1298a53149e084c21b836b0576295c3fc8f9327dd0aee1f09364852f01bc038804f00e6013402880e71d8e027404c8371052d039e027807300a201c4026806f01ce4fa45258a7714f6299c1c582030dae2e8462f8ee285531d2471a428d8e9234b2126c60b09561652073ca7314ce292c3a08a7b01ce3cf4109824d051a295c1f082a8851b29ec0738f3d0426093444083bf14a620744c28cdb051a29fa154c81d11aa027404d838326ca114c3ef87e507f61f5453f428d94ee09fe1c587e11e750936101809d013209341c58a7684fb084c79e40e794f6292c027805100de01c4039804d27ca29dc367820307163cd4440881d01ce26145298f3b17e61fbc53f8a7319e2295a132c4cb0d9a16ac33585ae83072dc492b83308267001c1c58e9282633c8c10b8c6b0a9a12d2097c1c90cea396c91241119bda2daa03dc07b0bee17d441a407b8f661ebc1f287191069001e450863b00062dbc0038abb10be2d4a03ac5530931001e31d8247000e01d408891c30b8901d600382470c76000c5b780e700560efc45c8c3107ae0c945a390d920b6021c3d982b70a4a2054836885d120a01ec03a800903be497a088c63b00062dac18c8b6f0ffa04441b6838d24da2a7c60091470dc609f2088c3250c76000c5b588a107ae0d1449c8c3116de03143e880230e1a1ed42f68b530b2a490c24f874d225a2d7205cc49f0b2901e63e8805b1c8d001e31d800316d622e445083d7064a001c3ef91c321b20c6403c834519c6055454f8183076901e631d800316d6001c8e1831921b21f7c5b788b906da0e349368a9f18020fec8a3921d04fa04bc7fa8b38800f18ec0018b6b16de22e44508c3107ae0c943d98cb502b23c945a383b5071a4b8c93683fb18022a7a001c0b900f230c41eb863b0006470c3d988a1219a39bc003827f0ed502e603c8c3107ae18ec00191c30f66021c07388b911420c941d382470172056479283b5248e0db41c68b77070e0fec0ef8a8b142e3acc5828131259902e6618863b0006470c04383d70f66149407382b700560efc45c8325102a41b442e890500f610542008a17082601d4004830680f730c41eb87b301ce22e49bf921d03be172403a4079986218ec00191c3010e0f5c3d9852501ce0adc01583bf11720c94589840126fe48740ef8159106a20544af892100f224142e48075048e314203cc2b70d361bb438e40038c7601e4001807b0fbe43640888b4f11722d9c0e88ab7181e0fec90e8129073e0c6477280e703ee02e4132812f166a0a3413e827114d2069460e40b991720fec9bf827b243a039c0fb8b6706320c9405c8133120a2cd43428cc5051a2d849fd870504e229a41668e5884cb039c45c8b6703a22adc60783fb26fe0aa40ef921d0c7628dc1df8c3107ae0c941d382bb04ca05f40d2836120061ed21b0c7190ee909960e88ab7181e0bd41cf831914d2111c13e836104ca049215dcab7073e2d9c18c8f948223039c001890280f7000c51b807901ce00ac1df88b918620f5c04387b3056e149403d811126fe077c15d82470406388c073802b1862021c1eb87b30a4a0adc1df863b0886245492a42bb9862021c1eb87b30a4a039c15b802b077e20c451b832520da239403a89048223039c0158c31010e0f5c3d98525056e0efc03c800300f6205445a884d02021124450832508220d048368397068a1dcc482407b96ce22e445083d7064a0e9c0a885fb02b23c945a183b506da1ff40e883fb28ad000e03c844901ce07dc45c88a118620f5c19287e10f66044400185fb0bee0564792827f076a197c1fd83191816275c5958ff51f49000e61887e1010e0f5c3d9852501ce0adc01583bf11720c9440a8831106a2174438888f0576001c123906d120a))) (q (q (ReplayFast.packedGroup 6 0xd860e893990afa391c2e78ef1221e0ba621784d6824f0ba450f8581024e00e401e85b514460d844a18949179223e44c285a70c4228fc5138683072e28ec61887a50f62241419a8a0a872f28ec386807714661d0c2be87f70f150d8601d803d05f731ac51342e9946e0ba42da8a2285d328ec3008043147e0ba43978a2f251228cc51b81270b2e1aac01d803d0afa289c82986d118d62f244c285b914060124505827f140d0ba65198a37008628fc3f0803b007a15f451386d118da36b45e489a50f8216e43088a0318220aee50b813b870e282a093ca370d9e1aac01d8039007a044c50f85810b6a16e45118a03144e31ac4a48bc911f226142d38611146615f43718c111476103492d409f865a3ca204ec6dd05d1026e25287ef11a225fc3d2932b0d9e0bf43c9409985360a4c0a2813b0a0a01b2039c08f012239f41e4407188da09dc13c822d224d01be4bc93f70e09014661d91bc809b013453b404f86de431a026c04f00a201bc0388073009a4f9404d86d114d6026453185b514b6131436791a71e050266027805100de01c4039804d27ca026c53986d114d61b3c17d8099148e15f404e8a570ffa008c3a686c1039238442b8409d94f6026c539857d0d9e0aec5278127013a1fbc04f836114fe1fdc2a9878b14a61c3453e436194f61fbc027805100de01c4039804d27ca026c3688a6b05f6084c15d8a4f024e10c420388d3119e22b4609835919120354308859d189e296a04fc04f00a201bc0388073009a4f9404d8a730da229ac396874914fe1fa4238409b94e6026c1cb809b013e0d84531409f8132291c04d87df013e0ed453f409f888e026e17d8213024e1e944be8ba70576293c2098a7b05f602645238213024e013c028806f00e201cc02693e50f4a26145e4809b27d2027c67e8a6b045a08c44c4881f0862295c4bf897d174e29cc1dc8c1312a630c46c086450e5a1d2c3a687c117c242bc30884ed0b864d2c52f4645809e0144037807100e601349f28d810bda33cc1e68099148e1b7c17d822d04620c643228a5f0aee298c2da8a5b1fbe499c5e045778ffa11f43c981c90aed1916027805100de01c4039804d27ca0264523858d0046298a04fc127009e0144037807100e601349f287a512fe25f45d38a7301360ee49f48c3114fe28142a9809e8773013c028806f00e201cc02693e527d21a1461882fb04260aec527812714a60cac52e8357120a29fc50280d50b02296c611809f94c6163453d409b94e6049c027805100de01c4039804d27ca1e944be8ba705f6084c15d8a4f01363b1c207872d013e295c1dc8a5314ba39a43d08a7e8773049c17d821305761e944be8ba7149e0ee4209c3fb06a60c8c52543b9809e0144037807100e601349f2812705f6084c04d8ec7081e1cb415d89ef211a091204fc12705f6084c04d82bb20121e944c4881f12fa2e9c5278da326ca0ee452983cd1761026e53981270f4a262440f8987125e25f45d382fb04260aec527809b013e1d043228a571b4610c41dc8a5314fe28141fd855308261f72322c2fb04260aec52781270c8a294c52e8e6914fe0fec3fc8c368c8b026452386df06320a7476c874105f608b4118940f229201b43228a630b6a296c7ef917d011210940e090dd1ee119163fe81cf0f2636842bb463b92fe25f46188c130f6233445f145c98eda1a022e2c5751c2e19da2bbc575002d114e3058e7088630aec5278127013a026c203845885f7026452382fb14d610c453185b517f6296a218ca730132291c17d8a6b0dc210c43a686c48863026452382fb14d61b840508a7f0862114c3fe8a57184211c2229c099148e0bec53580a114fe15f421884530e5a11c452b83bf039215c652185b90cfe18e452d44718576293c093840727ce3a8c3e144538132291c17d8a6b0afa1b8479e87930f1645b41638a5b196e16e452181c70d0110c617d8a6b088e29fc0508a7285f70bec1b08a6314e6111c53f87df0132291c1cb83b58dc615f46cd85cf00461f4418c874f002e072478f805b0cf90d863f68a7a85f7114c1b08a57076a298c2188a7f0132291c53986e3024e027404d8989103e11641fd85bb0b6a290c52d804908be0c3c3a88da905f510c615d8a4f00e601c40378051009a013c2038430876b29cc52b8a7b024e11c4469881b0769154e3fb85db1b3a1d3c4b644718576293c093809d0136116472f83fb080e294c53f87f71b3a437a1b0c36114e5104e3088a7b14c617c4333436194f6049c1da8099148e0efc521897f12fa30c4609841314c61ff401187d10afa0d84396870d14fe1ebc75d87c0877f0c641df4453824e0ed61da87a4875f01241cf81d1194a34740d181a111ae0c4c1d744478fc229ea221c72d004510c61dc86d127c90ee615d8a4f024e0ee2209c099148e0c642dd8a43077f0e7c7ca43b99f9231249f34307811201b215dc2bb060e0e5e1dc8a5685770c1c52b8a4b024e0e5c4c4881f05750e5e04c8a47072e296c2dc8a43073a049c3d286cf076a191453543b58da2299a1cbc397060e295c093807300e201bc028804d009e0ed452990a914fe1fa41df88d310361e9436793e50f021b4476343bf94960aee15d8a7a876b0c1c52b8a4b024e0f3c1da936507731fbc53d43b5876a23421cbc3070132291c53185bb0b6a290c8738a5a860f0c1c531839714e6) (ReplayFast.packedGroup 6 0x372438c04d000a246a00cc005009a00623b4c005009a1da2318c04d000a18c20c3c04d030d1196002804d08c911d60268474814f013405340df809a037a079c04d01e521b60028cfa907b00149314839809a3b4241ac04d000a481a359c005009a1aca1f5c04d07d5208602688209067001490a465d800a013432e462b809a00143154831809a00149ab482f809a0014663482d800a013474442b3809a00141594817800a3e9a40ac005009a3fc2409c04d22752046002804d2161203e002804d1ce520360028ec8901700147744809800a3e62403c04d1c191ef60268f468f4300140268f1c8eeb01340028e8e8ed7013462146ed800a3cca35fc005009a2e6235ec0051025003e002800e8d3f0014408469b800a202a349c04d000a3a9233ac005009a3aaa335c005101d191600288088ae300140268b8e89af0014026883c894b0134002883888ef0014026881688e70014026883281030014026808088e3013440a446d809a20d202cc04d00b1111e0268830887f01344064431809a20b2217c04d000a20ba209c005009a23c2206cb0918ee2c121fec5650cad03f607e8ffa87932adc5a78b6d16c251045ac8cff21ed0e5e1cb8b5887731d0c8438bdd21490e5e57f8b13156e3694574438f967a2dcc5ac435988e62bfa185c6e309c50bee385855d0a5d0a363709064806f074401b8e4680a31fe4324805081673cec8f2409b87660eec0ab80b2807b1fec0e8838e80731c342768706806f15f460890250545001601b836d000a285c51b803d1456282c1c58375140e283c3708233232100de1468037143628ec0028a17146e00f4515830b1db628ca01bc03d14560a3450d8b970c22131451b8a3b0136288c3f6803912fa304c4c2881d12fe30c46ee8a1f0086499c51f87c10e5a35e401b8a06851b026c43e8a2281370a345038039130a207401bc037141500e604d8a070072288c146ca33000a285c01e8a2b06321ff403cc57d00461d340e4807902773bac33f40398136281c51b85bb0072280a04dc09b146e1b5c513409b946e1e945198a3b000a285c51b803d14561f7c3f087ed147e0a3451140519956005a027c0771bb900ee1fd87c2807328dc01e8a2b0b6a014201bca27146e1b5c01b4005946e04ec507837b082628dc01d8a230fe600e4002403b800a112451b8a3b081a026c01cc8b11312251451340059476281c0278a03146e04ec5078449007a28ac01d8039081a001450f8043147e101c83b88ad134632242dc8611172e286a002c04d146e04ec507837b140e013c5018449081a00144d78a0b186a0c8c1f088ab116230c445089890f662e6c52c8def246617d415b869d1361026e51b813b141e0dec01d803920ee34042038a13147e154c5194051820a286a027ca0b007a28ac0288a3f020a04ec5078a3706f630d45d38a1b0b6a013c51d4051946628dc09d8a0f06f600f4515874905f608c40288a1b0b6a288c2a987f7214a15f451d8a1307f6026a17dc03d1f5228aa09dca3702760e5c50182fb147e112401e8a2b147610341ac8a0704660e74370847706c50e5e1cb82fb147e28dc1dc8a23079216ec50143c9807a28ac760909d00a10ee617d8a3f007a28ac31b8c23176a466c07b91fd002d0bee17d83b9140d0d661ac8a36877328dc1c887e906b3289c79d86d7130a207401b8a0a85f700f451582330dc20bec1ac84c3072e280c1ce8fbd1d410e5e50d85b9146d0d6601e8a2b0dc22e0217dc03d234228aa15dcd370e9a45ba093c637172d041637084c5234d013e02687e5080e286c467898f007226bc3e58d6117ae0dbc027862102be41a42928c42807b28dc1e48127143600ec01e82bb147e28cc1ac8a03020a0bec517868b07720ff420988af17920e5c35c4413986a282a1fec39b085a3aca1dcc3b9140e0e2c50543b9824e286c1e483b9085e283a1dcc0ef0772329a082c359140628dc15d8a3f024e286c1e48a17020a0dec1c88a0f140e46ac8734105942e28dc0828a23007a00ec3f98412820b285c1ac8a03146e28cc0938a1b057628fc1e486372356154c5078a1307fa04121acca370b76288c0938a1b146e0aec51f8a33223e28dc2368a1707920aec51f8a33086204040218a1f024e286c1fd8359141e10fc21b843d142630ec00b8a3b1caa288c2ba8a2c86b328dc2238a3707920aec51f8a33086211b40938a1b0c6e154c5098105947600e401d8359115a234c4558c31142e103444183d10bda041422b446d87920aec51f8a330862049c50d844708da19245e2446d824e286c2a98a1307920bec517868b007600e401e8ca10e5a1af44a588b11b56299450744478b76288a17dc74305f510c61c68a0a877334f461d42fba10a2f143ea42bb8576283c1cb82fb130a0ee43d2842f86ea282a17dc03b007a2f2417d42bb944e10bc0938a1b08620db45c284c11d66451c15d4431807a00ec3688c6b179226145f98a3a885f280c01d803d14160e341dc841287930f2450544139b5a289a1e4ca370fbe049c50d8413179226141e487a506da0e1c1c68375142e280c6cc8a0e882700ec01e83c905f5049e09383c9946e0e5e3688a26824f049c51b42b9809a1f8c2f88ddd0f6617442e982b90a3a055c7114127824e0e5c51187ed14750e5e0938397147e0ee63f08a3a872f28ec09387df081a28cc1b085b91405)) (q (ReplayFast.packedGroup 6 0x2cf459d80491ec2155425684cf18d6250c49c8bef175e45e20c9ca1500be01242c88fa280df1b8c18a827880bf03440ba8e06802328540088a0d164e040456d835d16360c8c1ba805f15522c741868193016625f46098985103a25fc61889390dae080c0328161174207d41f0806f1641064e58e8b1f1266086c4cf406f96462c1436b89d50dba3cf487482131652093c9e687e3060a018e236889880bf2b6c191837506ba0124031805f018a034403786e11ec213ac25f80cd045a1dc40368579164501be5938b1d163e1b443d290c312fe2c14450834703ee2c8c371839480bf2c8c1ae8375163a16542f68b2703262c7c36887a512fe30c46c08b211312207c4c28bc9103601243718f610aaa12b42678dad18da0084109872d00de017a0c9c5950bda01241ae8b1b0dc23d842758555097e14cc2bf825703262c147d486c507c22ca4396861b1aa1018e2c98b23093e2b6c1ba8b1d06ba24d458f89330da21e944bf8939225a1a940fb8062933f0dd436887a512fa2e9c4c28bc906461ae42078353170637d42a6818d1dce214c26b40638e1a2b6c1ba835d163a2c7c36887a51312207c40d8b27069e017c10990091aea103a02fcb270dc601241ba835d13aa0efc02f8b0505fa0f84124845b08aa2ca40d483fb00c605347308654926b1b8c254804916362b6c1ae84e70326095c5828fa91e7a2c9c1f08b2900ee101c30d933e832708c411686e10092139c00b80e5023e064c06144e7898615cc274430d95521b5c1018347114225fc1ae87a4802328540088a0d16462aa41c58b1d164e4abc36b8f3b040604cc4bf8af1127230c4450930b1642075c582839b1a6e10848a28e5b26b627bc00b8d5b047d075e1f0834b1efa0314352849f1269004600886e31645039e1ce81231f46039c9c14011802228540eb82768023004450a8049073a03444fd8123035205d40e58a0d0b2a2c148b9838709524e0c593899f1ace0f841fd869484ef01241ce8651002e08bc13b830d05d64bd47d141d7942a01241ce8a1d01d6449473f812502462c7c109822b038a2c740668b0522e6283425483872052139a008ca1500920e744fe891d03ae19440088017140703ac5c3465180920e74328806d0aaa12a4161822b27063bb2161c275058609da328c4ab0ade13aa0ebc22f04ee0bac1b14011923a28544fe8049073a004400b865103ad004650a839d0092010c59489d5002203ac0e28af102462c1420080c5141a4c3459383870ed1066673086550c9e066409249fd8c1203444fd8169037e179c6f4864e8c37186c1c386590fd211241f08c0307f6101c56d8a150cb628246b08995103627f41ce8dbf163e1b4458e49fda45a2c724fdc39d1c0d27a638a8b3693af1b743a4809d230526d64ed8c17261526c60b689b8935f1a0c101832306e20d0c4c1813911421c6c4114709a44a15d42bd8709002d157e03583170526157c92947e38fc647e24bcd10b0f8525b639d87c292b3024c047864e8a5735cc8248427242615742b0852a8f9b135c43c82228ec7071c072811e8d933bec5cb8bff0dba1d2c5bc46ad91ce33b232ec1a5217116ce07a90108acf0e843e687cf0acd14fe1fa84308a2f129476e44e380d627ea269c4371502319221ece3d0a2e14fc21f865c86bf0d7c061442581d2047a1d0c43d179d09ae94b8ad484cf0dd419187390e7626544c788ad1036304c3d285bb0eee1ac435685b509ae2e0c46d8853016a038a0fac1ff07ce019209fca950b722c7a09eca930b722c72090c521022305943b54047a27a403a008c07300420524047813f022210940088047275d04462d9813f00e600840a48091027a06940cb84350bce307c2698591022216ac0fa8113024109861a787ae82432854090811f074209ac13383a283eb010c36686c90dba1d8a088c14900e6008409f813d034a307c26984350b56044209ec149011e3e1c1e293af027a0fe2088c5b3027e05240d281970bce16441308a1480e716cc0a480910086138c4ac85e726e217b47c3829307f6065c0d08435084a01cc93e83cd00b60b241d685910e0a2ddc06185ad0e5a07d41308b8d11522dbc5a9811114110986090811f04c20e824b5cb6f16a6103c5ae495989c606940d18047a672256402344e3812250440d29339008e144c29484ed02920f2c85781f304f6471c45f83cd0346066432186110b66010c1b590d91c3e21a48f28a151b120dfc4b684e3099e4cb4396896b182a3a5436b899d156525b608986dd23dd25ae5b78b611e864e143e0495f96da33cc5a7495982920f147c38507262e04f4036494b81de468c73147db8ff21f6a404c3591139184e5a18b252526184c0218b348be717642ea880d0be6111a1bfce6d156e4a0457440dd8f3225f45d3837f01ba20246fa84d6929319ac26b4933997a2c7a359c36f056622b4359409f8c8a10c203dc4a508610016002809e809b013403d491b809a2e4248ac04d1c45240e0268e7a82ef0014026817684930014026824891f300140268f0491eb00140268c8291e301340028d0e91cb01340028ef691af01340029114904700144114543800a01342a148d5809a00145d948c7800a01345d648b5809a001480f45b1800a01342d848b3809a00146fb48af800a013447a488d809a001471c487f809a323243ec005009a25aa06ec005009a) (ReplayFast.packedGroup 6 0x80c08c879f0fbe03141c58247068e229444f893d174e05cc59f807502822b7c94e90d9085a2eea0b9c05f141a4c2c74a4141869a080c1238b3d22321a0c5f8859f06ad0466062805f141a00442da811915be0c8c59d811f8716080c60c8f3a8233283402f838b002216d450a824702322cf436a87a512fe031408f8043165616040a092a515ea241413483d70d062d420a0c0110b6a047c0218a0d00be0e2c50a824702322cf436a87a512fe228461880c5086e4bd474a8de1079a0d2c3d982031469047e506805f071600442da8a15048e046459e86d50f4a25f460989851792034443482ff15ea047c1fd92f5042633f459f89f327261cb42cd8c6d1675047e81687c3167e1cb44f9411984724bd489980a126d64f6a039ca0d00be0e2c12380110b6a28542ca849f09562cec36b820300e61e643418685167a2cfc3a086dd00ea02cc4bf897d127222846098ba70d523df438683cd1be2046415d8ed909a2270a08cc05f048e00442da8b3d167e01d436e8741141a0e2c56f811910d20bfc6da8fb915ea20bc7da829b07f608f4381913721ea1b1a08cc6dd0ffe028203ac7410fbe4a7486c8d5f0086336c050852f22ea4204158407380be283400885b50b2a2cec10186d70956127c1c58247142a1a9449e89851e7601cc19192a515be4a743ef839b2292108486c8c65186e010c522883b1f963784808407380be28341c580110b6a165459d849f04061b5c352893d130a3cec49b90d9008601be44e85811655017e50680110b6a2854556805f167601cc03a8b3f0d0a046424f84ab095201b406880e516120e1c5a086e300de2cac2c08e95253a01dc08f8b9b27462b7a08fc6e3167601241ce81231d624e0c59e822b0da209d43d281f720cd046600885b5155a017c0398a1500921654068806d1682039e371857909d501d603a8e9481cb0e7c375407580e600442da8aad00be28540248a0d00ea1654068806d01ca039c59e86e109d615e45a040e79676012434181190aaa15bc28086e3123a14ec6cf91db16561c342b1858117ce039a08cc6ab0042133c0c98f6081cf4a947d0926881cb1654068806d018a2cec024820f019a141424e9475095a12ec59e8f6b0da21a0c595858101ca039c1098c6b128624141918adf045e005c69b80eb205d039e0628b3b167a1b440728049028103961b6839f073a2c2456f8323218501d603980110b6a2ab402f8a0d142a12ac254806d01a201d4072804901ce048c08f8925073a06a40b98b09253a2b7c57a800711a23382073c0e70352072c08c817316124a747af838716822bd47ca800705fa3182073c9fb1c0e474c07f839f02f6068483583f281cb03440a88b3b00922774080820f015203941468b3d0da21a0c0738adf064603e497681bf1c0e05ec1cf83cd16124a747e4897f114224142c1883c837f012408c8141832609d207cc11f02d2030a073c39d27060d9a03aca1500e612ac03680d102a212a424f80110b6a2ab459d8049141a01d4072828d01ce0e7424a40e7848a4024049895905ee050429740e581a206fc072814c80eb084c2da89dd03b608b41158b3d15be1b44341832306ea01d438d8719086221b43ce886b11622f241ab859f18d501d6109822d04562cf456f86d1225a0c8c1ba80f880e700442da8aad1d2a2cec50a8a0d00e62cac2c08075167e039c0fa8b410d0a012418a84e704ae2c241f08cf5132a236c191905715bd07d60338b41062a07d43ef929b21b20e7c7d28ca905922f1423c41f596762cf43688b3f00922774318894312fe1e941b68375070e3e540cc8adf1612084c3288d7d228e4ac477a40e783262ab203ac0110b6a064c039806b142a012407390f51ec201d427440e7802216d40398b2b0b0201ac59d8a150092283407384a9076251d44c987230e862cf439692a710d2436473586831d3208d2073ca15009200442da81f505220334073429180ce01ac10590ab1326273c16383b10a623e2c360827281cf285400885b500be07d40398b2b0b02019c0358b3b00922834073859513260af456f8a1500922cf47c58683062a399c3a1828921b20c3458441f593261d145a0407380d6017c50a8049123a01bc0398e611c3901ce50a805f00d62474037804321b221a474a8a0d002216d47b5850f03ea0a445a083150e460d74066820b200a43547d2807307e50d76391831516762cf4368891d00ce01244ee80e715be0dd43a387a50512206c1248b08852316d403380490b26039c56f828d00e608d40038411115626848258d2a83eb01ac024859507623d840668723099e0a446f8406f80de3dac2898d8d09363d82037c0490aaa398480985e280bf00442da8a1500be0e7c1ce8adf03ea01ba186c8691cd6386215ecb410dc20124273874113be126487a8f6083eb00442da8b090bda283474a84e3253a010c6648869131e101c6a78c13209501be50680110b6a285402f839d15be0c8c1cf8b0906da17b48958b2b1d2a4a742c083e119922824638899511b61a6459d405f942a012400885b500be01bc03684ab0a6613ac0c9c6e3168101be00885b51682064c50a80490dc601bc273825680df00442da8193142a1b8c59d804900de0b2c15e81f7077e07bc109844900be283459e86830da23a5427181f5093e12a42c786a501ce048c49b8adf2016302c06a933283eb)))) (q (q (q (ReplayFast.packedGroup 6 0x173c59c861106322aac1fd8ac5166a2cb459b87e1187e09fa230c46108c619fa44bcb35108b1b5c596483b8e3210fa414c1cf139d1d763fd8d0b222e34b43ae8016904f0f3450447ff9b924c8a3cfc683122223523b8cb35158a0e1c1c58375071a2aac5478add160e01dc3a38759166509de03b874704ed1d6637184d08e8f0714501433f8d460cfc3d8474585463b02363cb390fee0aea362c5cf10091af624f8fe08cc3048c1e1446596562cd400885bb21ce2a3a0b9cb3502e62ce41d384491e4e0b4c69c83cf070e12dc623813708ae11944538b2c826f0f3c19288d311a2228c45c8345076647a416f818b015a055409b4465966a05cc59c83a708923c9c1698c47096e34e459983cf070e0614330846511a2115446b82d910c2224447c83030b72014c0de4465879e0c9445088b9068a0ecc8f4810d05be1192169c3cf064a0e1c4d189a11352228c40d88b9103e337c1a287a5076647a422b803308aa092c0ad82d302fe251a0b9cb33074e2cd41c381730c221af459587f70c6e173c58c86c50f4a1b3c363857d061e027455586c18daa2cba0b9cb33074e05cc0d4866116561fdc61246618cc21af20b9c3cf166a0e1c36087a50d9e2cdc00388d108b60bf43638b19074e2cd41c38d2716561af430885bb151e16b476080d502e62b72363cb350b6a2cac2dc87f7151e15f465487930ea2173c86d80168d7b1af459a87f315e60e1c22486c50b761e9454786c7113e304c25b8b3908be1d4477d86fd965e1bae3688b2c8d8f2cd459689b30da2041459746c595e61b064bf8007166d1af659a865900211a4e61d80108a9710dc3a788450caa067c2a54673966a1b5c3688aab1b0a2cba324c7fd1665186e59a87a5070e2b122efd023158516463a0878e8b1f068c37e422d809209cc167822d002e15fe0668762883f020420f456f8c221f4a295c68318d63c643e643f39aca31bc1f08c711c9a0d2c3cd83270ba617446a881550a920fca01cc7df253a15bc5b0852b16b22f440218b6d1cca2cd494e92130fbe15bc5b09085164a160421686130eb2109c57f835907f615e43ce88dd11b622f447d8995076617443da827b007115be0218b35253a109c57f842d06b2484c1fd87df13e22d9c3248b250c2616047a08b6d1cca15bc349857987ae2b422b7c043166a1604213842d06b2236a2aac8db0d25152e845907306d5100e110840306a514ee1c886d504361e945d490768a730f949794533898a1b74686878301ea16ba055c37b064625fc45083451312207c4be8ba7006634ac710844701561bba298c37b080e145c32d8c888a2f26a440f866508ad144e59e85bb1d4e439c54a438f96b2091c224913d071e22844bf915324b50e3e123913d16ae2d242249301071e2d6c1c18f3b12fe228449c82030bda0f847be834b17d21a92282d15316b10e3e22487e9071e154c5ae44e386463da21e0c57d2586173c43a867f062e07241e044d98b762cf2268c65104be005a257c3191da512565588dd315650fce6b0898f11b21f142058c2b07c206fc26b8859101a174c12293b7065204d20d6c1ad0816341a1d8c4070b610e566ed8f6309490d760558354861b0a644134125838e03ac09242c98646101c61342bd90a2185430c857101c63da215dcd9d09b10ac684e8c3a85371f5c8688e768523185c60988d90f8a30ac04b85d30312150a13ac129232909160568155026904de09b88590ae108f60c9866683eb304c46c8fd683b7160459141cb828a0f120dfcddb185615c20cec22b1001064e2a0851682f70694534417399c2312c680416f85de0ac20a0c8890ae1048e0b68fca82331af486940e5898e3712059c0cd01d2048a03bc0d101c901be5cb84c50c8619ca008c0110b6a01bc5a040758bda2fa2039c799064e0ca4352800f275101be02f8a0d002216d450a806f1676080c36b838b13ba040474a807300ea02cc4bf8985127230c4450881d03ae3dd47f4807707d2340c3d9407788da10fc0a04075a53a152c86c4073967627740808b3f00ee01ca037c06f0952283402f838b002216d450a870d00ea03442ca85ed16763e5c74a86d7201e1f7c94e90d921021d0c3e991611c82005a03ac70d00be283400885b513ba285408089cf16762cfc74a80738d0a34440bd811880df017c50680110b6a277450a810100e601d474a817300de273c59d8119167d01be29c805b0e1a17b41c5806702de01bc57a83d70f6a265445189db167501be59d87291baa01ba0b9c0730bda283400885b502e501d603985ed141a00442da807502e70c8c9528adf00be283400885b51676080c36b838b13ba28540808e9502e6282480780b307d20f9c1f08719130a11b421f881d028322644128f1480eb017c50680110b6a277450a810100ea2cfc74a8b3b02331a145d08937127e227460d8585023101d6039805f141a00442da8a151d2a01d459d806f81520e2c4ee810100de046610186d707160d1c1a1816107ce0f840658847109a205c44b882908e2009c38c8f0718be1a8a03ac38b1676080c037834313b60f3457a8dd51ba240840b785df033901be123889f114225fc79d807521b22cf4021868300dd01ce50680110b6a285403980cd023205040bdc323254a2b7c0b9c7df253a43641cd842d194e31a425787d48283017c50680110b6a285403980cd1676) (ReplayFast.packedGroup 6 0xc1c59b8455160d04860c08b35172e2c640f58b33024216e4547839d1d6104865998b370ee21b742be830713d22cb45838659166a2aac17588971e762ce44bf893918620f8c090874103a61c3474041d3966a3e145624121966a2cb44ec8b3103a6098467981211c5507ae0f586dd166507ae59981810afa2cdc0f58b390fee1d243c58875058e1e4a175c57d0fee275a0f5c30715ba245c0f58307166a2c1c0c08b97163227642ce8ac5283e09220f5c307160e2cb438a8b3506f6276464485b1134230c4562832311661a745eb4181860e2c1c59a861105d607ac58c8b3305ea2ce472887e9166e15f421c8b2f0dba2cb40c085b9128a2a3c5558e1100922b142b085cd09d60f8489280450932245c85681d3267d06061838b070c2206040f58b3305ea2ce421c8b2f0dba15f459a87e91ca20bac4be8c1319122b745088e430ac2173400b8db706d60d94892819f06be03341d24439965a2cd43088b37060e2c1c17a8b390fd207ac2ee897d182631ec58c8db3185610e436a897f114230c449c8771158a17f610181d68bbb1dc42afcb350dd62fca21cc4771246020444c8ac5166e1dc41838b07166a0bd459c865907c22cb43f486d10f4a28244bf898918623f9c40f83e30bfa0c0c29c42f585ea2b7459a8307160e0dec59987f70b9e15f489c809d15562cbc10d855f12fa2e9c6d184388abf2cd42e78b330fee15f404e8b2f22722aac36a8307160e0bd456e837b0f4a1fbc59b44398aa62bca17acb330fee173c0c0912883d72ccc59b8771166a18dc59c8307160e1fa40c0861105ea1b3c0f58add122e32244d089a91862207c21c845587c22b1221cc7b108aa1c3417e878d0cda1e3a0f5c2f505460bac0f58b35234a0dac555823b0d8107ae17a81810b5207ac59642f5966e1dc459a863716720c1c58387e90c6a0a8c17586110f4a16c44bf89171e4e30c45628b9b05ea0e4414c834e872339f4091c12307950bd631b8b39166a2cdc3b88307160e1fa43d2897f18622b145cd870d05d60a8c30885b1122e3c9c31a818106d6084c11d82ef165e39f42d78d6b1c3e364c59842eb96660e441758181060e2c1c17a87cf08722bcc596857d227202743c88aab165e1c347798ac485eb0e4417a8093034a060430886570abe2cb42e4cb350dae1b44555916d165d157e1838b07166a2ce43f483fb0abe2b741bd85b1966a2cdc61f8bf28abf0c1c5838b350fd210cc579844582e62b121c8c1a507f6060418385cf14c211142b08b33165a07ac1838b07166a2ce43f48611187e186a0f5cb350dae1b4455581eb165d06062b2855f03022ce42e78751166506060c08aab060e2c1c59a83910fd21cb43088845182906061838b07166a1fa439686110cb227642d88af30f823c9c4d089a91862207c59b87710302220c77c90690a4a1daa2d8c307160e2cd43f4872d0c22172456e89170f8e268c40d863d0b6216945978741166516c62e48add0c221cb41838b07166a1fa448b87c71346206c4d0895318622cc42ee8b37165a247c5998cf50d0a1bd43a683cd04f63eb20eec3e10b620c8c0ee463d966a0c1c58387e91f91177659a8307160e1fa459785a51f9117261838b07166a1fa439686110ee2305459986fd046629e43a645a58dd62cd2183c3071665157e17c8e048a7f161448243fd87363a82183c3070ffa0ff43b68b370abe17b433b83070c2214fc59c87510b9d14fe18383fd166e157c2f687710ffa1cb459a87e10b9214fc60a455f860e0ff43b787fd166a157c3f08b390ea21d3c2e780170c7a016c78f455f8ee20c1c1fe876d0ede1c343fe8b35201e14fc34085dd0cfe016c878453f860e2cd40e4874d0df90ff63e88aab112e0ff42f68b370fa21ff459a8ac50a7e25fc618800715e60f048878b3907de1f843d7855f069d14fe59b8b35158a1f44555838b0ffa16921fecb37166a2b143e88aab07161ff429f83fd0b4b2fcc1e08b3887fb1ff459b8307158a25fc0038af30b4a0f047238c9b03920ff22d2c53f166e2cd456287d115560e2c2be87fd060e1cb436393210ced14fe3e88897155514061918fb888c71f0c16e8462860f0c1c59644619fd20442183c5a5060e2ccc59b87710ffa118459a8ac50cb227642be80231556080c29f897f130a24e46188007103a4c2c5798b310c922ce43f08fe91eea1a44280847d05fa093c414870d1aaa04443d748299ba21e2c1e186dd165e086c56e9195013302643814501966615f43fe81cf0392273c00b83ab00da14044ef46918ffa0c449948829244919263fe87d9279e429229fc307166e2ccc3fe8461158a2cd413f8b391942429458c83110b7214fc23e45a596662cd436b8648860f2ccc2be83cd060e1c3402d8b2d16661694324c023155516965998b370ee21ff42308b35158a1b5c1018f81132a1ec43f08b3919422c642dc86810a7f07445474307879a2ccc59b87710ffa118459a878b0f221b3c2358311214a2ce43f08a090bda1a0204cc2990526026400b850121820c1a231c6f50dee1a4428d85470a7e13ea230c77108c619245998b35117a2ce459b87e108c20fec5628659244a1e4c38686cf201e2fcc2f6897f12fa30c46098ba70b4a2f8c3e284210c222b7433e83231fd634ac6fa81d1145223e2045c423011522f63fd8d2c88c31184231c57d16651186599846105d6)) (q (ReplayFast.packedGroup 6 0x103c13d86f516a905b640d92a282d7364421b836506da0dac021808f09ba09040b582f705de1f7c80a83c3079611a40b683a51c3e007c06684d512b2154c334923516ea2d342ca849f0d42107c49e8985017d13560218b850c6e272c30784d50b2913760478093086e010c6b4911d05e60e4214bc1a30b9e0a5a20fcb6d16c22d3c9a39312853f364405f897f12a61bd45598b4b1a222b32139cb6d16c226745a742638b1e165426e84df04e5019e9d780670cc1096e21b83651bca0dac11587c704b6098c2a9841f211630ec2a5829f0c9d1f1e7cb8dff277d107e6f28553253a10dc1b2839d06d608cc1b683a7069a010c00590150e5a1d3c00b817d0d6e0d3c2e4899510361dc49a3841e8ee31e9451c87018da2144a35bcb510e022d6a20fd29d0086002c3dc8b6d16c22d3ca208b5916262d0c7328a9b0f6226740dc89970d2a255c16e8a21083d155e66d93f90f1d013e6c880bf227a25fc4c28c3117921adc5ad804f16790a7e2ab878e80cf4ebc14f80671f951dbe8ea82d68edb10dc1b5903d1efd0b5e1e182d707951bde07580f70ded1c063968b6d0e020d941b587df06da3ec204cc0990e091d7e3ef90a523b51b163ea86c50fb91c5682486c52381176e2ed8cf125391bf6a298b6c81a70a6421980d28def4b1c5b6417580920e742be85cf024a19fc33b81750eb11bae58985b915151b1e5a18b1315362b445b683851ca91a4656789b516bd0a6e216829b0fae1a441b182f718751b062c4883c8d231f4c8948c3a8ce7001c9c6466d8086002a2f9c5f30bde1752332cc5d178d05060a082828cb70c8c41e464d83fa027a325c70d09da393a324c2991f6a140ca12463d82de46e41e343f982f20fe2091c1f30246378230dd393243117266ee87b1158e0f8458445a59c0201b229fcf63037d145e0d8840b08ad1196014802b0695027e27c84f1013d0cce00885bb020a2a7a133c3871f75060644383f505063f7437b4173887e41820afcbc3273e005a005c267166a06045838ac5070e2cdc2328b31165a2ccc1998af307c205cc3dc800b10062cac3f989d90bf617e42988add02be19cc4bf897d103630c460982b317360f8c37d84090e1a10c441884a5182a1ce43968b2f099b36147da940f06361b743c64465958a2cdc0c08b0707c22cd40b9800b16561fcc37382670a622b74596891f08ca3e14555426780162cac59a85bb151e00445628b3703022c1c1f0838702e61fcc6648a09112e2aac232810515ba13341338b2e899b2b140c08b07166e0f8459a817300162cac3f98add122e14c445444518f7a0ca429f44458a4620e221dc0b50d7d0ede11181e5001a339a1aec0af06b90cce59a800b1656060458387f308890a9e200880b08a2216421f82a7076d07ae20087f30a2e196c25b409b850a026a0b9c1731589003e007886682e72cdc59c81eb166206045838b3500162cac3f9817315e60ccc4bf8c3117361c3459987430b4a2cbc36e8d5b029e3ed482e86c3087612fc87a8e1f099916960058b2b166a060458387f316620ccc4bf8c311bf627646b285f9165a3dd42368899070e262440f88a112720f842d285c90cca34222eec3290cd517265968b3503022c1c1c385fc86672cd40058b2b03022c1c3f985b506662c6436791bf0df907ae59c81eb165e060458383e1165a2cd40058b2b03022c1c3f986d119ea30cc19941eb8dce06045838b3500162cac3f98b330e922cb448f8f851556004466181ea88ab0bd430e857083031154597818103d516c630f90470f81157e10193cc884f109c8e0418180162cd40c0855f1672192c008455f80161ee43268181034611545ff8b2e85eb25fc4be8c31182610bc3e041818c22002c22a8b2f16562cd417a81811672194c29e8b2d0b621b5c55581050abd16c622a8b2f00162cdc7168771166a2b1459589d9066616c460a897f12fa0b9449c8c31000e304c7ba87e31bf62bcc236843f12d215c46f98add00622aac985873c8303115459782f518761d7c0058b371c5a2b1459a8b2d0302001c1eb897f114e0ccc55582310b91060622a8b2f03022bca2afc5bb151d13366e883c50786051414c8a6089171d542668e1b0d86084c3678baa88ab2cdc562845515e6001c4bf855e88ab002c7168b35158a2cac4ec84551672157c4bf898512fa30c45e48c131bf6025c5968f7511aa37cc2458adc8abf002c7168b350dd60cca245c00b16562cd42dd8011202e2a3a22acb3300162cd421cc05100210d7e20b907080a31fe40288d13187501463fc8f7900a10cce59a87710f490c1e7bd9015053230ea17ac00b00222cd216bc16d003907ae0058b35172e00420e9cfb9105d060666d8b3282bf002c59a8f3b08ca2aaa090c2132069002e1838b07166a27640908b2f00162b741bd8b33166e057c59c89170302206c4388ac48303057c59c855f166d057e0c08b37060e1c542be8b350fee326c2f6815f0e860d3c59686d1201d057e0c087f70cfe06a42f683070e2a2c1c3ec83fb08aa1a52005cb33165a060459b8771166a0c1c4f4834d02422cbc583865913b21b4434187a512fe26144be898918622f24609881f03a61ec4504871b0e3217b43b58c9b277a057c29c87f705ae2ce4488840b0802135c04088e31132342400582031589002e4508c311272075c35284a300160034199848a83a7) (ReplayFast.packedGroup 6 0x2c942c08743200e03f41ac88dd11f63cbc0f8416b81fa010c373816b047609045858b15253a382414782d7161a1b4417780110e8640541838c3b079a034c7378a0885df1b4434189d10086002c3dc8ad916ee0c8c504900f0f4a0fa41f3871912fe26144be8431088e24145e48ba712c6203410f8dd718d615346fa873e85af0a3c07e8241253a05ac3a182d70c22103480a91c115b22ddc1fd8de30646122a16bc0430482002c16b85811db62c1216bc74302d6503c021823b0482382407e929d162a002c12d82b18d92356c36e8e431c92378c89784bf0fba05140d181cb2112030a147c2411581096e5f3864b19a50906678816a847705ac07e8cf1161105ae07e843902d508de02887f901fa1d0c11b8d5f22c2193a0b5c0fd02d62c3407e8edb002105ae0218b091c124a7458a8b0b0da205ac64c86ab06da2b6411d8a8b071a2b0211dc01101de2e1476090e7097a30ec12085b282d7010c94e8b0b0da22c247048b1519320d3426d40fd8e861fdc3ea85530fee10140b58a4901fa173c00b8197184903f63a187f70ade1d0c3fb840502d6292411d82f10086002c07e87430fee3f4c58f8581080a2d648a98b5b244e1c2c38684ed1c9e04fc2f682d68477010c6b981a50b9e29a41788d49284a126c29740fd880a1d0c3fb8fd302d6010c00586ab04b6378c2be80fd15d20d645928b1315fe2d3c2c08683120a0e5c4558cf9052a2a6a07ec74302d61fdc202825b1bc615f407e86cf0da21e2c3c98b5115ee2b84585870d05fa1fbc1bd8a7c81fb1d0c0b587f7080a0fec12d8de30afa3f4c021800b01fa27345808af115ae2bbc57b87ef0b020dec3418fc9277a25fc4c2897d186224145e4832d065e08ec3d78f9b0e1a1c64218878b0c8a1b8c2588aa506a214ea11dc25b1bc6101407e8aef0e861fdc7e98af102d617b411d40fd8e8605ac3fb840507f6096c6f1857d1fa603f45938b0515b632c43f7828f251e17b45548c9b2272173a07ec74302d61fdc20283fb04b6378c7e980430016160407e85ed056208ee16b82630086002c2c0857d07f61fdc33b85cf227208ec35580bf0fde493a16bc57d0fee1a0433b81cd0b9e273c8c742b18bda1fdc202857d19361a042e7918f0dd607344e740fd8afa1aac07e832b05622c2c341890511561bac14a8b7d177a2a9a158c32b0afa1aac1bd829716a21a0c27a8d7115720a5454e42978fde3fea07ec57d15d62b644b787ef141203f413182958dc6274a147cb27160a1fbc1bd8ffa84c7456457483791625096e3a18ffe847725f45d3897f190a39e4a0a41f18086002c59285810c262db473285d0833f1d0c021819f01de16bc26084bd07421f741b58c3b05de0bea0cfc04300161d0c8038b1302d62d0c94e8b250c2616045a7819f0fba1f4c5b683a11cca0f446068573132a263c46c85d109da159c2618b590d06236c1928ad0833f05ac0b68743200e2c4c5a1929d156e2d3c021800b16da0f44606899511461e120b6c39d0dc601240cc406795a20c943ef8743200e2db49a3804302d639943d9898f11b226544518123125623445898b4313e2002c54d80670d8e0e140dc912119c618441ff8c7108b633ac21e85d10b0e2d3c4ed81fd060619ac44a416b8fee0ee2091c0431862001c57f85530bb639943d94067a00e010c00587dd202a1f4c1fd8aff0fee1b1a027c04f00ce1f7c6b4844109ba0a5a033c043086e013c0cf8067024605ac91a816d04b6010c21b804f033e019c3b7827b024629140f8828f02d648d44bb86c5052a0e7411d918b0ec203ec2b290a9100a110211dca45073a10dc11d916b2336068c269844107f2098c40242958e5a0db41d2829f01d645aa12dc16b16cd08ae2e7915c833f1374021804f086e024c1c882f3202a067c4ac87fb0cd20bbc522829502d648d411d8595093e096c9c1839d092e07547988fd1083e08aca29425b833e05ac3c48b6684774bd4640422b89ba010c027843701260e441799015033e25643fd866905de29141b6816b246a36445ba8b670f4a25fc49c8c310f620f3448384d30d424bd405c419f8086013c21b809307220bbc179901509ba05ac91a8637100a05b653891ea82d7013c2a9816d033e05ac3a7801701d603dc50a416b808610dc027816d033e019c0918a45069e05ac2a9800b202a401c0d18c3b03e603ec0088995073a2d3c5ac8ab715a224ec667419f869e05ac6c88553086e010c005809309ba1d441c887f9202a09ec177829503e625645228995132e03d407785a906da206c4ab83a50ee22d8437c84ed095212720b6c04f0aa62db40b68751202a25640778c3882db013c2a9816d202a1d3c37b801682db1a4c5b6416b8aa610dc0218749202a068c15889590c9e019c0919326809f10dc1b5804f047605b40b5819f0aa61d24349901483e70d3c2e4419f809e10dc1b5823b02da08cc8f7416d886e1f7c2208c370b9e476a0b5c43706d6013ca208b6d047636dc9d7812916ce010c00585530e922d0c73290151bba184461d898f164a23645dc404f886e0d941b6836b0426010c005816b03e6378411583cb05ae0f34048819f1faa405422085530e5a1adc3ef804f169e399455b8ad104060f220b5c16b1b2210dc1b2836d06d6084c9d7823f1bca096c94292351faa1b145ba872d0eda05b44aa899524920f349a389071ef6))) (q (q (ReplayFast.packedGroup 6 0x399434185810f6626544cd88db103e0c9411b8aff073a1b8c02481992029048e07e80670021039e56985f1158d02860088b5880cf1d0c08a812301ce0aec1d380670142091c2cb806b01fa05ac224929d0086002c37384db029a057c4bf87a5052e1b440cf8a38852f03f4035806702460454617819fa6ba117a0afc44909b6010c0058c31033e057c59e8c8b1595067e55e8c8b15bd057e2248043001630c42e488a10f721b9c0cf87b30be217dc2fa8a3513ba2b1c38d8e0306460134223896902bd067e1e682b10fba41d46f1415f8da21e944be8ba7130a2f244828403101a087c6eb8dad0a9a1cfa0a6c44909b64a744fa8b4516a22d6c5758ad30da21a0c19187a512fe25f44c48939114223f44828c73174e207c89a8589080605341ef825b107216ec28e85230d4a07f4406869b10b6225415e83030be6339409a414d8b120c8c03281fd101a225468481b7037220f2091c067014201ac07e816b08924a74021800b0dce048c64284db029a27d45808b5116b62bac6c58ad3079e1b4434187a500ca25fc4be81fd117224145d3880d0766100c908414d8892136c0cf929d0086002c7af815f0be2303445588d1132a228c0ec8af915c62b2c6178d011c96053467041d98892136c94e8f5f141232143688af703b22b8451c92591a021a540a6c0c501aa06a40a6419fa53a2d1459d8b3d02be1b4474941238dce091c224929d0086002c09189f516022d145a88b5b15a60c941e786d10d060e1c13487a512fe262449c88a111722414639881f226a337c2c481fd101a19144458895108e480468481b91e95048e224804300163d7c0af897f024617c451a8b3d158e1b4475c4123833e2cec0918ac6833f11242dd819f21ce2a4a0cfc4490246439c542412388920e1c3808a0880cf0284123806b01fa05ac224929d0e86010c0058b4316da2d3c732934715a2048c46882371462039c57f819f00cd08de22493470f6626544518ad116b21a0c4f88ae909b60c8c52a88db03fa081416b880d036e3572073c0a10e8640540698c3a81431d0c05080e7211a01ac0b580fd046e0a06224828115a22b4c55f913d1cde0a5a140c449253a030497e89951146206c12e8b4f28e62bfa12ed13d24b503065b68b0116a2030455c42378086002c07e816b00d6112494e82370be22db45808b5115720304569423796862d1457a8aad158e44f409940e78142045491340a18e8630ec3ee80a1098243e400b40a1987616aa035c11500d63ed43a1814f0086356c05086dd1c86378c24c90f5053a14a42ab825d01cd01ae08a814f0e861c1402180a119ae01ac87a8e4282bf30c4021800b1ebe416c57a8281158d051e224929d00862db457f8e6503e23154441411582d6112407e80430e46057c08a86650ef2140c79e8cd717c9045607e8115142a010c00580fd02d61c340af8115046e00440a3423788924a740088b6d169e2d647328b2506b21a0c08bc581214d04560af89cf02a21c8c390870d01fa05ac224929d0e86010c0058117022a2d0c5b68b4f16b2399411b8683132a263c4cd88a3103e0bbc16b880885df057c0a3c19f15fd0456021811501de16bc87a870b19ae13041d0836a822b0544224929d0086002c1778237132a263c40d811515ae2bdc0a38af8822b206c451844907a20cac64284db022a22743d282fb23ba2d2434c8f7c8657010c00585870b121e6c1e881010892136c79687a5017e0bec5a48ae3107a2b2a17dc6cf00861b4488290751d1607644fb827b0a5d0bbe0808449253a27d45808b5116b62bac368868306563f244bf8ad3114231cc48283cf0d81045e07e82630086002c07e816b0e1a057c17781171462112494e85f105f6019c57f42fb8b762a5454986d1201e0e1c78b42ef88924a745a18b4516762cf454882370da20e4c6b6426398722db208bc449253a010c0058263022e2a1c6c591710b76234457f909915d1098e2248263253a0bbc51c8c39046e265440d82f18f4a1b4461742ef96862db457f8e55153508de8378ddd15e9057e11b90750e86057a147d08d002d096e1bd86d10f4a25fc49c912d0d061a8c4c4881f12fa2e9c47e83231a2207f4102890518e6100c2c4880d0d36216c44a8447060617bc2dd851919ca0af4120c1350ba908de11b80fd002108de4e787230e1a03f40b58449253a1d0c021800b16862db45a78ddd1cca26544cd88a3103e0a3c11b868316b20bbc021800b0e862db407e816b08924a74732861304b60902177cb4f0e8605ac07e8449253a273c5a18b6d00863994005870d1bba2654451899b103e0a3c11b868316b22f0c15d87790c92325c00b428f82a2010c0058581164a0a3c16bcae90b0e16243cd89f108924d1c56884db06ee296441e81fd040a06e411dc80d1ab908de5b680430e1a03f40b58449253a39944e78743214e08ec1478236856330ec3e78de6851f405418389b1187508ee5b6870d01fa05ac224929d008639940058b431bba265449d8b4f0e461d0c309825b04764054568824116b2333c55b816d1429090622482b084772db438680fd02d6112494e80431cca429c11bc3bd15d105ae07e87430086002c0b58b1316da2d3c8038051046e2c945ac85810d0608ec3868cf11cca2bfc404898f0af21ed211dc23b02d633c4589423b82d62d3c589823716b21a0c021800b00a2) (ReplayFast.packedGroup 6 0x5c8a481ca84db37ec2fd8d4284af1d5430241a38c22062a049c2570122024a0d0c703281e10dc03640719a3a068c0d08b7f00da0ebc0388380811f052472d809880bf09b42f4837509b60d841bf84db0632046c123805f0dc60efc03b8a6d1d163e9414481ef011e03a607480cd22bd0d86157836086e7046c1bf84db06da182418c8278822f045c592427980921b8c66a82cb04f1046e2f4811b06e62b42304c26d16cd181e0fe88ae867f24e4618833e81db03b46c4460588d21c0a301c4750c0311a42f7c499031517ae0c286ec8bd32ba413684db06fe2ba408d836d0bd21b8c1df8049063209e40f785ea85ef0efc371831905ee0a243a582568bd7012457480111d1602ca049c6e30632024c2b9919f051117a65748ae702360dfc26d8361272e324432e83be8bcf050c005438b871605ea2f2caeb009e2c02009d3070025178e43280c28bb7052c26e45c987862bfa245c6210fca354223ac475091601b2274c4e90ac6414a009c013002d17060e4874c8b670c4417b879088cf45248a284671ce115e618882f30f2115be0a4849b09b9159e2ba84990cf9159624b85ac8aaf105c252437386e62a6a2a5c1cf0c1a11f433d83fb19b90b764a58ec0843b1a2c67e8dd7096608741db414185ba050229dc421264514c61918aff009e2ba2297c7c30e6e14a61da8c470ae1145e0a483c4893b127422080168a232b4457484db20f106c6406844680f706dc0d8807a85d32b445bb8eff20862ada017c2e915822b4401787ef15a500be017815f158e2b3c2a98abf0fee1d241748ac105d61b742be82bf0f161e4c56984db157a1c3417e8a7c8a1b3e7c38a44bb8c6e426c5e19421002d057e567802f0e92196477d8a0c805f057c5688acb15921b441748ac10cda00bc5678ad30a1a1fbc1a784ba805f0ba40178ad08a1f027c2ec450d959a2b4456586d115822b4c01787ef1ebe35b467944c38d160b548e744bba01e154c07342e985d22b3c0288a0c86c3046c5fe837e85d32b443fd8acf00a22b0c2dc836115090b3e17485ce8107086c041934084574734115422d81ee48f2107c38d057a001c54e41cd864a4a6207fc23918ad03465828b13002216e42be8a8b1922012427584ab0416443c03681cd008a03444fd86790346173407f830f041e0b3a105cc91098601242be8a11062a08b4165820b0f1e03343b1874c83e32b0408984db1cde0e3454581f11e022c120f8c11309b639bc0f88ac1071a2a2c588836d0b2e1b8c0248c910afa414c2b184bb1c765164328910f216d1426328850788de42da1b8c98f010d04c6369813082730dc409c4001864e0002033c79b00cd140e8d58ca285430a845a74501a1b2480a1fec7e507f90266669809889eb170432b44e78b82194a00ec5c10039007e2e0801e89bf1704288400b8bd2002a26ec5e70015052e0a5800a89ab142400544d38c0e002a268c6090015050e0a1800a82930524005449d8c86002a24dc63300151266317800a892f18b4005448b8c0a002a23ac603001511be300800a88d3143400544418c7e002a21ec50f001510de283800a82ef00a40bb40ab8fe602aa214c4070d6504c60068130881b1f8431d4001800221fa202c3750a01100e3f5853080e311a403843ff9c7e2392037c06f1d6d0ff61c28e0a87a30e6464a43c99af62b421ded1070ec90ee63f58516858b1fec16243b58fd61bea1d9c7e921e50e86016888c84af1b8412b42cf8dc20b3a1cbc02b08e90e469078b6086f748b45924379854649821bbc7ef1f090dbe21490ca86cf451c1fe43658dba139a1acc6e11b790d461b7907a86571fe41da431f8e9640c217dc05b20a90bbe3fc8daa84bf1b8c12f42d78a663f6a09ec13d169d04fe09f8b5883c70adc0f142c3a12a4a120e1c0430385096612c8b4e857b403457f42b1a0322d6214ecf1715a10a5e9368b6e85033f8c5b6423f9ca62dba11bca39169d05ee32f8ab6824b0124092817a83e30db426d8e6f15820e345458ff909b639bc588819f8e9a410a0bdc2330092067a0b4c0490dc205a2091d12302f6048a0b5c16b009d062e2f1800a8227044c1c3838d1516136c0c58e6e833f1b84616816927ba26ea0ccc5eb0015062e873801082eb10d41b241698466324c161831f1b7d057e0218ace805f2b041c98a851cde136c0898f01005d044e5608393150a39bc26d90e7158e16d4561402f82262b041c98a851cde136c017815f1bf9044e0898ace805f2b0c56081471aa639bc26d800b07262a143f7802f15aa057e567814d8dc6097c3fb8174805f2b344df89a31a5201240a684ad005e2b3a0a6c7a31a09044e5608393150a39bc26d836d029a283408980491c2215f482981250c5e156c2b19459251a179433c816909a105367ac90e6828f2b4c5b683871629048e077839d06cd045614c8b6716ea26e41e58ae707f60dd46b140039c4e000c4d040fd893e44b2050cd3d05fd01ae37d8c2b0949019e2e885d703164322021c067022a03f40b5874300d60044381850b09da0084224929d00862db40f881471cca23ec04c8de3133222da035c06700d6045407e816b08924a743a18043014200445b68b4f156e2b44732837705022ba4669846f086e08fc8da40a181fa019c50a82470086002c07e816b00d6019c0508449253a1d0c0918b4316da2d3c592934715a2)) (q (ReplayFast.packedGroup 6 0x1aac1579255158e11fc22583ad15a61e944bf8c310fc627141f1900f0bf6111c47187b1079a17b455089390dba37040fd81810e8242fc60488bf06c5060656987a512fe30c41f187e3138a403c2fd8431087e25f460983b512a624e45668ee10fce14bc40a840903010eb6569870d069e3ed412b808f0e820eb400b931710ca068417b804088971e944be8c13158e0ed44c3892f12fe30c456980e70c2e18ec614858d141230ac32f844d0a4d0abe3d28985103a25fc618893912fa209c5678ad51592271456986591366403c3d883cd1ebe112c4d88efd0e820abc846940f0a2e180c00b444b82ca2b4c5508ac107c62b3c4e285f5009a10fc43d882518260d3435585331586408c204844b1d5a26ee2dc802693672b4c413870d13660d3a4dac57d0dba270a4d9cacf13271d0445ac57d0dba3a02413cacf1592464c55086d70f4a25fc618893908922b3c56a8ac9138a2b4c550899324aa2b1c23f87e30842209c80787b11bba17ec1e683eb078a08040a188b51599209e569870d069e1d041b0809901ce209c8ca4993959e2b4c4c9900f0bda267a4d8c1650d4647b415a876a933f1b746cb924300961d341b28dc30622005a4c9cacf0ffa2b4c386834f0e821e2e2be86dd0f1525e67a1853111391d861f382051f0115662ac876092ef001c57e435980be0d641c54975a02e2a6a3ffc7ff2329024e1ac8279012525be548901715e925763a083608e8b1ff40e88d830e892566371893492970d1463787b4928f0c6401187fd073210ac1b9822f1efe0a8c82c494584f21f4249ac7fd08421f440118319073232e417d842b0b8a3dfa499c04919220a54274855b0e0514c61928530924b108457f427986320e7c13c492387ce081405149219d8222a248fc73b23e91aa60a88c3d07d2273c24b8a09011e1aa248ec5b9000221b248bcf7313021f846188f751fce001c47e8621187a408c21888d5101e191424690b491cb0fa4504816304d1234e017940b064a013c57b48bd89ba22de0a188b5939e023a454c4970afa326c33c84dd0ffa477a340c57d19361a0433882a2881b2af402f857d0b2e2b4c56a87e10cb2125c9cb8507211e273c3e188f90e5a3fac0d08c8483831ff43e8831900461c344e7872d1cb60704206489795d22dbc5b689f1227e22d4589403b846621140cf90431cba39fc396803a911b383c44f89da91071d74585409d8fee1d2402186dd0afa02743c9878b0b9e0b1c65b86768abf10142af8aa290ff092456d4125873a0d640924867908a2ada416c497172d159e1f8882c88eb1ff43a086dd0afa370c6e784e1062201b423a81cf1b8e159c35b485996162d441a78b9a908b1ff418c83990856067a23ec12f08f900de1cd8036907b1b4c418c6c916b11f9e3f3861d0e6a305223fc47f15a918562c385890d3619d404f86150be511fe55f87e705fd10ae0e4842b08fd20b6045847c905307dc63c480ba02e0042404c49d06c51aa62f684dc86c70d8c35446e18dc201ba402c5850d351fce9be817a8fd7041454947e595ce2b3c5ab83231cf11f768ec86f48faf42845ab47d5826a17623e9c21f050e07b23e7c1fd068518662be82948c2b185430c47c79a8a1a8a2b6cba50ad9193e020864e805b187430f802c84031a1438982010d4500b6040807b11321162015c02d005200ac75789c48f230c941e78f5d19bd1e163f492eb15f22b2c41787c30f030b649954779963a25cc4df4771958637f44df476f8e5a410a0f8c36d03e239bc61680eb033d0e46342869907222bea3b6c37b16391d968ef84dc8ec71f0c2038bd28eaf13e448d4425809210923aac01d262d10ce89184330e89090e85f86c3181212fc121474f96260e1477f8a9b1e022ada3a1c1f11e0239ba38ac4970b551c06367878116e9116622c8d1b08ad1bee0f382228def126400b44c5898a35e41518b968ddb050481646c784063a72362c14300d91ace3aa86b70d651b064dc80168d6f126c00b46b38eae1d54354c0170292137234fc401079e0c941a18c53113e0bf46098fc30f1d177619385dc8d2b4f2c5ae468b864a2034416888b1f8a111a33ec1fd101a1a7c44a884d1a1206dc6ca466980862d3208cc2d50231025657e809516bd17a621e85e88ccb203c39a86f28cc325d4582465f81023a1232ec1fd10190e4e21b808f001509ae561862104d507c60f8839318f905a61ce8168834f10d40d34387870e07c232bcefd1aae2b0a2efd08f0bbd194e9688b6a8c974e245b5405d80ba1aa2324c00b1dbe13722f7c79b0bad135626a85ee88a70744229424da2923cac12646439b2e46bc8a0463f92ba2e6c5b840f196de09a41a58d1901e20c8c0fb8abb033a2bb231dc617182918ce1ae80ca8c3318642b8462f8c22326a304d10111fe3b522f4c4a928e9172600589c7078d13ee238892086c711a40c54069884208e41b1836b073603ea010c02113e62f9c03484de89b71be437a873509f50dce371827085ef10f43814297882e1cec11089788237087c0f6405f86fe136c304831900be2b441b9811b0bd2024c37182f7077e40e41448fa5201208a480587df0ff20a5c5b691270e0a198c2e481c5800e435a076c1c501d901c603b81050dc201240e88071194918b6234808a8c1f20347ab866a8c0b389400b849b03150d867da8cd30e0611a421e84370116) (ReplayFast.packedGroup 6 0x21ec218843f173625f45d38c13130a207447e88a10406344411393cd0f2e205c3bb8c790ae202b431184931829050e080800513ea2da41408ab925761bf43d2805d0f2e1e649a486850d121a1c4bf849f023e24e445088fd1aaa05841088143162a099c22388e31b81050e06282810f4a25f4609897f11722ae4224819b0285084629085190ba2188476d8b2683370f3414087a512fa2e9c6098985103a25fc47e8ab916d21aac15283d3010a08445808213100208f45a286170c7630a461583fb03362bac3bb865f0a923f342ec419b8e824654366836b26b6066c8be8e96847b443c2ca414382c227d42368431111e230c32283ed015a0d041dd87c305be0a12080c0050e1a0b8c0a1834f020207543a08edb116a0042080c7190e361aac3d2897f12fa262440d89391862228447e80071826207c61e802b08da10fc218889910c6215c11e83e1056635946ed824907f610242f885710a7a188c60a8549048a2a8c68481bd02023d9c1d28135002617642c08aa8848b080c68c8343048a1e6c2ec423d8e361c643d2897f186230f422388e308da226443d897d174e304c4c2881d12722a9c11384050429050e171800513ea2da41408ab925762c543d280c112fe26144be898713120e9c49c88a111fa2074609892f103e376c1cb814306ca02bc0db817f0c2e08f20a1cb1520d2050c849439780aa148c292851d0d4a3abc3cb86890d0e3edc2eb885b015a19aa0a1cb1515720a0438682a50e2641a481f821116c60fec10988010e821b3482791b4815f1e944be8c131bb6262440f897f11fa228449c89f502860d941ef8e031a320d0c35280af02aa056c3cd83270bde115c2e984870812188c4a443659bb627d441c8431102a43b447a414393ea05fc0a142e38e1a00143558449075a1e941b2897f130a25f44c389391862228440e8c13174e24bc01582e30e361c6461e855f087e085455187770ae215043118397155a17c433385bb1205085638d87a512fe30c461e871908da2264182844711c621ec21f870f12fa2e9c6098985103a24e41018227049e01943bb82150f5a15c4406862310210b8e3d2897f12722284015897d174e304c22486ab25762bac191877705c649545a281870c2e1c442918525147a20421d6c70d050207541a78edb03ce00421b2c34d08921c3400286ab0f4a25fc4c2897d127230c4450881d182600ac1b28c3d0e1e1c6c38c800708da111c43d8899119625a44718227072e2ab430b8c290b6231021cbc1e71569089e10193cd060a093c113800d0d12128c352436585c649545808e9706ab405c13142e396d21c340f3c7fd0dba267c2be86f1221d077e36e8fae82ff058c0b2834a828713ec2ff400582862b3c002817f158e16ec5428105141905fe4168ac303c203e62be86df0092082c64884eb095601b428380451d3e1732002cacf0286091c0ef8abd15aa2b244e28ad3072e2b0484781e705c6348c5638355134626844d488ad190e30c447e8953103e0f8c0268931111e226455f80f9000a1eba07cc6df0afa28443a08edb281e2b0c2c086210b722a140248c9106ca13ac25680210956169c066806d01aa03e2002cad30bee27142fa84470862348c5638247159a3bf4002872d102a1cdc262862508b22b0c32b817f0b020cbc196850e800b1bd437982db09f200147d9435595822af456a85df22d23222171cac903be0e5c84781430dbe2b54569870d069e1a5c3a08edb1586355c2dc8c85150a334c7da804906ca283400b857d142215fa0f3d08f15822af456a89c515a61aac3d2897f12fa30c46098ba707c6177c64487c3009a184443d85ad01aa41dc1aa82e303ce08921cbc1430dbe024c54285b9053a2b0c0118e450f060abe5ff90dd0e99080672385c1004506062ba81cf0acd050e5648aa11e7625f45d38c1312fe30c449c86d703be2af456a89c515a62b3c15782011582423c1f18c8922861f0c62393bd0c221cb41cb900f0f6224c42f68f5f09ba050c1d691ed136210fc29488bb03020b4440443ad9dfa273c04c43978e5a2e9c60986ab0e1a0d3c38787190862258c39e82d11f7232140d084d106c508061578acf15922a8479d897d1826261440e897f186224e436b81df157a2b544e28ad30d5611241cb900f0f6217b41e68165075a49545638abf0bf237cc1f582b504024f34566882f0e820fec1b089cf0286179c37f83c6875b2b4c5648f3b12fe30c43d883cd0dae403c567897d174e304c49c89c50d5619643fe89b10f323bf43428feb1f721d0441783fb08222afc1b0940f0a2e273c3018017039e4ca21cbcacf174e304c55e8ac915a61aac386834f0e1e1d041b08abf190a10447f581d2855f2b3c5648aa11e7625f460981df15aa0abc2ef8a6d0d750abe5678ac915421b5c5698397055e403a1cbc44915922a8479d8987125e25f460986d703be2af456a89c515a60d3c38c839714120eb492a8ac71026185c6f9815d047b30ac11e43ad959e1d0438687fd0f150e5e56782af8bda267c07341df95922b3c0ef86d715420abc56385bb150a3b2c50642af8a6604940fdcac303c316e454241df904e2b045678ad51592271456987a512fe25f449c8c3112a60f8c0fd82471b0a2b3477e834f04c2418c67a91ed02ca10c41cb83f5001a07840ef889d09b6171c37c41fb904e2b045678ad51592))))) (q (q (q (ReplayFast.packedGroup 6 0x3460bf876a81130d847da86b280530014070802916a602240688b3b002216ec3f540d1969a04045a8890716162d3458e85810c4203443d2813d16a2278412386ab0db2253c092886f15c2502c2038835267e078c45940d192fe25f46188c1310b236147f2408981c200a45a686df041602240808b1c8113024c02dc5b9152500a6070800500522dac0e1856b16ca2bb4342832301a2016c58b863f132a236c2c0808881a30ccc5a3405b800a15ac576832303862d94342805b01130404594405b96e2070c1a78581040217b4853402980521e94367820b00b600a43d2813301c20014044870116220f8459187890b0218840b4911b15ce4cfc34b8e18811303840808088814b2e6c05289951276228c17140898cb2016c01487a50d9e04cc0708247000a15f40688a1107c20ae45cd8995131e266c49d88a31826207c1718ddb014a06cc6c28741048a1c8c4e7910f0ec61aac044900105b220ba044c6ab07f6243c20489ef0112197c39380cf018614f414c858f002d06ce59086210b720ef40928a96814b2e6c4c78c131bb60f844ca88a308ca266c40f88d9132e255c342828510c222440d98d0900aa13c40de8be10df2043439b8735014a0094181814120010ae6099800500521e94367805b01c203441f08a110e1a0d3c387871b0e321a746c287410b220bf4122898f119e227c61e845b08ca0d0c1a584470652043437742458d56304c5d38ddb048a408c417840515b5091635583fb121e101c204809917a6197c1e287030a7a387c26f405b80521e94367813301c2016c105c06f002104160828c0680b71e94367805b00e231643c44071873e01dc652804900e2191c0758651002d016e0b7820b131e304c3fe831900461f44100872d0e9a016c5f181c91aed00a609980e1000a25fc4be881b1862001c6098245057200a412442b99eea30f44f68afd16220f845eb82b31bb64924386871907f6102488d8fb5087e36fc2b88233073a14f41b5801701ee1e22014c10100510abe36f87830e823b647cf8d6f22fa0a8c86e85ac8053001c47e88a118621b7c15c834f0e1e3614157802913a20d444e442af8dbe3dd461e8c130afa284415782b997360342157c6ab069e1c646c2846d08e225a442e82af0c22188443f8e74855f1f046158db90cc24e4c823873d0b0202a42a487d4848b04cc00280e1048a0996370801084931b24008424592fe30c40038265048a2bf401887010491099632c897f18623dd461e897d174e304c00388a1127200ac318824515fa2d7c0188ae7080a1ddc124909b04ca1ebc2fa843f0ae2188c60a872d0989099638687191f6a10fc00b82a30ae216ac2d6862309964e4c86e42498f120e7c038424582de082e3d781ff8bda08020b7c6df0e1a0d3c3a090ee826703840028b6902662c540a186df02022c9c31085b9153a0494024820b15d6077c3e584ab01aa0114036413396d203840498a9d04c616e4099415384022da20a1ce9714da098a099cb2702031b7c2be8a111c8a0abc26240e1800a04045a88b4d16a62abc0998143120e03840088a6d046d03865a88b0b17ae265440d87a50d9e263c6098ddb1336207c46c8c87114630c45a686ab0cb215f450881530b0218842dc810301c217d472784f11021040e02981ff0602040c1a5845b065206f482280ca82a72c7416482d681c31e945858b5113c2160431090230b724b3407085f707e6174c125815308b503864df872d0c4230ac64485811bb62d444f0843f08624f9442882850a7a15345a5802101c1050e5a68b5102861b3c0b78245167505be5a887fd133e079c2f6910f00b61ebc18b898f1b86304c396874d137e32bc5ff8b1c82872d345a8900f0bda17c44cf8b3a82672d345a889e10d561c341a786e702661b3c76d8b1d0b02188400881e70afa2c2c483816f0286149428e8f4f199105be2c88b0b155e0a940ff831b0d3e3ed457b41438c42160448a871d187a17dc4ad898f0916258c823881082672d345a8834f0e821c343d2897f18621c140998b0b1aca17c44da8b3a82672d441a7870d169a1d04557813315ee1c0c27687050f4a25fc6188c3d013225f460988fd0dce27843558143167617c430b863b12ce30a450485d5057230ac48a83cd0312160432f8515232a2c7429e84df02de09920a1c70d03ce2d32080c00502022dc455d823f0406050c688900f00ba1e642f68211893e351c08f414396e22aec79d897f186224e445082030286066e0eb8b1682872dc455d8f3b12fe24e49858b6516d61c3476d81e7165216d45a34101800a04040a1819b0d9e075436b89c1049219642be821114222a9c1f08bd7132a263c4cd893b1146321c40d8c1311b2207c6ed82df10c222441718d09036601540de85b9021a1db400c82d685c70a941029041221e3df406280b90d4d0b7e5538ddb0d56213c4b18285261e1d0476d8aa90b0218844df90230b7242cc6448c2b0e7a0fec552854d13de03862d380a901c106ce4488913086234242fb81b302a616f42c086210ba50a166ed88f5102a10245f14249955a09166a6872d047b3bec00842118ffa267c0f385ed221e016c3d78317131e370c609872d0e9a26fc6578bff1551066e35587a5201e25fc2f685f118622e6c0568aad154e267c55a40ada01e17dc3d2897f127238fc2fa8c311eea111c471846d1132) (q (ReplayFast.packedGroup 6 0x4d2404e8b690cda154c15f80f9190a160448288ab06560c845bd409d80f200145b487df00560baa03cc0050fbe43649228e5d00560c6403c408d8fbe00ae36e857d133e079c88782cd058e1e4c3a681c90275001601580050cd200ac5a8808d16760d3c2dd8011046e1fac53691ea811b00ac002809d169900ae082802b011a00143a4805d9c520042015c10500ba0014017866d00561b3c08e8137024e2c8c2c081430e2e1d4c7cf828d0a1a1b0c2e78091032e12fc5bf84df13d5050e5af8685012a013c3ae8ae716220c8c7d08b9a812b2bf404a8370826f19b4386834f029e1c5c3a98f9f051a501c28686c30b9e065c25f8b7f09bd0476002805d00561b3c3fb82a880571964017866d0f4a25fc49c8c311142001c0158631023a2d7c57e87170ea62c4425d83e117362c8c701870d0b023ed448285cf06464ec2082c005020a04dc0ea8749047904de082805d000a00bc33687a512fe24e46188007026e2ad457e8b41261617c46ee8b5f1b4e1c345888fb50d26109a09bc66d00860d3c0f98ddd19b649a2082c005020a07543ae82ea820b196402e8005005e1e944bf893918622284003802b0c6204145cd811d16be1c5c588411d8086154c57d4105869e010c38b8ab50bfa2c4202ec00516d21d2402e809d1c523a5a07fc97f12fa241470783230bc9000640685bb000103e63fb80c19fb22c9a02ec00516d2010c0178ab925760a0402e806f1602336c0278b1515d60f7c032406f87aa229a02ec281005e2da4021934925762ae479d897f12721a945b186fd0e261c444fa866d088e238c037804f15d60c8c02e406f93ea2da40218b6326921bf43888713088e238c140802f25762ae479d897f12721a943368b01064a017675f84a280632c5458092c90f2100a615185aa800b00c402e8b47066600c402e8b4713f22d4c5b58b710052001455d823f1746080c79d897f127230c47ba8dfb1fd2111c4718dc1041601ba02ec02900622dac4168b2900ba03e496e405d805211bc0188b5316d62dc40028abb133e2c5c06083768063017407f8265005211bc0188b1100ba0014355882d16460414373811d0ade0a3208ecb6915fa194c00382d31a72311c4688db30f02197a082cb2316d200140188b1107c201749248995131e1e244568c1302d24b842ce87b681ff0174018802901fe041412440cf8bd21d0418f81a10132334c26884dd019e19540614105820a11bc2b7874d0dbe03e42be811d0932005c118830f0f1e03341d18cbb27ed04167af86df01f215f4082890f023a184424d8499267e005c3869167069d047623787650cf104162be846f0466067c24d8e570cf103fe0a1802900ba03e436492c6819b11bc2b7819e80672c544fa8b0125920c941e782d31a7212dc6238137265634bc22b82d911ae2244181805300ae00cc78582a680bb00c401480050d5601744f08b51169a2abc58580cd173626544cd88a31036207c3d286cf020a047457080e100223b2c11b40e188de15f4508807101fe038208ec40703b9038623780e100e104165858af7259a4cac1258cde819b2d44066806f900601ba066c0c116a10176018800500ba07545b48ab516221e94101897f127230c445081d680df1c341a787410dba1c14270878d05ce0c6a02ec0290062033402e806e819b00a4018801100bb20b432c800500ba030408286d7154e2aa406683e11546101c8268d7e820b1e94807897f127230c471f8bd71eea1ec42308aa6819b11bc36e857d142201c406680ff8e823cf485f89930b2608e46048041139d033624f80cd01c319240a4814b0e9a278a066cf5f0f6226544c7893b1146206c6098ee104fe0dec1c88aa7154a383c2cc84b681831c344c9834e80bb11bc002828115724aec59380c10dfa01743cc821081832c5414087a512fa304c5d38005018225fc237870d01c24d240668aeb21260c8c64492d91a55033638682810f4a25fc49c92bb019903863a0825705ee3ed466986b70bb503361408071093e1a944c9934880e31b742be8a1103be1654025811d01fe0332018c02901c200c45a686c9169a070c008403181c200a4002803100e20236082801080e31b240384089a24e0df2038c011006320b40e189ed02a611bc32c8b23040225fc4be89391862254c0038c13174e3dd457e803103662b9c3d787b106463ee43bb81110a2a146c290808d0d9e01c454c8bbf07f60ae45af808926ee1caa15cc68517c21a9c37c8735050b07f40a0408d98623dd432c89ed000e2bf40d987af0f62044428a83cd0d5618c45af882f01120fec9f5872b0a2e37442e482c1011a052c21e870a84031e943c486cf00e1070e237820082a711bc0a940e1805203845a681c304922d32122cb510f4a25fc61887b107ce25f46098953201e17ec2fc89e10fce0bd4217846327c9082e386895d069d070e237899e83671c34044834e81c300a400286ab01c2070c0ea8b6913da478c55a8b410f4a080c4bf898512fa24e4618881d18264c2c7ba81b31bf64f345af8431088e258c47185b1094a18743e0872d06c21c346e041c381c201bc0e141e3a7be2022037c6dd00dd070e070801083671f8c7f48aac826707f434c8125867221b448240e1805211bc4cf802908de196400281d516d227b48f18ab50f4a080c4bf8939186222843188f751fd22d7c044870d0f5e) (ReplayFast.packedGroup 6 0x4bc224913d017e25fc49c88c912fa304c4c2881d000e2ac457c8203279a02b423781e2825f44f405f897f127223244be890b182626145e4881d000e04bc341891102622a945548143023904c605f897f227a261440e897d182624e4464812f0d062f2448881531272080c7868fe718623dd400388fd029e30f43cf8431088e189447488e30f8a04c46768189101a17620a9c97f127244f4464897d1216304c4c28bc9000e050c0a7c11d0469050e3418581120a0ca448b412f8892001c5588af904064f3408e80ad842a02b2042c037003a001489e8acf23ba2b2c0428abf025e2b0c09b814282932fcc4be8c130fc20e5421883e52055050e5608ad50fc22fcc4c28bc912fa304c4888981154225fc49c8ec3174e2714373813b157a423c35d930519124ef4206862510f904ee7b690fd27ae005a09bc7fd01b504be55f8ad50fc22fcc4c28bc912fa304c4888981154225fc49c8ec3138a04bc5608db311aa05441f293bd139e28241fd85ed0bee023c1c98f8700d904be4be8c1312fe2afc4e2811d20461604482812f157a0f246da832f065a1ef2097c3fb0ffa190c0f0411d8ffa11bc2b78c9b1c8e12643388016810b007456a87e1000a477489e8acb17e626145e4897d182624444c08aa112fe24e47618989103e2e9c4e28acf006e1b9c1d389ff157a02140858ac11ebe4be42008d2f277a21f2085cf6d0207396c057c7fd020502161d3801d000a2b2c550913d15aa2fcc4bf89391d86262440f897d18263f9c61887e1138a2b3c32c8ac3010a2b0497f8f5f04d6100483f876a810b2fcc4be87e115422e9c4ff8abd182607843fe93970c8618441fd87c480bb16042c1858508de1a6c64d87a118e900de00e8005227a19646c8834f00ba01bc3ef92451cba1f843f78b6515762e841018937127e25045d388851836217c58180af165200dc5ae803515da1e1c191821b177a34c40c68343049e02143988832806f2c0c5ae8941006a2f6c4fc8037153e40cc320810b06860d1c44e810f04a2085c08e83e71e0e049e4068894823b11bc454410b9eda43f400b831108420c9c085851522924cf40e78d408217042c237910f054a03e2085cc9b1c8e125c0e780f9054a0f9c1a580c524d6165207cc431013e221c27f40af8b722a7c0e88d9708a611bc88791490b020c5c240901b07362bb2037c34f1b2244f405f8d1112fe27043188ab280bb0d3c002913d15aa2b2c5668aa121f61f845f9840f182a0a7c4bf897d0432085c49c8c3112a6304c896898b0f622f843e183a9115d0076002913d15a62d6c95d8b7100ba1f7c9228e5d003a01bc58080af01b71a04887860b0e460c5c07c812f1b42396a057c7df16b61a0c55c8b27021622ac4a180af15d60c8c06d410b964e2d6c3ef806f0fd22ae44fa89391142333c7868523030e0c8c0578aea80df1b9c55c806f115627fc57580af164e3db472d81038d02455407cc57d17b21a02057c5b9153a01e69cb8d970c86443c8a38723062e2642037c9f5127222846678f0d1dae361c29183d5107100765b8805d0fd2397492287df257600145ad8ad3227a495c0378b0100f200744a189a1030649bc6be84ad202e084c2d5804b054618d4184831108ce152c01f806d051639f200ec06f00f22c045b18b7124ae2ae45ad89f5227a24e44508953199e3c34500870d0e22127c0c38323064e2bac21090171eda012c039857d21fa13942418487002e2f5416885b30af20a0c1b5888f0b5203d42368c9b10ea054423783ef003a0f1a04ecb6316b6333c3888f0d13ea2f240c1848500e501e65808b6316e22ae45ad913d164e02744a1807924dd027658089f5127222846678711030e0c8c5758079884201e2046d38100e501be5b18b7124ae2d6c3418ab913ea44f41928bcb15d602340378881128600d40c18f23095a2e1438a804b153a139424f87251e6e24dc49f810f1c1e306c12a880d1dae2254182406f864a1a0c49c88a11d06333c7868a011b0e0d1c244871107aa02c4037408d96c62dc45ad8bcb15d6495c4fa8b27011a250c4d081830b72166c54e87c907f6190a046c3250d0624e44508b931d06333c5008d870b0a1c441ea806f888e3b34335405d800a2d6c3418b7125762ae4569913d0cb202fc37e897f130a25f44c48939114220745e48c13103e01745b486e716b62ae495d8f0d0a461a0c488891f0e1a2b4c32c806f1602023458a809d1b66376c593846f092e023c26e409d88ee258438f83dd060226dc820810302160952046cad315722d6c95d8f0d0a461b9c0378b010e1a27d4224818706462bac210808d1eda396c669935b06f10236593832315d61ff403cc643249d01be4fa806f1dae20e202ecb5b12723c34291868316e2244448f89f524ae060c5b18c150f8634c47918a0103220d042a18451015e18aa002c00500ba2d4412c87e10fde220c5a9405d800a017403c91db0086436203cc05d000a01e49228e5d0e82008c02e800500f249140468e5c80f3010c38b928480bb001403c809d23b61d2402e8005013a476c03c929d19b634d4017811d0fda2cfc07c8aac823b01e4002809d23b64a740288e96813b01e400287df013a047409386df05510476002809d0fde01e401787df023a049e3ae9110823b154c0158b0f15de03e4553410595522bc459080f993b6305c5d0409d80f2))) (q (q (ReplayFast.packedGroup 6 0x23f43108581120a0ca42ee80370d3a0d2c2dc80ca806f1e9460a897d208e304c09a81bf09e61762019c0370066007407e808482c3161c3454085815a2ca201bc0370da200cc00e80850061054e91287090af64f52098c71b0f620ad435141158da22fcc4be8c13130a2f244bf87e1022a0f6c815411598621f841ec86d10d0624447f388d50eea40da01bc033003a02b401b40858fc207043d240338ffa04c408a8131000a00c401987e116ba1b445b28ad5069e364400e81531286165c5b28ad513f20d3c01187d1128a053c3968a9f093e12ac35a8e330e5224dc49f82a505962f6c60d894714422f84576808509e20c8c4758def087d054e36889f91272254c0038bef19b22c0c0fb81fd01f22a7c01189470e5a2bb45f0832309e2054a07cc7fd01f1054e45089711bde06c2014c36f0051053e2be80231a2a0c2a098c03100661f8400e8b2901fb16e44a28a9e81f312bc2299148815f15f401187d1128a0c2c2ca85631f2e3304267403380620d3c0028d910ffa007432c80330da2403c3d285ed12fe26144be893918622f2460988c9225a2fbc8f687b1093e0ad408883cd02ca16542578f2b01fa0f34368879f0c4a374c3e28f9123e500ce05787fd022a00145aa8b5d1596279400e83190ffa00c401988ab12fe26843d286cf1b861f444a2872d152a1f043e186110c4a0fec64d88750bda0bec1528d81073226544cb8ae31146255c1918fb917c237bc47840339b221ff432c8c3112a618c413086cf0bda370c2e2872d0ece2f8416885c7006502be018834f000a364432c80af0da2403c3d2897f130a25f449c8c311792304c48588c917de47b43d882b5022203e407ecad50c622d9207cc6d112221dc40a18631164102be00e8037800a251409f4033869e30c44a980071ee624147ba8261187a0ca42fa80f88063007401892451cba00cc0568036814f228449c86830da227d423b84d712c217744829135101a07f48ce8bee806700c472e92450fbe00145ad801d015e250c5e48939134a00cc5938115014e0b440118f1b01f9045623780d1892e326a053c95312722d8c5b8925716b61a0c01187d101fa3d942b18f7f0e1a029c8968a210de611dc35640af96c600145b89257006239749228b5b0da200740c184ad006e1c5406880af134624ec07ec57d0fa20c2c38680fc81a30b4401440af8da235f410980a7095a02bc2be87d106161c3424f912d269a2882057c5970da21a0c23b88ef010b1f4404284b50e1a24dc27c8a50814f18943e483fb083232e457540858fa21df46994037964e00ce4a2924e806300145ad86830da22dc4569801d048e1e944c2897d1792304c48f8037010a2da458a86e70da21e944be8c13130a2f244bf88a112722b4c4fa80af014e2c9c018846f092e22f40194031962a1b9c34186d11222247c45c88a115a627d46ed84d701022034447890500620c8c09d8aea814f1a0c36887a512fa304c4c28bc91222247c6d980a6815f1a0c36889f5064e07f4012826706862fbc35281610889029e36887a512fa2e9c4c28bc912fe1a0c2288dad0a560c8c0538904810b091c5ad86d10d061e944be8c1316e226145e4891f006e02145b480ad8ffa1a04047d1550fa102161238b5b0da21a0c3d2897d18262dc44c28bc9123e00dc5b48b5b0da21e944be8c13010a11bc046c0232486396a042cb27088626fa01bcb5b16e21e944be8c13130a2f244bf89f524ae2d8c0c18c150f8612b43088191100e23cc01b85ab164d00de48884d710f2254c4df821d08a10076002913d003a00dc042808d0fbe491472e87e116ba2aec341808f128602b459480af0e5a396c6988f6d15d902b62dc8a9f0afa4e5c6cb910f0e460eac3968e5b1a6206943218aec811f1f8455d820316ba39749228939114223f40038ccf1d863c3458187a70f521c6408e83431a321e6c193832902ee231c8198611272e2a7a046c085006e0074002913d017e25fc49c8c311142023455d8203033602fc4bf893915762dac89e8007160623244c2881d08921ff408e808f01b62ca2047c939040630c47f48f75187a10fc412889313763c1a046c01d010a001405f897f18623dd489e8939119225f460989851792228401b8659011e2d5c48f8fe7156a080c0468b111ac20524068408d800a44f400e8037010a02fc4bf808f16ae2ad40038afd12fa242c5d38c13130a2f240468b23015a11bc081c4971012062c14c8423086e4c72056cab51272080c786849f0d063444386800715fa30c47ba913d119230f43cf817d0eee1894573861b202e08341bc811525ce443c5f5408d9fce1a0c488800715fa24e446488a1028611bc1018f0d093e1a0c688870d11921654062811f18f20d2c0468ae7079a1cb404c9194811f001405f897f18623dd489e89391192262440f897d12162e9c60989851792001c0568103011e04c45528aa70d520f84697879e826330c47ba8007114224e41018ccf03ae1c3457786a90f3e05f43bb8e5b15b204be669935d06f1023e3418911123e023c6188f7515522a9c6d98d6111aa12947fb8538811f001c4508c311272080c66781d70e1a2bbc582814308de15bc04784dd26ba1bda081cb0d15620e3c6b040ad817e25fc89e8939119225f4609898517921ff409780ad0d0624440818c311eea05f40e4863911aa19ec61e846e815b) (ReplayFast.packedGroup 6 0x223c01b8aeb25ae297474d902d1852087c04d403796b61b443d2897d18261a0c4c28bc91222247c5a28fc708e625fc0198597048e254c1a680370dce00f4784852b095a2e14131403d8b0e029a01bcb5b1222135c43c847711ee2d8c92b8fbf076e33f2019cb5b0da21e944bf89390d063a0c4828b0106462bac1cc8421144a42448a28c69042603dc20780170e5a495c018c0e5093e15445c4401d96e200145ad86d1003643643d28985179225f4609891f0d0624444bf88fd114224e45a28ad313ea112455c92bb0dfa495428087250e1a148c0c3832315d6027400e88b726f6134c1c9401d93ea1124291818706521e6c30b8c29101e121c039401b800a0074336802f00661b4400d8031250a1e944bf8939186222844648037187a25dc7ba8b11009a2e6c43d8719088e00f40528b232152075c32e87e4807b1b442fe40318036001400e802f00661b443fd8037007a00c431b8c230b564fbc06a84ad12ee22ac4a18c6b18da084c3968a710fb22b9c1fd8d2a806300f400e87fb00361e240e88030807b00dc00e87fb0036001401780330da200f431b877b27de2bf43488ab4807b00dc00d8005003a00bc01986830da219b401e897f213e2ad45918789040616041628ae70646414201ec01d0ff6006c002802f006619b449c803d21c6076c3f2403da46a4de201bc01b16d100c611583ae8037001400e802f00661a0c368865900861fdc01b801b069e00c47ec80430d061b44017866d007a013c037897f0f4a1fbc5828ad90b021bac2be86e306463aa402488cc80df1a0c368893918622fbc03789050b022c149c58b2080df0c8c19c8ad90fde1ec201ec6830da23d7c01e897f0f4a1fbc5828aef0b0216e42be86e3064a3aa45458295093e12e201ecc31000e1ec43f78aee8063010c1a7866d00de1fbc5728aa7174224fc60d885f15de05ac15d8ad900622c1200dc037003a1fdc002802f0066006c7ec87f7164e16e454e857d0dc6012489c84e90f26173c18a887480371fdc336801b0b02030200dcab9162a00bc00d8553160100de00e8005005e00dc1958043069e00cc0288043007a154c082403d8aa616e433685810d061b440418aa51512406c01e839b15ad020e341832507ae236c4c1899515061ed42f68d96806f0074195801d00862d8c22487f7000a00bc01986d10f72196455c92bb006e22044a1897f017e1fd44d589ad1056226c0428b270c6e308c15d85ab01aa2c04256808306622bac39687da810b11242dc8027153a3c1c6cb82a5221d00de55c87f7006624e4667870d078100ce5ab8b5b0cb2010c3fb834f00662c342828b9b00de265440d87a50d9e15f489c85cf10ea19fc18a8ca9002e071c0ca8c23027d00ce195844900862d545ad834f1b2219b489e8ab1174224fc60d885f15f201440b58b1f15c600c62c0901a803b001400e8247006200cc9228b75159e1e944bf893911922d5c5b5806316222d5c32c924516ea1e944bf8939119218c40038afd12fa242c5d38c13130a2f245af803708de040c9228b750f4a25fc0038afd0cb224e4464863116be22846188b23010a0fa43728a090f622b9c0bf870d03ee1e240ce81d1170e4e0c21e84d50c0902163d2897f1fce1a0c6188f7512fa242c6098985179222843cf8431088e247448290b50962177201bcb75248a1a0c488800715fa30c47ba89391192050c61e8b230f3e05f431287770c362b9c6fc8378806700c400e8659000a00cc72e80370da21a0c3d2897f127230c445088c90262021456a8b17000e18fc5cd8d6516061c642f680f1116e1dac2b784dd0dca396c24c8aed01a6005a078c6d10f4a25fc6188b9b0e32001c58183e10d0624e409888a1048e30f4026844710f6029459481d703fa20344828323067a2bb40788f6d06f203f672d80d2814b1b443d28985179225fc34185811ee6241419185dd096236b478c8222810b1b443d2897d182625fc1238659010a11bc0318ac1000e18c45778b0f0ade22dc26e861109321f14186801680c71b443d2897d182626145e4891f12fe3f9c3418939186204c44c4881f014a061420593bd00c61162052c6d10d06244448f879f01020f9444c8f8f1411021636887a512fa304c4c28bc90d06244448f897f1fce24e4618813112162e9c32c811502922b045778631028630f45878b0511aa05f431287771cb64e4c56c80d306f100de0198e5d006200740028acb16ba2c3401b88d112fe1e94367857d010a11bc05284970cf206a48cc892126350296237857d161a04fc14a84990a1219e498d81a92331021600280331cba00c45ae803712fe1e943678b0d11a22b2c1f089a11a5e22ac00e8247010a0294373878502762b8c98d832303a502961f08659069e02945aa40858afa2d7472e8b1f027e188402482950d2a1944730860d216d00de0028acb161a0f844f286591862001c6798f7517ae358457c8b550e1a1c642f680370ed615bc0a88e5b034100de0028acb161a0f846188cf316aa001c57c8bd7114227940428b1f006e1a7409d8a5915c500de6188f7513ca2f5c38c8c3d08e221740268969088e10fc45083e11c0633cc00388fd12721e940eb897d1312206c0fe8c13103e21c44068d2f0812241476383290bba188c01b408598623dd45eb8719187a11c4426885d009a25a4223843f11420f847018cf3000e)) (q (ReplayFast.packedGroup 6 0x3e1c1fc8808803b001c5778ad9120a02942ee88b709062194156400180364364002801d000200cc0428b4710d21b443d2897f000e2c0c49c88c912fa2e9c4c28bc9103a030405a80e31576039c5768421006232e45b282130e66103a073cdf5044225aa071c683040600d205ac6830da21e944bf8905127230c40988dfb013611b44b488cb111e111c4718431000e02d47f68e32816b1a0c36887a512fe24142cb884b160625f45d389851792228449c86e7050e022455d803115da038c1fd808b06a634ac29e821f016a1cfc6f5866a81c71b4422480e3083a0d4c10f880d017d038e37388ed0d0601f439f939b0d6900c62108de501ee396c01840c186462bb42dd9017153d026e38c85f9201d021636887a512fe001c3418939186204c400288c912fa304c4c28bc911fa228400d8fe7122226040428dfb0f3e111c236805908e210c430f8df3109621e4476888f11ee1f146e98287031200442cb809b0112029c7848223273636b2053c5870be213f42ea40898f36047c04487728137006c36887a5000a25fc49c88c90d0630c409880071fce25f46098985179224444c080851bf61e7c30f8df30f8a00442cb83fb088e23b443c8449120a029404d82470df636b43be912d069e02fc11a409b8f8a0fec04d80a7017f22dca2a80b389a61c841c940a7869e344424a40a58be20a4204dcc851d6a3b12042c6d10f4a26145e4897d182626044bf8fe7000e1a0c49c8c3102622e9c450863115ea2cfc008808511ca24143cf846d086205f43bb888f1cb62b7c143896f0842022455680318732034c5128031002d022610181f91e1a19042448644810b1b443d2897f000e2bd43418939186204c44be8c13130a2f2440e832315be02141f48c3d141222dc2f689b9101102161918adf000e2bd421089811fce1b44224879f088e11b40be85dd1132396c241830513de03d46f2836b0d8e2ab2019c01d00021b44341801b21b21e944bf8939186204c400288c9130e24bc4be8ba7182626145e488fd08922b545638fe712222604042879b141a165c0198cb50bf62afc6c082610f660f340ab815d011222dc8ca8abd1fd615c4239809b10de23847848247040e3fba04ec43d0c22066204dcabd0f362a841e4821b06ae123c05a858a811317ec30b85870baa199c2b684fc810b006c5638ad500021b4400290d90f4a25fc49c88c912fa30c400e8449141a00cc65a85fb157e09843d983cd03ea22dc1e2837d01161274037c469033100ce5638ad50da21a0c86c87a512fe24e4618813112fa304c4c28bc90f3e187c7e38c15157e37f47f38ac70da21e7c1f58df314122af42f680e7004f202445b89b88003007400d90d9000a2d74008800112fe0bc45f980bf073e1b3c18c8f951d1603b403b8fa503de03a2000c027000a006c565801113ca2cf461888a10fc637ec7ba8447109600cc367913d063200044d1881b05e216ec0c78fa50ee620a45714001800a006c5658011167a009c019913d06321b3c0038af90f3600041688c2b009a2b8c1448fb917520bc2026c3990842373425e8a248003001400d8acb0022165c6188f7513ca2cf43f18dfb08e2009c450844700661b3c89e831900023c240038af90dae10c41fa8887087e2594462887712a61124112828300de2d542d888b7105e01341fd841b05e24c5c1a68fa501120a22037c7970e1e1be424884da809b25f45d389e5087e01ba019c00715f2165c2248bf312fa304c5d38033080a2b8c80b8a4c806730c47ba89e50fc637ec21f896517e625f460989390f2e00cc2d8870f1c622084831403398623dd44f287e31bf611c447e8007087e25942188857009a3c2443b8447109600cc1128bf312fa2e9c609806f918a21443cd8455105e106c1ab80b50b76038a026cbf312fa304c30b863b0b1a16242f88c2b0e7a1524823824080671e6c041811e804f001400d8acb00222cf401386cf227a0c64019897f05e2063c1cf83bf1d16012401bc289045202ca019c027227a279461880070fc637ec7ba8af9088e00dc4828d910d2e1ebc6ee85ed03c5009e4f2844917e625fc4be8c31000e304c5d387e31bf63dd457c843f0862111c4b28027156200cc01b89051b221a1440b88b70b6200f4308861d03323b1c21b840526f62b8a01ecc1527261cb4054843d0e16066414c849c806f279419185dd15c6120c1cc8421144900ce60986170b1a17c42d88810804f2fcc4bf8c310fc63dd46fd844711c610fc4498877104a10c44be8c13130a207445089390406089c7838c790646241440b80c7004d0076224801b21b200145698b5b168a2dc436886830f4a25fc4c2897d127222844a98bc918262e9c488891f003a00442cb80330f3644d401b83a7007a01345758feb08e611dc0408f0911ee223c141806f0dce22dc042912d0912162c05880b504d234ac1e683fb1baa0f1c0548299087a12740cc40858da21e944be8c130d0626145e48911123e2e9c3cd8feb08ee258423988c1109a25fc49c88a1226a1c7c02a83ed068a020e2dd877280df2dc45b192570306123c673404d873210848488c691ace1274116403d8da21e944bf8985179225f4609891f0d0624445a28fbf007a37cc1aa8aea806f2d6c36887a512fe24e445080330f3644d44c28bc912fa304c48f868312222e9c45c8b4516023f1c239808110ba) (ReplayFast.packedGroup 6 0x11c02a89731b222d2c3bc805b13410156004800116a600145a8806317e601544bf4063a27a01863e89155011901560008b51006e011c58e858116a6188400487e1000a2d244f08bf3182a25f439c8c1320460704557805515c2502c6da80dd120901561fd87fd0c8604f2023c03700121ff40008b5116a61f840028b491592278402389731b222d2c1a780550d9e44f43e8857d094e016c4d0902d1ba60fec3088015193621d49ba8b9c80b70d3c6188953187a098450c86f30bea111c27c85c70bba241202ac7e117e63054807897f0b864dca023c009000a011c056913c808f00243fe800116a22d4c5648bf312fe001c06d8af6807b1ff40a94037801200040028ac9003a2c7401b913d128a016a01bc46f0ffa2d445a987e117e625fc0038af7004e25cc3178c14804f22dc05f862d0015007623787fd01a100260008b5116a61f840028ac9167600245858907003a17c46b08a09002230c401b913c803b00045a88009120e0014564801116162cec5a88b530fc2007489e80371862009c42c403796162cec5a887e1134208dc8738ae11fca101c601402796a230c40038cc915ee17b42018026803b2d445a987e1141200742f681eb08062bdc013c02715c1002600880011676001400486cf227a08dc019c31900920e7c1df82771d1600da004c44900022d445a987e1000a2d2456489e117e625fc4be89871862304c4978dfb012e002431d86170be237744b38fbf0e76245428f86670b7617aa004c00116a62d443f0800516922fcc4be8c13012e2b244bf800715ee2e9c2cb844913c2007405988b7003645246ea8ae1281600241af8feb0d1a1a3c2b8869b0152027401e401d96a22d4c3f0897316960d3c60a861f0489006e05988b726f500260008b5117e625fc61887e1000a2d245648ae1281600241f387b1056e0192004cb5117e625fc48287e112fa304c04b835f174e3fac2398f09094a21842b8886f109230c46fd8987125e26145e4881d11424f9441985f91032147c0048209010631e2004c7bf0436094c3338357021206ea000c00500360004336802f00120ac45ad8b3d13ca17c45ab80431b2209841a789951336136468880471146207c54a801108be1d4412f8ae30646429c2c48587003a2c341f0826700c2296432d815b03fa08ea00ec7f904f240e2004c01d00122da2018c3230d06111c236880d111e07f43e940098da2001400d801d23b61e944bf893911920004017866d00122d04373802f0cda1b443d2897f186230f434189390262001c4be8ba7130a2f242f8809b250e1ecc223846d0b6a0f344478b2300621f94573879b101a07f410f8dd706a607b4172828680630c1c396875b024235f200ec001003a006c21c929c803b000402186830da200bc336801b000a1e944bf8985131224e44508bc9103e23240048b4516c603fc66c879b003a2c5401883df036e130c1a1845b040607f40938302806319b436887a50d06010c07f85810f3625fc49c8b6319b2262440f89851792254c47e88a112fa00c4580804f15d6096c3888447101a07f410f8dd70dd220da018c6d1079e337c26181fd0c2a20345108711088d007600d80010cda00bc36880430f4a25fc00289391192002434180ff0b020144593400998620d3c6ee8631167d0006002800116ae00140008b75003643643d2897f127223244be8c13130a2f245678b4116d61a0c488800916220ed45b48c311eea37ec46a4009803600040028acf16d22dac5ba90d90f4a25f46098985179225fc49c88c9174e30c45a080071eea37ec57e879f0eee2b9c0089017180d000600d90d9000a00040048b5b167a2b2c5ae8b0d00220f8400e913d006225fc4d082f121ce2b8c98d8c03191100c65ad83e11862001c6d38bd715f217b42f88403069e009c571401d96b62c341f08b3d14120e3c2018ab10a262b8a004c0010036436400286d10f4a25fc49c8c31119200245b88ad5168e2c5c0038dfb0136369c31f8b030bda17c445b800b09ba10f4234801d093a005c32a81a5262e178a00ec97f16e2001c58183e113720a6457683cb07f602aa004d0d90da21e944be8c13130a2f244bf8c3112721a0c0048ad3158e2b0409883b50bc21e7a004d0d9003a2d1458a803100120042018c6d10f4a25f460989851792247c3418911076a129444885711212135c4c4881f12fe228449c805300aa0f7c0db8d090406333c78683430e3e17742428d0480131b443d2897d182626145e4891f0d0624441da85711092262440f897f114224e400483dd040a44d48208d5506523c4c4db40098da21e944be8c13130a2f2448f868312220ed42b8884912fe22842dd80310012032c0124031953a165c36887a512fa304c4c28bc9123e1a0c48885711092135c5d3898712fe00c43cd8773023e00cc20387c3087634aa019caeb1e8a14aa018c43f1272241419183290bba2bac1ff83a1170a14742568840803b004400e86d10f4a25fc4508c311bf60fa45848a0900c6080c0bf401d8da21e944bf8c310d0624e4098897d182626145e4881b0f3e0074584840b10e1007636887a512fe30c4341893902623f9c02c88f708da223c223884b12fa2e9c609898517921e7c3bb8431000e247c48888fd1142187c1da8c150f8a374c5878aef15b21cb41fd8189050e4e4c00e8089014e2a9c45b80d3078a)))) (q (q (q (ReplayFast.packedGroup 6 0xa5c14380671346268446d886d03fa046a033c0971b6a1292029cdfb006e1c6438d83a7003617c402987b280cb1c3c1d3844900ca02fa022cad116da2bfc022870f0e5e019a004c00100122d9a031c83d156d00260008b4f00c60024418404d902a129420b87c2806737cc21787c10f8618742ab400f9db65102004c6cf21b22dbc5a18ad116da1aac34186d3156e00cc004944116c2198c0078d4d074e01344ca8997131e24ec4ab8c1327fa2f8404b8dd3205a09bc30f86a7040a0a12026c3a70b2e2db44f88f750fc637ec2368059087e223c477804d13462684694895327fa2f8416d8c4d0a8a123425a404d812e374c816861f009a15c420b8ae880132a6c3698ab70d061b3c5688b6d13e21b9c004800f074e011c30b8ddd1a9a45c44ca87390e761ac445589a111461f141fd808915d20c8c7f5835709ae15c406b860f111207f441f834305560a1a044c085002a15cc253400f95361b4c55b83190d062b445b689f115fe14b41928007010e031c4d08995012e3f1c45188db17ea07dc0fe809b15d20e641b9822f001e185c2c38c2b1235003e2cb800f093a120c044409b800e22ac0e286b114b9022600a9059228d01fe5b6800713421f1400183fb00fb005457440098dce1b4c55b844916da27c434e800915fe011c03e8995131e228c609903300c901f630b8b6d0be227c40048aff0e321c6c34184491bf61ecc01b83cd00aa22b403289a1134e24bc03e853d00fe021457483230062236a042cde506de4f4203ec9f116da17c430b807d02e615c433381a9020e138c29d8ae880fb01f40d781730ccd019601b86170be21c6438d8097185605cc03285711252021202ac92d1346025c6158054810b061433340098e321c6c0038009134200dc04b8fc70eea25b42b8406380022d3c03188308107236440881890ba502068ca863d0d9a386c8cb917d0116072a031d0d916de2d0c5688b6d13e21aac341806328822d84331920d00ce01bc4ca8997131e24ec6948957182638c43518be127fa247c30387c080df353490686830fc636046fd85ed08da10fc447806f0c22187430f818b0ae213b4a068be105c23fcc4aa406f9ba635ac4d082db2631019e3418325000e0f5c0e2898312862684051891119fa247c7e381fd0f99018e5b786830b2e112486c8b4315a22db43738045074e011c30b806322e237746a6892b134226544c7899b0e721cec3e2893b0ec21a8c35081fd0102019c037408196da37744c788d913e214642508dcb0be616240c4891a80df2db44f88447087e20342b88df30149018e5a18b6f074e1b9c3418597089243645b689f10e32018c4ca898f1332266c6948c13125e244448f806500cf019c25289130c2e2db42f881930cce06d42df406796da0fa42f881ab025a37cc0b38ae9019225d2032c61718261f1446c87190e3617c402c803711ee15c46f98189014e0a42031cb6d0e321c6c5a185f1074e2dbc86c89f11bf61ecc01b805388e2217422386170d06014c49589431342244448f80558f8a05cc480857080a7238c341893900a631cc48284a30efe2032029c8fd114224e4033833b067233b47574047817e22dc045844100dd01163418ad116da27c457f8325000e0f5c4a189a11222247c7e384d7010215c4425888f008a011c3d8852d014626544c78f5b11b6301492381550ee5011e1eb83250e3600dc6fd85fb131e4edc6388c0502aa4942022cb6d15a22bfc1eb89f1001200dc3d8852d01462654063820512760ffa01bc71b107500261eb83250bf603249db400180022d34002800115922d44004866d0086234c6c8834f006e2c2c48387ef173602ec4ca80c5114622b440d88db06861e942c081f70d9e2c7402287f7184615f42a9850301aa2bdc6808ae0808b19b402188d31b222b245a8834f16161fbc5cd899511b6160458e90751036097445688a316922cec11b85f108be3a2c873830f03b238dc6f1900904520f2c1e18855084900de0008009008600146c888d3006e19b45a88043069e2c742c088db132a01143fc813d078207442299397059e1ca2022cb51167609646ee403780a20026002800116922b245a88b530fc2002401b8047008a25cc6c88b4b069e21644cb898f12ae304c37987791ba613b423781a2808b00040238b1d006e00245a88b530fc20014029890d12fe268412e813d0afa32440248295095a02442b0855b00aa18842c08fe50b4e1d6406a804480ab11bc0c540538dce00040238b1d006e2c2c004865916a22d4c3f0800516922b246188bd70e1a014c5f9825d0d9e04f42be893280a730c46648bd70a4a1f844be89891826207c3138db3076615c4252890910c21c7402989b70b7206f2023c00116a200dc4838b0b001219645a987e1000a2d2456489e10b2e011c4b98d9116960d3c42c8997131e266c4ab8c13103e1bcc1d98dd31a5e151c26b862b09f2172c2ee889c808f165c0008b51006e241c58580090cb22d4c3f0800516922b244f0804711a225fc4d08bf3076634bc02a8395122616f4031813b15c2101c1d886b10f85018e5858b5113c22bdc96683250ed204348cc40558b2e1964237849711f2137445b92cc808f1b9c0008037161600245a98ac916a2278461888a1000e33245eb8af70a4a04ec57082a114b2058c15b8914806f00045a88b530fc22b244f08005006e) (ReplayFast.packedGroup 6 0x24401802d008a1b3c5b6934716262d0c56889f1076a01343098b25191212dc61587c115d22bfc3968069173626544cb898f133624ec4518c8712ae207c02b8b611e861cd440a857109ae237c444885300b22adc10186a7068633b43cd83270652177437c8bed090a263479c40598d9e319a02bc7c10e5a1f141fd86ab0dce4e4c85f8083001501365898b6f21b245a402c8062808b2db49a38b1316862b444f88b590da601144d189a11352228c618881f1eea1f8c6fd87b1004a11c434e8893109a0d0c1a58d0906523c4a022cb590da62adc3418b6d268e2c4c5a18ad113e2025c1da80450c262c9464484b70f8a30ac3e0804d15d22bfc1fd872d0cc61abc5cd89ef01a626544c78c8711b2002c2f8858118fe236c2d380b70b6e03ca005c0b3116e21947c383c500da05e41b1800b087a11a4327404596262d0c1da8b59012e1b4c34186cf16da4d1c5688597008a01945cd89951276015c5b086631f7e40b45ef899d081209bc2b886a7111208140fe828280af2b445a18b130b2e011457f8ab700ae184430b80b3116e137426889cf00da3e1c18a83fb0f1a1cb43e1405795a22db45898b9b1336207c4cc892f132a24ec5a18597008a2bfc1da8ab7268e32243e28c2b00d62ba41fd889121ce2a6c64081b91a12015c10281930d4e1af433340658b2e011457f8b6d13e2510434e804d0c22185c05988b709ba06642f684d108d231c403683231f0e23fc574402d8012200c0008b6d268e2c4c86c8b6f16862b445a789f1005a184c592806516b201ec4d08c31000e257c3d88d6515fe2d8438685f1019d01ee5ac8b250c26200c58990d916de2d0c5b6897b18c612dc39683fb227e2bfc0348927156e36fc1ce8a1480d31c34266944080cb1a0c03289a3134226a46948c31103e12cc01283b90ae2102439d82d5221901963418097076a3224615804d00d6135c4938b9b014622444ca899b040a07f41818d29103e14ac22d84b10f7a01ec2ee85850bf2429a016c009100600045b6934721b22d0c016806913420192034cc3112be3b6c5b0406580022d0c86c8009100600b45898b6f15a22d3c5b68edb2882249c55b916900b332243e0876f15d101161da8b6d13e20c940038d39080212dc45588d10a9e3cfc3b481e906ba1afa016c00116da4d1c5898b6f15a22d3c5ac8045074e00b4a208b610cc6107c5cd80a3241a2f7c4ce8995131e07f46948c13123e014e4578dd2805b2db49a38b1316de2b444f8802d134626844d488a3115a30c440f8f750fc637ec6b284710bda17c44268809116e26e4574913f0a223884319402d96262dbc5b68097076a00b44938b9b01462adc4ca899b040a34a440f891f094a22441818d09200206e41fd913f22462a6a016cb1316de2db44f8871b0e3201343088617016622dc26e81990bda13442348d6100da26544cd8f871a52207c1fd88ff123e225c016404d8e321c6c38683b5012e4cbc3e0806b00f615c43968431004a09b44cd8569103e1b2a004c00100122d9a012cf750fc637ec21f400980a600040048b250c2643645b78b4315a22d3c5b689f100ca1aac0378aff0152019c5b08f43004a268c4d0893b114630c44a9895f1eea1f8c6fd83cd00b211c421888e7109a04cc353804d15d20c8c48280ab068d013621083c304f633b437c402580022db45a18b6f21b200243098b2515a2014c03286ab00de2bfc05480671e862d845a789f10f8a30ac3e0872d0e6a02744ca88a300d22ba41918db511b6013426b85830b0a211c33581fd004a0d0c1f480ab8b6e1dca034caff0d9e11241a6854302fa01a204ecb6f21b2184c3e0872d16da2d0c59286ab00de2bfc56880a900ce2d8436789f1085e05f46da8ae900d301a41214065964a184c86c8b6f16862d3c5b689f116b21a0c032944116c2198c96f8d4b134626842fc85fb127630c44a9895f1eea2f8421880590266239c9d94065816a2bfc3698ab70d061b3c592861321b22dbc5a18b6d13e2029c38d87190d3a01944d189a1114622b46188dfb08e221340558ae9064624141a385810ee6431405f406588921f141fd8065017e37ec1f485fb0b02263c04e8c70816b1b4c55b86cf21b22dbc5b6809b15d202ae13b8a1480a700045b3800100122c9430990d916de2d0c5688b4f16da27c402986ab00de2bfc054806716c23d0c0198995131e24ec6099063261630ac3e081fd156e1cd48c98ae9064636d444e85710b062012019cb4f15a22db459286ab0152019c5b0920d1e8627c44af87e31bf610c401989a3134224ec83181fd024900ce5b68b4f0fc62b4459286ab0152019c5b0920d13e237ec21883f51bba257c1e68f430f8a1f0401983fb085e2ba40be9193232a01a455b83c302964c2c13d8483126e2f6c26d40678dce019c4c78c130f8a0fec05f80838be2160404140a996da1c34a20820b0e8217c42c080990e0613b42e888fd11f626844cc87c51b621eca037d0d916de2b445b6800324aa464c574405395a22db44f88b590d0601141d38053014e2d8433192df134230c403740a7874e1124033898f18261f141fd80bf0be21604853809d86460a42033c8191bba17b40134053874e1a0c2248b6d13e25104029898f18261f141fd8065017e17ec2c0829106462272029cb6d0e321c6c3879441074e1a0c4f88dfb0862221c0298ae90646)) (q (ReplayFast.packedGroup 6 0x8140fe84190282255c510404b801200045a7868315a22db400383d7128626840a78047093e17b467f8e2a808f326c2be80230dc6184415184a71e220be403e402780022d3c5ac868316de000c922800f16da1f7c224800915a2009c55b8051164a16044468aff00962ba421080471bbe018a025c683135e1ea480d40478afa391c9218d971936073c02584f50ac2273c6c7804680a31f7c02880db15fd014655b8b4f16b21a0c5b683d70272042c574402780064914004808f004d003e3ef8009001e00ac01ac1c30011003e0008009001e2d84a20846f0fbe2b445a78b6d16b2198c01a8ab70406333c49b893f12822f6c60d8d0519de4ff45fa84ad15d209ec57f8e471936453c2559149272900d600780010012007423787df005a2bfc018c01d08de391c64d87d1015e073c24c84ab00da022c9bb402d863200045ac8b2516c200245688b6d000e22ac4a18cfd0426365c37185c51536008497b8ae8801f00242378001001e0474016847516b100b60008b6d15a22bfc1eb832500122d3c0168983011a2ada016c001169e1a0c5b68ad115fe001c4a18b2509662204192844913e21c640138ab70406276c01a88a5113e24f4602889d1e1a160c01693a116da2b4457f83d70f4215c40959240805b276c44f8c0504061c6438d8007110200dc3ba843111264dfc43683051ea9009e046800880430c641cc914722820dcc1b48479085603ec893400380022dbc0108b25004e2d9c0008ad113e2002432c8b4f16da2d8431889a1115651044918f43005a18842c09023137e30ac39686630e6a000c57f8051156e080c98580a31dde24dc1f483270652236404f880e805b00243fe800115a227c432c8b4f16da2d8431889a111562204a2089231e861124237802d00622bfc2b7874d00a22adc101930b014624dc49e83cd17b6265c6c081110a361bcc37c87370e6a09ec9ca8ae9203636d42c1858510663d5448d405180121ff40008ad101f20c6436f919320be2a6c29a8ae90e5234848a482c107f63f042bb40318ffa18bc001402d96c22d643178dd2804f00040108b6f16ce000459280090ffa009c01686210062000c57f802b009b1d043fe83190dbe417c3c98181139d000e5688b6d07ae000c99f8ae90682219a018cb6d0e1a05bc0f3402d88ea0022013c0090ffa00045928ad1169e2db45ac8683004e00b457f811d0c42160401885f50f5e393c4ca8519246d00c60008b2500122d3c56887fd16b2009c0168aff023a16045b689230d0611244f88031156e080c667901b014624dc1f48c131282242c44e84472046189c48f85dd0a8612c485a403180022c940048b4f15a21b9c3fe8b59004e00b457f811d16da248c4f880f90632015c54d89cf02a2073c1f8803109020e64574402d96da1a0c4f88325000e0f5c04389431342028c4ca84b303fa017446d402780022d3c5ac86830dce2c94224800915a22db4386871b0e32009c3108581005a014402b8ab70406013446e8905104631c447d8ae9079a09d42e9404d956e080c59285810c422db44f88323064e0ca4574842100c601342ee844707d230f44ca898f11463f3c46c88c71a31018e3fe910f062e0fbc23e40578fa20022028cb250b022db438c871b0e1a2d6434189f10bda1eb42fb84470fa22adc101804d0bba35643ce404d8906011e3fe8c9b0afa391c9218d971c76073c72d804b007e4d42016c5810c421a0c5688b6d13e22bfc02883251d3217dc6ab87390ee9009e0008b6d169e1c6438d868300121964568846f004e2bfc192800712862684259891f008e2adc10189db0682393444f87c5005a22742d086b8808f1e54004402d96da2b4457f83d7064a27c43b58f2502b2227c602889d248e49042c1858503ca105448d402180022dbc0108b67000200245a787fd005a0116015803982020022016cad113e219645b68b610c6226844a18b591a0a4d146e9402180022dbc5b3802100120004568800f169e01343738b6d13e20f5c01680a316b2080c1578ab6805b1a0c192800707ae021c4a189a1014626544c78911123e08140fe893b11b6301401691ed02c10086004800115a22d3c5b689f10e1a2d9c3fe800f0072426c1578741156e011457f8fb500420264a0782a30e120204887846b0cf5011610180071c9a0d0444089a10bee1f143e18c47006e18947488570807300240008b6d169e2d9c00787190e361b9c5688b590d0600e409b8050806310c414b83230d06011c01888ab12860112028cad116da27c457f9291064a39344ca898f03fa236c602816080732d3c5ac8b6d16ce1c6438d89f10bee00dc01c804d826e2bfa023c79d10d624144588bc9008b268406c8911094900e6341800712862684488891f0eea40dc2b8400f8ffa11bc24b80470cf613748ad85ac801300045688009001e476c02185311e86510401c929d16862db433685f100a22c942c088dd12f223ec4c78c7f0f6a04a41e683d7078a34d2007c001001e2d9a016c325214e203433a888b2401003e0008b4316da002433685f115a22d3c4f8804328823d0c2988261214e266c2c085890b0e207c592805116264d1c05d8c710406081433e400980022d9c0168009100600045b69347162643645b78b4315a22d3c022804d134230c4003895f0f62359457f8b610e1a17c400780ce809b00045a78b6f21b2) (ReplayFast.packedGroup 6 0x1cb43868a9b004e2ba4191801d15fe01845b080311eca00a42f6910f054a00ec1f48045164a18842c0887311b6106420b891911e21742022d10f26ee43f4045403b8f6a252c4ca8997018e03244518957068619345f04029863215f402b86770b8a13d200ecad106461f4438680230e5a2db400383d7082222ac4d087c9177e18445928c9b003a02b42f6895116c1009e00487d10e1a008c396831900022d3c3418ad116da0e6449a842b15fe396c192800707ae2d844d080270bda11bc17d895107f61f22013c00116da2b44004893515fe001c4d0802307320c642158e5b16c2011c2e280219efe008200cc00116b2000c5b78ad1169e2db44f8801915d20c8c0138b13227e0ec445986b10d3a1f0c6478b9a804f00045b68ad116de000c5ac801915d2026c57f832300122d3c3698ab70d0627c43fe80230fa21cb40138b610062016c4d087c1205a18441fd937710e9009e3e8870d16da0474056808d0bda045a00cc0090002000c5a78b590da62adc3678b6f15a22db400c8aff126a2c4c9a3802728822d84331827317362f7c4ca898f133624ec4518c13103e0b8c69787c1205a151c0a083270f9d009e5b6934716262b445b78ab700322bfc5ac868313e201140148b250b0218840358063153601945cd933f132a263c4cd8409081624ec4518c871eee304c40f839505c6448444887bd1a12041c2d340198afa2db44f8800707ae26840078b130ffa008c3e883990e5a1f043e1861107f60bec33b400380022d9c0018e5d00022db49a38b1316de002432c8ad1169e27c401386ab00762ba489f889706460ec400c82b3156e22cc49d88ad0dbe07f41ae805128822d847a186a10c6220d44688489023101464f88b6d04fa0ec201dc02700022db45a78ad100062c4c72e800900762adc493870d1326510201dc0010012000c4f88b6d169e2b445b78b13268e39740078aff004e004c59286591b0a51045b08f431736028c3188995132e263c0fe88d11342228c4ab88d91a5e00ec54d9121019a18842c09023137e30ac39a87570cc9004e84d86091eda23fc00980171d3e0e92013c00100062c4c5b78ad1169e2db44f88b590d06009c592805115d244fc19184290566160c4568d290966037a028c00116de000c72e89f116da2d3c5688b13268e003c0288027164a2d643418aff001200a4310858100d601a455b8203124e3a1c0b8871900a617dc01b84470a7e212c4d189a9114634a446d881f1a3212cc19480cb07fa15c2035caff16de2db42f6910f0f66347c3918293132a263c39687390e761c1c46d8c1311b213b4194880f0f8901a60008b25001227c45b68b4f15a22c4c9a3800f15fe0144014862116b21a0c034806517364cfc4ca83fb1276320405c86a080cb15f4014870d00ca024421a858f1902165425484ab09be40840a280c280cb1b8c2be870d22ce1c6c1238e5b002e019438181510aba00dc33c88930a7e06a47518d0880d3018c0044065a81e1692031c57d0dc6012414a86511cc242da029c7b318e226544c783270652228c7e788d9118e0d2a014c46f005101460008b5916da4d1c58980090cb22b445a789f128822d84331841f1246028c3188bdf04e607f446889431342130c02940298ade22dc30086c0804f00045ac89f116da2d3c5688b6f00062c4c9a38e5d001e2bfc00480271eda00a455b89270e1a510472d812e805327c45b68b4f001e2bfc0148b590cb210cc54d804528822d843318923014618c40d68bdf04e607f44d084f70dd901167b68e5b01fa0a8c93080170b56156c5f3402988de125c49040279cba2c4c5b78b6d13e22ba489f889706460a5c1d8801908520acc459821f016222b41028ce901aa15942c3880d0c8a2254181900111a230c43d88c3d0e3210c2007c325000e100446889a10f8a40043e188b31a5e235c16c8203040a3fda001c00116de002456880030fbe4914007802700522c94028804515d200ac1918aff0b022d3c5b6816f009a03e45b08f43153621cc777886b0f76106410281fd12ae1bd40a084f717c1011600187df248a0114013405d88420744229839b280101460008029164a00240228ae90056012e0008b6d15a2001c45592f701262a6a022c009108a00aa016d09b0116464c07c802d00ba16b48878ccb1f0d00b636f83190546018c6594029808a0022013c00116de000c922800f0fbe11240048ad1169e2db44f88b590d06009ca208b610cc600a455b8203261624dc49f8c1312822f6c46c8c1b19fa341467791d11e4628849fe86f317ea084c2568ae904f613e457f8421005a2c9431085810f923bbc2a185dd0c8606244458a9b0ba62fb43d587c7021e0d2a016c4210b560a8c1848467078500a60008b6f004e198c5b09441169e2d640019245001e1f7c0048ad100522c943108581005a2bfc028895915d100b60008b250b0218843318b6128822d3c5ac868315a227c4192802d1f3a1f742f688fb082500a60008b6f004e198c5b0944116b2000c92287df00122b440258aff00522ba41918065221e183418c857d0fa21b8c75e937707f6022c5e6863504261174138406580ae0022031c57b0cdd017664f867b0cee073c0e4857b002e45246a040298052108404284c70029015e07c831900461b8c64d85c50546022c17983c3049a0f2a028c3230d063bbc85e87dd10d6))) (q (q (ReplayFast.packedGroup 6 0x2c02f81f10011002e001805f0012002c422801c80170024355800300be002c089814716264d1c94e82e915a20e0c1c287410e921d3455b8a75153651045b78e7f231a0fec309933e8017000c02f80091f56002c5b790d90006002402f919302f62b441c48a9b16862db4355834d06da2d3c0f4820300de2bfc80b8367228a458c592874b04724e0c05484c900ce1b0c5b086cf20c62e2c019400b8012000c02f919307162b1c0af80030012017c8c9838b0fe649544058abe8013000c02f8009005e002c00983871dfe2c4c55b8385029a2a6a009c00b0012000c177805e8017002401780430cda000c02f8d910016044c0a38eff16264a740f98531156e0e144ca8a9b05ba2c942c088da8017000c02f80090ff20db414d40098016004c00b800916b22dbc5a7868315a2000c54d838516261ff41c48ab706322c944f88b6d00be0db403080230fa21b8c49a8b61057a0c941eb80190b8a17b423782fb0b0218841fd85548033000c1b687fd00be0c642158020802f004c5688003002e3bfc00d8ab6802f002c3fe801316de2b445b6800300be017457f800713421ff43219397002e0fec30886630f91004e00c8009002607ea00cc003003239bc00dc0090016017c30c86e30ca21834031401980161ff4004801315862b5400c86110c4211bc421401980262b24001800b15aa2b4c3f0805f1b2e005c2f68dfd2675005e3fe80788027002c0048003071a0e2c1c38945152a2a7c001838d07160e1c4a28a9d0fc22a343fe805f15261a0c368801700261844310846f1935005e1c689bd153a0db43fe838b063210ac32c820f0c620cfc2108a970e1a396c01e40139342110c3e0400b80122854004801716b22d3c3098b2516862dbc56889f116da4364001805f00263bfc5899347156e097c0b6867315fe002c5b0936f25bd002e00589a1186235942f685f106c5002e341800300be0ed499787c518f64e4c2b884d707f6113c00580250be216044ca898f1332236c46c892f0bba174433384ef0325004e5a7868316862dbc56889f116da4364001805f002605ec17f86d315fe00648a88b61067e0d6a00cc4490d060d3400d80a70be2160405287190e36263c6fd80250f66015419a88da802f002400840138dc609da004c00300be002400b8ad10e9e2b44001836d00be1d1454d838900262ada00bc0090006005c001836d00be1d143f980138afa02b43e88013128e0c2c29b82cb0e51005e3a1805e802b017c1c5831d070d00260048b4316de2b4486c800300be005c54d8389070a2adc58980190c2e00543718013094e16bc2d58573004d005600a807f12490066568800315360e145898389156e017c00985ab06de127200bc36d1d822e142b0801721a2139a00bcec1170a158424e80171dfe048c55b401781de436480b80a115fd004e25e84c1228e0052004c017053a006400180170fe6044c86c805f06da0e345498a9f15222a5430b86d10052004c2108085228a00541098d6b152e396c28589df07e20022014c38d153a2a4454f87f30226436402f82bd041e3c3c4d083fb1f7e005454b84bd095203942d785ab004f03dc2734019802e3c5c00b8003022643641c68a93153e2a4454a80030fe6165c02f86e30032108404440198da21a0c1c689bd153a4df402f834d057a083c19289431342260404b8fc709ae15c423988ed004a265446d8f09273614aa00bc0030226017c1b68d98802703dc0ba400f9372005c24d81c701d6069a004c421202e1ffa001c00115a22db400480030026003c2a98aff000e22ac175855315fe2c4c15f8ae90642368a007c00116da004c9a38003008651047a18b6115a214c400487f70cda2d3c4f88b59001e2adc00c86cf0afa44e42e786770cfe21d42f682a5062a1e4c654872d002e00ec0e38a9a8033000400180090032154c57f401980022db400993471626000c02194411e862b44298866d169e002400388ab00322ba467b80d518462c942c089791d5207344c7849f018a16542f687b4803300045b68ad1169e000c00487f700863d0ca208b59001e2adc0099347008651043fb866d16da1b8c2be8d9b0a06173c59286770b0217b44bc898f0f69004e00080030012004c3ae8b5880270004001804328823d0c56880090fee2d3c007832b156d003e02185310cda2db410189830da63bbc1eb858115fe0aec5924003800600045b7800915a22d3c5b680190d56003c3ef8e5d003a091c8c9802715d22bfc191804d005a03e45b08f43006a2c9454d858110e621ac3dd8419082e255c5f086db09ee12944a6400f8032000c367800116de00245688b4f16da27c40148b13268e003c57f8031002600ac5928ab704060384310803928823d0c5cd8995131e24ec4518c1311b21a9c68c807507e500e62be8a110e823cf485f940f132608e4604910f139e01c42c98040806327c45b68b6f16262ba489f832300a20acca208f4311b62e6c6bf933f1862168c1648b24805700044f88b6d169e2b440148b13268e003c57f80091b0a004c0669441164a2e6c310898f18261f043968058805300240008ad116da1ff400e816f23262ba4191802715fe01340168f43006a07fc08b40278002464c574804b00722c9200ec7fd0055006600186cf00022dbc0048ad1169e2db44f88b590d061b4c55b80190fbe397401187d1128a) (ReplayFast.packedGroup 4 0x26520804e800f000c567800707160002003c003159e002c000805f071a2a645a680151646001c3368a410b0248d40278094800f000c005800100be2b3c1c68a99002a2c8c03b81d113f61d1c652804916ae2d3434187a313da2dac003858100122bf4210800f120a0cdc19a800c801f160431080d5121a26842d3861b095a02f401f801f26f50036001893918623f9c924807309061d549c140098b02188434183251d32355c46d87390f4226540438c3d006d001e0018b6b00162b3c000838d1532074402f8015164627ec06280770e8e01243d1837506da001c210800d0c222dfc8a4838100110036000805f0842000c567838d1532002c00a846f0e8e2d343d1800f001a2682007c46f24321f04300872d051d003600189ed159e19643188b5f0c024624007400780062dac5ab8b4d0d062b3c0058afd05da0c940038943134212cc4c0801309ae238c00b800d03fa0d24452893d0d46279c352401788de091c5ab852b0f9a12b4325803f0c020f4403640138c5210543e2400b8016000c603400b8016004c1bf80008027202c001800b23b6478a005c00b0023017c000400b831e0042004c6c526f5000e001805f00121aac005814700262b4458982e91dfe0e1439687410e921d3455b8a75153651045b78e7f086a3be457f40138006)) (q (ReplayFast.packedGroup 2 0x1e0018007248a19b45ab8acf0016003c591858100120e2c55a82c515ce0c8c00687f10fad003610d8003159e1b5459192451156250c5c1859f26821fc45af4009800e002c0e8839f0022000c92287df058610b40048ccd239a11ec189875f0b9e0032007c003000e002c92287df23560042006c55907ed) (ReplayFast.packedGroup 1 0x316ce000c5678005070e0002002c00316ce000c567800506b2001a002c005000f000c5b4800700062b3c54c838d0001)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2314786 : (runProg 6 (evenMask 217) (s2314786,get4 s2314786 0) p2314786).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z536 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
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
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1719 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3631 := (m.bitC 32 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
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
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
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
  intro h44 h56 h58 h59 h61 h100 h106 h122
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u106 Z2975 106) 121) 122)
  have u126 := (R u122 (R u121 (R u106 Z2978 106) 121) 122)
  have u114 := (R u122 (R u121 (R u106 Z2980 106) 121) 122)
  have u90 := (R u122 (R u121 (R u106 Z2982 106) 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2314786 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3312 u124 124) u126 126),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z858,Z3942,Z858,Z858⟩,Z1538,(R u106 Z2356 106)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3509,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1022,Z4014,Z1022,Z1022⟩,Z1639,(R Z2487 u108 108)⟩,⟨⟨Z527,Z3690,Z527,Z527⟩,⟨Z1174,(R Z4088 u126 126),Z1174,Z1174⟩,Z1881,Z2742⟩,⟨⟨(R u7 Z691 7),Z3860,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1385,(R u57 Z2076 57),Z2900⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3341,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z916,Z3962,Z916,Z916⟩,Z1561,Z2394⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3564,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1054 u69 69),(R Z4032 u90 90),(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1699,(R Z2562 u58 58)⟩,⟨⟨(R Z576 u108 108),Z3746,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨Z1214,Z4127,Z1214,Z1214⟩,(R u6 Z1923 6),Z2782⟩,⟨⟨(R u71 Z729 71),Z3882,(R u71 Z729 71),(R u71 Z729 71)⟩,(R (R Z1423 u90 90) u124 124),Z2181,Z3070⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3388,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z948,Z3978,Z948,Z948⟩,Z1581,Z2420⟩,⟨⟨(R u65 Z405 65),Z3602,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1093 70),(R Z4050 u90 90),(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u100 Z1777 100),Z2639⟩,⟨⟨Z613,Z3784,Z613,Z613⟩,⟨Z1286,(R Z4143 u56 56),Z1286,Z1286⟩,(R u7 Z1967 7),Z2833⟩,⟨⟨Z768,Z3905,Z768,Z768⟩,Z1468,Z2276,(R (R Z3232 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3469,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z985,Z3998,Z985,Z985⟩,Z1621,(R u44 Z2442 44)⟩,⟨⟨Z495,Z3633,Z495,Z495⟩,⟨(R u7 Z1127 7),(R Z4070 u114 114),(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u100 Z1841 100),(R u100 Z2683 100)⟩,⟨⟨(R u6 Z650 6),Z3817,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1365,(R Z4159 u124 124),Z1365,Z1365⟩,(R u71 Z2002 71),Z2855⟩,⟨⟨(R u1 Z800 1),(R Z3925 u114 114),(R u1 Z800 1),(R u1 Z800 1)⟩,Z1494,Z2317,Z3265⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3318,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z868,Z3946,Z868,Z868⟩,Z1543,(R u106 Z2362 106)⟩,⟨⟨(R u71 Z308 71),Z3519,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1031,Z4018,Z1031,Z1031⟩,(R u1 Z1649 1),(R u57 Z2497 57)⟩,⟨⟨(R u44 Z536 44),Z3706,(R u44 Z536 44),(R u44 Z536 44)⟩,⟨Z1191,Z4094,Z1191,Z1191⟩,Z1889,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u7 Z700 7),Z3864,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1389,(R u57 Z2083 57),Z2905⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3355,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z925,(R Z3966 u114 114),Z925,Z925⟩,Z1565,Z2401⟩,⟨⟨Z368,Z3572,Z368,Z368⟩,⟨(R u6 Z1063 6),Z4038,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u106 (R u100 Z1721 100) 106),(R Z2567 u58 58)⟩,⟨⟨Z580,Z3758,Z580,Z580⟩,⟨(R u57 Z1226 57),Z4131,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u70 Z1935 70),(R (R Z2804 u114 114) u126 126)⟩,⟨⟨Z739,Z3886,Z739,Z739⟩,Z1430,Z2214,Z3173⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3413,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z952,Z3982,Z952,Z952⟩,Z1587,Z2425⟩,⟨⟨Z433,Z3610,Z433,Z433⟩,⟨(R u70 Z1100 70),(R (R Z4056 u90 90) u114 114),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1784,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z622,Z3791,Z622,Z622⟩,⟨(R Z1294 u58 58),(R Z4147 u114 114),(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u7 Z1974 7),Z2837⟩,⟨⟨Z775,Z3909,Z775,Z775⟩,(R (R Z1479 u89 89) u125 125),Z2283,(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3479,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z992,(R Z4002 u114 114),Z992,Z992⟩,Z1626,Z2464⟩,⟨⟨Z504,Z3642,Z504,Z504⟩,⟨(R u71 Z1142 71),(R Z4074 u124 124),(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R (R u100 Z1850 100) u108 108),Z2704⟩,⟨⟨(R u70 Z661 70),Z3824,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1373 u123 123),(R (R Z4163 u56 56) u126 126),(R Z1373 u123 123),(R Z1373 u123 123)⟩,Z2011,Z2886⟩,⟨⟨(R u1 Z808 1),Z3929,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1500,(R (R Z2327 u105 105) u125 125),Z3271⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3323,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z897 u90 90) u114 114),Z3950,(R (R Z897 u90 90) u114 114),(R (R Z897 u90 90) u114 114)⟩,Z1547,Z2382⟩,⟨⟨(R u71 Z312 71),Z3545,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1037,Z4024,Z1037,Z1037⟩,(R u1 Z1658 1),(R u57 Z2505 57)⟩,⟨⟨(R u44 Z543 44),Z3722,(R u44 Z543 44),(R u44 Z543 44)⟩,⟨Z1198,(R Z4098 u56 56),Z1198,Z1198⟩,(R Z1900 u69 69),Z2759⟩,⟨⟨(R u7 Z706 7),Z3874,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1393,(R u122 (R u106 Z2162 106) 122),Z2909⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3375,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z931,Z3970,Z931,Z931⟩,Z1570,Z2411⟩,⟨⟨(R u1 Z377 1),Z3579,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1071 6),Z4042,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1760,Z2601⟩,⟨⟨Z596,Z3763,Z596,Z596⟩,⟨(R u57 Z1235 57),Z4135,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u70 Z1944 70),Z2818⟩,⟨⟨Z749,Z3897,Z749,Z749⟩,Z1440,(R (R Z2221 u108 108) u123 123),(R (R Z3180 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3424,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z975,Z3986,Z975,Z975⟩,Z1601,Z2431⟩,⟨⟨(R u106 Z460 106),Z3615,(R u106 Z460 106),(R u106 Z460 106)⟩,⟨Z1110,(R (R Z4060 u90 90) u124 124),Z1110,Z1110⟩,(R u100 Z1826 100),Z2649⟩,⟨⟨Z633,Z3801,Z633,Z633⟩,⟨Z1336,(R (R Z4151 u114 114) u126 126),Z1336,Z1336⟩,Z1979,Z2841⟩,⟨⟨Z784,Z3913,Z784,Z784⟩,Z1485,(R Z2297 u61 61),Z3257⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3491,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z999,Z4006,Z999,Z999⟩,Z1631,Z2471⟩,⟨⟨Z512,Z3661,Z512,Z512⟩,⟨(R u71 Z1150 71),Z4080,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1860,Z2719⟩,⟨⟨(R u70 Z670 70),Z3835,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1377,(R Z4167 u126 126),Z1377,Z1377⟩,(R u100 Z2042 100),Z2890⟩,⟨⟨(R u65 Z824 65),(R Z3933 u124 124),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1510,Z2332,Z3280⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3331,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z905,Z3954,Z905,Z905⟩,Z1553,Z2386⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3550,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1045,(R Z4028 u56 56),Z1045,Z1045⟩,(R u65 Z1673 65),Z2545⟩,⟨⟨Z559,Z3737,Z559,Z559⟩,⟨Z1207,Z4123,Z1207,Z1207⟩,(R u6 Z1912 6),Z2770⟩,⟨⟨(R u71 Z721 71),Z3878,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1406,(R u44 Z2171 44),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3382,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z939,(R Z3974 u124 124),Z939,Z939⟩,Z1575,Z2415⟩,⟨⟨(R u1 Z386 1),Z3591,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1077 6),(R Z4046 u126 126),(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1770 u36 36),(R Z2618 u59 59)⟩,⟨⟨Z607,Z3776,Z607,Z607⟩,⟨Z1274,Z4139,Z1274,Z1274⟩,(R u70 Z1951 70),Z2823⟩,⟨⟨Z758,Z3901,Z758,Z758⟩,(R Z1453 u61 61),(R u44 Z2233 44),Z3211⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3443,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z981,Z3990,Z981,Z981⟩,Z1612,Z2435⟩,⟨⟨Z480,Z3620,Z480,Z480⟩,⟨(R u7 Z1120 7),Z4064,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u100 Z1832 100),(R (R Z2670 u36 36) u56 56)⟩,⟨⟨(R u6 Z642 6),Z3808,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R Z1347 u59 59),(R Z4155 u124 124),(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u71 Z1994 71),Z2846⟩,⟨⟨Z790,Z3921,Z790,Z790⟩,Z1490,(R Z2302 u61 61),(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3501,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1003,(R Z4010 u124 124),Z1003,Z1003⟩,Z1635,(R Z2483 u108 108)⟩,⟨⟨Z521,Z3675,Z521,Z521⟩,⟨(R u71 Z1156 71),Z4084,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1869,(R Z2725 u61 61)⟩,⟨⟨(R u70 Z679 70),Z3841,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1381,(R u100 Z2049 100),Z2896⟩,⟨⟨Z847,Z3937,Z847,Z847⟩,(R (R Z1533 u90 90) u126 126),Z2343,Z3299⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3313 u124 124) u126 126),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z860,Z3943,Z860,Z860⟩,Z1539,Z2357⟩,⟨⟨(R u71 Z301 71),Z3512,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1025 u5 5),Z4015,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1640,(R u57 Z2490 57)⟩,⟨⟨Z528,Z3696,Z528,Z528⟩,⟨(R Z1186 u56 56),Z4089,(R Z1186 u56 56),(R Z1186 u56 56)⟩,Z1883,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u7 Z694 7),Z3861,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1386,(R u57 Z2078 57),Z2901⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3351,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z919,Z3963,Z919,Z919⟩,Z1562,Z2396⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3566,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1056 u69 69),Z4033,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R (R Z1715 u36 36) u42 42),(R Z2563 u58 58)⟩,⟨⟨(R Z577 u108 108),Z3749,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨(R u57 Z1220 57),(R Z4128 u56 56),(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u6 Z1924 6),Z2783⟩,⟨⟨(R u71 Z730 71),Z3883,(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R Z1424 u90 90) u124 124),Z2183,(R u44 Z3072 44)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3390,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z949,Z3979,Z949,Z949⟩,Z1584,Z2421⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3603,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u70 Z1095 70),(R Z4053 u90 90),(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u100 Z1778 100),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z616,Z3786,Z616,Z616⟩,⟨(R Z1291 u58 58),(R Z4144 u124 124),(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u7 Z1968 7),Z2834⟩,⟨⟨Z769,Z3906,Z769,Z769⟩,(R (R Z1476 u89 89) u125 125),Z2278,(R (R Z3233 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3470,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z986,Z3999,Z986,Z986⟩,Z1622,(R u44 Z2446 44)⟩,⟨⟨Z496,Z3635,Z496,Z496⟩,⟨(R u7 Z1129 7),Z4071,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R (R u100 Z1846 100) u108 108),(R u100 Z2692 100)⟩,⟨⟨(R u6 Z651 6),Z3818,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R (R Z1370 u89 89) u123 123),(R Z4160 u126 126),(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u71 Z2003 71),Z2856⟩,⟨⟨(R u1 Z802 1),(R Z3926 u114 114),(R u1 Z802 1),(R u1 Z802 1)⟩,Z1496,(R (R Z2323 u105 105) u125 125),Z3267⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3319,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z872,(R Z3947 u90 90),Z872,Z872⟩,Z1544,(R u106 Z2366 106)⟩,⟨⟨(R u71 Z309 71),Z3521,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1032,Z4019,Z1032,Z1032⟩,(R u1 Z1650 1),(R u57 Z2499 57)⟩,⟨⟨Z538,Z3716,Z538,Z538⟩,⟨Z1193,(R Z4095 u114 114),Z1193,Z1193⟩,Z1890,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u7 Z701 7),Z3866,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1390,(R Z2086 u42 42),Z2906⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3357,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z926,Z3967,Z926,Z926⟩,Z1566,Z2404⟩,⟨⟨(R u1 Z370 1),Z3574,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1065 6),Z4039,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u106 (R u100 Z1730 100) 106),Z2594⟩,⟨⟨Z583,Z3759,Z583,Z583⟩,⟨(R u57 Z1229 57),Z4132,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u70 Z1938 70),(R (R Z2805 u114 114) u126 126)⟩,⟨⟨Z743,Z3891,Z743,Z743⟩,Z1431,(R (R (R Z2217 u105 105) u108 108) u123 123),Z3174⟩⟩,⟨⟨⟨Z188,Z3415,Z188,Z188⟩,⟨Z964,(R Z3983 u90 90),Z964,Z964⟩,Z1589,Z2427⟩,⟨⟨(R Z443 u42 42),Z3611,(R Z443 u42 42),(R Z443 u42 42)⟩,⟨(R u70 Z1102 70),(R Z4057 u90 90),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1786,(R Z2645 u123 123)⟩,⟨⟨Z625,Z3792,Z625,Z625⟩,⟨(R Z1295 u58 58),(R Z4148 u114 114),(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u7 Z1976 7),Z2838⟩,⟨⟨Z777,Z3910,Z777,Z777⟩,(R (R Z1480 u89 89) u125 125),Z2287,Z3245⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3481,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z994,Z4003,Z994,Z994⟩,Z1627,Z2465⟩,⟨⟨Z506,Z3644,Z506,Z506⟩,⟨(R u71 Z1144 71),(R Z4075 u126 126),(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R (R u100 Z1851 100) u108 108),Z2706⟩,⟨⟨(R u70 Z664 70),Z3825,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R (R Z1374 u89 89) u123 123),(R Z4164 u56 56),(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,Z2013,Z2887⟩,⟨⟨(R u1 Z811 1),Z3930,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1502,(R (R Z2328 u105 105) u125 125),Z3274⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3325,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z898,Z3951,Z898,Z898⟩,Z1549,Z2383⟩,⟨⟨(R u71 Z313 71),Z3546,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1039,(R Z4025 u114 114),Z1039,Z1039⟩,(R u1 Z1659 1),(R u57 Z2506 57)⟩,⟨⟨Z555,Z3725,Z555,Z555⟩,⟨Z1200,(R Z4099 u124 124),Z1200,Z1200⟩,(R Z1901 u69 69),Z2760⟩,⟨⟨(R u71 Z714 71),Z3875,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1394,(R u122 (R u106 Z2163 106) 122),Z2910⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3376,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z933,(R Z3971 u56 56),Z933,Z933⟩,Z1571,Z2412⟩,⟨⟨(R u1 Z379 1),Z3582,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1073 6),Z4043,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1763,Z2607⟩,⟨⟨Z599,Z3773,Z599,Z599⟩,⟨Z1237,(R Z4136 u56 56),Z1237,Z1237⟩,(R u70 Z1946 70),Z2819⟩,⟨⟨Z751,Z3898,Z751,Z751⟩,(R Z1450 u61 61),(R (R Z2222 u105 105) u123 123),(R (R Z3181 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3425,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z976,Z3987,Z976,Z976⟩,Z1608,Z2432⟩,⟨⟨(R Z468 u90 90),Z3616,(R Z468 u90 90),(R Z468 u90 90)⟩,⟨(R u7 Z1113 7),(R (R Z4061 u90 90) u126 126),(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u100 Z1828 100),Z2651⟩,⟨⟨(R u6 Z635 6),Z3803,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1344 u59 59),(R Z4152 u114 114),(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u71 Z1988 71),Z2843⟩,⟨⟨Z786,Z3914,Z786,Z786⟩,Z1486,(R Z2299 u61 61),(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3495,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1000,(R Z4007 u56 56),Z1000,Z1000⟩,Z1632,Z2475⟩,⟨⟨Z513,Z3663,Z513,Z513⟩,⟨(R u71 Z1152 71),Z4081,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1863,(R Z2721 u61 61)⟩,⟨⟨(R u70 Z673 70),Z3837,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1378,(R u100 Z2043 100),Z2891⟩,⟨⟨(R u65 Z830 65),(R Z3934 u124 124),(R u65 Z830 65),(R u65 Z830 65)⟩,(R (R Z1529 u90 90) u126 126),Z2333,Z3283⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3333,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z907,Z3959,Z907,Z907⟩,Z1555,Z2388⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3551,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1048,(R Z4029 u124 124),Z1048,Z1048⟩,(R u65 Z1679 65),Z2548⟩,⟨⟨Z564,Z3739,Z564,Z564⟩,⟨Z1210,Z4124,Z1210,Z1210⟩,(R u6 Z1914 6),Z2771⟩,⟨⟨(R u71 Z723 71),Z3879,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1407,(R u44 Z2175 44),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3384,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z942,(R Z3975 u126 126),Z942,Z942⟩,Z1576,Z2416⟩,⟨⟨Z391,Z3593,Z391,Z391⟩,⟨(R u70 Z1086 70),Z4047,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u100 Z1773 100),(R Z2619 u59 59)⟩,⟨⟨Z609,Z3778,Z609,Z609⟩,⟨Z1275,(R Z4140 u114 114),Z1275,Z1275⟩,Z1952,Z2824⟩,⟨⟨Z760,Z3902,Z760,Z760⟩,(R Z1454 u61 61),(R u44 Z2242 44),Z3220⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3445,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z982,Z3995,Z982,Z982⟩,Z1613,(R u44 Z2436 44)⟩,⟨⟨Z484,Z3629,Z484,Z484⟩,⟨(R u7 Z1122 7),Z4067,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u100 Z1835 100),(R (R Z2672 u36 36) u56 56)⟩,⟨⟨(R u6 Z644 6),Z3810,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1353,(R Z4156 u126 126),Z1353,Z1353⟩,(R u71 Z1997 71),Z2847⟩,⟨⟨Z792,Z3922,Z792,Z792⟩,Z1491,Z2304,(R Z3262 u123 123)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3505,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1004,(R Z4011 u126 126),Z1004,Z1004⟩,Z1636,(R Z2484 u108 108)⟩,⟨⟨Z522,Z3682,Z522,Z522⟩,⟨Z1158,Z4085,Z1158,Z1158⟩,(R Z1874 u5 5),(R Z2726 u61 61)⟩,⟨⟨Z682,Z3854,Z682,Z682⟩,Z1382,Z2051,Z2897⟩,⟨⟨Z849,Z3938,Z849,Z849⟩,Z1534,Z2345,Z3300⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z3316 u124 124) u126 126),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z863,Z3944,Z863,Z863⟩,Z1540,Z2359⟩,⟨⟨(R u71 Z302 71),Z3515,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1027 u5 5),(R Z4016 u90 90),(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u1 Z1644 1),(R u57 Z2493 57)⟩,⟨⟨(R u44 Z531 44),Z3701,(R u44 Z531 44),(R u44 Z531 44)⟩,⟨(R Z1187 u56 56),Z4092,(R Z1187 u56 56),(R Z1187 u56 56)⟩,Z1884,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u7 Z695 7),Z3862,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1387,(R u57 Z2080 57),Z2902⟩⟩,⟨⟨⟨Z35,Z3352,Z35,Z35⟩,⟨Z921,Z3964,Z921,Z921⟩,Z1563,Z2398⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3568,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1057,Z4034,Z1057,Z1057⟩,(R (R Z1717 u36 36) u42 42),(R Z2565 u58 58)⟩,⟨⟨(R Z578 u108 108),Z3756,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨(R u57 Z1223 57),(R Z4129 u124 124),(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u6 Z1925 6),(R (R Z2800 u114 114) u126 126)⟩,⟨⟨(R u71 Z732 71),Z3884,(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R Z1427 u90 90) u124 124),Z2185,(R (R Z3074 u58 58) u59 59)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3410,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z950,Z3980,Z950,Z950⟩,Z1585,Z2422⟩,⟨⟨Z421,Z3608,Z421,Z421⟩,⟨(R u70 Z1097 70),(R Z4054 u90 90),(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u100 Z1780 100),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z618,Z3787,Z618,Z618⟩,⟨(R Z1292 u58 58),(R Z4145 u126 126),(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u7 Z1971 7),Z2835⟩,⟨⟨Z771,(R Z3907 u90 90),Z771,Z771⟩,(R (R Z1477 u89 89) u125 125),Z2280,(R (R Z3234 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3472,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z987,Z4000,Z987,Z987⟩,Z1623,(R u44 Z2448 44)⟩,⟨⟨Z501,Z3639,Z501,Z501⟩,⟨(R u7 Z1130 7),Z4072,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R (R u100 Z1847 100) u108 108),(R (R Z2695 u114 114) u124 124)⟩,⟨⟨(R u6 Z653 6),Z3820,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R (R Z1371 u89 89) u123 123),Z4161,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u71 Z2004 71),Z2857⟩,⟨⟨(R u1 Z804 1),Z3927,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1497,(R Z2324 u105 105),Z3268⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3320,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z895 u90 90) u114 114),(R Z3948 u90 90),(R (R Z895 u90 90) u114 114),(R (R Z895 u90 90) u114 114)⟩,Z1545,(R u106 Z2368 106)⟩,⟨⟨(R u71 Z310 71),Z3522,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1034,Z4022,Z1034,Z1034⟩,(R u1 Z1653 1),(R u57 Z2502 57)⟩,⟨⟨(R u44 Z540 44),Z3718,(R u44 Z540 44),(R u44 Z540 44)⟩,⟨Z1194,Z4096,Z1194,Z1194⟩,Z1892,Z2753⟩,⟨⟨(R u7 Z703 7),Z3868,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1391,(R u122 (R u106 Z2160 106) 122),Z2907⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3372,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z928,Z3968,Z928,Z928⟩,Z1567,Z2409⟩,⟨⟨(R u1 Z373 1),Z3575,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1067 6),Z4040,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1746,Z2595⟩,⟨⟨Z584,Z3760,Z584,Z584⟩,⟨(R u57 Z1231 57),(R Z4133 u114 114),(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u70 Z1940 70),Z2806⟩,⟨⟨Z745,Z3892,Z745,Z745⟩,Z1434,(R (R (R Z2219 u105 105) u108 108) u123 123),Z3178⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3417,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z972,(R Z3984 u90 90),Z972,Z972⟩,Z1590,Z2429⟩,⟨⟨(R u106 Z451 106),Z3613,(R u106 Z451 106),(R u106 Z451 106)⟩,⟨(R u70 Z1103 70),(R Z4058 u90 90),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1789,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R Z627 u69 69),Z3793,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1322,(R (R Z4149 u56 56) u114 114),Z1322,Z1322⟩,(R u7 Z1977 7),Z2839⟩,⟨⟨Z778,Z3911,Z778,Z778⟩,Z1481,Z2289,Z3246⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3488,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z995,Z4004,Z995,Z995⟩,Z1628,Z2469⟩,⟨⟨Z507,Z3645,Z507,Z507⟩,⟨(R u71 Z1146 71),Z4076,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1852,Z2707⟩,⟨⟨(R u70 Z667 70),Z3830,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1375,(R (R Z4165 u124 124) u126 126),Z1375,Z1375⟩,(R (R Z2034 u36 36) u56 56),Z2888⟩,⟨⟨Z814,(R Z3931 u56 56),Z814,Z814⟩,Z1505,Z2329,Z3276⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3327,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z900,Z3952,Z900,Z900⟩,Z1550,Z2384⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3547,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1041,Z4026,Z1041,Z1041⟩,Z1661,Z2511⟩,⟨⟨Z556,Z3733,Z556,Z556⟩,⟨Z1202,(R Z4100 u126 126),Z1202,Z1202⟩,Z1905,Z2761⟩,⟨⟨(R u71 Z717 71),Z3876,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1395,(R (R u106 (R Z2165 u105 105) 106) u108 108),Z2911⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3378,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z935,(R Z3972 u56 56),Z935,Z935⟩,Z1572,Z2413⟩,⟨⟨(R u1 Z383 1),Z3585,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1074 6),(R Z4044 u56 56),(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1768 u36 36),(R Z2615 u59 59)⟩,⟨⟨(R Z601 u5 5),Z3774,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1270,(R Z4137 u124 124),Z1270,Z1270⟩,(R u70 Z1947 70),Z2820⟩,⟨⟨Z752,Z3899,Z752,Z752⟩,(R Z1451 u61 61),(R u44 Z2229 44),(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3427,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z977,Z3988,Z977,Z977⟩,Z1609,Z2433⟩,⟨⟨Z474,Z3617,Z474,Z474⟩,⟨(R u7 Z1116 7),(R Z4062 u90 90),(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u100 Z1829 100),Z2656⟩,⟨⟨(R u6 Z638 6),Z3805,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1345 u59 59),Z4153,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u71 Z1991 71),Z2844⟩,⟨⟨Z787,Z3919,Z787,Z787⟩,Z1487,(R Z2300 u61 61),(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3498,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1001,(R Z4008 u56 56),Z1001,Z1001⟩,Z1633,Z2476⟩,⟨⟨Z516,Z3668,Z516,Z516⟩,⟨(R u71 Z1153 71),Z4082,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1864,(R Z2722 u61 61)⟩,⟨⟨(R u70 Z674 70),Z3839,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1379,Z2045,Z2892⟩,⟨⟨(R (R Z840 u89 89) u113 113),(R Z3935 u126 126),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R (R Z1530 u90 90) u126 126),Z2337,(R Z3288 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3335,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z911,Z3960,Z911,Z911⟩,Z1558,Z2390⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3560,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1051 u69 69),(R Z4030 u126 126),(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R (R Z1687 u105 105) u113 113),Z2554⟩,⟨⟨Z567,Z3742,Z567,Z567⟩,⟨Z1212,(R Z4125 u114 114),Z1212,Z1212⟩,(R u6 Z1915 6),(R Z2776 u56 56)⟩,⟨⟨(R u71 Z726 71),Z3880,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1409,(R u44 Z2177 44),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3385,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z945,(R Z3976 u126 126),Z945,Z945⟩,Z1578,Z2418⟩,⟨⟨(R u65 Z396 65),Z3596,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1089 70),(R Z4048 u90 90),(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u100 Z1774 100),(R Z2620 u59 59)⟩,⟨⟨Z610,Z3780,Z610,Z610⟩,⟨Z1277,Z4141,Z1277,Z1277⟩,Z1958,(R Z2829 u56 56)⟩,⟨⟨Z761,Z3903,Z761,Z761⟩,Z1457,(R u44 (R (R Z2245 u36 36) u42 42) 44),Z3221⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3446,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z983,Z3996,Z983,Z983⟩,Z1619,Z2439⟩,⟨⟨Z490,Z3631,Z490,Z490⟩,⟨(R u7 Z1124 7),Z4068,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u100 Z1837 100),(R u100 Z2679 100)⟩,⟨⟨(R u6 Z647 6),Z3811,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1354,Z4157,Z1354,Z1354⟩,(R u71 Z1999 71),Z2849⟩,⟨⟨(R u1 Z795 1),Z3923,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1492,Z2306,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3506,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1013,(R Z4012 u126 126),Z1013,Z1013⟩,Z1637,Z2485⟩,⟨⟨Z525,Z3686,Z525,Z525⟩,⟨Z1163,(R Z4086 u56 56),Z1163,Z1163⟩,(R Z1875 u5 5),Z2729⟩,⟨⟨Z686,Z3858,Z686,Z686⟩,Z1383,(R u100 Z2054 100),Z2898⟩,⟨⟨Z854,Z3939,Z854,Z854⟩,Z1535,(R Z2351 u42 42),Z3310⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3317,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z866,Z3945,Z866,Z866⟩,Z1541,(R u106 Z2360 106)⟩,⟨⟨(R u71 Z303 71),Z3517,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1028 u5 5),Z4017,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u1 Z1647 1),(R u57 Z2496 57)⟩,⟨⟨(R u44 Z534 44),Z3703,(R u44 Z534 44),(R u44 Z534 44)⟩,⟨Z1190,Z4093,Z1190,Z1190⟩,Z1886,(R Z2750 u125 125)⟩,⟨⟨(R u7 Z697 7),Z3863,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1388,(R u57 Z2081 57),Z2903⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3353,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z924,(R Z3965 u114 114),Z924,Z924⟩,Z1564,Z2399⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3570,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1060 6),Z4035,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R (R Z1719 u36 36) u42 42),(R Z2566 u58 58)⟩,⟨⟨(R Z579 u108 108),Z3757,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨(R u57 Z1225 57),(R Z4130 u126 126),(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1926,(R (R Z2801 u114 114) u126 126)⟩,⟨⟨Z735,Z3885,Z735,Z735⟩,Z1428,(R Z2196 u59 59),Z3172⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3412,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z951,Z3981,Z951,Z951⟩,Z1586,Z2424⟩,⟨⟨Z424,Z3609,Z424,Z424⟩,⟨(R u70 Z1099 70),(R Z4055 u90 90),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1783,(R Z2643 u113 113)⟩,⟨⟨Z619,Z3789,Z619,Z619⟩,⟨(R Z1293 u58 58),Z4146,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u7 Z1973 7),Z2836⟩,⟨⟨Z772,(R Z3908 u90 90),Z772,Z772⟩,(R Z1478 u125 125),Z2281,(R Z3236 u59 59)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3477,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z991,(R Z4001 u114 114),Z991,Z991⟩,Z1625,Z2459⟩,⟨⟨Z503,Z3641,Z503,Z503⟩,⟨(R u71 Z1139 71),(R Z4073 u56 56),(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R (R u100 Z1849 100) u108 108),Z2700⟩,⟨⟨Z656,Z3823,Z656,Z656⟩,⟨(R (R Z1372 u89 89) u123 123),(R (R Z4162 u56 56) u124 124),(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,Z2005,Z2858⟩,⟨⟨(R u1 Z806 1),Z3928,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1499,(R (R Z2325 u105 105) u125 125),Z3270⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3321,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R (R Z896 u90 90) u114 114),Z3949,(R (R Z896 u90 90) u114 114),(R (R Z896 u90 90) u114 114)⟩,Z1546,(R Z2379 u126 126)⟩,⟨⟨(R u71 Z311 71),Z3524,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1035,Z4023,Z1035,Z1035⟩,(R u1 Z1655 1),(R u57 Z2503 57)⟩,⟨⟨(R u44 Z542 44),Z3719,(R u44 Z542 44),(R u44 Z542 44)⟩,⟨Z1196,Z4097,Z1196,Z1196⟩,Z1895,Z2758⟩,⟨⟨(R u7 Z704 7),Z3873,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1392,(R u106 Z2161 106),Z2908⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3373,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z929,Z3969,Z929,Z929⟩,Z1569,Z2410⟩,⟨⟨(R u1 Z376 1),Z3577,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1069 6),(R Z4041 u114 114),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1758,Z2600⟩,⟨⟨Z590,Z3762,Z590,Z590⟩,⟨(R u57 Z1232 57),Z4134,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u70 Z1941 70),Z2817⟩,⟨⟨Z746,Z3895,Z746,Z746⟩,Z1439,(R (R (R Z2220 u105 105) u108 108) u123 123),(R (R Z3179 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3422,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z973,Z3985,Z973,Z973⟩,Z1593,Z2430⟩,⟨⟨(R u106 Z454 106),Z3614,(R u106 Z454 106),(R u106 Z454 106)⟩,⟨Z1105,(R (R Z4059 u56 56) u90 90),Z1105,Z1105⟩,Z1798,Z2647⟩,⟨⟨(R Z628 u69 69),Z3794,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1333,(R (R Z4150 u114 114) u124 124),Z1333,Z1333⟩,(R u7 Z1978 7),Z2840⟩,⟨⟨Z781,Z3912,Z781,Z781⟩,Z1482,Z2294,Z3247⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3489,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z998,Z4005,Z998,Z998⟩,Z1629,Z2470⟩,⟨⟨Z510,Z3651,Z510,Z510⟩,⟨(R u71 Z1148 71),Z4077,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1857,Z2713⟩,⟨⟨(R u70 Z668 70),Z3833,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1376,(R Z4166 u124 124),Z1376,Z1376⟩,(R u100 Z2038 100),Z2889⟩,⟨⟨(R u65 Z821 65),(R Z3932 u56 56),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1509,Z2331,Z3277⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3328,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z902,Z3953,Z902,Z902⟩,Z1552,Z2385⟩,⟨⟨Z315,Z3548,Z315,Z315⟩,⟨Z1043,Z4027,Z1043,Z1043⟩,(R u65 Z1670 65),Z2542⟩,⟨⟨Z558,Z3735,Z558,Z558⟩,⟨Z1204,Z4101,Z1204,Z1204⟩,(R u6 Z1909 6),Z2762⟩,⟨⟨(R u71 Z720 71),Z3877,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1400,Z2170,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3380,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z937,(R Z3973 u124 124),Z937,Z937⟩,Z1573,Z2414⟩,⟨⟨(R u1 Z385 1),Z3589,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1076 6),(R Z4045 u124 124),(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R Z1769 u36 36),(R Z2616 u59 59)⟩,⟨⟨(R Z602 u5 5),Z3775,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1271,(R Z4138 u126 126),Z1271,Z1271⟩,(R u70 Z1950 70),Z2821⟩,⟨⟨Z755,Z3900,Z755,Z755⟩,(R Z1452 u61 61),(R u44 Z2230 44),(R Z3184 u58 58)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3441,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z979,Z3989,Z979,Z979⟩,Z1610,Z2434⟩,⟨⟨Z477,Z3619,Z477,Z477⟩,⟨(R u7 Z1118 7),Z4063,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u100 Z1831 100),Z2662⟩,⟨⟨(R u6 Z641 6),Z3806,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1346 u59 59),(R Z4154 u56 56),(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u71 Z1993 71),Z2845⟩,⟨⟨Z789,Z3920,Z789,Z789⟩,Z1488,(R Z2301 u61 61),(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3500,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z1002,(R Z4009 u124 124),Z1002,Z1002⟩,Z1634,(R Z2482 u108 108)⟩,⟨⟨Z519,Z3670,Z519,Z519⟩,⟨(R u71 Z1155 71),(R Z4083 u114 114),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1866,(R Z2724 u61 61)⟩,⟨⟨(R u70 Z676 70),Z3840,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1380,(R u100 Z2048 100),Z2893⟩,⟨⟨Z845,(R Z3936 u126 126),Z845,Z845⟩,(R (R Z1532 u90 90) u126 126),Z2339,Z3298⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3339,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z913,Z3961,Z913,Z913⟩,Z1560,Z2392⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3563,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1053 u69 69),Z4031,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1693,Z2560⟩,⟨⟨(R Z575 u108 108),Z3743,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨Z1213,Z4126,Z1213,Z1213⟩,(R u6 Z1921 6),(R Z2777 u56 56)⟩,⟨⟨(R u71 Z727 71),Z3881,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1418,(R u44 Z2179 44),(R u44 Z3069 44)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3386,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z947,Z3977,Z947,Z947⟩,Z1579,Z2419⟩,⟨⟨(R u65 Z399 65),Z3598,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1091 70),(R Z4049 u90 90),(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u100 Z1775 100),Z2627⟩,⟨⟨Z612,Z3783,Z612,Z612⟩,⟨Z1280,Z4142,Z1280,Z1280⟩,(R u7 Z1962 7),(R Z2830 u56 56)⟩,⟨⟨Z766,Z3904,Z766,Z766⟩,Z1462,(R u44 (R (R Z2247 u36 36) u42 42) 44),Z3231⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3458,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z984,Z3997,Z984,Z984⟩,Z1620,(R u44 Z2440 44)⟩,⟨⟨Z493,Z3632,Z493,Z493⟩,⟨(R u7 Z1126 7),Z4069,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u100 Z1838 100),Z2680⟩,⟨⟨(R u6 Z648 6),Z3816,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1356,(R Z4158 u56 56),Z1356,Z1356⟩,(R u71 Z2000 71),Z2850⟩,⟨⟨(R u1 Z798 1),Z3924,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1493,Z2311,Z3264⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3508,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1019,Z4013,Z1019,Z1019⟩,Z1638,(R Z2486 u108 108)⟩,⟨⟨Z526,Z3689,Z526,Z526⟩,⟨Z1168,(R Z4087 u124 124),Z1168,Z1168⟩,Z1880,Z2736⟩,⟨⟨(R u7 Z688 7),Z3859,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1384,Z2061,Z2899⟩,⟨⟨Z856,Z3940,Z856,Z856⟩,Z1536,(R Z2355 u42 42),(R (R Z3311 u124 124) u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2314786 ok2314786)
