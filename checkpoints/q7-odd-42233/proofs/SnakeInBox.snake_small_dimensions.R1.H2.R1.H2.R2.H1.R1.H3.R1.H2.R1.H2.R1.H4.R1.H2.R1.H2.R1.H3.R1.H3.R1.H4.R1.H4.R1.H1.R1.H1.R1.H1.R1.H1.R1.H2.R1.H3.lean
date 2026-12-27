import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s1817814 : Store4 := (node (node (node (node (node (lf 286739) (lf 499771) (lf 139103053766861) (lf 8523800679)) (node (lf 837756402579759250) (lf 125358554259650) (lf 9445746397716005191888) (lf 3260685)) (node (lf 8338730055520019054755) (lf 13893198023) (lf 131957033582820) (lf 3318163)) (node (lf 4228243495) (lf 122609976631447) (lf 69826438324303) (lf 1867876))) (node (node (lf 1695903) (lf 103916332482716) (lf 53332690001999) (lf 141304224653501)) (node (lf 10805813397) (lf 1663051) (lf 15369789635) (lf 3260715)) (node (lf 127005338427555) (lf 123159329751244) (lf 1071986469458493610) (lf 3359083)) (node (lf 7583703085) (lf 15101272277) (lf 140203773485263) (lf 123159664394326))) (node (node (lf 1220629) (lf 140200551866527) (lf 123710025162959) (lf 141304358887647)) (node (lf 10805829787) (lf 5436448843) (lf 130307497681093) (lf 3440961)) (node (lf 102816082649251) (lf 14295916739) (lf 132507057873125) (lf 3449251)) (node (lf 1387141673934684180) (lf 121510733373595) (lf 141303419363561) (lf 128657893703776))) (node (node (lf 1269787) (lf 13624729795) (lf 9371954918370892693662) (lf 1157564759124345056)) (node (lf 6509830173) (lf 8707854109071898132676) (lf 128108608413863) (lf 3375445)) (node (lf 11611234469) (lf 119311307530437) (lf 9298240007368016167116) (lf 3539327)) (node (lf 34638710399019) (lf 68725718605853) (lf 974931) (lf 138554572243056)))) (node (node (node (lf 1597603) (lf 8389107771) (lf 123709890928797) (lf 2105577)) (node (lf 1286173) (lf 56630687883331) (lf 9445746397715736690848) (lf 3211535)) (node (lf 6778298403) (lf 16040714439) (lf 13355938164705535475786) (lf 3473761)) (node (lf 12819243183) (lf 999917878962176150) (lf 132507192090855) (lf 2064508))) (node (node (lf 1812111379) (lf 1564735) (lf 69825498701855) (lf 140754468831420)) (node (lf 14832345237) (lf 12175256455500821782594) (lf 15504007331) (lf 3424565)) (node (lf 3288653861) (lf 1728595) (lf 62129722712165) (lf 3309933)) (node (lf 11879694508) (lf 51133398278171) (lf 9372026984762366017742) (lf 131955757547606))) (node (node (lf 696341) (lf 175926021685296) (lf 140202833862815) (lf 140754602934462)) (node (lf 10671579287) (lf 6241755205) (lf 1062977070778040516) (lf 3547567)) (node (lf 837765199746654370) (lf 14430134419) (lf 139104127639781) (lf 3391869)) (node (lf 11363716799950563344404) (lf 120410684874907) (lf 141303419314385) (lf 126459138850916))) (node (node (lf 50031738707987) (lf 15235375299) (lf 53332689952801) (lf 3219847)) (node (lf 2885984291) (lf 6376005711) (lf 1044962122311188646) (lf 3490133)) (node (lf 12685025453) (lf 121510330671253) (lf 9298226494919463764140) (lf 119859250413626)) (node (lf 105016045559963) (lf 68725987057741) (lf 679987) (lf 105016045559963)))) (node (node (node (lf 1679517) (lf 499741) (lf 139103053717661) (lf 2072701)) (node (lf 6241394717) (lf 118211393151171) (lf 7181475939) (lf 3424537)) (node (lf 125905692565667) (lf 62128917192783) (lf 130307900334283) (lf 3375461)) (node (lf 16040452267) (lf 1777753) (lf 140203907735783) (lf 123159530176596))) (node (node (lf 10403094675) (lf 8523341871) (lf 69825364451359) (lf 2089087)) (node (lf 2214846491) (lf 129207314784459) (lf 1876069) (lf 3359035)) (node (lf 58827831861283) (lf 5704933395) (lf 68727060930661) (lf 3441009)) (node (lf 483379) (lf 12765570287955625000986) (lf 9372026984762097385646) (lf 125358956118106))) (node (node (lf 14228357269) (lf 4765294659) (lf 140202699612367) (lf 141304359002353)) (node (lf 14966579351) (lf 14832738507) (lf 1062977070777794724) (lf 3342663)) (node (lf 1417261) (lf 1744981) (lf 139104127639725) (lf 3506557)) (node (lf 1564839) (lf 990912328639266970) (lf 9445818464107209818288) (lf 139653278580836))) (node (node (lf 120407194837147) (lf 55531042086981) (lf 12986944728738332016672) (lf 3449251)) (node (lf 11208532131) (lf 7449731147) (lf 62129454243941) (lf 3424599)) (node (lf 15906349229) (lf 990909030104334484) (lf 69826572574827) (lf 128655343566906)) (node (lf 105015911211163) (lf 105180088500219139439820828) (lf 1728691) (lf 105015911211163)))) (node (node (node (lf 647199) (lf 8389107757) (lf 9298167940976408625308) (lf 1711436585126035516)) (node (lf 10805813403) (lf 117661570228418) (lf 6913024035) (lf 3277083)) (node (lf 1368103) (lf 123709085573325) (lf 131407411962027) (lf 3359079)) (node (lf 8781505959783715651750) (lf 6510288981) (lf 140203907735727) (lf 131955623329876))) (node (node (lf 14161207443) (lf 12819325103) (lf 123710025195735) (lf 1720444884563509310)) (node (lf 4228112411) (lf 129207314768067) (lf 107598678058756990325784612) (lf 3522875)) (node (lf 129204361732267) (lf 6107586627) (lf 68727060930605) (lf 3359091)) (node (lf 1466531) (lf 122610379350219) (lf 13577312605488510992432) (lf 138553095848026))) (node (node (lf 14429642899) (lf 13356277955) (lf 9371954918371161194702) (lf 17249050865)) (node (lf 6509830175) (lf 15906513101) (lf 131407277777123) (lf 3342667)) (node (lf 7315267629) (lf 102762974726248130400632852) (lf 139104396091597) (lf 3408255)) (node (lf 12013854871) (lf 68725987057755) (lf 958563) (lf 139653412798566))) (node (node (lf 102815008776339) (lf 125908377182403) (lf 123710025179345) (lf 3383707)) (node (lf 12013854883) (lf 14027448523) (lf 132506789404901) (lf 3440987)) (node (lf 4228259887) (lf 103367511432038939215151126) (lf 62129856897071) (lf 1736788)) (node (lf 855787295844155546) (lf 123709890977949) (lf 1024117) (lf 855787295844155546))))) (node (node (node (node (lf 141841429446674) (lf 8389107771) (lf 139103053766813) (lf 8523800663)) (node (lf 981871590655615122) (lf 1026937276964839618) (lf 8302034753247350751392) (lf 3293453)) (node (lf 1351717) (lf 14966972619) (lf 1925227) (lf 3342687)) (node (lf 7449600047) (lf 118211661586583) (lf 69826438324271) (lf 1884262))) (node (node (lf 1695919) (lf 138551150198956) (lf 69825498701911) (lf 141304224522429)) (node (lf 12684894365) (lf 58829979623499) (lf 15369789603) (lf 3309867)) (node (lf 15503515811) (lf 131955422773452) (lf 1062978719843958954) (lf 3391851)) (node (lf 7583703085) (lf 123159866687700) (lf 140203773485231) (lf 125358687682646))) (node (node (lf 172051) (lf 17114325167) (lf 140202833862871) (lf 141304358887615)) (node (lf 10805829783) (lf 5167996997) (lf 130307766132933) (lf 3473729)) (node (lf 129204361715875) (lf 14295916691) (lf 139104396091627) (lf 3187075)) (node (lf 1387172460931465252) (lf 122610245066955) (lf 132507192074449) (lf 131956428636256))) (node (node (lf 50029725442067) (lf 14161600707) (lf 9371950412022486253726) (lf 3162371)) (node (lf 794657) (lf 1695823) (lf 131407143297191) (lf 3391829)) (node (lf 12684992683) (lf 121510330785989) (lf 9298240007368016167084) (lf 1523770)) (node (lf 11584834534455804051498) (lf 53332555767885) (lf 974899) (lf 139654083887216)))) (node (node (node (lf 13020446866) (lf 68723570860077) (lf 139103322218701) (lf 2105561)) (node (lf 2214830107) (lf 56630687948871) (lf 9445746396616225063072) (lf 3244303)) (node (lf 368677) (lf 16040845519) (lf 13355938164705535475754) (lf 3490145)) (node (lf 16040468655) (lf 972895731106496662) (lf 140203907735787) (lf 2080894))) (node (node (lf 1812127763) (lf 4228341807) (lf 69825364451415) (lf 140754468700348)) (node (lf 14832607389) (lf 12175328513094859710530) (lf 15772442819) (lf 3473717)) (node (lf 7046832165) (lf 5839167571) (lf 68727060930667) (lf 3285391)) (node (lf 16107577518) (lf 52232909905947) (lf 9372026984762366017710) (lf 138552827412566))) (node (node (lf 5704491029) (lf 175926021685280) (lf 122610245099727) (lf 1153061708313116862)) (node (lf 12819095707) (lf 7315628109) (lf 1062977070778040484) (lf 3178821)) (node (lf 1053937981860438178) (lf 14698569923) (lf 130307900350669) (lf 3416479)) (node (lf 1387172460931350548) (lf 999920078253867210) (lf 9445818464107210014928) (lf 128658162139236))) (node (node (lf 10404224882845128286226) (lf 8338874188302428700867) (lf 12986944728738600517712) (lf 3227907)) (node (lf 2886000675) (lf 7449747535) (lf 1071984270166769830) (lf 3539285)) (node (lf 15906250925) (lf 990910679573217476) (lf 9298240007367613317292) (lf 123157785346106)) (node (lf 103916399648923) (lf 68725987057693) (lf 13651122103079349665842) (lf 103916399648923)))) (node (node (node (lf 1679533) (lf 1024061) (lf 8265136760400524181660) (lf 1711436585663037532)) (node (lf 4093878293) (lf 127007486173379) (lf 6778806307) (lf 3162395)) (node (lf 11544076450) (lf 62128917192781) (lf 130307900334251) (lf 3391845)) (node (lf 12819226791) (lf 53332287348821) (lf 132507192058063) (lf 125358553464916))) (node (node (lf 12013707411) (lf 8523341855) (lf 69825364418639) (lf 69826438225983)) (node (lf 2214846487) (lf 120410416439491) (lf 107598678076773038304280644) (lf 3391803)) (node (lf 10994520702001000833058) (lf 6107619411) (lf 62129722662989) (lf 3457393)) (node (lf 417827) (lf 12765570287955624935450) (lf 1974385) (lf 126458467762266))) (node (node (lf 1237015) (lf 5033730115) (lf 140202699612319) (lf 141304359002337)) (node (lf 14966841503) (lf 15906480331) (lf 1892455) (lf 3162443)) (node (lf 3288703019) (lf 51132995624981) (lf 139104396091621) (lf 3539325)) (node (lf 1564823) (lf 999919527894007962) (lf 9445818464106941382832) (lf 128658296356966))) (node (node (lf 102814874558611) (lf 1459221259950268482) (lf 12986944727638820388896) (lf 3482023)) (node (lf 11476967587) (lf 6375989319) (lf 7047274597) (lf 3473751)) (node (lf 8707709976289488486564) (lf 990910679573102740) (lf 62129856929839) (lf 131953878499386)) (node (lf 102816351084699) (lf 123709890978005) (lf 15168323762) (lf 102816351084699)))) (node (node (node (lf 647215) (lf 8389107741) (lf 1826911) (lf 14020088509751603462204)) (node (lf 10537361557) (lf 126457663250626) (lf 7181459523) (lf 3408159)) (node (lf 6912532515) (lf 132505178595533) (lf 129207851638955) (lf 3408231)) (node (lf 401455) (lf 123709622509781) (lf 140203773485287) (lf 138552693194836))) (node (node (lf 12013756563) (lf 12819325087) (lf 123710025195727) (lf 1720444884026638398)) (node (lf 6375596059) (lf 981897982156300482) (lf 107598678076771388835266596) (lf 3350935)) (node (lf 102815948431523) (lf 6107586579) (lf 68726792429645) (lf 3391859)) (node (lf 1466515) (lf 122610379350171) (lf 13577312605488242360368) (lf 139652607492186))) (node (node (lf 14429708439) (lf 13624713411) (lf 8265145767599913156766) (lf 17249050849)) (node (lf 6509830175) (lf 14832738501) (lf 128108608643239) (lf 3178833)) (node (lf 4094009381) (lf 102762974708232082422267924) (lf 139104396091565) (lf 3441023)) (node (lf 12819161239) (lf 53332555816989) (lf 958547) (lf 131957099724906))) (node (node (lf 120407194820755) (lf 125908377247941) (lf 141302345490649) (lf 3178765)) (node (lf 15235080355) (lf 14027448519) (lf 15638257893) (lf 3490139)) (node (lf 7449485359) (lf 122610110881991) (lf 69826572574767) (lf 1753174)) (node (lf 846779546229620890) (lf 121510733455565) (lf 7852564565) (lf 846779546229620890))))) (node (node (node (node (lf 1335443) (lf 4094124077) (lf 123709890928845) (lf 7986798679)) (node (lf 981886983818403986) (lf 125358554316997) (lf 9445746397716005191840) (lf 3326221)) (node (lf 303139) (lf 16040714443) (lf 59930565173291) (lf 3408225)) (node (lf 11879702699) (lf 122609976533143) (lf 69826438291535) (lf 1917034))) (node (node (lf 13825851550) (lf 138551150198940) (lf 53332690001951) (lf 139104127525053)) (node (lf 14832378013) (lf 58829979639883) (lf 15772475619) (lf 3375413)) (node (lf 15503581351) (lf 131956429430990) (lf 1071985919098699946) (lf 3441003)) (node (lf 925745) (lf 1794139) (lf 140203773452495) (lf 126458199326806))) (node (node (lf 5704425491) (lf 17114325151) (lf 123710025162911) (lf 140754603065566)) (node (lf 12819112095) (lf 5436448837) (lf 130307766132901) (lf 3506497)) (node (lf 129205167055019) (lf 14698602707) (lf 132507057873101) (lf 3219847)) (node (lf 1387172460931465236) (lf 122610245066907) (lf 141303419347177) (lf 138553498501216))) (node (node (lf 50031738724379) (lf 15235342531) (lf 1843297) (lf 3187075)) (node (lf 10805821596) (lf 5436465227) (lf 1071984270166999238) (lf 3424597)) (node (lf 15906218155) (lf 117112149942421) (lf 8855504637150434525356) (lf 116560715481146)) (node (lf 11584834534455804051482) (lf 68725987057749) (lf 811091) (lf 139654889193596)))) (node (node (node (lf 147339658756124) (lf 68723570860061) (lf 139103322218653) (lf 1908953)) (node (lf 1946378261) (lf 1468220762757849154) (lf 1859683) (lf 3260687)) (node (lf 827429) (lf 8781650092566125297862) (lf 109411845445267746617638954) (lf 3514795)) (node (lf 11745452199) (lf 999917878962077846) (lf 132507192090831) (lf 117661971955796))) (node (node (lf 3422773267) (lf 4228341791) (lf 52232909938719) (lf 139104060407996)) (node (lf 8117414157133615939732) (lf 120410416455883) (lf 15772442787) (lf 3506485)) (node (lf 1400875) (lf 6107603027) (lf 62129722712109) (lf 3375473)) (node (lf 16107577516) (lf 52232909840411) (lf 8855513644349823500462) (lf 139652339056726))) (node (node (lf 117108525670547) (lf 175926021586976) (lf 140202699612375) (lf 140203706269886)) (node (lf 14966579355) (lf 14027432139) (lf 1044961022799544484) (lf 3342661)) (node (lf 1053944578930204834) (lf 14698569875) (lf 130307900350637) (lf 3441021)) (node (lf 1466535) (lf 999920078253867162) (lf 9445818464107210014896) (lf 131956697071716))) (node (node (lf 10404368998033204142098) (lf 1613893) (lf 12986944728738600517664) (lf 3326211)) (node (lf 3422871587) (lf 5302214727) (lf 1071983720075411622) (lf 3359063)) (node (lf 12684992677) (lf 990910679573217428) (lf 1957999) (lf 125356808634426)) (node (lf 103916399583387) (lf 68725718556749) (lf 1859795) (lf 103916399583387)))) (node (node (node (lf 13691617436) (lf 8389107757) (lf 9298167940976811278492) (lf 1711436585663037500)) (node (lf 6241361941) (lf 127008023044291) (lf 7181492323) (lf 3195163)) (node (lf 15302172834) (lf 1513262256791076940) (lf 130307900137643) (lf 3424613)) (node (lf 16040452263) (lf 5973401685) (lf 132507192058031) (lf 126458065109076))) (node (node (lf 10403111059) (lf 69823216705583) (lf 69825364418591) (lf 1720444884563640414)) (node (lf 4228128799) (lf 129206509461699) (lf 107598678076773038304280612) (lf 3440955)) (node (lf 10994736874783114616866) (lf 5839151171) (lf 62129722662957) (lf 3482023)) (node (lf 417811) (lf 12765570287405265141786) (lf 62129856946257) (lf 128657491050586))) (node (node (lf 5838659603) (lf 6644342851) (lf 140202699579599) (lf 17249067249)) (node (lf 1318945) (lf 14027432133) (lf 108203214782563847118798918) (lf 3195211)) (node (lf 3020251173) (lf 102762974726248130400632900) (lf 132507057823949) (lf 3359103)) (node (lf 1368215) (lf 1810525) (lf 9445818463007429755056) (lf 131956831289446))) (node (node (lf 120407060603027) (lf 117111747289283) (lf 123710025212121) (lf 3514795)) (node (lf 12013838499) (lf 7449731143) (lf 7584161895) (lf 3359067)) (node (lf 1433647) (lf 1761367) (lf 69826572574823) (lf 138550948364346)) (node (lf 855787295844221098) (lf 123709890977997) (lf 8389566565) (lf 855787295844221098)))) (node (node (node (lf 148439304618014) (lf 139100906021037) (lf 53332690034775) (lf 14020088509751603462204)) (node (lf 12684861595) (lf 126458200121538) (lf 15504023779) (lf 3195179)) (node (lf 56628003266595) (lf 132506252353743) (lf 1071986469458690250) (lf 3424615)) (node (lf 7583703087) (lf 14564384981) (lf 131407411994831) (lf 139652204838996))) (node (node (lf 14161240211) (lf 17114325179) (lf 140202833862875) (lf 14093884494345342271550)) (node (lf 6375858207) (lf 1053955576194228418) (lf 107598678076773038304034852) (lf 3375425)) (node (lf 129204227498147) (lf 14430150867) (lf 68726792429613) (lf 3424627)) (node (lf 12550824099) (lf 121510733439179) (lf 13577312604388730732592) (lf 125359358771296))) (node (node (lf 117658348609682) (lf 14161584323) (lf 9371954918371161194654) (lf 141304224686305)) (node (lf 270365) (lf 15906480325) (lf 131407277777095) (lf 3211601)) (node (lf 7315365933) (lf 102762974726246480931749908) (lf 139104127590605) (lf 3473791)) (node (lf 104465551376534) (lf 68725718605909) (lf 958515) (lf 138554169589866))) (node (node (lf 120409073901723) (lf 116561924366530) (lf 141302345490641) (lf 3195149)) (node (lf 12013887651) (lf 14966989007) (lf 16175145191) (lf 3277149)) (node (lf 3154468903) (lf 122610110881943) (lf 69826438324327) (lf 1785946)) (node (lf 855786745484361882) (lf 139103053766869) (lf 958565) (lf 855786745484361882))))) (node (node (node (node (lf 1597587) (lf 4094124061) (lf 139103322218709) (lf 17248887001)) (node (lf 981886983952621714) (lf 1630279) (lf 9445746397716005126304) (lf 3162383)) (node (lf 3020202019) (lf 14966972615) (lf 61030076801067) (lf 3440993)) (node (lf 11879702695) (lf 999917878962176198) (lf 69826438291503) (lf 1966192))) (node (node (lf 1543675923) (lf 138551150084252) (lf 69825498701903) (lf 140754468831452)) (node (lf 12684861589) (lf 58829979607107) (lf 15504007363) (lf 3391797)) (node (lf 126455515504802) (lf 131956429430988) (lf 1941613) (lf 3457387)) (node (lf 132503030849709) (lf 52233044189211) (lf 140203773452463) (lf 128657222615126))) (node (node (lf 237589) (lf 1144019321196232862) (lf 140202833862863) (lf 140754603065534)) (node (lf 14966595743) (lf 6241787981) (lf 128108474179749) (lf 3522881)) (node (lf 129205167022243) (lf 14430134467) (lf 132507057873069) (lf 3375485)) (node (lf 1387172460260261908) (lf 122610245001371) (lf 132507057856721) (lf 139653010145376))) (node (node (lf 50031738740763) (lf 14161633475) (lf 53332690051153) (lf 3195139)) (node (lf 15033704606) (lf 5436465223) (lf 1071984270166999206) (lf 3473749)) (node (lf 11879686309) (lf 121510599237829) (lf 9298240007368015970476) (lf 117660227125306)) (node (lf 11584825526706189451290) (lf 53332555767837) (lf 811059) (lf 11584825526706189451290)))) (node (node (node (lf 1417373) (lf 499757) (lf 139103053717709) (lf 17181769944)) (node (lf 6241361947) (lf 1468229558850871362) (lf 6913040483) (lf 3326223)) (node (lf 6778363941) (lf 1712209) (lf 131407546245323) (lf 3539297)) (node (lf 12819226795) (lf 999917328870719638) (lf 132507192090799) (lf 119860995244116))) (node (node (lf 10134659219) (lf 8523341883) (lf 69825364451407) (lf 1153060608667254972)) (node (lf 1302559) (lf 120410282221763) (lf 8634112179769926238370) (lf 3522869)) (node (lf 58827831877675) (lf 5704933443) (lf 68726792478821) (lf 3408241)) (node (lf 1466419) (lf 12765570287955625001034) (lf 9372026984762365821102) (lf 123159932829786))) (node (node (lf 10470203538) (lf 175925887369248) (lf 122610245099679) (lf 17249067261)) (node (lf 12819095703) (lf 13758980293) (lf 1062975421309026468) (lf 3162439)) (node (lf 1053944579064422562) (lf 8043744303020015894674) (lf 139104127639757) (lf 3473789)) (node (lf 1466519) (lf 999920078253801626) (lf 8892402629997261095088) (lf 138553766936676))) (node (node (lf 102815008792731) (lf 55531042021443) (lf 12986944728738600452128) (lf 3350935)) (node (lf 6644129827) (lf 6375989323) (lf 1908841) (lf 3408215)) (node (lf 15906218149) (lf 972894631594852500) (lf 62129856929895) (lf 126456320278586)) (node (lf 105015911276699) (lf 68725718556701) (lf 1859763) (lf 105015911276699)))) (node (node (node (lf 385055) (lf 8389107741) (lf 9298154428528259072156) (lf 1711436585662906428)) (node (lf 6241624093) (lf 127008023109831) (lf 6913024067) (lf 3244315)) (node (lf 15302230181) (lf 1513271052884099148) (lf 131407411962059) (lf 3457381)) (node (lf 16040583343) (lf 6510288983) (lf 140203907735759) (lf 128657088397396))) (node (node (lf 12013723795) (lf 69823216705567) (lf 105784551419033653416149022) (lf 1720444884563640382)) (node (lf 6375612447) (lf 129207314800843) (lf 107598382910851810972958756) (lf 3506491)) (node (lf 102816082665643) (lf 5839151123) (lf 68727060930637) (lf 3539313)) (node (lf 1532083) (lf 122610379350227) (lf 13577312605488510992464) (lf 131956025983066))) (node (node (lf 5838725143) (lf 6644359235) (lf 140202699579551) (lf 17249067233)) (node (lf 270367) (lf 14832771277) (lf 108203214782563847118798886) (lf 3244363)) (node (lf 7315234859) (lf 102762089264516544363790356) (lf 132507057823917) (lf 3383707)) (node (lf 12819259543) (lf 53332555817045) (lf 974965) (lf 138553901154406))) (node (node (lf 120409073885339) (lf 125907840311491) (lf 141302345490653) (lf 3547567)) (node (lf 11476983971) (lf 7449862223) (lf 7584161893) (lf 3391835)) (node (lf 3288719403) (lf 103367511432038939215151174) (lf 62129856897103) (lf 139650460008506)) (node (lf 855787295844221082) (lf 139103322218715) (lf 8389566549) (lf 855787295844221082)))) (node (node (node (lf 1433759) (lf 139100906021021) (lf 69825498701915) (lf 141304224653533)) (node (lf 14832345243) (lf 126458200178887) (lf 15772459235) (lf 3244331)) (node (lf 11745419427) (lf 132506252353741) (lf 1071986469458690218) (lf 3457383)) (node (lf 401453) (lf 15101272279) (lf 131407411994799) (lf 119861129461846))) (node (node (lf 7748434236364146507923) (lf 140200551866543) (lf 123710025195679) (lf 14093884494345342271550)) (node (lf 86441664369572614550798358) (lf 1053962173263995074) (lf 128108474425541) (lf 3408193)) (node (lf 129205167038635) (lf 14698586323) (lf 110016382146554406048989228) (lf 3252619)) (node (lf 12550824083) (lf 121510733439131) (lf 132507192107241) (lf 126458870415456))) (node (node (lf 1261056276323024916) (lf 15235326147) (lf 9371954918371161129118) (lf 17248952545)) (node (lf 6509830173) (lf 15906611405) (lf 131407277777063) (lf 3342673)) (node (lf 11879686315) (lf 102762974726248130400518164) (lf 139104127590573) (lf 3506559)) (node (lf 1531963) (lf 68725718605901) (lf 974947) (lf 139653681234026))) (node (node (lf 120409073868947) (lf 125358017388738) (lf 123709890961617) (lf 3244301)) (node (lf 15235113123) (lf 16040730831) (lf 16175145189) (lf 3342685)) (node (lf 7449468971) (lf 122609976631495) (lf 61030076833839) (lf 1835104)) (node (lf 1548349) (lf 121510733455517) (lf 958549) (lf 1548349))))))
set_option maxRecDepth 524288 in
private def p1817814 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf448946cf8e861b3a4cbc48f0c0215d426b499589ee240a4c9c7d90c061e924c8c12303b9263e008800f0ac9263619f83fd0c56238c4c5c3cb02e2027441f801491ef12a447b49898822103c00a49878816103400a4985884211c417383769307004400982209303034c123497f8caa183a4bec393120125ee101877092f30b64190473b8e7617aa4bbc59912e10dee1bd88a509d525d62cc823f0c8d25ce32a896f12d6192441a8971848a00924b7c59912db090c323496b88ae1154012496988ae00924b3c4ff09a125962ff85fd0f25255619e895492c7009412284570c912576086895d1221099e1e683cf04ce0af24b0c48f09221f4a4afc09d07a11a1e3a1868692bb21f40e1495b84b60af24acc4d50d1e12ca4abc0a7113525561ce836c92a706c40e146e786aa1b9c25c46f38c0a1bca4a8c64f0c89253e29786128b7b06942de494d89e212ca4a5c613129322bc1aa46e58e821b924a3c59b0c8925160db85f28e2b1d0438a4943904617ca348c7410d21250628d83d2924714c425e89230c2523ce003803511e524fe28d81fc927b00ec040493b806a07da38fc6510b221912379c37709aa1c7c379493992621b0a49bc90b0c6924d610985f90c2d24ce2dd89318e6a1cca43fc33d070d1ba6374887f038924be1178636925b14a4496434f800a00241a7492d892212d2345c68b00391c2e386870a925714ac3094929800e01fc479484b9096142a0f9c5f1057220140f983d2924f14c425949258a4e132a491c8690e8d1d563aa89218eae1cb248fc5b10a39247646186169237230c31a491988da185c48bc7490e0924561148646922724242f949118bfa0434433490f825216e2486c0e308d9242e3ad871d8e821c72484c005000e12ba483c10d038124162ff88e6920706942dc490186560d5247fc5710c6923f61a6808091f70cac1ac48f9824613b247bc12309d123d61fb862a91e70af41e946c78ec2092c33bc6770d8d23c62be84d491df108c31a48ed86560f941ac88af0c3519c6338871491d715f426b48298a5e1852333c7450ccd19a6334826f10512026404801c91d3011c0e248998092226233dc67b0019239e195871780920d62332c7170965198e3328662912701240e24131868a224a097c12f02620ec41d7806500d20a9c15187fe91cb08bc31d46d38e861b4a112c25b059e0a0a111c225001e088a471c33f0799238631586290822226a46fc5950242139a46ec83f0575232614b88c891b70b7c00a840d0ad1236616d827c91af1dfc46ac39f0ef5234e16d828291a31e1c27b8780919f16542e948cd8f0e009427a85a50f05232e2798782903f100c40f48538b2a214a464c59309c9231e29384c8918b05b400a48c390f61d1a460c5751139162e2c58846917f132430f836a8cf319e43aa88aa917b21cc1bb46f18e821bc2376c7570dd91a3e434871085d7127c2f942e985d20baa337c01d0cde1a3a45dc20903c9227e1a2889e8dc71b8c3a587049173096414d45858c02161431a48b780fe07f22aac555002922d643d8710916722c430b489b8ab2226a458c6710d5122be33886e4897b15d424784d4896f12dc2ec84bc915b06dc11e81f69157108c301863891531154453c5a50c8922960c98024914713f430748a18d4e1afa175c2eb0c691a9e3a586a6913f10e41c4489d90f618da389c74b0e25226e2ad80148d271d0c349435f8c720bdc31b435786ae176c1af4689803a01b434486958e8a1a5217ac37705ea18d244cc32b06b5225e1018616912b17ac35287570e71224e22582b707a522462af8014911f164432347498e961d22446c87b0d49222e227838e910f0cfc443488985720f4a443c3f307991abe33b86ae910b166401246758cea1ba238bc35b0dcf1c5c39a86e69107071c440c6e910ff1c34356487d8ce61aaa43dc7570ea9072e226838e838307042ee81ca90f3078c358c6790d6121de27d860e90eb152431448738de21d043ad4871848a21be121802490db197c30746a18e561a82435c1b10412070a434c7570e31219e24784b490cb02ac20a82d105be148a41fc2d1107d218e19e839d071121860bb813290bf094c16182a904e61b4c3a186ca90bb133426582dd0aae005242dc4cd09960b7413e48598612212242bc1470a49215624885290a15214e2c9802490a31624292484f892214bc284484d892214bc422850910971d1c390c7570e4121260cb8024908f195432248458bf21fda421c2d302ca0052420c14103f920fe1698626907b17c40f583cc907704dc0fc4839848208fc0124837894617ca41ac5970ca2191238fc7350e3d1fc63f88002906702ac0fb483180fe0f32339c6730e2d20be229882d88a20092415c4a50be520a63338002904f044c26747fd8006043c3fe482587a2208e1a688218696002a40fc4010029207610f87fa9037087c10e8014903306f440bc1bf0015205628f852502e2204e16980149023193c324480f85620052406c5a31017168401248098d1219f600686690cf9201e2b784d68cc7198c001480589560ae4291480389562006256800a8fff000c3fec00d0cc61d0c33d47fb8aa2153c00a47f98a621fde10986148feb181426a47f3856609aa3f8c01d0cce1d1434447ef8d120072338c6710e991fb612f825b0a391fae1a387e98692002a3f3c09b0029) (q (ReplayFast.packedGroup 6 0x66e1d2819a8d2f1aa4100895282ef24bc34b842708521d6c3548a05074a05da52cc1b10c5207fc44946978c6a1d8433b8697046e2962350c7610cee2962102c2050216254a34bc3a50c6a066e3ad87590d661d8433b86a9140a06c411782010492254c0e281e503c6066c0cf8105008a01b434b86990d4204d4335849b865e126c2f54a5b8092272c45081c494b3080406d824a940b06c4103804b038905de3b086770eb21acc3ad86a9036208bc10081e503c60714124802900da05dc5024a57838a02340f24a558d2a1a7409a81e714a700a40364a1b893e153426744f9893a13e426544b7821a12da4c6ca3b0f12077c4c6895f0f3926360d883a5131a291420d8429084e108c3c683451316207c52987930abe08bc1008a1b14aa18dc36086bf0d521acc0e281e503c600a4046868982fe1a2250dc2011435294e522841b08461e341a2898b0806294c360873114aa149c3fd889b0f2e1e642b8899494ab18a40ff822f1395262e315862713160f32529c6a90e7d26360ef895f87fa18ac3138171067e26344af85490aba005404e80a707a20dc4528c30312b5257e1fe862b0c4e05c419f898d12be029c00a883f07a200c44f7495f82e20cfc1fe837105ba09fc00a825b12bd293e2c484e494771dfc51d878a949b0f9c1f1867c9477290c51d8a0a910701244418a4894970cb43bc4a4987321c5a51bca370d920cee19d866a948f18a431584110ff529165058a438ec219dc520c22f147f08044e54a3d8d4e1afc4e54a3b883e1df251cc39d0c1d28de24d83390d9128d61368a33899a13240b7811294630804517c1a50e1923762a488dd1312189a46ec55f093e18a40b68163099e147c2918279060a2372369c6d30cf518be19e895506d6010426181c503fe18ba147c39306561d6c3af86e50de20a3c2f546f98d6a1be409781e2945b02ac2094a2b8746183a439c8730c6928a633b8760944f0e5c3bd4a25834a0922511c4fb0f0528863ac8634943f08bc1008a1d9156286e3b086771395286607888f709ce285e1848298942b048c0054a13893a13ec27246cd868209e413542e7846e08d4404406980d21ffa147c70b06ee095c235427384e61e441cb878c84e71dec1c9877e800709cc00186cc84af095c173835906aa0114162828e942306c436440b3940a01aa015c0b30056022c0354a0f8f3a180c3c646cf8fa2180c3d146cb8ef6180c3c5428f84e61b2c367866309320a3a506c759141708bc31c4a0987c609c41aa4a07845e1cfc4468638940b1a543f7473f84021cfa501ca03140a1ebc21587a0940b107c211879e94071f1c3d6841d0f7504e609c852094030dbc12c838a8ac7051c2b149ff86260c4440449fd8322065408049fb824213b24fcc9b50a3927de011830313eb1494395814893e7038c23748eb892a180447549e993d21f7c29787d093e315bc28449ef819a02024f4c7df13d21f424f6c96113d714bc25949e9892212ca4eec9dd0fb614bc3e649db893e1d144ed49e788b20c2c22f801f01a216c426e838a93cb0c2c2d8845d803e118222cc45d004211624f1c341095617ca4f0c0d100b9277e25384e493bb14ac29887ca93b70cfc24f827905720dc428e872b07a2152c3f349d9801203f415d85248def274437b49d793a610541b549d584f2002a4e9c36f01520daa3a2c3fb0e8927461048614939f057c28f427584b609d43ab495d841214c43a588b10c2923b600880808eaf1474395856a8df703cc37d474b821a21823a2c3b907fe1cac00a4741867e0ae415883b904fe0daa37bc6f70c251cfe0d8873d821a070a39dc1b90376002a39cc2b904d51cae28e81650a491c36071824e8df7058408946f78ed60f643b446f589e6257235dc39311d912f627884bc801b1aec00640038d76000a00ec72b003919b6395866c8cd71cfc33546d58e8a1b5234ec7450d3917ae3a085ea8d931d2c39d46b98e961bda359c74b0d651a063ab86808d371d5c37a468d8d921ae2342c70d0df517ae39e85ea8d031ce42f540bf8d3602fa00ec68d00390036342800c8cff19fc006466d8d020032001c66d000519ae335800290af12b442b492389e2248a4aec5fd12b91b9e2fd86e692b3123c4ac48ed8bee23b201ec03b007923ce1a688f292530d3449447f98bea1fe2380c5f90e0126be2fc89ae9377127c4dd49cd8c0623ba25ec601097920a62fa8828932f13c44cb499183722642488c5f9112d237e279891090d712a446f48618bf221aa428c4a510a1054e0a9886092b70b3c4ad49cb81c6092a4e4c0ab0832271e0098226938b0adc1e549c38eaa18da4e0c5cd05fe17524dfc2b7094a167428e473590460f2a393c7350e4d26f60e186a98e821aa2391c74b0e4526ee2a5851d059e13224dcc09f03ed26de06681f6936b15142a38014936704fc0fa46878d0e00724d8c165029526be1f5821b0c2d1c06023821b03891a0e00687010d0526b62f881f69357149c26749a98a561852399c3d90f1d1c2639987350e111d0e3a185b6934f23fc495c8c31255199e3338002934b03e407b81f493471d542dc49a187b2184a4cfc57d0c6926760a381f4933714ac3cb493b837e24ea490c3450be51c66490871893330ccc3c749138b721d0e30a87490e5d158e0fe81f5013a20522abc5490a3d15562ab85548ac315840098562807b) (ReplayFast.packedGroup 6 0x10ac1178201040e1b0435f86bd0d521acc43d8953038a08140f282350c6e04140468a5481df06c4232820101de0e841cf87990f52224c21582f681df0804117865b083606c40ef8ab70f6e10bc218842b0f522ae435286a70d6221ec35f81e303ca18dc12483ab02fe067c34087ef0a0e03bc4744ab98cb6183c10081b10e7e1f3409588930f312ade1fb84850c4e18ac0518ab582e20882557c95506de1014503c25904fd24b619f83f306d918be27b892c82532a640948aa50fc104a655281288257101c31741298cb606c40ef822f0402281c31c87cd0eb61d84354871d0cee254c0e28249025604a455a83a1155d2ad630784fb00921f543cc88eb12be23743ed492d821a24b2559c88106b52ac631a88ff0aea1f4a548ca91040d08d611a857b0c6d22462ae8890955f01243cc4aad880e2aae19e836c9553125436446df801a1b7a299c2710a6612da553c52909652a961178207145218e2548c6c10d7e1af435486b310f608144a981e51522078a551c73f0f252a8639f87b087d701241ad420d87d6083430b420b8416243e29c86148a6b265c298890f10cd0936071824c893314d42dc411b8932046c26b4a9f84b62a76167827e953729ac1b84a99803a1e2a54bc48f0fb12a5619f83fd06d929a60778a6895271aa40e2401d803a1dfa548c35f0c6e041405d817f151f1fbc2b888e8951b09f42674a4591622442344c8b10389007600e8a45045e1a22380c33d067e280a344c1b10e02107c3444335866a0dda545c911122e11aa543c73b0be502c627d8780803b02c400e87890cb22a1a52ac57114aa1fba543ca87148608bc45586370ada15d454586a904021a8439f89530f1a1e543c98103147b13ec51e4a8b8d822902543c799045e1a8200eca87003a1e22529c22f040f0804512401d8162290c32c822f036218e431b835f083e10a43db82011482272c2bd86c1003a1aa434c820714a60712543c789045e2a1a544c9ef07a12a1e1fe8a43139618e4030841b11c52a164aa8a6b11c529c653883ca950715042644a81899e29fe37d852294fb0d3453dc1bb0be529e6183845e94ef06e453ac4ad0be529ce53583d094e303341e8447188e20b1c2364a6f8572002a536c12509d929ae04d8031009d272e0d882011396079452bc6b30d7d28162a4862c935f0b2c33e49258fde23a634e813490f3152426742078362081c47446a183621a82399c20b0c2a055c0f146f7845e0fa610189ca816302c43c5417787ca1cca058c77f07d205dc11789af10f202c435286af10f61d4c5358638816321e44d78925036208240ef8953040a041434486390eb61d643a486b30dee244405881e503c60b2c1948683140a17ac351801714d124960d88209045e21e43c783e512221d1c358887b03c618dc31c835f02fe10a4532487987b2107c48888c30c710fa61f4878a8d6b123c27984b887d30fa43bf4095836208244888615059621e437e808f012a07940e286a90d691bf61f8866d0df90fa64928177045e1de419f83a5135e02c43a3887b0d1218e2058c9af03620824488861507aa0fa443c8a6d0c721d6c3ac875f0d521acc3858953038a07940f1810500820db41c8867d0d06281436e86a3002e006405881350a56295a536ca6b135f06c410489ae94af0c5c23849af935e1d343a386a90d62295a380c9af11621c02344c427085206c41048a6b0e9a1d1c35486b110f607140f281e30c6e010c3444a6b884e10a40d88209122218541f488790cfa1a0c3f7872914d618dc3ad87590d521acc50281e494d706c4104858302fe15ec0f1853f0d6a1aa43a54879836221e219bc7510e1611b2013c027066e0de2534c5050269298613c836a940b06c410281c50cda00a434c806c924b1e2c0bb822f14c224940d8820914d218e4502875a94d306c410480bb03ca1ad4502c6a9112524961d28a69036208244928a050c6d24960d882090af6160c2c3817f0f861f043df81e3094a13f435a868d0d521d4c4a9874b0c2a040c49287bc94d30e94531c1b1041229941af8a058eb61d6435487490d662814102891103ca0fb45318a678d2619ea532c1b104120074343869914ca244430a83ed07de19ec43cc20502ae21e43524a6583621d343a386a90d62298c0f24a6187320f94488874710f618e421384290c6e08240d886b103c605fc0f2874d0d521b941d28a3b003a1fbc34c806d009607241ac80e914c1298e0d88a05038a01140364a3b866201141ac42f588660bd245ec433117a16124e0c89b0c511c0e4e083208ceb18ac314855f103d05de51d81df02ee1f1433a895f0f2119d63e381b1074a080417b8892886f15f43e042f7840208bc0d886a50d5a1a9c358887b0cea1afc0f281e30c6e18e41258249017605fc17b808b033e1a1c3f7866f0cf61a54381806d086e01241ca833711f60b241ad417782ee1e22530c32f0662199a52fc26d0999296624f84ca947b1274509829510b5263607b814882ef263451d81770f151a861008a5a8d2f0cac3d646338dd223ea11bc2970049066e03083cc82ef05dc0cd82370c661a5c3608a3e846f066c34b875b1415066e0cd810d1416106c21182370d4215242af8553103e262c1a287a90ae21e9a350c7a3068a262c201889b14bd08de31481ff0c6628f452c419b833608dc3504a5f8ff629763e685710f95))) (q (ReplayFast.packedGroup 6 0x13a59ac91d0c6d245e48b86129667045c0804b31868a25124e1c57113862652597c26105352cb62a1862684eb09e413a42178bee085c1f78616866b067419a4b2b869617ca594c04903810bd6376887b05e920c61a68830918f09b44634b2785720f2a592c1a5049d2c8e43d863881b303642364b2184ca0a6a58fc07f03f52c7629784b48dbf1b7c18b4b198a622c64259494b8a5617dc4a5428384be0a0a58dc07f07a12c66339874f0c252c5e12f827e962b097c57c4b1384261a2254ec7ed15392c463008636961f051c2914905872a2412585c33d16152c3625184ce96170e741b5433b85be02ac00a433986720cea4aec5f512b92c261af840d130e226c580c21d0c5102ce1da83af0172023c059435f8c56189c10f889a82f71284251800a816b18dc1af80b502f61fba51bc33f146e238a371c3930bfe012c58086e311f52c1e1a1834100152c1601c89e096070c4c1f18aaa960303841f3846c95ff029c0274afd8c9227840ee433583462022128c25106692bee055809f03f12be616e827e95ef10ac31a4af5859e0aea579c09d01012bc6298886695df05840a44aed894a13b221ac435046618f2555c42308d50d6e109861c830309c4137818082bb0cac1ad810d021209bc0e381c10bce06d455584b50cd6057433f4109821206cc0e34a45948a2182551c4a50b3e2a8a575c59b0c8d1946328864695d3032402e420f8192020a087c20f021e0702573c05303b91bd61ea89348b0b08040d886f48437016c0ee40478436011c0e0443388661612572c33308560de202fc0e300bd2b8e1f28abf0bd22922570c23310112b7e215863895bb19443244adb866610741bc4ad987ca240256bc3cb0616147205bc5a108a2193205ac0b5016e18e22e0c64d0b82192256ac01f00b92b4e3008a9895a306540934acf8bf206941098912959b1d2435f4879893e21e2565c5f707ba185a451c65f1145042e107810b03852b260a281fc958f051411f81fc958b0f542424ac384260922560c14b03f52afe10985f900920f9455ec1c50d521d3449a490f80920e5431946898bf21a2430a42198432243a55dc33f06e12ae620f8639076208a403081f6956f094c1544aad8ca61912555c097012623ea552c43d0c912a8e0a2851e9543034c06681f89523111c41a4a8f8aea244a532c4870c0e120a3fac4950fe9298e08684f7034a0ba4360824891cf0e4c07188e714ab1b8c2364a4f853213b23ffc27104de1ffa51bc30307a11fd62b787f487370e6c55549238a9a152c00a48e98022003c2b447f185120a2c3f847fd8c52189c26580ab11891c6610e821f1312005416e86268dd3257c1fe862b0c4e087410f82dd00290fae195839507d51b6e03b83d08da30cac1ca80490dd20d6a337c09f03f505f60fb816303f903ae0be80eb026514d62fa8213021a0ba2249c4f7092215c42598315932a1c4c39742f3842e037412742e98e2a1aa425a85e7038504a620386270c5605c4094801505b2031e240848b018e0392094c0a3014e04a2163c23d03e90b160538014851b124c0d985ea830304243fe4179894a293a05ec5310bea123c27886010aea14d431b8635017a05e40c084d512b2248c38d871d05921c4c3a4873110ce18542db809702b619ec1748686830315d430085350c6e05e431a84f1091e14c42fa828d0e621cbc38a874910ce12cc30986150592025c0ad8180851b15d430085350c6a0bcc31b8179017a13c424785310bea16dc343866f0db61b4414684b30ce61d3c30982c708ce0c52146c2f304a20b141468423062914d62ba84f10bea1d6c3ae87150e3a24c429a41818cfa23a20bcc57509e214c40c08179132e1c642dc4881838a22041ac49f588aa16943264933894e2496254800a91d30bcc05e87ee913b010c0da81c4900f125440346fd8bde27d235ac42f0b09126e2c484e6846b0e2c18388b884170c2445c420590fa1ad20aac42b0f4504d619683b081df03a40aa8134803303bc54c849b0f0e08bc00c40bb8d4a224a04ac08f0df9006604a82090362006405d8095040a1af4529420592220f7444e40198032006c2178a62812b08240d8846511d2025405dc74d0e8e1aa4358887b10c208140f181e5046a18dc08280bb151d0256105809491d310bc1af88c3012923064aa88630e9700bc027449b954a08240d88465045e18e43ad87590e921acc48886150e66078c0f2808f05961a0c394867f0d5208240d8874b10c2071429f8105005214143358a3709361bf2105c431085e08240d8891104160e9c1ef83e103ca19f434687ef0ec208d244ec20903621ac443d81e5046a0d7c05d8a6482ff2444095c68d0ea504a632d840706e6122c24282fd05aa0c8a077c1b1153204a407787e1045e080454840ef836203bc09583a1073e05fc3c6820114a62284449412b81de196c20d81df156e04ac1d5c6a7033f1afc529412b82fe196c0d8819f02560eac283caa30402224a1d5c1b104021cfc0e287a300822ab2095c431085e081432d841b036221dc09583ab065a08bc100820712a61b0435f86bd020a17ac359887b03c608d431b850712490eae3ca82f7845e081c2ba889d0d7904ae32d88770362101c240830f02561e9411781a5040e13d42ba89330d8504ae32d812b1471067e550822f040e21dc35e88c10f6505fe0d884350866) (q (ReplayFast.packedGroup 6 0x1d9c195876498430204008827c983b301426384a317fa00840048005182e02040088a8c980f301c3c94c1788a20f3a5fec1bd182e0cfc41b8c1717fa002413f8013059e0b5419f83cb0616307260fc71518361e0260ec023035218242e84c1b92c217e408684b8981b30344c987ac98331f2c2be87c8982f2ff400484ff05012ff60de8bfd067e20dc0de8bfd067e30042804ab192c227743c3878b13262ac43ad87150bf212cc3c04c09982a02f460487a2982b1efc21187a498271f8c3d484230f85300625485f297fb08f4004826d180a09f45fe82cf089610ec5878c01182318243134c01883613ec3c48273045230043c586390ec219dc3c38bb90efd264e3008992916b1f843f287ab0fba1f3c3cd87c50a5217ec25988b5167925864b087cb092a1f22607c7c70f3a0e4c3d64c018bc23004606c6051325302e58785a906192ff660584c7094608f40de800904fa2ff41678b0f079e16a40f884df0201302e004834507960ab413e4c0988461ef2603c3e50f7930160048280980717d42fb879298031e843c687a90f4e2ffe1f2894a97fb131c25181bd001209f416782d5079e0c340f8829d09c204025fdc21f00292fe616a827c93f3005415889f897ef033c06481fc97eb0ffc4aa4bf38fae0f743d94bf1837e07f2593c34b164d2fbe2f6849d07160e241838b2097db0b5416d848a8ccb17ec3324beb867e28dc4ad83d097d30ff419f86750c4e1524448809d014e28dc1e8895b06e12f9e2cd864c8a1314ac284406980ca01a25f2c52b159d2f8e317852906292f4e06681b703fa26dc0b1814a979b115c22a8be1024a2f4c2f781b917992f4e09281dd17a60e144fd4be1837600940928b7e8257082459c812b03c92f7e1eb8a488ca316643284bdd86de274c0274bdb888e2ab25ecc5e30a562c4a5ebc29500152f5602d8ac497a7086c5bf8ac512662f365e6800a8437091410d4bd1852e2f3e11c823b00492f3614a84ec9797122c220832290930c2c0698848935f167c2ce80248fd3174c2e5816b0351138e22b805b048a007c4c884e3135e1fa41c74bc9857205225e3c1a512252f1605180e483370f540cd4bc3802a09ec1b54b6785f60a62562c5a516cd26be4b58347071d203e11e864c849725d43238597004902d605a83cc82b30cfc47180b5879601dc407409184261b043a6875b1586092c422893502b202d404889ae81ab084c360874d049624d406a8ac4978317b4292872b13192efe1a6800a8493092445081c2977b0e7443f49b3843a26ca1b9c8910986029c1b94bbb84862dea49bc57d126e23aa5dcc1a50499225639f85fd091e225250bc4e7142e13a20a1c14300492ede0b28628976b116c3264bb38b4e191a2e4c5c909092ec62f684cf04f60d8c5d7c81b0c592eb63158627043e22422abc5ed0aad2eae1518808975308744c44b098cba2c225d3c491105214bc4254ba58bda1694326830709d92e8e0418015019608745d0c13b03e92e7e323864903220c2c0124b9d8b1a163c0124b9b83ea07dc09f8b9980ee00525cbc3ff07f6005258ec49116391cf62f185d70e79010e2fc804303892e5620d86488217199c33e81b302152e4e3238b4703b92e462fc8018971f121424482d706452e36182834507a6072c1e58b8b813e2d224dbc0d3136d2e26202840900292e1e1fd83d08293148c28e8191029112660d18498970b147429084ad1707063c0a44b818602098415d4b7f80b207725bec00700b92dee2d3864c969303245a440a1814203925bcc0d301960f32555c4950a1124062cb864491f7033c01f46df84c20a62049c3e508460e4c19586010eb61d643af86e50de21d24385890111f60ddc3098617155609c4049828b0a7a1b7a48bc5d30b9a0c3c293891708d52dde191848096eb114c0124b73925e230c4e84b71873e0e1a5b7c91b129d2db621d802496d727445b4c8c314152d9e2d3802493d712444f54b65856e2d8e15c829896c30b4415e4b5f821a1db25aec3d30796027c0404b5b801e10625acc7730a621db25a4c035010125363248b490c891ebe247894c82ef05dc3c883dd0f5d2d5e11283d30796027c16d841894ab0e640718a551491017e024805e96ab029c1134b5383fa03dc0934b4d84862d325a8c455169f16843224b4d8b46191a5a5c1970b592d260678858968f06540124af180b60e2212bc5e504ad298e2fe8a62892714a42494ae38bfe2b8a4f6c50313d923c62788af08c5f17f431745ab8c0223c22d4c5a9004616aa12bc5d904ad00663188018963317d458c48e78bfe239a441c5ff11050076318801c85eb180c17a490f8bfe243a174c5fd05d11b462ff86d08d4317fc350427584be09d24ecc5ef13b127b62fa89ec94030d045004b3d8c062cf210cc5f904310d6e2fc835a95e317d4578428d8bfa0a32299c4f70a6529262ff8a48965f17fc44949f7861627da478c49511e1253e2fa894e962315f45884adf8c062b7a572c60315c904262fe8108947717fc51d49fb895227ea39fc5fd0e7d2c3e2568b0e94d3166c57642c7836e0b1a0abc15714d11b3625086cc931b06344c64b1586022cba260c4c116292bbe0798aee968b16940124ae9806a2ba25a1c25d067a09f25a0c1bd0be52cfe19e85f2967b108c47f4b3b800a013a344c2090d112ce62fc89d083970d140e54b37800e) (ReplayFast.packedGroup 6 0x32a609f8522994f0c3401249278fa21f8c49387e4994b1e9c21187c0994720642f94c27889a309a650cc45027e147c29182b70b61323e2958c8d8ade2b3a63fc3b90a3a0c2c2d84c73939a1d9a5fec33f150d11ee5fe814908f6323c13c8c7309fe13ec6508c8d07ee31fa646c0d31919328627d841b07aa10e464dcc9b193f1de462d8762993b1ddc62d879c9937178464e8601193532763e38a550f39326e3ca8a550f7d32661fc801498e731cc23d4c77922231dc309447b8292323c003834b08f531fe6428c7e992f1d9400c879c992b17e43c44a238c02288a647cc8f17fa324e19f84bf150d32460cb8644991f23640a44c5f8202002a62ec03f0015313644b876c97fb05245fe83f318be31340698c5d191b1184645c023048d31760a482db140e2ff419f836707162c5c0eb8c5c938b124c4e24b198f121e1c58c8780938b2a643b8876d0eea14bc4e24c5f98e631365fe833f02923064003847b84b611ea60cc14905b609fa23dc47b07a52ff60a482db050927164b086130e9a1d1c38a887b13d212cc60c863688f7027c065808082932ff423d8149191612fc62289c504f2313454e8c870015271662f814908f629ec4e24c8b8292317c23d8a9f1389317e0a4847b17fa2e165938a9d9062002a4e2c8490a3a14842f681f107a105260a48a9d04f22ff4626847b097e31145c28c45138a002a54ec47b029212fc6228bfd153a034c5c2c9f700492a7623d8149097e2ff45938224938b0d344e280248507032c005834d0799089653d8c5f04f905261418bfd08f608946268c690292001c012830b153905265fe847b044a313419f8a9f07a20204008800f162e052254eca9d170a09fa141c47b032e2a7409c4225844a310409c802510460f2c4fb830b05062e160098b8498bf004c0a44139832e04e45c247359636002a23dcbfd08f61cd462f827918c22faa62fcbfd08f61cd425f8a7b1636002c1a58c5e928706dc4a14c899062313c1e54c87804a0c0c58dc34d16353156616832b18a932162fc85ff0f35320e63a8b3898fb0c9c1864c7180321dd2610c77500321f9253dc2cf04b609f252bc76f0aea1dca39acc7108f612fc5fe8c21048e008c411895b0e6a18b41e8809d14f6020239acbfd104611ec25f873504f229ec00548b9809a088c0b980148e6b1cd420d8c711842091c011895b17fa208c23d822904da13fc27d88b914ae31f2640c5ab0f0931fe606878b00321d8a63ecc0d0f1618e43b086770f0e081c3b14c7b8a561e1262ac52b0f4d295e114843918aa0e441e8806114ad1cd66388c21048e008c4ad8bfd0e6931e648585aa98ef1dc4295877298eb1f7c29587e2984311ec25f8bfd184209e419f8beb0be600ec0054c21984231ce228887098e300844ad8c4098df06c410081e494af295c628cc510eea1e6c62dc5ff153131466288b910ec531463ce87770bee2a6252bca5717ff1f9430087d694af178c2f08bff0c02295a5ffc79d0fbe1f1c5ff87e2984311ec25f8bfd048a31441a5834d189e30841e74c518be60f341e5803b189d11ee62d847b17fa2fac03f81ef18a1317619f85f298a30cfc62e4c4f84b6002a23dcc5b189a11ec5f58627183a181c54a486f9532124e2fc85fd0f9d11ee4378c5b189a0cfc114824718de11ec24983a118e1124e0118461083609b427789550082313c3e787dd0fca1f842fe8492989f313c62885f913ba177c2f18c7318ea12cc344876c98eb1c44339887b0e9e18ec62b857112f531ce344877288f7316c626886f048e31bc0c4819700460cfc639847b18e331c41b6447b88f211ec2e84c7388c22554638cc1d17d531be62d833f0046256c1e54c6d84b20a62635c7dd0afa1f5a437cc5b17d6032c635845110dd298e1098a6298d7316c634c33f153e0f2a633c11502e5319631c8c638c061dea630c07f0015317e1e881ef0be5316e62d822517fa208c1e8807f03de3176005825f0be5316e1128c4111da08941e8834b050131662288734916b1f3c3ee8491116930760188c1c954f1f3c3ee8aa70fc1315e4ee861498ab007c01181d30716118261fc6010f0527a64f487e491db0a04142800711d9301616a828497fb30fc5fe8c05189a314e11c802498a327742fc8c4f0c721d643a487f6989f17e43e887e313d219c43fc4c3f97fa30146268025031e229461f84a3098e06e40804a578ede30c452b88ba989b034c06588e2897317f425c4c4793ba311c3e74b1d8bea2c7261fcc3f095a311261fc01f180a00240028beb0102004413f4c0597fa002461f8c050946131c626802500fa034c1e7895b056209f2626c1bd0326312e0a08100989309040124c478fba14a43f04c3f97fa30fa609c6390c6e304c2ba8c14988b065c0c7851e9807300c3e785fb0f35310e33b8bb8987f0024140827d0946131c00882cf187e310606980cb079d30fe0028025114a02040c783d10be2040260ec09b01012ff660e8c3f17f930f66068c3c987f0cfc61cc4a3187130f63c48c3b8bf2309261cc1b90be52ff60108bfd183a0024002827f0022020451b4c37836222ea61ac4ed01f217ca60ec009180a128c2638c1d055a2a32619c49509ad30c63df8a3f0edd30be3b986a10f8530b63cc832b0f5130ae3cb84950f2930a644c8798984f0d141c34c1d97fa008c0108c1d048d309654c87629847)))) (q (q (ReplayFast.packedGroup 6 0x1c66b828500222a2266bc149078e096c12f867118be13f427f841b04da13bc66b839d0c0e221456b4cd7878e0d2c12d825f0ce2317c27f8c68983f1dd45ff8a9895af2e644c98789183e1d6c56b4cb389263092644c6590c4d23b647683d098bf32cc1e34c4b836e07d24f5ccb913d632d22e4c5c909052e663bb87e50406312a56bcd090c692a9e3cb805f0f8129460c38172909704343e74671869629c456b8cde878f212c64983c7196e12fc4a243c79822324c5cc884b078e29441e881eb14e2335c600867108a20094112850112eb19544ba46719926212c5cc83c714a20f440f581ff19ae300420d826d09de317c112849312c2312c23d8aa70c6a2ffc30087d30ce21f22553c75b0eb21c543a48c57154d317e1e38c9310962e6452883d100ee271c6574ba18a5e1e125ccc3c71096324c0a48c5f19122e640de8ba099af294439a4c5f94a21cd40de81f5153b03fc2f943c79096324c1e38a9d10620f2c1e680b5107a01f40b682b7001612b462f4a9d8292324c69b8735153e05246498d371096205c17543c7992605244ce8a9d0292324c4ce83c719ae002a1e3c1491926267469c8d3b0292324c4ce884b097e13ec26c83c7102e07da69dc1491926267427f8c931a732a7c39a4d37961e0f1c696493f8bde0f1c49f499d837a2672698c1ed0a4534b60de8d2c99af114c0df807f158e321a625c7d10fbe19c43f24c2b88f618d25ccc3cb079a0b3c5cc49a380fa07f247fc8ff0ae2268a605c307061613b2090c1bd0952312c0908024977f04ec080484b867e0a0419f834d192629ec6908c110bda0cfc2638a8d05aa004c00883451a6e0a7453d84ff192605241368bbf1a7216a41a2833f190a17c41948d3b04e61e2c3c4847b0f0a30ac425807d03ee07f40ff812d19ad212e60581ff06520cfc1a282730f121e2c23d85f10bda30ac69883c50f0e07f4096884a981717c42f681f7134a0f146058c4a9a7717c42f68d27183234a269cc33f190a0d142f8832904da2a94139822703ea07dc09683c50c9a15b43c4878509fe30ac1098cd78f0e212e295884b135130ae61584950faa335c3eb4d3789f60a0269acd150f3134ce10989a89a630f3c605807d1a5134be59287da9a5b051c0fe4d2b8efe0f943cb467193da19c44144d29804a047c6254d2780fa10fc1e74cd799ae252a63ac7e50fb21f8c3ef8c751a4715bc5e34c4b98960092690cb0f001533e628e8a970b61324e01e8c93153e09fc16d860d1a25335654c8cf919f61db42b88be29813335402e445d80461172558c78b0f121e1c6048ab09a270cfc660836c99b32a7c6604ccf817a1e1a649c281007b12fc01e8c93067e0ff45f485f30c0e3482649c03d11b2304248fc7e5123e1dda01ecc9300792e1e19f8cc117d6256c0108c1c923f17e454c44d9952e2b5c48f4225897e17ca01ec4fb09fe131c25f803d02922a3446c822509b1234e30480c689b30b5453d88d9097e004468885f309fe13ec2d48345069a30f414e8c190c1a333c66c8b0519d100f60a488d3007a13ec54f827f0502004416d833f1a2233042f9836d09b2349a469c64f12be189c31482db11a6207c0b684bf151900f60a48d131a460cfc54f827f196e004416d8b8708a6114466089ef004a0db401e85a31a4f181c3234d258e7e1f22102c10d040a1cfa442c64708a611444424d239926344a690c36d0066347e0dc800a9a27344c1404d1d8a621612689c26d02922a9425f88d914f6131c54680111a2217cc1a283291a2609cc6428d1d06aa1de268ec6e51a371d3468cc9350f11345e66b879499c333843d54d138292344c3bc4d158fc20f943e14cd799ae1f5a689caa50efe0f943c44d118be20f44538893c954b195c5524b6996d2225a687c575125d343663b87889a1708bc3b14d098c72341e626857d19e534161c48d03860e0a6a680c52b0b7133fe3b888eb0edd33f61a68ce899f700643b94cf980321dc267bc0350015320e641877691170d144454cf58eea1dac1f2876499e708bc3b74cd581a23352678c7770fca31d44e84cd581920f3a34bc6970f3931ce4978c730ed52b5e15b8ad698bf050c62f422594f609f4112851d0a462a5c008800519aa00842d84cef813a24f2676c2b708760f2a62fc51f168e317a675c3cd07a211444ad4ce9804a338c0054ce78f2222643d04ce5964a1ea2671c5f1023e07724fec5f113fa208a670c7a107ca1e3266fca970049337601289fb0015336e2568cc899b310fc6674cd787ca1efa66ac08102860c2c1e74cbd8f2632f43cd4a978a3a064429149278fa22a5c4934cd3803e16c2668c07b0015333e1e784830182020265ec799017a1e52634cc6917d632f41b64b6d887e2db2666cc6917d60db42298c1c83cf08240f34ccb87163326017800a998f12b40a1851e998b12b409e8522998701340054801871617cc02c880099830f2c65e83d0997f1e9c3e08c4d115532f60668c1c997704940ee49e98fa21f7c3f289e90ce2253a65cc22f0ed932de54f827f05b60f2a65ac22f0ee93136117877092f7313430b894f12f511ee23d85750ae21f4a23dc7d50afa1f6a0a4c47b029232ce1a58cb184be251260cc43b061905260a482db08f6306425f84c7151a0cfc6514caf89fe09fa656c18f031205ca614cc290f512b0611c81b7158132ae1e9809f0831) (q (ReplayFast.packedGroup 6 0x32a218bc6dd062d2ade0be8c9293db0d1403f81bf156204c40fe89b3889e0514012484f895a06f42b1446f837e2ac218bc7ef062e036c2374159972e056239ccb9b13662fea173c20d05cd0bbe2a2814905dd1b4e255873885df151415883f505c10b2640f80b4842f085c570415b85de2ada04bc6350eb21c8c3a4875b0e2a2dbc58e89ed1052213c164815b012e0bb43698ab6995f0304655c09901c92d6e3918749129e2d6c42748eb8faa23ac3ed4ca5804210fc1334c9b87a6027c4914bc784062f1a24bc49709a92a6e6498b971535326610481b103c500f6261803c8a2b02d41e785f10a2a07ea649cb9711c5320e627878898d30af458d4c5f84d6002a627cd090ef12406228890083df07bc15983d2982b087440f4b2390f62c8c60a8b1119492c7e0df8b1e98670ae4135851d061233e25ccc34b079a0f2c03b82af00292d6e1ea82a107952ac603f883102fa07dc1e98b9713ca02ac1688418940317c40fe49e587ea3262442cb15071d20ee15b858d0a39205e2c38686902305f45cb44c78566009225fc01316b50a4604887dc833305b4113414d868a0f4c03f813b026e002c1488224829306640a48885007a053416d83b709f6066425f8a07177a0fcc1fe84fd140112fe01e814d05b60edc19f84fb107508961a5802500fa0f4a01ec817029a0b6c142819902922e64408814d17320fdc40b8ab1007a06641a582590806096c1e98b49071e0b6c1b380070102007c0d580090042207c26384bf07aa09b467c814f02e607fc6068c9d044a06bc4f28c330bfe1e44211878c98672a6464b86d10ecd2e66558803d04b60d2c40b8199029a0b6c0a48b99154a32aa476c8ed024d2e660a682db0332205c2638ab1007a0d2c12d83670012001c25f83d3013e020400a8021003e33e40a781ab044605ca58cc5f1077e05f2558c4c7097e205c0a682db19ae2a324e2cc330f09247e18e8c18902f06640a48817110b1824324483b962e251240bc199029a20ec44283fd07fe0cfc1ea826d09de205c649800704b6097c1e98081004233e44b08b18902f06640a682db1076281c5de83f3110a0ff40a4826d09de2ac45cb8817027e201241dc14d172e0cfc0cc814904f2324c41d807f001606f411248858332053416d84ff140e2ef46068b1707e60ff419f83d504da13bc48f8945173227146838884923f13fc54f8199029a0b6c5038bbd162e32bc1f983fd172e0f543f68ca90ada22166068493183e247c49a88c318e5205e5cb88170bde12b4630817c902f32a41e0881690770f4c1e3817d037e313a1dbc4fb05090d9e27f8284835b058c291419986ce06b4227844b089a10e4442814d07760edc20d82db07aa052414284fb044a00940cc881f1076326a528c7990bfe33ea0ccc1b703310d9e0a68367035a0edc16d8a51140e2c5c511838a98531f843e68773116b043452241ad829a106c1ea8149116a2a940d683fd13c92b5e3cb8be30f2527963bd877f11ce1de20d6c14d05b62794142814d029222d455289e508a6114444283b9076e09b425f8225004a2a5c0db81ac93cb22d42288c6d08a6053416d8a5113ca2c5c66f80249513184c3c449e5910a294428048b5829a0b6c45a83fd13ca0a124f7cc9d12ca33524f2c14d116a0fdc1fe84fb181a279464f49e98bfe1de24f2c14d116a207c1dd8149036e05f245ac14d05b622d414289e5029a22d444283b707aa09b42778b9713de2a246588493190627a4365c7750d960062544c9e5029a2e5c4f788b5110a201409f8a0194021f8c3f287d112ba1dda500cc63196527be0a683bb029228024f2c8b5029a0b6c1f98284916b22140a683b9076e0b6c25f84fb13de279428e8a5104fa32c445a4a51829a0eec0a48279172e28066498817878e205c0be49ef89f612fc442814d07720edc20d82db07aa0fcc21d827d19f21e2c64487590e9232c46428d0c910b05341db82db029213fc6578b17050a0d9c1b4888513de2804511c1cf0be5221632a888493df053427f82db050a0ff458b84fd076e106c13684ef13de251456b49ef829a13fc16d828507e60ff45cb8caf09fa201409f8c0d196527ae0c8818d09d923b60c68a509077087441d47118a6a1d321e3c1bd027607f20a6c3c7000e0d2c12d825f0e2205341e5472187421722388c62d07a229c42f981eb15e5053654483c704b6097c338834b000e052462f814d0e2233ac4f78011050a18346664711954a11341368279035b09cc3c48c850ec608243c281ad0e9a1d4c372867719ce28bc61441ad98ee26a469a414d98be2a2420d83c704b6097c3388259029234e4634814d033209b43c587891806311c2778501096e335409285df09da15b431d8c4d13d61c4433987210e9e142c49a8c5703c233d20ccc78b144631420a6cc691a72096c1a5814d003e23b20a6cd3904b60d2c0048007087213bc27d878b0f12106c644875b0e3a30342d483d113de003c0a681ad033204645c88cfe9a732db46348d3b116b13bc69c826d190622d269dc44b089e009269cc4fb187931a61a5827918d1320e2498c47184a177c36784b30ce61d3c641860316721d9a69bc30b0b5d31a63068c689a130f943bf4cdf8b4e29b266bc34b128932266068c2a896f311c3ad87590e2a1d2425b87cf0f9a34cc3e54c7b98f616e2544cc89078e096c62f84ff0696) (ReplayFast.packedGroup 6 0x20d44378d7695c71b945714d778eea305e49a88af915e2b8a588c1b1157d270e61f878a912f0f5460183e91386178c3008bff0f3a2afc3e343e98ede1f5c3ec87bf19e6225c56683e885df3034601878905de1e2a465c2df05ae175241ac86f0ec919764658780813727343c54097812e197419f895f07fa181c1b688e306d6026c0a487fb170d197604b865d106a13fc60b83f71621305e3278d670cea19244a8898b0c4e0d2c2a488911ac62d2c04e8c16962320d427f865d1622025c327867503fe192411483d51aed35e63b3878d0d421e826bbc7791aea1dac65887a09aeb1a843b14835906a1402662ccc50bda148a6b9c7a317c61e9a617cc2f0f3120d604b865d0c9e192441a88709ae3001c1a68d6307a5327e0b786288cbb025c32e8c9f0cb60fdc47a8d670c4e15244488d1d813a028c13383cf05f2121a64fcc9f0c1a035264fcc0d193d290e04e80a3079e121c15b832292f71e543df8cf30d4123ee3bf87631a161a82443c7650f22290c497465d8f06197444f88870fa218044bd4887910e18043c5465d812e140432c8d1d0cba0fdc47d86269a3b30344e1c88712f71db43e889650039221e2fe8c24833714a44e140978f061e2468e803d12f6025c44384ef1436066c3b98c8f0ee1066e3c38209036217e419f819b04521924303836b06de0f540208abc833717e40cd86bf040d286e19f849f14362a1a628cbe50ee12f1e5f287a69337266c5e3497b8f12025c277897b110e18244ac48879ae2221c6b88097113e1e2c3008c5094a31f8c3008a509ae31e2404b8c0d0ec62e443c54d6f83621d8a68ec0970a0132fe2498789197e1e02669c6050ef52c4658880d50c0e19245a68b5112e1333e3cc8d1d0ec932fe3bd86050f0e1d8c298848f13a225dc3a34a5194a21f8a65ac7e10aea1f92659c7cd0aea1f42640c02119a531e63e28cb50d4123b616f856a827323b409c81dc855f0abc0054c7388f615bc3ef495992b21922627c33f07e60e841b5493d813e24f2588c0d50c0e2e324bdc7870f0a15bc29587790ec617dc5e349598c8a24ae2d185a112e1171605e878a8b83333c3c040c18f9a1f2c3de8c070f4624ac59e40978f06025c2c5878b012e171406086010b81221e1ce80d48b8b13fc3c085c5113e13fc6018763091e18044bb86a50e7d1c86078800a8b8b180404b85c18b1613fc65942ef989e0bbc5b440d5868a35bc1c440978f061e2404b85c50292197c30385c109fe13bc443833f06d60f543c5860101aa1e042fa897b0e8e21ec65f857d18e503565de828701aa17d44bd874d0e3a320206ac7cb18f21c8204bc7830f1217043c584ef09fe03545888781074a256430082ef012d25665de82870f0a18042fa852f0afa16ac4ac871b04da1d245858d4187aa184a588c78301aa1e24443c4ff0b821e2c6018d410e8e21ec3c28d0b16211c863e58cb91621035606a833f07e60e84240836b0b8e052206ac78309fe300c2e084ef0e420e7c1a28b71050e1e2c3c4860101aa221c3c240d58f9632e42d5871d01a91c863c48c0d18061e143c587630e421e02443c7630e4335b42978b7281830cfc1f9888707421c84060836c913f0e7c1a2889f1adf0e1c58a8b8a9adb1e142be878a9ad71e5c2be879c8b8319542e04d69867e0ff44c54b8d8c8a2e343244d678aba10043134b8d971a2d2a5c5c3cb17160f4a022c359009601126b2c9030ee5358e18282bc9ac3224431684cf15e705b41104aad81c61f02329c65307ee2ab46688d61069a23d43248af31ac62d2a6b0caad07ee194c6b04d63860a0f3a6b0c3cb060a2d2c3244d5f8f86017c3cc42b3931e18b2040c021000e0acc04083d2833706c43a486b318ee066c45d4d5d86120c1462f4d5b8ede1dcc3b8852b13e13346010801f0b5933161e98cc519a1356624a8cc6971b0c245c648f3806a23cc1e982d10799355e2f9873b1aab2c9c25f8c9a94370cfc64d854d1436354e0b0880499370ae45938c9b15c127c624a89f09aa30adc3954d4f8c92065c4b84d4d856e1d5a6a5c01105be23f26a4c241183b002c237c34d08dd03060608c1c9a8f0b441e94159856e056241dc9b51075092e11e824a90230eec4084d45800e0af2695cd2b0fb925de3bc877b0656331a2e0c9010c8a25dc2e04d43819e032c44283d29a8325ec67a8c071a5614bc4e84d3f847e34f6427800a8ce312ac15c8670928317b403f8941163d34e628f85ef03f92ac63c48c8315611b4e226864483030d2c3694045808a060269accc115751b1e3638b1090cf123c4334d0f8ff6100c686c81d0c55219e433818109653426535836c9a0f04fc58f4a21942228820acc72b02b133fe05e87c299f7051c0804ceb8fc2343c3ba4ce78f5202f43d5465d8cba23d25dfc1bd177d33560de81fa91f7171c47d889a999b063c0fb4cc783621a02658c1b1121d23f61e588fd079d2fee09b81f497930ff44708b2d0c4e226c4ab809d17372fac55d490992122dbe0df85f2902f0cfc1b54429903e0ee41dd821d027e32a42f781fa884f06c43b542ef8ef6108c3bf40978f0a15f431a809718f10b9e18f82ee841b109c214820d05ce19ec40b86368b1f12b441d858f00492b8600484ab1791163e2c78cc6912f225c3b74ab1912e1d8a28ac07713ca145447dc0a3090d1b760df8ab111f600921dec5ed077a))) (q (ReplayFast.packedGroup 6 0x14ea433c5fd10cd1b7603f86dc8b8b1714591498b981a304a10bc601042d20164028cc4930b1804675497b8c62322228ac00f0a2902165d1808492bb12c460d4129874204a245ec28b1179256630289c4926f169c5e6492b895230d247cc01f17a5235e30089368dc70f9c37148cd87262c0a04bc601012d231e2fd8a0886d30da45c348bb8bee2b62141c0d3050522be1a58cfc8c4b06e469443738c4a0dca02fc39900bd010e0da80428d1306c434444358c0610d244fc601133d221e2d18d3e9107134c63941e78362079a40bcc8710611c0e1968bde8cc712a447c4653824a08da161c3fd102d056e161815a8c7b17b44fe41eb83d633ba2e2c63113250e061c08b048b0f096c57a433b82e20cea234c67d0cf61fbc2c38662884b152452c40db81b611a46bb40d9884a03622c3c579023b047426b40978462161c31e403b8ec6171401d8653012e220c4bd86530076025c44185c50e0618042ba88871a161a843bf48938ec219dc442ca410efd220e32d83f711ea189c4c18a430ff521be24f854909922574265470391261dca2e2c5c50f15025e04b886f0e060d141e683cb110a00d40bd81cf12411c0e38187628ffb08bc6bc47038ffa00ec32d85c50e06235a3bbc5d915311c0e6068c5a812f21bc3fe803b0c3e0f5432d86530b8a025c38181030eee11ec3b1889f18b6221a3bbc79d0eee1f1c64e81b10bc2220a437c03b0ffa196c32985c510dd227e300897a912708bc61747038e06132a3fec5c50ca600ec04b82210c1e1ff44c5834507451ff62008403103e1ff4437c9c313dd08861fb88f50c4e05c44c18d1d04411ff633a889102da1ff4381c4d109422362329c03b012e19643298b2d07ee1c0a329c03b0cb2194c1fb88f50c4e260c44d80a3013a121c18e82668ca700ec32c80970ca60d14381898a83cb196433a855303ca189c250881f02da05a44b38bf90ba9194e01d80970ca51c0e2008403103e226c31481690d1b1c0c2ea46538cb228aa2e2c03b0c9e256401d864f012e183c2e288930ca60e8a2e2c03b0c9e1a32106ccc70d4902ee66380ba83cb359c2a987fc82571f945ff8c7081ab18043ca87d50fa601245ec403b83ca227c0f2820d025600ec30580d482573214437879a807722bc0f2812b012e0d1401d85c4915f0794106889392b22e32106cc85112619541064893812e04ac35681e50a7a1b1e21985c50eea31e43cd45c5886620d42e287650f221e5c104822f01c61b1a29ec6450c9224042cc853c841b307c642820d0866180400e85c50ec910ce219879c8ddb13d43c3403b893e35542f9885b01ea002c1a2803b006e04c414d838e8b8b10cc64288350c0215f4457876a8afb0f9460b44338fca1ddc58887c685230b4c264421985b6132210bc57d15521d6431b41e58f1204ac2588097074a321414881e5181a1bb42e2876f0eca308c3bb87730426224c24f88990e9a1d6c0488935043210cc11883ed042d226602483950dca1aa444c88bb0381224e1ca87730ee226a43a6874f0e8e1b9439382f51132217c6ad45c5841232140f28c0d012e04ac37682910b8a127c5c881b1118e1e722e2cc0d190a224c2e288cd185a1a5c62a8c7316e523362e28b91119917163ec87d30faa11ec2e248cd99e21f7c6ac874691271e543ce87990f2e35ac2e2c52b16e507960f2865705222a943228197048a23342b68c85112617143d480250b422f1a449c6450ada1dcc4ac8c508b8b0914322892b041215b45a582ff060a17143b383d519611d9e2438cab079d17164cd8798852332140f2812b012e171460686ad0dda0a443b787950a761f62376c78d0ece14ec3d64291981a1d8c64282910ef11ab624f85410992132c319ca7b14fd0a4619582090362224c35286a90d0212543ef8c4d052114ee117853a8b8b197c2e28aa4845708040d8832b0726038c02486a1112618cc116822b0d4a1ab435386ed0e161afc4c2824f0fde068c52641e583ca1e2250fc5ed0696216a0f2c7830ec607943bf48c780921b44463868883cb04ac3bc85f707ca24d43a681e5091a1dec302832b036217aa0f2c3e504e6025c50f8d570652079250fc5f707ca24d43a6877b0c0a0cac0d885eb12ef12543c2495d94f6252654b8aef0a4522be2138209115e1f1a46bc7910f1a287c3ce41e5948a079445dc10314bd07962fb8949126904ae3c481e5113e04aa0f2c78303ca32fa29dc203036214ea0f2c12b0cbe025c0f2858b873e183a0f2c7630f060824601877903ca1e8c302832b03622cbc352868112c2162c3e88cb90a750796095865f012e183c095846511ae300c3bc860503c922be117853a83cb082424781b1009207144bb86a4812b1ccc04a81e4912f1e4c4ae879890df1f843e28775040206c40718049038a1a9c35f8b2482571e24095883518061dfc43783e5042622bc30b486f999e1e4a41ac76f0f2a2c443df412b82561954346c6490b8b2404438453d868a350c01243e98f8a1ef43df8cff0f8d0bbe3f185c50fa104ae601820d02561dac3e3860110dd083668b83e8825704ac2f18bff0c020832095cc03183e0bbc1a2889702560f9441a412b82561e7229dc04915260242106cabf0f3904ae60187650f2606c411783cd00c222ec09586b30d1a14ec29e87590ea608345054a1194221d626bbc7f106ed0bbe1778762906b) (q (ReplayFast.packedGroup 6 0xe943bf877b0ef225840ef80db0e0e1c9439887870f0613c4025878501d615bc0ce85b881d70f9c1f1832b072613c430287850ade16e42db81a30622119c075404b89e20e4c06c87850ade16e42db81a3033a012a06dc71511be1e0a022c627182a18a200dc09312ca006c3c483e9181a011465e80db07ca1f243d18cb3126a230c4e6401b80361e22075c6f30d06003414486a30db20aa4286813301d6000426b868f10cd012e188856f09e2123c302839306561fbc4ff869d0daa012c37189c30cca056c370850d10d203ac403401b8126259404a83a50ef20fbc3d187bd180e1f341958393042610844ee87cb06b6252c3a6801b0d75108621a842080371f343e58d330e9e1d44393870b01b2006a210c8390cd20094013c499037e01fc563401b8de21f2430289610b1a17ac00d84210366009a1f7c0930ef21e0c3c3853107de1d344224679803e114c30e8d4887df1dfc3bd83e50dca1c541958393138628ec1f74669803e114c03e846f1a5a002c30ec2b9044912662d18145110e12ac15c8524886b114405b82b70b42215c4118c5907a612fc47681f10a410a2e696800a804f18141bb80270fe1025e2478393065613c4379828b0e0e1cc43ad88cd012e10d434384990cf5036e3c180db19cd01161f487d90f3a1a5c60787d10fc60f94109853109e218743a687150dca249c02288f08b1b1f343e589dd10be27c21f7c53109e2219a198c4bf11d90a3622983308127025404981e38cb20d7c200840310362702049c7890ef6078c3c580930b1a1e041718c0d0b661dfc19583e5072624d43a687470dca0a3443d83ee8b1b078c3c58093012a1e543c887930cd20adc2c681b710ae18fc0058b1b00fe0f544e4893503ee1d1c11486788127078c04a809308c2117406680d101a6163a36ec1bf136e05f45aa803e8b1f06dc5a981dc85eb049c0ee40938f121dec2c781e30f1625943c0832b181a16cc04a80930f7e345c1c989350e9a1d1c372828d10f60bd41f7ca3b115608c41f740938b66024c3bf43ed8c7218d4114856d109d024e247842307da024c45589cd045215b4237884f001606dc31f40db88460e4c1f2832b126a1d343a387510dca1bc4146887b0e1628ec04b846b01b611b22c7c1e30f1602543c687950f221e4c33481b70c7e1b743ac8749108a24d429383d51062002c2c781470476268a36ec8ab139a08a42b6846f1a7918fe2558b2a87db084c1f687c10c7e227a1f6c3e5126a1d1c1f6887b012d19a63c88d6b0f2e084c4e6863f918620a21f6c32b07ca0e4c45e83ed036606d41f7c42307260f9419589350e9a1d44372870b118e22ec334831687db1a043a389348663007c03e83cd07a60b444e484bf083207ec05486dd065e0af4004814a865f0ae40a3800a84af230c49a41e3812a25d432a890116ea19544ba8c490c91072667387a282eb127c54140bb88a6114405d40e9848608aa05dc02510e208aa04ac03b017603a43b185e7087a303420d809507ee196c47a862703fe05d43ca87d914161d6c3548b2e82eb125448a85490f09055e3e885490fbd02562f385d9087a303421d843f08ca106c1d28095039200943ec87d702ea33cc5b48b6b0c720fb41f787590e921acc3998c990d061a8c0ab41c9887a30342ec848f092a072400c878a83931e0427f86ad0f0903a63c18763007602ec21e841b01d2196c1fb862b03fe078c3bc81c903621eb43d48575165e223447241c98bfe07220f1c65b07ee189c29381b1181a07942a1896503c61dec19586c90eb21e2c6b6822f0c7d078e2c2879281d300ec05d843d083603a20e4cc0d06561e1c4d4878a81d332140d88c0d08ca0e9404a82570f5a1eac5b4822f04020fb41f78a0b0eb61d6435485eb0e921acc198832f06a61ccc0f181c90cfe03a43354257865606c460686c90eb2282c3c54095990a06c43ce879b04022da41178b6b14160b2c3ac87490d66025205dc03b01761e0c12b87628bcb13fc356425784ae177c3bb425788a6114412b864f092a123401289150bca1e1248ac48f0f0117962a485a3188a191a12bc77908361d8c3bd8789091e1dfc2f285df07260f9449a8a8b0e9a1b94378825706ed02ee3c18cd3017508ae32a85990c8d02ee3b1803b0ef2106c05d877b0bfe0cac3c58a11141502ee01d89ef08a6114448a8779036208ac32789fd0cea07fc05d87a101c62cbc35386bf19c902ee19585ff036202ea4fec64f13fa1ea46bc80250452191c2b685a31ae527f619589fc84571f143d5822b0fc1245648a876293fb17fc106c20d13f924563bc85ff153200ec4f787790caa114c2288915004a090c32849fd8402267e0d88b2e922b06c43e280250402267c2cc891483cb13fc0f249ef8ec61de43bd81b10bf2184419586810e8e2ac24e2c025037221c467185f292f317344bc85d2938717fc02583e706b126a62ba8a2082bb17fc0ae40db8c0a036a115c5ff0455024e2fa8092931718c44c5499f8bfe296a469c60d11a5021600280848253196c09448bd8c0a22f249bc243126d23e606988f891770e4c45d43eb8bfe0faa441c5b31105264e0dd8b7e91bb2fa446e46d38b361b4c2528aeb1152191422b89929337166c32b8645087a1294223864701a6264e45284ed004a063c2928c4505a62e02147c5ff051d12de24984b6913317fc44c453b8bf2) (ReplayFast.packedGroup 6 0x159e0db801b01b61e24606863f0a7a17b41a6800b028e159c1148bcf056e348429285270ada1e2c31b85c18eb21d244224567869a002c696899d00ee0f241f38d208a7b06dc31f819d001601fc23783d3056e2f3a1dec5670452006c29e83d501b60ef460685c105121e2a2e0c7590e9234622b3c01b0a7a279406d846f1632026a29ec3bd0a7a170400d80db04523214411834b053a17c42f685a9181a2f3c2b380770792306418c827d002a04440b78a8d09de149c2ff8c7504261f922ffc47b0c6e1d643a488450f11159e06d83cf14f60be41568567001e04ec08881fb07ce2a322b3c0150ace13242678a6501e6028c0fd45c18a7a0ef42d4849906960a742f888310036170403b83c91042179460c8319002a09f409d811103ea05c458645e595d233a22e0c5f1106207f441185b5828201742c7453d9062026e2be809b12890ef600d80db093e14f41fc89e512460ef46548ca10afa0ae460e453d90622c9c29e85b500ee0f244918d208b6b2c9c41883cf056e0a2e5e7828a8a7b2c9c418857d001505be266816f0991126600d80db05b110d6197807d08de0a2a197c01f0042187216cc07d003e06dc11d858f03fa05f423781f713ca30241978ca5051f004411340db8cb60fdc47a8045043e206c16c883f090e349c072403d988e0a3c3e6401b803600f422680db0caa14f206dc01b007a113401d85b501b60d1440789450ada1e242e08435060a311c3c083cb1392126410982c7025a2e9a2e0c44d047a1924590860b184d16d6226858d8c9e15ae11e864881b7006c01e844d00760d142be80db089a08f44a2846f01350bbe17787d887730044007856a83cb06fc03f84730049058616f8566807b00f41dc8160807b00f40f285e507721b1a2bec4a3168114ce66681fa886717542e5818b03510ee601e81e30ef21e241bec57d0efd06760de8a7481530e643bc403f8ed61e441008b2e807b00f401f803b0836006c1a28c8502c210cc054819d183e127c41a85f30c0206bc55f8c96807b00f401f803b083602a63c580a90f2217fc0ce40a98ef202a43008c2b04ab1d8433b88850ec506763b58ad30f7d00f601f801b007a05863c58965187e3092054ccf30d421dba01ec03b0896127c2a4886f124233e401e81b90772133c413816d140900fe0b0803f04a901660a581f8807f06dc00d8533033a0d1459884a10946002c03f8059007e0df405480508af30f4c5b083cc8a67058400d853304a915de3ee8be30fc114ce59884a109462fbc286c059001505860ce81610f161e0423d878517c61e1a26cc3cb061a1004193446788ce1f4a26bcad70f3113563ec87d10fc61f7c4418be289331f4c02587da892f1f2446b87ca88cf1f542948994885318b4170881a82c3067400d84290bde128425184670852128c25085ef033a006c005837d0802100c40f88d91036224433a8b1f0c0e0584268437d80fe0d144188b1b08960df415e803f00220142233c00b00fe119c225844f004a01fc1a2805908e708e401f81f7014e0142233c345070e0e24479830107a510a6598801a84ef1bb43c141f3899218b413b881a833b006c0f98611033a12ac256800b13da01fc0988bce884305b408b43ef82de045a1f1c345070e2c541e5419d83e60f8c00d8345033a2d041a283eb96de002a0cec611068a0ae40ce8331164e0f4469d8077028a14940cb8c4b07cf05c411341f380361e240f983eb0bde200c03f83e7026207ec4d9894083e707cc1f5cd0f00890f9e311881b05622c6a0f9c3450be60d140de81bf00160ae40f987fb0c3e1b6a0f9c671085207ca1f1c01b093e2cc21d2c9311205017e02f8ca8862f19e401243158cfa0c5a154caad1a5d0a3e3e487cf0f9613d4691428d8f261e643ce819b0f2d0a2623d863684ab1e243c582518b821e0a0cec34b057213646198a9718fe2d5a0adc4531a91055e008800f0acd0386167827705b61cd206cc4cf0292132a02fc3c103f1006e3bd801b0f05000e51d828f04a2000a00dc77f012a006c02f81570ada1de40ad878901b2203c2288453004a25d43c340d987ca0e4c57185770af21c1c3a680d906b616d429c853708e60384404415b8ef2056c3c5842307ca239a0adc0950036017c0ab856d196a1f9427f8c6b1376056c2a087ed04f9055e2b681e501b6055c3f1847b093e15240ce415781b615b4258856f0aea220c0ab849f033b147428f8a7b027e051c413405f80be1dfa0bac17d029505761098a2e81371284005405f812a006c3bc805f0e9a1d6c2ff809b0c0a23bc3c5409b81b61e2464182130c2d017e04d84f50efe1de400d84b100bd04ce3028289092d017e30286e50e3a1a44482805f07d60f8c02a813302b9000e0d9800282bb046c00141338c0a0a2412a84d481371dfc3bc81330136006a0adc4ff02e904ce04a801b01b61aa43bc81330f861f1427f89750caa084c4808b2f113200940d785ed051904ce06d869115c61f844ba865500be24040298025047a01f42c7409b813607943c3409b8f120f9449a874710f6026a075c4530482192206fc5b91272093a06dc64f0cea025e6b3881a8037006c3c0409381be11b200dc77b0f061dfc049877900361e2c21185750dc6025c27883930e2a1b94354853300920572049c0930f0d012e18a88de80371e0400d80950c9e011468785270126))))) (q (q (q (ReplayFast.packedGroup 6 0x20c400d83bd00150f0610e81ed16650ef63318991060a30220f2c8310b3a2c9c69e417b803605ec2378933012a05ec0f2833108de0ef41e08cd705310f0600d8cd71032002c2f983c1077e21042d743bd80360c9621a8aa3004907960f2829904c20d2c1e541e5864a05ec04a83ef0ac211bc66b801b1032002c14085f3078216bc1de81e50c7a01dc1e481f505c223121f7c46f003610d459383ee87eb0b2442743ef85323374164c59f004905ee00d817b094a0b2420083e3925224ca164c01b106224ca0bdc17b00360b244188095064a25142f8834b05320a0400583c10b5e0ef431e83c907de10a21e0c4ed19ba03dc4d143678cc6264456a85ae85df1e143c582e78ae21e1a02fc4011036207c20187fb027e017a164c2c90be21ce42a782b10c5a34c41e742c98be60b2441e82d98aa218b2167c5290f0907ce2748b4709c9025600d849d16620254330801b074621da0a6c49d0532053442d4095803613ec24e8095030a0a4424e817b03e50a46182830109c907ce41883cb06961c8450f418589ce0c242744095803613ec24e8185007602520c2c01b093a05ee40f8b191289025624e8831012a01dc44884cb099207cc636814d8e4213a204ac3cf04ce0b3c148403b8a92109431984c88037006c04a843d007608f455240d59ada1e0a05ac01307ea02d204ac01b012a10e401d80d508720d145b88b1507a6197c1cf8b31164232bc18e848881ab006c04a84390076036c0bd839f07c60f5416c814d04521e240c280d50f1506160c282ee829b025400d84390076036c1a28b71190a05ec1cf83e307aa0b640db8c47162a27940a681f509aa09dc0ff847b007a012c388861285b3006c04a843900760d1406d853c82f70d1421c8b71162a0f4c03f817b16610b360628488851313d448141a78fca1f3c3f0819b0fb9061612b828880971f5c3e7804b0fc1057e0ab83e6826f279415e8136812f06fc45b4095812e025209bc14103da209204bc15f012e06440cb81950781025e0af8239012d038632f85b6812f04dc0af8023053e025c00d80e10cbe061423c860f09de069c070841b02be007c01181b7051624244f081dd02320b343c54185826e057c011829f012e006c58480e10cbe06140d3801f00462c2432f81b7051624244f081dd031a061c0fa81fd05b217420d3c14505ce14541b38d3900fe0fe20c2c5d30b9606140d3851511d215a41f382d305ba07d458f85ef0be206f462f45158a8a26d4142807717e20fe21e0c1b70ce10a3e57481fc826f057c11c83c109de057c011829f012e006c58480e108de04dc60283f9012e006c58480e108de057c00f8023036e1e2402e88af03ba04643c1877b1ada1e143c0895916b61c6a09bc01f0cbe0a3c4f28137034e174419d8c4a8783057c04b83c100350fe6427818100150f0600f8b090cbe06dc11c846f00ba07740c6818703ea07f42e682d980ee0f9a0afc01b012e2c245b685e502be170c32f82d9004a0c143b383f901ca1834244415f8036025c0708b6d0bca006c584865f036e0b64012831d0a2a17440d48169001e057c1e04515863a2c2416c865f036e145447485ff07ce0f0607281fb14ca0f041df891f128a099414e45ff9362210c0048025053a247a28ac5151369179604b801b161203843c48c030cbe303416c85e50452009418e87e90ada0c143b383d504262cd43c545e585b206dc32f846f00ba07742c78127004a01dc4d2831d07ce089c0b485d48b6f174c23c860e8b6b27945cc45558f4e1e8c42687aa877b079450083cc87770024519428f890e32bc07283cd014626b20f2c831028204dc5cc800a81c3025c27f801b1612197c30786ad01c210ec21f8475004a08e4145809b02ce24ec0f2428b870222ba0b3c1b7128a026c250807f051e2c6a070c01b012e197c27f8b0905b20384011831d0fd20c143b383f507f227942aa85d502ce259c42e825f04f9038600d809716120b64629846f013601744574097812a006c1de843b012e0eec4f281b7179e05f204bc097077a106c606828b0f1616d462380e10f1116d614583bd0036196c315862710360b4c58d89e108361e2c0db801b087e10ec2db83d103d2077408c8277059b1e1446b8782851706dc00d83bd087618fc5e7828b127e12b439a40e18b8230aa04bc01b077a10fc21d85b700360ef421d80970b6a179420d8c0d0f1630ac3c487590e92211429381b70be60384250860d01362c6c15e82cd0022031a2f2c01b077a025c2da841b181a1e2c61587890eb21d2421f843b108a149c30480e10b6f0e045e788ae81c3006c1de81b7087615f42f984a101c20af458d809a81c3004c08980e109a10a3e15e817d051d025e32d80970c5516d624f828b80360ef421d81b7128a29f431f83c50515159e0b78813099107260e487a48933279405a43bd8036036c1de8c030f12126460685670b52311c3c5866506960d3400585ff069a16d41e483bf0b6d16d60db85b503f916de1a5829d069a17b423d81b7079e01dc2f28c19061e0c6400a813b03ea07fc0b68c57177e1d343a781190e3a24c413b85b711d519962b3801b01b60ef43c58c47181a19942ffc2290bfd19964a28567077a242400d80db0f1606dc3c48665001603fc07d867183fa19a657481dc8ccb11ec6238c0304d20f2c1ea87870c261d3c49882771205) (q (ReplayFast.packedGroup 6 0x20fc58d41a7803602d425484a70bde17b402f81e5034e0c1c005802508c201fc1c28472834f006c05a84a50952129c2f7805f034e008c185800b09d601fc0e8817483cb006c05a84a50952129c02f843908760a640d3c1a7114a0cc427541a7834e0094275800b031a025a0d3cd370322025c0054121803e0792070c91d0c6902d602f801b016a13f414680e1001206f44358025089e01f406982e081c3006c02f80b509fa0a340f1882301c2162409089f900ee069c21f81ee834f0f8c0d3802481c3006c02f80b511f213f414683e301c2002c01280db012d038627e828d000e00940f8859503360382146c307061613920a0c2dd076d02d605a805f003625142f8834b068a0f144a18141003e034c0fe8d2d01ee16bc5274141804a05040fe8197053227ea0f8c46117ae07ca0f7c0d303de002c15c8a71139206dc0fb41ef81a2034c36e41e5903205d60ba81fc834f167c0a28525012e29ba0cdc18b030e139a09dc47908fa183a06dc18d0322139a05ac05f0036302c4a281231045017e00d805f016a04ec06d416b8782002a09dc4a50bda04ec32f84fd0046164c18e87e881b7006c05a84a50bda036c09dc3c11265036e02f80db003602d4252849d188e300c25484a70bda0fd4005807f08de20c41e9822907aa0a841828301051a13bc0d3816b0276184c425416b834e04340f7413b8e8e21ec3a78931188e0d9a05ac05f003602d409d84fd0cbe164c18e82910ba6172c0b589e5090e32bc1e7413b8036017c05a8943033604ec21a84fb09de0d140de81e501b6048c0bd83cf00ee0ef411481f10202040c0d3c3bf0f561f9430181a6877f300c25a81ef188e0efc53187e2877f300c62383bf108a1d3438a840107dd12d624c84b5098f15dc3e744b5988e12d456787e2896b180c31b87590e92084c62b44999ae61ea21dfcc470b810ef600283bd05f6234a09dc1bd13ca0efc09d81fb02da135221ac94300360fe405a44298e9a1b94482877a8803177c25a86ce87eb0a5c5b8436786ce18dc301855486cf1f8c4ca87d083cb079415b859d1aa2208c4f283ca816b017c00d80b509fa0d9c4a1800910d6009403e8579068a0a6447b436789fa16240bc8121093216d41a28298824304fc2a3851e816b066c1a289430012006c14c80b506ce048400f85af0cc50d9e0cd83451286002400d8299016a001407884ed06620d9a0cdc19b12850fbe31b81ef163a1e120f7ca5d0fa102d600d805f016a036c5e781ee864b14c430a42c9853213920f7c43507e902d6411801b064a13ec02f80db016a12640f782c91062341c012833b15450b26164800b05721d5a192c05f01b6006c41180b509320fbc1f1846f064a002c2a682b9004a167c3ab43ef904607be19783ea80bf006c02f81e303de17b425484a5126601fc41883c107a612fc01182ad08010f0603f83ef106107be00d805f09fa07bc1fc83c084cf272413380c18022271a02fc01b0782008c06085ed094e12a4252800b00fe20c41e982d100be106625f84018832052c0558b1e80bf0f0406085ed003612a4253800b00fe0f4c180830510620b44252802300be206c58f89b1008a1824146c1d109d5079615b84c6833706f4600801a8333311c64281e4818310040f783c100be08a400d812302f6061427d8c0308520d142638c470f160a343c480c10332338468a8d2b0c06066a263c59d10ad10a60de83cb07a612fc0f88b328803017c0f7801b037a17cc1e08123030a05ec20081e9077e100a146ca0f05190b9e173878488030f3c0de8401103e206c112c13b03f507be02f83c1104608942f981ef00150fbe6a3892887c707cc452885909cd0f065e7805e8663065c2d74225869a2dba02fc01b00be13f40f1846f06620d1449988c9050a0892198c05f03c611bc00d84fd12660cc42c9818509ca0a4c50a4331803613f41128009037a21ac012807d05c307f407b829909d108960f1846f003613f4198800b06960f041708261044a0f4c2ca807709ce10640c382df05ae173a1e0c3cb079a01f40f9826100150cc62378325136a002c03b882311110b860f184bf003613f427484e50b2a2d1c0a5807d139207e2140c2930fe507963c587890333184c3a3887b0ef61dfc3c38b3d0f0905ee18283010cc5025627d814c80bf006c04a805f068a05ec0cc846f06622d5c4998281137e0792142c1bd18010a0600d805f068a06642378933012a2d5c0bd8331064a07965a084bf00162f5c13582d108322bec4f5814a8333006c02f817b068a0254200881b03320a5c1c7893b126607920ccc401166212941f1417b868a20c4499894480bf006c02f85ef094e12a4005807f08de20c40be881e80bf05ec04a801b0332017c0f2846f18061e2c3c480c105020a4c005881918020efc4e481f6850302540f2801b00be1e24237802300420a041a584c716ae09aa140c819001617cc1df81f703fa07fc09680f709da15b45d3878483cb006c01180210802207c1428b190be606f40df88191aba0a4c26384d880bf26fc02f8330833305ec1f783c1012a006c0bd81e50ac20fbc1408831001620642148b6706020b841e78077002a04ec0fa819909ab048c5df4429877a006a1f7c02300420d2c26383ca8783006c0bd8831012a206400583ef06020f3c1fc84e10782100e304862a87f3048c0c243ef82f6) (ReplayFast.packedGroup 6 0x14b40d085b882cf009c00d81251775053e27d849d03e50496417814f004e006c0b38aeb094a168c092860909cd059e013801b094a168c228844d0326063c5348b630a49053e2288027029e166400d822b0caa13f40c48978829f053c013801b00b20fd4327816687eb1e043b18c83116a1e220a7c0270036169c02c845308a2113427d849d14260f8c0a78c6d17660d2c0a484c902de193c2f9815702c23442140c62b0502189a130c26107a5047e121811f037207721f7c7cd145e1ef2019c0330015098618082610af10fae66880cb0c990f1611f8bfa87830cfc1e68a6b15750446251811109950c5e44880150c5a05b42654281931e2ad20f3c7190c55075e24e829112b613240ab85668317240c3f0416b894e0a040124159893a09e42be83ea826f129c09b4081867e0ff41b8403d8e7e21f43174027807a0cfc040844d10c62ef414b8295004e056441581d717cd05665c582bd0af200445a44027807a11345de8295052e0cfc142816b007a0cfc415819d004e06fc0ac800b105e18720a7c45108a60a4a075c26113bd02ee2c88846813702ec397874906b5020601e833f02b60204252859b105629f44a2800b05721bf43958b4d01d22e5c32782751a69020619f803d02b6020424e8a7d0782002a040c03d067e026c54f80eb010211442298c6d029e0fec68980250c16059a0a7cb1719be20ba040ca9f031632dc253808110e217cc32481cd0c1213a2075ca9f067e00f40ad8945094e2c5c1fd8734813700f4075814f0c160edc0b38b75013600f20a7c33f007a056c08a82c306d60dbc5ee83fb14d606ec017814f08a2114c01282431975053e003833f0af235c40118847029e06ac2b088b881d700f411e81b7062e182c1db80eb03cd0c5e19f82c306d62f74408846e83cf00940b3c2431765056e0dc8c008273053c63340bb91a2240a04dc3b71a9e1912025c4930f9e1dd40d2810d040206c4124403d8096193c3c480bb007a127c53e833f14ee012c04d864113b6002a04dc04b067e127c2f9864f0136286c13c873a81770cfc01e8a770096193c04d86550c1609dc08a82230176114422986410e82344c1ea8b9707f61d142f784ab162e002c1b78025008200bc09c85270d120d6c388876c8177012c3278493067e29dc08a865504ee182c04d80bb02ce32dc54f800713c609d459383d302b606bc2b683d500c230a410986170e9a1d1c35486b103862d7c0f3812d100a149c567416781760cfc025864f0136088c32a836f17ba29ac53e83d30a2e144428d864d02e6090c0d540b78486193204dc23d004e067405b8316807b012c32b8655007a026c3058166877f0cfc54d4167842617e419f816706d20db41ea8c770ea619dc15487870a5609dc646878282cf0dac1b783d5008235bc1b3409b8096193c19f823d036e026c03f846f115a11444088166807b012c32a864f188e00f442282770e21062e12c8cb682ff1f5413b85bc82b30cfc0ac403d8926084c01e415988a2168415b815907a612ac63040bb867e324c5cb8d088097012c5a680bb0c9202dc5ba40bb969a091405d880b0c8902ee122882c8097012c2288649047a012c2288d6912020cfc322830507960f4c03083d50c9215b4114827703321e240bf8c368097012c05d85ad16ea191205dc04b12e202ec324404b81d2012a04bcd250edd012e4b6833f077e17cc00f856d032e062c0c88097077a192422689e1036e2714005822304ee06641e08c470ac2124c025811513a208240b9874d0d1200f45cb8715008225741368aba878309e4519860d17b90efe00f856d032e2d1c0c880970c9211342f78afc877b0cfc1fe862b0dd22bfc1b84097812e257c3c4878704ee2f943c243b788a2229a1b3c5f915790b862ce8d4c85270a640f9426790b628cc089801304f9088632d860e834f196c11041998ee61dc45f2877482930a4413081f28283006c0a0814882b70d2c15c8b5c816b167c292408187a60f2c04f808080b3006c02280b50042114c120807d01d62f9c552864f00b206f413381f680b301f41208453003e00840ad834b079a099c25f8058816b011400d80b5036e08f417081a7000e01fc149809703ee11445cf80250c9e009c0cc42e1847a12a40918ac509ce07c63048646834f011411e801b034e07c422880250c122eca0d3c0450036069c22880250b4e002c09284a709cd0b7611f8bb283e3006c27d80b5052624cc05a8293003601140f88025008a006c2d2882300160a044a88b568527006c02281f1000a0d3403f8831004a0f4c2d282b7055a254420c41f1847e2dea0f1c1e30f1107be3c88a2f0f31078e3c386130ea6310c3bf41a7808a006c499800b026e0f8c5bd8024826f169414984e4816b0114552801b087a195c02fc8a71071011600d805f016a129c25484a5008a01f40698120808b04dc02281e3003613f405a84a50952129c2f7805f034e112c499802504722f820d3c46108ba002c17e830b00fe205c0ba84bf03522b0419d85ce833303044e48c68808b006c05a805f034e136c49980450896314c4c94045803602d40d381371266017c22e8817016a006c252849d126612a402f845d07aa066440f821d163e26c43048044826f006c05a84a5094e17bc02f843b126601fc012853300fe00940f782390182025c0be813683df196c1fb881b03cb))) (q (ReplayFast.packedGroup 6 0x254c43e863c891b12344b084910fbe25bc2c886330e3d18f62c2810d0bfa12ec136878b0f060dc44b785910e3e17b4319c28d035118be3188a0304aa31922eac65108922b722adc64701a61912288c47f0a86156c32c860f1312154c46d83a30ab626242a9854311b619643bf85110ef105560aa87b088ff196431386290156183c317801502d2175423f868c8c5f196400986328aa7196427f85530c5e189c31480ab02d20054319c2d7086518be2a9865909fe1754307862708fe232c346461d97da281a1dbcb8f002202945bb41e19302091c24180210645037e0d280e30bb215bc1db80df0e5e1cdc39186770a1607845dc41d78c56075c314454f96a22d344b141ad8a9e06b21bbc75b0de20ddc3bd46178c4e28b431445ff8c5218ac2af89868893111c22445fb869e15f22f5c64f0c92191c66885e5861608620d6c49f0a9221d431380ab002a05b40d68a8c8ba7127c53f454f8a9e189c41f82db05591126224802489d31a1435b43bb893e132426589490df608462c383050a3d071e4ce809d1a5905660ac8a32821f06142748a1718da0eea084c5fb021e071c08481c1036a08443ff44bd8cb6189a192c637166a1d641ee87490f6e0c943d842ed87b21dfa155c5ed0a3e0c1429142718a3e149416982ba84df0c04292415384262ca209ac239159104be40d8659081e0d7a076c021191500b6247826f04e21c741968601132e15d425e85eb0c6a03b43ac86b90e4604d41d7802d05da19ac34f86d7055614a447f8855025e054a2e8c7870f121e0405e87828b9f15d457b45cd837a0d3c60045b9915216e22e5c8a9107216e63248bb312d116de196877c87ff0ffc00d4595874216541b68a611985083e00880c1041e07da2dac14719a9030e574805d018602b22cacb891785164e14681f288df11bc3bf458b8fa21ef420f87b08af301c41e8444b82620adc22583450796027c2ce84a5137e1cac41d87fb11d9126e252849a88b7180c1bb83950ef105763d5845b126a2b340ae45778f6e1ea43e187e1072e107407183d9066f0cdc49a44b5896a12022b8c98d0a4915a614a873a8acf2e5c69a41838c6a060c31c4561804a111c5a7429985322244206821f0c55155632b860e84430e7c110450792ca141a2a3c521102a1744134831d057514f604380e7015914b61fe804488330f5c3bc4263942e098c27442cf859e1e021dbc56f05110ab62a4849f150108b63fd862c81af0ab440e83b6817f019c06b822d085a015c20c80be8a2f06c444a45158c062b9421588728a231364013877d065a0f5c3818a550dd61b9433b874d126a1e244b98787172a08a45dc44d98f160d4423288fb008a1df419683d709ab107c52a44bf8902122425ac0a501c906b619d80ab0956133c16d825b035a005223eca13052a127427d8a3d01e2099a23cc3a1125906a63f489790642004c0d44473801e1052237c41f0f150b263f2841f0f710a46075892505220b2222dc7a10f560f643cf44538d2e009c0b5c45302d61e32229c16b1331114648687a08337066c467444d804606a221ec65f0b150e26222839f0711104e0be8b5503ed10061ea8b0a844b06f411243db952a0ff45394235873a0cf411a8862805f0cf41b78bdd005e001c4318d0307150ede3158551130d0cae1d0822085d3043427b853105d1024e1ed809285c31e4c3d883d70f7905de0bb87b90f8a0f5c3cd42af81521dfa156c65b053318a4313821d130d09ae14882bc8457034410cc45b004e11820ebc2df082505ae196832b0f3d059e0e487ac82c30bfc1858488829b03f42f789d90a3e0b4c292413984260f7448740f981f217c42f7818509ce167c2878a71004904de013852501fa1bf45c18023003e2ed2092c3870716115422b8037001600942d189d880f7354c570402780f610f432b8645004e006c1db8d4e816f151c4e785cc8137168c05b407b804e04940b3801b00f6026c09b822a81370494013801b00f602ec226805902ce026a067c8970ec9026e2528be70456091415b89bf1a960b8203dc125004e006c05d844d00b201ec27d849d03ae033c1a285f307960f4c04d893c819f01ec0928027003602ec0678137804e006c24e84fb026e061442d8a7d0e41033e013801b00f613ec0b3802501360d2c1a6814c8137009c00d844d00f613ec0eb849d024a0f2c1e984bf02c201c410c801480f7009c00d812502d601ec0678401055901ee0b5812500f60914324407b82d60084013801b00f60d2c1a6800b0532182447b407b88a2190c32a816b0042113401380590036059c0928b5701360f541e68a710dbe1584064807b00e226444998223001609ac15781390029026e2b68027089a01646238c2901361e22228c16b024a0ab6122864c82d705ac013801b02ce04940f1c8a7004905ae0138167003605ac2f6834b069a009400581230c1206120b5c02702ce114432a844d003604945ab816b03c60f541e582ad02f621c2156c561004e01641e683cb004a002c1568075002a088c09cc1ab0271078e013844d0caa11441148c471806078a228c0270036059c0928b450c991136092864f0c920914013801b024a193c4538167004910d6024836688331acc63741cb80fa15e2067c345019e032c13081ca88032f5427181cb1322264c5eb43f5947e1e42115c97117cd068624686c88327) (q (ReplayFast.packedGroup 6 0x92214cc28513be002a13ec3fd067e0dac54a8a6b17d509263c085fd0a521ebc3c1420f804e1e2a105c27b11222eba0dfc33f004e01fc0df8831146e11742308b7902e90796013852d00b218ac40d81e50779017e02f864883c32eb44c4855f160100d60db823d0ad6191c1858cd10b5a2e4c0c882c703fa087c01a808283a7196c14c417f89fe25fa0b0c7f904260ba43a640cf855e0cf410580cf0efd035606a863481db045c2108c9e819f0abc19e834506920d1c2f680a506fe0e04222844101da10f41108593019d03b60528441088a0e041578349068e0ca407684fd09fe1e2c6748bcf04f903b60528441088a0e7c15781610a020ab40764161814a1104222838106fe0d241a387eb19ba21244c840ed855e0e0419e834506920d1c067c17f179e33a2025c04b0fc102961cf82af014a033c0b080ed179e0a5c0e9416189fa1fac1cf89910706016c304866302ae058417f84b481db13f41cf80ed0c12055c062c0c5171d033e05287eb02460e7c157833d068a0d1c2f6843d044223dc0c284e7070615b44c883e317a2065c19880c50452083c4f481e10f16033c1098049064a178c1b38b13165e0f745ac86a7033e1eda0f0c229041e27a442d83bb0206149c2a581e107aa35043a686a902a629143b2420f93d21f84610804b0eea178c0d2885b0402040c12440a5873e029432f865b068a0cf4157817f0f1209dc1a287eb067a0d241a385f10bda0c643cc879d0f2a15d456785270a56083c3cb4319868a0cf43f5827713d20d241a385f1065217b418c83dd17e61edc3dd8575159e149c29587b5041f051c587851f05562c5415d85b1032e083c1c64319809209dc49a874d0dca1aa41ae815304da040c3c187870f1615d42e889ab159d0c3e29c8215151d05fe4f4812b033205fc49a874d0d5203961098d6f165d02961cf834707ea074c1c6805b014a055c0848329055e0cf41cf860f068e0fd41c6805b03a602940ab84ff0f160d143f585ed01ca003c08b862504fb0e543c140e581ca1724244831f082d055e5c783b701c902961cf860f09de0abc19e89e9068a0d1c2f885ed014a1204242830f063a0be418c82ff195e2f14072850104fa18ac0fb812b02ae05fc0ccc9e90f3a1e543008c9682ff0f745f987bb0ed2180429d40a5873e183c157833d068a0d1c2f885ed11b202940728489063a0b5c28082ad082d02961ea84ef081a029404f80ab091205840fb830f063a0be4280815793d204ac49a874f1262055c28e852702fe16f4528415793d204ac0ab84cf02061e0c5288883148a06621fac29b05f6008425f42af867a0d14194840b055e0fd41cf84430c8a21c418481d383a60e321fac33d081608a411e87791aea1dfa157c64f0cae05dc68d86570c9e05dc11486e5047a115449a87530cee0abc1fa8764855f27a4157871688ab1f14524879a88170d241a3840b08ae11541c08ce88817102c19e83450be21924326864f0caa195c0bb848f03ba086c0298789101a1442247c64908161934247830909b1144613b8783055e24d43a68691154e323c6af44d98c1607541c6448f868e0a6c5a3805b0c160e32205c7eb0be2102c2dc89f5091e2dec01281230435123e1a4834706fe115c3208cdc88171fac205864308bf21c414b8662881722a443842bd8efa1c0c3bc42ad857a15742af8891055a042432d89870c56028c5e58484857b17b419e8347055a196c25e86290816261c0b68a8c855b0cf412dc77f041713643bc40378212127c2a4803b09f600dc00d81ad0c9e181c32d820b04b61fac1a38349055a29ec43c86fb0556147c15d85b100220b4400f8197010634b46b042ad868e1fac2a482ad161e2d0c46c89831409082e2a4849f162a0ab4105851c84b70e1c1c580d113ce117c181851c806f00ec27d839d067a0bac01784fb04f208d401b8d1e80771524212825b00760e7419e82eb01ea00cc40c8a95077500ee24f803a84b7127c2a484c9084a096c2e9419b8c9e172a09dc2a5175504be2528aeb0b36251c069821913ee0c1c33141298252042615e89730212066c09d84fd0aa61e0c3bc878b025e0e56300847e857b042415e851086bf181423f42bd825e1de2145c6291306185a084c13b0aa61e0427e8783091e0a2c4b9877b057a1df40cd84ef0cb20e542888b0906be1dfc1ea810d0e06012437386eb0d5e0422288c13b09fa1e0c3bd86050336154c23f428b851613643bf428b82761e2c27e87830c02154c0cd8b0908fd066e15e819b05160e7419486590aa604ec27e802f025e08d40e788e10be6260c58b448d8f4a235c3d3428b857a0a2c3bd447f8f021d8c28b8782857b04ec27e86591792006a097c659025e2382145c3330ef9069e35f88848337292c3be413b891a1964307813b0cb2066c1d1878b152217544b78970833725cc3c5413b891a1964307851106be04ec1cf818991f61de209dc6590a2211fc2a18553091a0d7c3c2813b0f0205ac4f484910ef61de43b18603041904ee24686590c1e0e8c288847f06be150c0d3801b03362db409d8189119d066e32c848d08fe226c288862b013a0d7c2ac8543034e10fc00d8b6d027610ec145819b07a2129c15e448d8cb2183c288835f17920e741d0848d1a1618ba246c6590a2211fc315860f0742255c2a185270aa61e04246835f0ec604342fe862b03fe) (ReplayFast.packedGroup 6 0x62a051c6351416295a037c3a1081206dc4a289e3067a0d0c005809900de120c19182f905fe215a037c147036e028c04e806f03ea118c42481f8814734b41358303179d026605180990b6901fe2a085491246021c09580e700e2149c24f866100fe04dc3c48c0d140606dc4a289e30686002c2e083ec826f01fc61e412b93d2039c2a48071010e248c2a08527093e030c3f08bff0fae1ee465a812b09ea25140c5872d10f62bdc31b87ab0452071c3f540c38a4e150407382770f0e030c3c140e7810e1e2a061c575159d02b6133825d1465021e05680870c16153a043c0ad010e050c1d140ad8286021c05685410a9201c40bb8527030a1e241ad82130e9a1d4c3728677120a07ba057c34f187102b6067854f093e17cc53b81bb001602b43048a32815b09640e7838a810f248c24f8087167e0cf41ce81b90185021e0a18071124615242a08527015e039c1a1834106c202b4306800b028601c4491854b0a92149c24f84cd020603cc0438788815b15dc056878881cf02bc0a1854d093e25142f98a770376002c13c8a330c0e039c2d0850f053e1b32073c1370c8e0ad443840af9246127c05785f314ee030e4e981bb13a902be2a081430a9201c44918527093e17c41a18341001602bc1b183650aee1e2405680c3047a158a061c2230186039c122853c81cf17c432681dd17820c0c2c340af86820d0c2f88541028601c449185490a4e127c07384c506820d0c00585f10f1215dc05681f1045208f410981d1020204b42fc86150e8e1ac40a740ad84ee02242b685a30b42009405780ad042609dc2fc874312260c4c188833481cf002c2a08277028601c4491854b0a92149c24f860f099a040c07880f30f12021c2b685a30b42190c01281dd17ee084c2fc86150e9a1d3c354893112a63592056cacf0f85021e29282bb00420c0c073880f0446021c12d83d5015a010413e83d90d121daa13ec6890ed1096e3c48a450ec506163d4815d0f41053e64c87628287195c07cc0db169a09142b040db8cae192432385a3089102d6241860b090d01fe1ce833d1472130c4e9407597e61e52038c49f00e20cfc2a6825b00ea2a1a038c9e900fe009c2a4854104b6153424f84fb01b629f403880b5068a056c0058bd71936113c0a74071893e149c2a4825b00e201fc27d80f913d2050c67a87650c260e64024874d0dca29241ab83290309050e2938b3902861d320c2c15b1469050e372802713d201c42a48a990bc2149c12d80f90ef20f9452440f98ed61f143c880490d11036e15b859d0ae2061205ac6cb0fc901fe2a08787003615242a0825b0a9a248c2938b9700ea01fc05a8d3b150902d60138c0d016a1dbc3eb8b910fb102d6013878b0f1202d43b1407f8a9a096c03a802700e2248c011829b01b6117419f854d04b601d44918b9700fd036e19f839d17ea29dc66540b58c0215d405a87590e922ce205ac33f0c6a106c03fc07f11c501d619f82b904f2159a038c54d13ca248c24f8071000a001c1a68075079a33b42ca8439087e006c27d829280e315344f2849f00e2002c1a58b2705722db42ca801b09f6036c05a407184fa15344f2825b1246152c24f87e700e211e400d84fb01f217cc1e481430b3a2f040c2427d8a9a279424f8c39067e0d1400d84fb04fa0f3c287829084fb10fc21d83c3028700940a180b484b7096c02c426b9a5a212442b425b924601dc2a6833f172e0f4415c824990320baa123c4111121082e54f827515f214720fcc30310ad079645981c2837f024410989bc807700ec007418981a60f8a0a4c3d901d7084c49a88b10e7902563df84370f8d013644f85ab08360a1c5de404590a613aa007c20f009a0fdc013800f008a0622026c04d0cb6003c013825a809b0134007801b012a127453e40958212003c013804505010136007801b1266009c02280eb09f601344488317130618b2026c00f003603ac27d8933009a05241fc800f003601340758149001224cc27d8095124203d442d4095809a003c00d80eb0292002404a414989f624cc005882307a229c41e5809d0b260a3433a82950cb60862075c109001e006c0268027008a0a0432d80eb131e18b404e83cf07a20e041a2834b08ba002c4c0899081d7009c007804502120a0432d801b1266013468889210be63024075834b00162644620824681d7009c00f845d11f90136084800f0036009c02280eb0c5a05244c1804c82933044075c109001e006c01382d3009a13ec2b281710805013602680eb124a09aa040c29513bd013618285af1ac6007c4998148801f0424013833f07fa003c4af865b037e0b0c58580810c0e330415081e50c5a149c0fc88910abe01341df841b08ba34dc148878b08f625ec3ac87230f0a2aac3c141f987fa0cfc00781bf010233040f2862d05a6042453581f9041507960df82c3001e02044af8607021218840f284d107fa0cfc6608a6b0416260c0fcca371a8907960538af2837f003c4af83690c162a5203fc0751872002a007c785001e013e0848786801f079432d83fd067e0424013827d073a01fc04083c114d6117451b846116f206fc0278aff0416003c0fc857d029506fe1fe8005037d082e0278aff056501fe0f2827d0c0e0e74107865b07fa0cfc084802704da2fac03b807f00fa082c54f83cb0836117410c8d37060e0a644bd875b0e2a)))) (q (q (ReplayFast.packedGroup 6 0x6c439986a70412024c01486830cf61a8c3498953126a023c11787870186081c07786bd002e15ec43d806d074e2392049c5f903890156049805508d106be0d08ba9148d06866868626814f208c05580a70af20ae462e418f801212b40c740d982da0b1203dc49f01b201ec5fe40bd87d2162c0d0841f059202f43d941a18f6e107c3e14197893e10942a486fb0992084429140038ebe1c2c3ad86f10dca25f41c988cd000506064a281b713c62c1c0a3818f05560602065c0cb0009063e28f8523060a0aea0c0c0c102572f3c0fa40af815e020205cc9510312073a040c2ef004e02040958787007a15b40ab877f0f0a1dec3be87890ae60e5c07181a5083a0ccc29583d908da1c1438787490d7219dc30c83b1075e09341798215017204ea0abc951039e090c069802503a20c1c2754137899a03c45194135860e2542057c2e7015d0206040812b007a15b409a849d08fa139a09ac2ef00be04d4013808102ee27a462381370efe1de42db8a48826f1b943a68a8881030bbc095803d0ada020409b849d0952050466482d310c5050619e839d12aa0bfc1b74137807a0bbc095856d09ca139c09b886308ae194a09bc12b007a15b40ea84e6826b04ac173803d0ada1e2c058864f12a2073c2ad88a906f502c6327860e807b0b9c3c5803d016204aa01ec1350ada073c11e8763007a1e1209ac12b09f6311c27783110f1104ae3c387830ade1e1207cc1b70c7e0cfc4a28a77170a318404183d1146e0094141893e81af196c06b40a1828209f414a8180809729ac2094033826a242c4cb4011867a0e7c050801108ee10142048863177a1d2c503836e80232c2c07c8259073609fc0088b3b199208d419e8389046e02840198af9153e0cf41c4839b0082196c32981dd045208e442c818f00961d8c29082b50d1103e61cd8b0b067a0e7c1c5812b00222c5c51140a1867a03e45b88445088200941cf8a3909de140405084050812101c095836f162e29b42b6859f014b0294263412b966e2cec09540a1873e2c2c1cd80a109162fb40f740f9873e28e419e80f900820c0428080a1052e0a542708b8f004a1cec1c281dd045208e43b181370c3a2c2a09bc3d5080e012c3c08c290a621a2207cc33d073e2aba062c47b0c7502be02f878a814b311c188405f8cae03e4062844300be02bc32b826b014a0c045b8815705f612fa062c657015e017c43b87830ef6031402f80af04d6009c30287850efa1e1c19980db0f12074c094876313d208343bc40db8a5604da062c657015e017c43b89770f05017e02f80af0cae036c2c885a70b4a0c5c22480250042031206dc05f015e195c2aa81a10c92065c06d85970b860b3401241a180be11242cc80db815e14042aa405f80be195c0d08781015e009c07c80db0aaa06bc121864b08861d8c0f281e30ef907963d287a70f5614bc2c241e386660d7c3c141af88920a7c1228025097e0c7428041a18c8e191411f844880bf266c3c080af0cae228c06d805f0fba05843ed40db97b6156c4b6802480bf02bc451878100be1d8c01ec03d0f0d02be06d80af0cae090c122844903c5036e1cf80db0ef504e60d88201121d036e32b80f901b61d8c318839f0742114c4f487790f0618143c284950419044e512878681b708f4057c39f0cae036c057805f0c8e0b743248cd10892111c0c881b7051e2e4a057c8d501b618c41cf83a108a60e440138763027202bc18b878313d218143be8611036208243c28779092a14ac1ee80490d020792057c78911aa0c6418b813901b60e7c1d086570c92111c23a862b0c4e05c40ff8649083616cc0e78cd10c0a1d8c318845313d20e440138281015e044c30681af03622e4c029838106f217cc0d086ee835f17bc0d784cd04da1b443bc43198f060c5e32b831682731e1c06d878502721e0c32b888e827304243b188d50c620e7c1d0845313d2009c30284950362331c10086a5038a0c6409c8788863301243c7413982721de216ec65712ea0b7218bcbb305bb1124324405f8cae017c16e844882f712940db894515462c1c587814702f62f3c0128bf713210c4e2fa87130e9212cc309826d08010c46111878080af0ccc216805706f10c062228af085ff0b6c58b40c780220c7c16d80c685f30e7401742e9860e0c041e542d3926e25aa0edc6630a1a076c25384ec856b197c4ee42af82121e22156cba10f010a7e224864a81930a7c0648004853f33dc0648006853310c411986388527084c565412f8da604ba148c3a1114509f62528a8684d713fc436425d8a1a08d212dc94d177900b620f83d7065a13c409a875b0dca00b41aa42238e2221120fcc57b046218da0f8c0d1135d07be19182fb088221fa0f2c9e90dc21d1c1ac861b0f35073e3278646838f136c0dfc12303772c1c2f941b98bf206fa01ac027006904960138124815b2c1c056418b8bf207920c2c1090bd5053e39d8800828703341f5403f884e00fa09bc4f5191904d630085ce82430cfc1ed407980f20482095c7eb1995039e3018af6818717e46994083836e04d2039c34114c1002e039800a80f301e400540318062002a01cc0390015001e0038082800b0014041405d800a017204dc06f0555021e011801f0432026a03fc77f083a1df2037c07f0a8215242a58923010e04ac07380710a4e127c13b806f01861f5c65a89850eaa) (q (ReplayFast.packedGroup 6 0x15a41c7419990e2117c14b87eb03b60e3a061c655018615aa001c0030ef500a6014808d00d505b6057891b004100fe01f83a50d5504a6280812f0501035e06b8789021204a43c3805f0f161d8c084816d13d2086402f878b0ec608040d8822f0212088427d8199165e2284103412981ae1e240ea812903a61d8a10ccc630031074e0d8850700be0eac3c540d78f12074c06b8109015e1e1c3c28be30f01085e14c81830fdd02ee4da813f18c2148404182b70049019e02f85910176008c033420b8caa223a0c2c05f010215b41ce818504160b6c017420b80be02042b6802702762c5c10542098b4e28e44b584dd177905e6047872f1205007e00f824102e90566142849d09f6056203dc5ef00f502de2c48179093602dc4c68b6510a107c604e80c880f712846308ab680e301c403d41eb884610743c580270ef901fe3bf807f0f16108c3bd407f8ef6009c03f41e397020a6c184851c810b103c4c483fd1036021411241cd8bda0db20d6c629131e075a0d4c1b7094a05ec0dd85510246051c59941859616255411a820b04ea336a09dc33d073a2c2c4e984148223127c037818081d3038c48c40c3847a03a412580d1019a163a049c94701262baa051c8dd0359008e011801f043101a63c385750f05015e02b8c9480cf195442381a905fa1fa2032c5011471015e0f181090186073415089e903d601a43c5813b02da280c02b80a3015e25ec3ae893100ca149c481878680cb01a402b8067021204ec06182a103d627a40b680a30c5a0f54207898902a21824088878b0186280c4bd87590d721d6c38e85a908b2073415089e90bb60c9c3c3877b0efa1e0c3c287f507620a1c03080650d9a0c343b1873b027b14cc03e40a393d2042424f8549140a33e428e852313120c2409e86cd160e2a1a02bc13b00d20a840f589e902da280c08480c3030a028c02b854903e1015e1c88a030f16030c0e685d90bae02bc3c3897b0eb61d743af86f10e3a24c4385877f0efa1e0c3bd8785054e0a941518ae50326015c02a40a393d21e2c084860703c21d8c3c385d701461d8433b8a52830b082409d8069054207ac4f4816d14061e2c08480c30bae0614207881b04aa028a0c2c185182108260c2813b00d20a840f589e902da280c3c581090186183c31181f112f61d8433b877f03de206c13d836b0bda13220f8c49f152e148c212820915dd06164f483730c42183a0b6c4070742196c19585ff06e612f209dc0c301be27a2034c05f00d21dfa06fc13b04f20be2034c64f021227a446e81e10ec601a429380c30f061e1c0e680df0f09047602f81850c9e04240f88b4b0ab501a606187830186193c4f480670c4e26240b68069073a047411a8bef099d04764f4811d01860a841c286cd02770cf417c8c3904b9047612d886280d3047406182a103d6017c32789e911ba07843b1806703fe0f543c2898902a206143cf822900d20eb44e540698bba176c034411d81860a840f5805f0c9e27a446e81e10ec6019c0ff83d50f0a26240a885dd0bb60dd40c282290efa1074034c6f90e3a01941d884e918dd019e4f48629048e18aa032c2a3054e07342ec85d700ce01a4032813b0afe047210ac01308e5030e06184fb03c508462cd86fc82df08f433488ac81b317e43e240c3992a078c4f4849d018609e407a40c3854207ac24e89e9065604242ed85d7099205bc26688910aba15244c480af161608442f9837113a6030c06c83910d9a18ac143864f0f16280c1bb8634842312745838341143103d60818a86818727a4264816f099a22444c480f50185083e4498a0a841b32b45fd420993d2127c2a484c9161e09e45838ca283d727a419f83fd001e29c41e882eb03d628120f8c219004a324432441cd992a13bc08481e3039a09da0f7ca410ec5073624e89e9020607bc1ce810f039a17ca0f7c49d13d2183c45f8279150d072e27b84f30fa9040e583833d0246040a069c4330d1a113419040a793e60b04172831480fb06dc0538024802b034c00a800911f201f400a833f07a609a44a24171867e34ec1308bbc81a7005419f832f057212ac5388b97027e32a40b88aa0814f08ec0ba4021855a184a00ac07d002a324c40c823b02f900560108819067e034c0688811002a29c2010c81900fa008419f81cb01a607f454e8078802b01f40fb817d056234b4053801483cb0cfc13c824917d5078e2fe878083ab0abc3c341c58f9a04243e7402d872600b20c4c36b018e09fa0bbc525060609c209ac021025502e627281350171040e2f6826281df129414a84ed070e07c41c540c399860dc200ec00d0f16030c3a4861100be0072061c027001a1e2a047c00d041e023c3be4093851a0622047c00d0f16017c1768749122101d613c8361150d01b61d0826a803b05dc488400d801a1a9c39f40178d4e08244cf400d802e16cc3a489350d6608bc61b808f108a0b2c29385f903621ccc35382090c2221840e2868302061ca429f8503055a13e4006835106a6006c10b8074801b1d2442280170b6617e40d886b3045e1ccc49a82cb186e023c35386830e5214fc28182ad0a4e218408184f91932141400686ff0412071402083d50c6200743008c0d12aa1e5200ec749126a1acc1178c37011e211416585f903620074364846507520fc200bc749126a1acc1178c37011e21141658c990bf2) (ReplayFast.packedGroup 6 0x1df43bf80db865a1352028c12501b60142092c61101ae042402c877d0102049401a878b187e03f420f8c2b0eb61b9415e41258212184406b808100b20492028c0cf128a184406b8059036e20ac08d819d0956182c28686290c2e087c41f805118ba07a40f681dd15a2148206dc0cf128a184406b810900b206dc29380db0c3e0cec0d681d70a2619ba06dc0cf036e036c0d0882b0c16046a06dc61101ae042402c808101b604960cd80ad09ad036e084861101ae020446880590efa043c3c1878b0c0203f420f8c2b01b61e1a08dc0cf128a0674255850d1a0a053a087c64f034200d2083c0b70f1103f63e181070f7902b61a88017015a035c3be846f002e1e24084877d065a1e1c06b80af06a203f4170810797c61e1207ec01701ae039652a877e815b06dc24e84fb0be6033c2fd80ac819b2584007861101ae00d45018c0d02121e2c61587590e46001c0db807d019a032c0ff87610cee02bc09683ef0552215402740cb821202bc00781b70c5a149c065812d0a161e12065c0cb03e901f600483410376097c59b8370800f003c30880d7006a280c60681090f16039461587590e461ae422c85a9015e06dc1ea86230822103c04281bb095e099413480070a6631f403e40078efa018400383b1026a0ccc09687a90f4e21543d140e5801e06dc07289890822021410e81bb0c5212bc0b281fb026a001a072c00f0c22035c01a8a03181a04243c58c2b11a202bc313852701b6013a01ac1090c9e00d206ec0db015e1e2c0738d7281b70e943ae40cd895e06ea05dc4190efd011614b8044810b104404240b58b3612b4415892b01fa09bc0a6401f819a007a053c1b7025607c40fe409983ea07f410f80c8812f06dc0c88195010607d40f881dc812b06f467d40938a46147c6408305168d02362528092805324d44588213031629140e085e90bc606cc1d883af01c2023417880288113006406b406b8f16006430885f915321d8c0448639045206dc0484001842e1a5449a87510e161d1c34d874d0d5218e41198183042617e40148001036601ac0e183b3020e029a014c9350e8e1a6c31c82330306084c10b868b0d2a0ce41d8802901310246025836d01220dba044c78b0032184410985f9065217c419e833f160e30343be8a990ec6025c31c863505320fb4114809507b224d43a3869b075e2ae41d882f100c2085c1e38695044e00a4044809986ce06d4035409780320cfc3be87590e920bb449a409185b6105404f8832809b1c6c3ac804c80db06dc00a833f033a2e7407c89e307fe02ec5cb403d84f609e419e802700de127c2f981e3024900760a3899d0182063a00cc06d00321f2400e805f0f1602dc01e877d01321d8c679808f0eb22b7c3d28011087a13bc04b82f90d561aa4086826d0ce602442ef84b8813302dc00c801d007a01b43e4861102c2197411187d50a4e03942f6818080db007400c80b70742017c3c586110c0201b432f860f007a036c06e8763036e278c07285ed160e06040a389b50b7e171c0bb8409013202d2072c1b713c600f432f83a1128a0624202840917122c5c4da813f06de29ac0fe81fb047605a45ce854681bb08bc04781b10eb2282c0aa810d0371036e036865f016e0e8402f878b0c02006419e802f018e2c5c503894510fe1d8c20d808f141901b602f878b0032094201ec3f3189e11e419f80f919b1007600e8019055a21143a687150079007600c82ad108a1d343e4865d0a69006605b806d0426017c3c585f90c22043c30080190ec601cc3be811105ce037407280db034a13d400e8a8f0a6e054c3ac875d0ec21d2435c89310cee24d42dd8ac307c208cc118866d0cfe202434c842f05ca1d6c354871d02360ce41da889d00d5054e30082990d6a039c0fc863510121e9c20d80891181039605b806d0f0d037602f878b00da0b9c2fc860100321d8c039877d04260f545c48935166a03840a8874d0e9e1d1c3a9823108561c74498887b0cee039406e87a90fb609dc02640dd84260694144824f0a6e037433d410f816e01b402f878b0c221f5409b876300e604440874137811e067a087c2e70fa614ac13b8ace80e70e841f98c4f067e0794039857d18c1039630082990d6a1a1a05bc0170ef100f646f8780803b068c1874017802e1e0400e803d0e9a1aa40868152807b0a4c3be401d807a0df432f80170bee0d4400d8059114613f43b1839f003a084c15689d10e9a1aa44cf403d802e23443c387810a620c4200ec4a5016d005e00e810f002e1df406784ff0f0e0a4c3a789310e9a1aa427f84ef01ca06dc175803d034a31ea087c0170efa0074067837d087a017c3c5810f17221d8c0db82eb05ce0f7419685f70092084c1498367166a03843a6874f0bce06d40d98231046610bc37287270fde0d7433382530f0e14243c2410f87ba043a00ec0170039043e2f18213086900763be83dd08520a4a00bc35106fa017c3c5801b00b213ec24e8763002e08640878123026e099c12c8a130ada00743ac892e84330df41a8801b09f6005c02c876300be1e2c21e8b90802f0df42f185e106a2006c24e84fb0bee084c00b826b087a0e44087813700922cbc1368ab2802f0d4402c837d00be1e2c3c38763002e067a103c1610f45076e4ce81470197032c0fd41d5920614c43c041d38b4a169c5ea8871004a264427187eb0436))) (q (q (ReplayFast.packedGroup 6 0x43c480d70012002c0018b0702121e2c0db81150052278c008811b13120db40208a6b19863324041822d05ea07fc114898b0eb61d8435486770063241c1f74029800606dc0dd8b07095e097c017800706d5004610e8551027e05cc10681aa801706dc00180090376127406f80010f12000c0db8009037612740848b0705d616a425081e101ae1df43c58a0308b20a744bd87590d721dec199802907aa188c20783b1057e0c9c030830d0279002600087890212035c00181b70012021400584a3106e1c0419e80110052051c04d804d0aad00a63c4810901ae02bc084878b12f61d8433b875d126209dc3c3877f1206149c0d2862d03fe1c32008c4fb01e9002e00180010f12042406b877d001606a4142833d0f0e04244688109059e00d2005c00b000606dc0008789010a042406b878b0efa00c405780fd083e004401487c8806300e421082d9022d00a63c481090faa02bc5f187d28023002c00087890f1604243008031002200cc0144039895a0252008c7590e46000c0db80850c5a00442a884ad022e0252019c1b7043e07a406481dc80630fb46154029801600a425685b508420252014c0010f1204243c581b718561d643b087230cee00440ff821f005207f411481128053000c0db80ff167e0332008c961000606dc04281090c5a263c065400b80021e2408480d70efa000c0db8119024603ec07b85f30e020cf40058011012620740e8899c802300443c481090f1602bc4bd84970f0e12343ae80331262119a008c7890212072c0e284f50f91002e00080d7000606dc3c480fb0be60cf422c80f701e2048c042800902122eb40058bb10b520a74310855d02560c9c15f830c8017000c0db806f093e06ec0a380928003000400886110efa1e2c014800b017a0fa41ec80e3006207241cb83368063000c008800100521844005866100c9002e01480110f1600043be8003001600c401c841f0f16011430087c900861f4a022c77d0f160ab401b875901a900de3a486b9006d010e3be83d90f16253c3a3887b113e1e0a01cc961055a1ef43e087bf09e600e2018c2ad0efa01fc01887590e921ae43bf803787b226842ed8057075d00c603f8c0d01aa1e2a005c029000200443088003036e278c0058181095a00c40608037153e0b5412e8459053a010c0fa81f7028a33dc17a4043847608e402140378062000c308800b030217b40db89e30002004401b836b012200bc16b82d1047608e422c829d008500de308801100620304001800b030217b40db89e300020e7422c829d008a0dc4535804b010607ec11d80250a36146401b404580260b5c306860b0865010e5ce8ca68063000c308800b030212b42f680110086000c4eb81b713c61834305868d01a605a410a813f03f600c41b84043800606dc4f1802904fd002e01485f9000606dc4f18611002200042938545136a1fdc3a3887b00162be409d400b800606dc4f1878b181a01fc1f686390376002c114851303f900de18d830c805300043088003022200443bf878b0efa0f64001800100520e7412b8c3f0f161df420f8003000201aa014c001181a1e2c3be841f07b2095c06a4001809e000c0db805109fa000424d84a5037d00063be878b002200dc2fc86110fee1d1c34d887b0e9a1aa438a805103be011403f805900021ef43d087c10426043402183330c062b7c2c084910b0600a425d8047042e02cc1ef82530215000634d887b0bf20f640148063021a1e8c3e583330001018e07586ce80b3039c31a87a102921e8a022c003036e0cf41ce809109fa08ec11c81d1008a0092029c2230f79014601b88d1062100d604080dc80231e2c001801100320a4402787cd006e21143a7893100a200dc00181b710560cf401a40518f9a06943e580af11a23402027c00309f6040c0ac404d812e16c201cc31300990046001801101120a443c340378006149c0bd82ac80231e2c00880890a6212c401ac5b30c221df400181b7040e00d4057817b10560ee458383e703b500d62e080e6802312c4001833d128a00441d082910cbe00bc0638b16805b08f410580c28007000c0834001934e24d4109874701c221ec34d858100020ec41d78029042e018c15381050ccd000e30880d70efe1de401b8039009e042430880d7010201643be89e907ae014401a878b1406303431a87830ef600b40014051807200dc30880d700b206dc02880ad0c9e08f4323858d003e1792028c0590b9900e601b8051017200e407281090c22035c02c81b7039e1e2c034877d0ef609cc28a805303ba04643c0878700661e0a01cc059006e02ec05c812500a2184406b8109036e025c09380e503ba026428c83a30be602c401c8c8116f9039630880d7021201643be89e9047a1e2c3bd87870f021dfc3bc802d0f05025e11c809681770d3c53b40b9824a00dc05c80bb0f1502e6252859b017102ee30880d700b205ac3be8631140602ec0728778824b00dc09281b70c12068430880d704e6129402c877d0ef604d4575878b029e05342b684df15ce14520a7c9b903ad053640d881d107e147209ac05902d6184406b877d045208ec11c823d03a200943c58a030b3a2b7c576875b050e1bc422d412582121404028c059014618240cb403780a200dc092819b0069049630880d700a201643c580cf128a15f4250850d17de182c5d683d50ef2) (ReplayFast.packedGroup 6 0x1c3c4808f0d7e07ba003c003000e0e740098019015e00543c5877d083e1e2c00a80010ec607bc51488e480330cf41ce84a510562a1c14a80ef03b20e2a009c001001e04841618071153d00460038786800b134c001800700021d8c008878700321e2a001c0030ef2000c00a80010ec60014013877d07ae04e43bd400593d2001400087630f162a6430187fc801b0124004c2011101000e00a800903d6000c009801500021d8c3c58c0d141628a40f740098006001c00087630f4a1ea400c80130f15000e001877b0f16180c00a81eb000a000410787628007002427d84ef000e001400080030bda17c458381c70c1204bc006812901da26240808163176d000e00484fb004e0014000801d094a021c2cd882b016a04bc108864f0c0e2a7c001401d802a289c2778007000a0004006864f02520f543bd81eb0039003600380af014900260138007002a0014006864f0f0e00241cb815c801b040c0038001011a183c1c8800902ae056c2d28871172a003414083d5003b001c0578015003e1e1a006c49d00ea28ca004c0270efa005400280010ec61e2403f83d9121a023c3824007800e0024006865509fa28e400e400d8f1600043b181090f12001404781a680130014004878b02121e24000876300421804679800c8043001400481090f12000461d40098012004a00fc01f0e12243200fc8d1059e240a00ec4fd00cd006630082f6802b00143bf4013800a1dfc3c1877b004e1df4009841d00021d8c3c381090029004e013877d083a00043b18013002b1e2410183d9192a0e5c07440138b6609dc30280270efa0ccc00087630c9e11fc05180af023a1e14171849501c60e5c302841d040228bc05f86c10d861b14378871d12621c2c099819315b611c402a401180121e1c005c0110016193c0094011804e1e0c0048277000a0004083864f0a9e02bc00a8527007e0a2449c8010802b0014000828a802700043b1878904060e74017800904ee023c35f872f002600f40c281d4802700043b18005015e05e429582a8801700240054011800228c43b1400b9472037c2804009800204243c480170012002c3ca839d02fe1e2c679800500021d8c006cc31011e1afa005c00902121e2400280010ec602dc1ce817f0f16180400580d91531002e0848789016e00241ce817f0f1600043b186f7001a1afa004c1090f12005c3bc810909260be413687810f0600041028762800b001406b800905220062004c78700021d8c06b805f026e1e2a003c109020d001605b80d680070dac4eb82df05a21472000c1b700060004013833f002a1e2c00289e301f209f453b82eb07fa0fcc5cb806d18c204fc1f4817d010607ec114802503fe04c450e8166800b000400181b7001e001c025800502fa2e5c5cd40058002003c3c481b700060cfc2f98005000e012c0a0847900fe009c2fc82ad0f1601dc57481dd01f63184253825f00fa1974606812706de0f540298187032a0e44305860d122e05b2003c001001e1e2400285f9036e000c19f85f3004e1e2c00a822904720094003807714d611e40a0807f00120db403e8abb05d2182c3068c6104da09fc26088f700260b54219865d096e0312004c33f07aa0fec0108b170e8e1d441b7887b0e160e4431c860308a1001e00787890bf2009c3c58171146e0f541f9807f00421d1c43d8c64800b00040078789036e000c19f85f3004e1e2c00a80730946127425080df18c2001411482390b8a00943a386f5146d001625084a318c205d4011807a8003000411e8003036e001c00280090c9e073c2c68989035e0c2c00f821d078a0092004c003000a2c1c003800100be0854008823d036e0b1c456809f019207740c681271056052a002c007000200b411e805f000606dc04282150016002400888ad0286027c00240118156089a005c99d095a051c4324007800208f4003800b00222674696809d07ce0072008c003000206dc0058007047a017c58381bb10560bac025895506e2021c58b8127018205ba005c00b0002000c0db81bb160e001c11e805f009602444aa83710c16097c2b5864700f21792005c001000e00b411e81b70012002c0ee811f134a163c04e81430009002e0008007005a08f400181b70096002c4aa805c80173344068880e80130004016805f01021df43c4823d000606dc4c884a902460a1459f8ba500fe1e1c11580a70ad605bc09680f30c1207fc0af84cb0bf20ab407e8c57006e1d3c35f8727055221541f74007847a017c001864f039e163408781af041216942f2822b132223e2000c003036e00043c480090016001c0d48011005629ac014862d03f607dc0b28ac08053002c00087890006001c00880090efa04240d480af0f1600a424c802b0082039c3b086770eb61aa406b81ff006100ae00181b703762c1c0e683710c16079a008c0010f1204240058003000e06a405780290932035c07e898902a20f543c5877d03be00ac008402980021e2400181b7001206ec00384a7001606a458380d7073a00a2015c0010f1204240058003000e06a405780d701fa06dc00481bb094e2c1c1c88397093200a62868863071623e453c4011883e0ccc073875f0d0a0ebc1d8870b0a2a11b4235808b00560b045334007800600441ce80010f12002400580070c1606ba003c003036e06ec08484af000e01f410f82b28023)) (q (ReplayFast.packedGroup 2 0xcb41eb8008801b02840074007801a000c00280cf002e1e24003877d001e129413e844b052a07cc02d888a800f001c002400d8006001400b878909f600ec3be8007802a0f5c19680010ec606c41a880a913d20032002c7790006001c00282d303a606643264005800a1e0a003c0050f061e2c00a80010ec6) (ReplayFast.packedGroup 1 0xa00541a8800100361df41eb80030022036c005878a800300043b181b1000600141a880cf002a02a400b878913d20124003800d0efa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1817814 : (runProg 6 (evenMask 217) (s1817814,get4 s1817814 0) p1817814).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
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
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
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
  intro h36 h60 h61 h64 h91 h92 h100 h122 h123 h125
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u28 := (R u92 Z1375 92)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3915 u36 36) u100 100)
  have u66 := (R (R Z3916 u36 36) u100 100)
  have u3 := (R (R Z3955 u36 36) u100 100)
  have u67 := (R (R Z3956 u36 36) u100 100)
  have u8 := (R (R Z3991 u36 36) u100 100)
  have u72 := (R (R Z3992 u36 36) u100 100)
  have u124 := (R (R (R Z4110 u36 36) u60 60) u100 100)
  have u90 := (R u124 (R u92 (R u91 Z1405 91) 92) 124)
  have u96 := (R u124 (R u92 (R u91 Z1408 91) 92) 124)
  have u84 := (R u124 (R u92 (R u91 Z1410 91) 92) 124)
  have u76 := (R u124 (R u92 (R u91 Z1411 91) 92) 124)
  have u12 := (R (R (R Z4020 u36 36) u76 76) u100 100)
  have u20 := (R (R (R Z4036 u36 36) u84 84) u100 100)
  have u26 := (R (R (R Z4051 u36 36) u90 90) u100 100)
  have u32 := (R (R (R Z4090 u36 36) u96 96) u100 100)
  have good : Claims4 f s1817814 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R u32 (R u26 Z1482 26) 32),Z2363,(R u57 Z3010 57)⟩,⟨(R Z627 u69 69),(R (R Z1743 u66 66) u100 100),Z2482,Z3376⟩,⟨Z840,(R u71 Z1997 71),(R (R Z2696 u84 84) u100 100),Z3756⟩,⟨(R u7 Z1127 7),Z2209,Z2820,(R (R Z4106 u36 36) u100 100)⟩⟩,⟨⟨(R u71 Z312 71),(R (R Z1528 u90 90) u96 96),Z2387,Z3199⟩,⟨(R u70 Z670 70),Z1852,(R u121 Z2522 121),Z3522⟩,⟨Z937,(R (R Z2059 u72 72) u100 100),(R Z2750 u125 125),Z3801⟩,⟨(R u20 Z1176 20),(R u124 Z2261 124),Z2846,Z4124⟩⟩,⟨⟨Z421,Z1576,Z2413,Z3245⟩,⟨(R u71 Z714 71),(R u6 Z1909 6),Z2573,Z3616⟩,⟨Z1041,(R u121 Z2098 121),Z2780,Z3861⟩,⟨(R (R u26 Z1290 26) u28 28),Z2311,Z2890,Z4142⟩⟩,⟨⟨Z580,(R u65 Z1679 65),Z2433,(R Z3314 u96 96)⟩,⟨(R u32 Z755 32),Z1952,Z2630,Z3707⟩,⟨(R u70 Z1089 70),Z2145,Z2800,Z3886⟩,⟨Z1430,Z2339,(R u57 Z2921 57),Z4163⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u26 Z1488 26),Z2368,(R u124 (R u92 Z3096 92) 124)⟩,⟨Z633,Z1760,Z2486,Z3384⟩,⟨(R u26 Z854 26),(R u71 Z2003 71),(R Z2721 u61 61),Z3761⟩,⟨(R u71 Z1144 71),(R Z2219 u123 123),Z2833,(R (R Z4111 u36 36) u100 100)⟩⟩,⟨⟨(R u1 Z373 1),Z1534,Z2392,(R (R Z3206 u122 122) u125 125)⟩,⟨(R u70 Z677 70),(R Z1874 u5 5),(R u121 Z2529 121),Z3566⟩,⟨(R u20 Z952 20),Z2064,Z2754,Z3816⟩,⟨(R (R (R Z1210 u72 72) u84 84) u96 96),Z2283,Z2853,Z4128⟩⟩,⟨⟨(R u26 (R u12 Z437 12) 26),(R (R u32 (R Z1609 u28 28) 32) u64 64),Z2418,(R (R Z3260 u123 123) u125 125)⟩,⟨(R u71 Z723 71),(R u6 Z1923 6),(R Z2588 u122 122),Z3620⟩,⟨(R Z1051 u69 69),(R u121 Z2106 121),Z2784,Z3874⟩,⟨(R u26 Z1294 26),Z2320,Z2902,Z4147⟩⟩,⟨⟨Z599,(R u65 Z1685 65),Z2444,Z3320⟩,⟨(R u1 Z798 1),(R u7 Z1967 7),(R Z2644 u123 123),Z3713⟩,⟨(R u70 Z1097 70),Z2161,Z2804,Z4081⟩,⟨Z1457,Z2343,(R u57 Z2928 57),Z1457⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u32 (R u26 Z1493 26) 32),Z2374,Z3158⟩,⟨(R u6 Z648 6),Z1783,(R u57 Z2493 57),Z3434⟩,⟨Z878,Z2019,Z2732,Z3775⟩,⟨(R u71 Z1152 71),Z2223,Z2837,Z4115⟩⟩,⟨⟨(R u65 Z399 65),(R u32 Z1543 32),Z2398,Z3211⟩,⟨(R u7 Z688 7),Z1886,Z2541,Z3589⟩,⟨Z1022,(R u57 Z2074 57),Z2764,Z3828⟩,⟨(R u57 (R u26 Z1223 26) 57),(R Z2299 u61 61),Z2857,Z4133⟩⟩,⟨⟨(R (R (R Z473 u66 66) u76 76) u90 90),(R u1 Z1644 1),Z2422,Z3292⟩,⟨(R u71 Z730 71),(R u70 Z1940 70),(R Z2593 u122 122),Z3651⟩,⟨Z1057,Z2117,Z2788,Z3878⟩,⟨(R u92 (R u91 Z1353 91) 92),(R Z2327 u125 125),Z2909,Z4152⟩⟩,⟨⟨Z610,Z1710,(R Z2460 u64 64),Z3333⟩,⟨(R u65 Z821 65),(R u7 Z1974 7),Z2648,Z3719⟩,⟨(R u70 Z1103 70),(R Z2168 u122 122),Z2808,Z4085⟩,⟨Z1468,Z2351,(R u121 Z2944 121),Z1468⟩⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u26 Z1499 26),Z2381,(R (R Z3182 u61 61) u64 64)⟩,⟨(R u70 Z661 70),(R (R Z1794 u67 67) u100 100),(R u57 Z2503 57),Z3446⟩,⟨Z898,Z2039,Z2739,Z3784⟩,⟨Z1158,(R u12 Z2236 12),Z2841,Z4119⟩⟩,⟨⟨(R u65 Z409 65),(R u91 Z1571 91),Z2409,(R (R Z3234 u61 61) u64 64)⟩,⟨(R u7 Z700 7),Z1895,Z2565,Z3596⟩,⟨Z1034,(R u57 Z2081 57),Z2768,Z3833⟩,⟨(R u121 (R u91 Z1257 91) 121),Z2304,(R Z2881 u64 64),Z4138⟩⟩,⟨⟨(R u91 Z516 91),(R u65 Z1670 65),Z2429,(R u124 Z3301 124)⟩,⟨(R u12 Z746 12),(R u70 Z1947 70),Z2621,Z3670⟩,⟨(R u6 Z1073 6),Z2140,Z2793,Z3882⟩,⟨(R u91 Z1362 91),Z2332,(R u57 Z2916 57),Z4157⟩⟩,⟨⟨Z618,Z1727,Z2466,Z3341⟩,⟨(R u65 Z832 65),(R u71 Z1988 71),Z2674,Z3737⟩,⟨(R u7 Z1118 7),Z2193,Z2813,(R (R Z4102 u36 36) u100 100)⟩,⟨(R Z1478 u125 125),Z2359,(R u57 (R u26 Z2953 26) 57),(R Z1478 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u32 Z1485 32),Z2365,(R u57 Z3011 57)⟩,⟨(R Z628 u69 69),(R Z1744 u66 66),Z2483,Z3378⟩,⟨Z845,(R u71 Z1999 71),Z2700,Z3757⟩,⟨(R u7 Z1130 7),Z2211,Z2821,(R (R Z4107 u36 36) u100 100)⟩⟩,⟨⟨(R u71 Z313 71),(R (R Z1529 u90 90) u96 96),Z2388,Z3200⟩,⟨(R u70 Z673 70),Z1860,(R u121 Z2523 121),Z3524⟩,⟨(R u91 Z939 91),(R (R Z2060 u72 72) u100 100),(R Z2751 u125 125),Z3803⟩,⟨(R u32 Z1178 32),(R (R Z2271 u76 76) u100 100),Z2847,Z4125⟩⟩,⟨⟨(R u26 (R u12 Z424 12) 26),(R u91 Z1578 91),Z2414,Z3246⟩,⟨(R u71 Z717 71),(R u6 Z1912 6),Z2579,Z3617⟩,⟨Z1043,(R u121 Z2100 121),Z2781,Z3866⟩,⟨(R (R u26 Z1291 26) u28 28),Z2313,Z2891,Z4143⟩⟩,⟨⟨Z587,(R u65 Z1681 65),Z2434,Z3317⟩,⟨(R u32 (R u12 Z758 12) 32),Z1958,Z2639,Z3708⟩,⟨(R u70 Z1091 70),Z2148,Z2801,(R (R Z4078 u36 36) u100 100)⟩,⟨(R Z1450 u61 61),Z2340,(R u57 Z2922 57),Z4164⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z1490,Z2369,(R u124 (R u92 Z3097 92) 124)⟩,⟨(R u6 Z635 6),Z1763,Z2487,Z3385⟩,⟨(R u26 (R u20 Z856 20) 26),(R u71 Z2004 71),(R Z2722 u61 61),Z3762⟩,⟨(R u71 Z1146 71),(R Z2220 u123 123),Z2834,(R (R Z4112 u36 36) u100 100)⟩⟩,⟨⟨(R u1 Z379 1),(R u32 Z1536 32),Z2394,(R (R Z3207 u122 122) u125 125)⟩,⟨(R u70 Z679 70),(R Z1875 u5 5),(R u121 Z2531 121),Z3568⟩,⟨(R u20 Z964 20),(R u57 Z2067 57),Z2755,Z3823⟩,⟨(R (R (R Z1214 u72 72) u84 84) u96 96),Z2289,Z2854,Z4130⟩⟩,⟨⟨(R u26 Z440 26),(R (R u32 (R Z1610 u28 28) 32) u64 64),Z2419,(R Z3262 u123 123)⟩,⟨(R u71 Z726 71),(R u6 Z1925 6),(R Z2589 u122 122),Z3632⟩,⟨(R Z1053 u69 69),(R u121 Z2107 121),Z2785,Z3875⟩,⟨(R (R u26 Z1295 26) u28 28),(R Z2323 u125 125),Z2906,Z4148⟩⟩,⟨⟨(R Z601 u5 5),Z1687,(R Z2456 u64 64),Z3321⟩,⟨(R u1 Z804 1),(R u7 Z1968 7),(R Z2645 u123 123),Z3715⟩,⟨(R u70 Z1099 70),(R Z2164 u122 122),Z2805,Z4082⟩,⟨Z1460,Z2345,(R (R u57 Z2929 57) u61 61),Z1460⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u32 (R u26 Z1494 26) 32),Z2377,(R (R Z3179 u61 61) u64 64)⟩,⟨(R u6 Z650 6),Z1784,(R u57 Z2497 57),Z3441⟩,⟨(R (R (R Z892 u66 66) u84 84) u90 90),Z2025,Z2733,Z3776⟩,⟨(R u71 Z1153 71),Z2224,Z2838,Z4116⟩⟩,⟨⟨(R u65 Z402 65),(R u32 Z1544 32),Z2399,Z3231⟩,⟨(R u7 Z691 7),Z1889,Z2562,Z3591⟩,⟨(R Z1025 u5 5),(R u57 Z2076 57),Z2765,Z3829⟩,⟨(R u57 (R u26 Z1225 26) 57),(R Z2300 u61 61),Z2859,Z4134⟩⟩,⟨⟨Z474,(R u1 Z1647 1),Z2424,Z3293⟩,⟨(R u71 Z732 71),(R u70 Z1941 70),Z2594,Z3661⟩,⟨(R u6 Z1060 6),Z2124,Z2790,Z3879⟩,⟨(R u92 (R u91 Z1354 91) 92),(R Z2328 u125 125),Z2910,Z4153⟩⟩,⟨⟨Z612,(R (R Z1716 u2 2) u36 36),(R Z2461 u64 64),Z3335⟩,⟨(R u65 Z824 65),(R u7 Z1976 7),(R u20 Z2651 20),Z3721⟩,⟨Z1105,(R Z2169 u122 122),Z2810,Z4086⟩,⟨Z1471,Z2356,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z1471⟩⟩⟩,⟨⟨⟨(R u7 Z297 7),(R u26 Z1500 26),Z2382,(R Z3183 u61 61)⟩,⟨(R u70 Z664 70),(R (R Z1795 u67 67) u100 100),(R u57 Z2505 57),Z3462⟩,⟨(R u20 Z902 20),Z2040,Z2745,Z3786⟩,⟨(R u32 (R u20 Z1168 20) 32),Z2250,Z2843,Z4121⟩⟩,⟨⟨(R u65 Z411 65),(R u91 Z1572 91),Z2410,(R (R Z3235 u61 61) u64 64)⟩,⟨(R u7 Z701 7),(R Z1900 u69 69),Z2566,Z3613⟩,⟨Z1035,(R u57 Z2083 57),Z2770,Z3835⟩,⟨(R u121 (R u91 Z1258 91) 121),Z2306,(R Z2884 u64 64),Z4139⟩⟩,⟨⟨(R u91 Z519 91),(R u65 Z1673 65),Z2430,(R u124 Z3302 124)⟩,⟨(R u32 Z749 32),(R u70 Z1949 70),Z2624,Z3689⟩,⟨(R u6 Z1074 6),Z2141,Z2794,Z3883⟩,⟨(R u91 Z1365 91),Z2333,(R u57 Z2917 57),Z4158⟩⟩,⟨⟨Z619,Z1736,Z2467,Z3372⟩,⟨(R u65 Z834 65),(R u71 Z1991 71),(R u124 Z2675 124),Z3739⟩,⟨(R u7 Z1120 7),Z2201,Z2815,(R (R Z4103 u36 36) u100 100)⟩,⟨(R Z1479 u125 125),Z2360,(R u57 Z2954 57),(R Z1479 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u26 Z1486 26),Z2366,(R u57 Z3013 57)⟩,⟨(R Z631 u69 69),(R (R Z1745 u66 66) u100 100),Z2484,Z3380⟩,⟨(R u26 (R u20 Z847 20) 26),(R u71 Z2000 71),Z2707,Z3759⟩,⟨(R u71 Z1139 71),Z2214,Z2823,(R (R Z4108 u36 36) u100 100)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R Z1530 u90 90) u96 96),Z2389,Z3204⟩,⟨(R u70 Z674 70),Z1866,(R u121 Z2525 121),Z3563⟩,⟨(R u91 Z942 91),(R (R Z2062 u72 72) u100 100),(R Z2752 u125 125),Z3805⟩,⟨(R u32 (R u20 Z1181 20) 32),Z2276,Z2849,Z4126⟩⟩,⟨⟨(R u26 Z431 26),(R u91 Z1579 91),Z2415,(R (R Z3258 u123 123) u125 125)⟩,⟨(R u71 Z720 71),(R u6 Z1918 6),Z2580,Z3618⟩,⟨Z1045,(R u121 Z2102 121),Z2782,Z3868⟩,⟨(R (R u26 Z1292 26) u28 28),Z2315,Z2896,Z4145⟩⟩,⟨⟨Z590,(R u65 Z1682 65),Z2435,Z3318⟩,⟨(R (R (R Z786 u72 72) u76 76) u96 96),(R u7 Z1962 7),(R Z2641 u123 123),Z3710⟩,⟨(R u70 Z1093 70),Z2152,Z2802,Z4079⟩,⟨(R Z1451 u61 61),Z2341,(R u57 Z2926 57),Z4167⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z1491,Z2371,(R u124 (R u92 Z3098 92) 124)⟩,⟨(R u6 Z638 6),(R (R Z1768 u3 3) u36 36),Z2488,Z3386⟩,⟨(R u26 (R u20 Z860 20) 26),Z2005,Z2723,Z3763⟩,⟨(R u71 Z1148 71),(R Z2221 u123 123),Z2835,Z4113⟩⟩,⟨⟨(R u1 Z385 1),(R u32 Z1537 32),Z2395,(R (R Z3209 u122 122) u125 125)⟩,⟨Z682,Z1880,(R u121 Z2532 121),Z3569⟩,⟨Z1004,(R u57 Z2070 57),Z2757,Z3826⟩,⟨(R (R (R Z1215 u72 72) u84 84) u96 96),Z2291,Z2855,Z4131⟩⟩,⟨⟨Z454,(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2420,(R (R Z3263 u123 123) u125 125)⟩,⟨(R u71 Z727 71),(R u70 Z1935 70),(R Z2591 u122 122),Z3641⟩,⟨(R Z1055 u69 69),(R u121 Z2109 121),Z2786,Z3876⟩,⟨(R u92 (R u91 Z1350 91) 92),(R Z2325 u125 125),Z2907,Z4149⟩⟩,⟨⟨(R Z602 u5 5),Z1693,(R Z2458 u64 64),Z3327⟩,⟨(R u1 Z806 1),(R u7 Z1971 7),(R Z2646 u123 123),Z3716⟩,⟨(R u70 Z1100 70),(R Z2166 u122 122),Z2806,Z4083⟩,⟨Z1462,Z2346,(R u121 Z2942 121),Z1462⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u32 Z1496 32),Z2379,(R (R Z3180 u61 61) u64 64)⟩,⟨(R u6 Z651 6),Z1786,(R u57 Z2499 57),Z3443⟩,⟨(R (R (R Z895 u66 66) u84 84) u90 90),(R (R Z2033 u8 8) u36 36),Z2736,Z3778⟩,⟨(R u71 Z1155 71),(R u12 Z2227 12),Z2839,Z4117⟩⟩,⟨⟨(R u65 Z405 65),Z1549,Z2401,(R (R Z3232 u61 61) u64 64)⟩,⟨(R u7 Z694 7),Z1890,Z2563,Z3593⟩,⟨(R Z1027 u5 5),(R u57 Z2078 57),Z2766,Z3830⟩,⟨(R u57 (R u26 Z1226 26) 57),(R Z2302 u61 61),Z2862,Z4135⟩⟩,⟨⟨(R u12 Z478 12),(R u1 Z1650 1),Z2425,(R u124 Z3295 124)⟩,⟨Z739,(R u70 Z1944 70),Z2615,Z3663⟩,⟨(R u6 Z1063 6),Z2138,Z2791,Z3880⟩,⟨(R u92 (R u91 Z1356 91) 92),Z2329,Z2911,Z4154⟩⟩,⟨⟨Z613,Z1724,Z2462,Z3337⟩,⟨(R u65 Z826 65),(R u7 Z1977 7),(R u20 Z2654 20),Z3733⟩,⟨Z1110,Z2170,Z2811,Z4088⟩,⟨(R Z1476 u125 125),Z2357,(R u57 Z2951 57),(R Z1476 u125 125)⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1516,Z2383,(R Z3184 u64 64)⟩,⟨(R u70 Z667 70),(R (R Z1796 u67 67) u100 100),(R u121 Z2516 121),Z3519⟩,⟨Z911,Z2045,(R Z2747 u125 125),Z3787⟩,⟨(R u32 Z1172 32),(R u124 Z2252 124),Z2844,Z4122⟩⟩,⟨⟨(R u65 Z412 65),(R u91 Z1573 91),Z2411,(R Z3236 u64 64)⟩,⟨(R u7 Z706 7),(R Z1901 u69 69),Z2567,Z3614⟩,⟨Z1037,(R u121 Z2093 121),Z2771,Z3837⟩,⟨(R u121 Z1260 121),Z2307,(R Z2885 u64 64),Z4140⟩⟩,⟨⟨(R (R Z522 u67 67) u76 76),(R u65 Z1675 65),Z2431,Z3304⟩,⟨(R u32 (R u12 Z751 12) 32),(R u70 Z1950 70),Z2626,Z3690⟩,⟨(R u6 Z1077 6),Z2142,Z2796,Z3884⟩,⟨(R (R u91 Z1374 91) u123 123),Z2335,(R u57 Z2918 57),Z4160⟩⟩,⟨⟨Z622,(R (R Z1741 u66 66) u100 100),Z2469,Z3373⟩,⟨(R u65 Z835 65),(R u71 Z1993 71),(R u124 Z2678 124),Z3746⟩,⟨(R u7 Z1122 7),Z2203,Z2817,(R (R Z4104 u36 36) u100 100)⟩,⟨(R Z1480 u125 125),Z2361,(R u57 (R u26 Z2955 26) 57),(R Z1480 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u26 Z1487 26),Z2367,(R u124 Z3095 124)⟩,⟨(R Z632 u69 69),Z1746,Z2485,Z3382⟩,⟨(R u26 Z850 26),(R u71 Z2002 71),Z2713,Z3760⟩,⟨(R u71 Z1142 71),(R Z2217 u123 123),Z2824,(R (R Z4109 u36 36) u100 100)⟩⟩,⟨⟨(R u1 Z370 1),(R (R Z1533 u90 90) u96 96),Z2390,(R (R Z3205 u122 122) u125 125)⟩,⟨(R u70 Z676 70),Z1869,(R u121 Z2528 121),Z3564⟩,⟨(R (R Z947 u67 67) u84 84),(R (R Z2063 u72 72) u100 100),Z2753,Z3806⟩,⟨Z1193,Z2280,Z2850,Z4127⟩⟩,⟨⟨(R u26 (R u12 Z433 12) 26),(R Z1584 u96 96),Z2416,(R (R Z3259 u123 123) u125 125)⟩,⟨(R u71 Z721 71),(R u6 Z1920 6),Z2583,Z3619⟩,⟨Z1048,(R u121 Z2104 121),Z2783,Z3873⟩,⟨(R (R u26 Z1293 26) u28 28),Z2317,Z2897,Z4146⟩⟩,⟨⟨Z596,(R u65 Z1684 65),Z2437,Z3319⟩,⟨(R (R (R Z790 u72 72) u76 76) u96 96),(R u7 Z1965 7),(R Z2642 u123 123),Z3712⟩,⟨(R u70 Z1095 70),Z2154,Z2803,Z4080⟩,⟨(R Z1453 u61 61),Z2342,(R u57 Z2927 57),(R Z1453 u61 61)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u32 (R u26 Z1492 26) 32),Z2372,(R u124 (R (R Z3099 u122 122) u123 123) 124)⟩,⟨(R u6 Z642 6),(R (R Z1769 u3 3) u36 36),(R u57 Z2490 57),Z3390⟩,⟨(R u26 Z863 26),Z2011,Z2729,Z3764⟩,⟨(R u71 Z1150 71),(R Z2222 u123 123),Z2836,Z4114⟩⟩,⟨⟨(R u65 Z396 65),(R u32 Z1538 32),Z2396,(R Z3210 u122 122)⟩,⟨Z686,Z1883,Z2537,Z3570⟩,⟨Z1013,(R u57 Z2072 57),Z2758,Z3827⟩,⟨Z1216,(R Z2297 u61 61),Z2856,Z4132⟩⟩,⟨⟨(R (R (R Z468 u66 66) u76 76) u90 90),(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2421,(R u124 Z3291 124)⟩,⟨(R u71 Z729 71),(R u70 Z1938 70),(R Z2592 u122 122),Z3642⟩,⟨(R Z1056 u69 69),Z2112,Z2787,Z3877⟩,⟨(R u92 (R u91 Z1351 91) 92),(R Z2326 u125 125),Z2908,Z4151⟩⟩,⟨⟨Z609,Z1701,(R Z2459 u64 64),Z3328⟩,⟨(R u1 Z811 1),(R u7 Z1973 7),Z2647,Z3718⟩,⟨(R u70 Z1102 70),(R Z2167 u122 122),Z2807,Z4084⟩,⟨Z1466,Z2348,(R u121 Z2943 121),Z1466⟩⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u32 Z1497 32),Z2380,(R (R Z3181 u61 61) u64 64)⟩,⟨(R u6 Z653 6),Z1789,(R u57 Z2502 57),Z3445⟩,⟨(R (R (R Z897 u66 66) u84 84) u90 90),(R (R Z2034 u8 8) u36 36),Z2738,Z3780⟩,⟨(R u71 Z1156 71),(R u12 Z2230 12),Z2840,Z4118⟩⟩,⟨⟨(R u65 Z408 65),Z1550,Z2404,(R (R Z3233 u61 61) u64 64)⟩,⟨(R u7 Z695 7),Z1892,Z2564,Z3595⟩,⟨Z1032,(R u57 Z2080 57),Z2767,Z3832⟩,⟨(R u121 (R u91 Z1255 91) 121),Z2303,(R Z2880 u64 64),Z4136⟩⟩,⟨⟨(R u12 Z481 12),(R u1 Z1656 1),Z2427,(R u124 Z3296 124)⟩,⟨(R u32 (R u12 Z745 12) 32),(R u70 Z1946 70),Z2616,Z3665⟩,⟨(R u6 Z1067 6),Z2139,Z2792,Z3881⟩,⟨(R u91 Z1360 91),Z2330,(R u57 Z2914 57),Z4156⟩⟩,⟨⟨Z616,Z1725,Z2464,Z3339⟩,⟨(R u65 Z830 65),(R u7 Z1978 7),(R u20 Z2660 20),Z3735⟩,⟨(R u7 Z1113 7),Z2191,Z2812,Z4089⟩,⟨(R Z1477 u125 125),Z2358,(R u57 Z2952 57),(R Z1477 u125 125)⟩⟩⟩,⟨⟨⟨(R u71 Z311 71),Z1517,Z2385,Z3198⟩,⟨(R u70 Z668 70),(R (R Z1797 u67 67) u100 100),(R u121 Z2519 121),Z3521⟩,⟨(R u91 Z935 91),Z2051,(R Z2748 u125 125),Z3789⟩,⟨(R u32 (R u20 Z1174 20) 32),(R u124 Z2255 124),Z2845,Z4123⟩⟩,⟨⟨Z417,Z1575,Z2412,(R Z3237 u61 61)⟩,⟨Z709,(R Z1903 u69 69),Z2570,Z3615⟩,⟨Z1039,(R u121 Z2096 121),Z2776,Z3854⟩,⟨(R u121 Z1261 121),Z2309,Z2886,Z4141⟩⟩,⟨⟨(R (R u12 Z550 12) u28 28),(R u65 Z1676 65),Z2432,(R u124 Z3307 124)⟩,⟨(R u12 Z752 12),(R u70 Z1951 70),Z2627,Z3696⟩,⟨(R u70 Z1086 70),Z2143,Z2797,Z3885⟩,⟨Z1428,Z2337,(R u57 Z2920 57),Z4161⟩⟩,⟨⟨Z625,(R (R Z1742 u66 66) u100 100),Z2472,Z3375⟩,⟨(R u65 Z837 65),(R u71 Z1994 71),(R u124 Z2684 124),Z3749⟩,⟨(R u7 Z1126 7),Z2207,Z2819,(R (R Z4105 u36 36) u100 100)⟩,⟨Z1481,Z2362,(R u57 (R u26 Z2956 26) 57),Z1481⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1817814 ok1817814)
