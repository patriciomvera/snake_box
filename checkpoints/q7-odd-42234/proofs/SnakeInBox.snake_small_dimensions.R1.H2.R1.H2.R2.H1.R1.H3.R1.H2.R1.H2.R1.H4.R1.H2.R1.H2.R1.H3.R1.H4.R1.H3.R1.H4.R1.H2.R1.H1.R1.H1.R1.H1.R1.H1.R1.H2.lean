import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2312686 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 128653061865496) (lf 286739) (lf 286739)) (lf 136902151184553) (lf 14564368537) (lf 132507192107241)) (node (node (lf 1269787) (lf 131955757547606) (lf 1269787) (lf 1269787)) (lf 9445602264933595545760) (lf 17114587351) (lf 140203706269886)) (node (lf 3020234789) (lf 58829979639883) (lf 1612345298024710182) (lf 3408169)) (node (lf 15906349229) (lf 14027432137) (lf 132507057873125) (lf 3318163))) (node (node (node (lf 1679533) (lf 138549740404776) (lf 1679533) (lf 1679533)) (lf 1548349) (lf 121510733373595) (lf 9445818464107210014928)) (node (node (lf 6241361941) (lf 138553901154406) (lf 6241361941) (lf 6241361941)) (lf 13758963909) (lf 14967054545) (lf 141303956250817)) (node (lf 11678318759) (lf 6241755211) (lf 136904835915977) (lf 3522869)) (node (lf 12819226795) (lf 51132995510293) (lf 9298240007368016167084) (lf 3441003))) (node (node (node (lf 5704425491) (lf 117660629778496) (lf 5704425491) (lf 5704425491)) (lf 1135012671898615964) (lf 12839492372788570325020) (lf 136904835801273)) (node (lf 4228112407) (lf 1468229558850879559) (lf 999920078052524192) (lf 3383707)) (node (lf 128104984289445) (lf 15906480325) (lf 9150634525732254580904) (lf 3211591)) (node (lf 106114751783085) (lf 12617996333166656897046) (lf 69826438324271) (lf 3506547))) (node (node (node (lf 14362591383) (lf 136352864600136) (lf 14362591383) (lf 14362591383)) (lf 35738222010417) (lf 139103053717661) (lf 140754468700348)) (node (lf 1297071879269629980) (lf 44535120437257) (lf 1603340847750594628) (lf 3490067)) (node (lf 4094009387) (lf 16040730831) (lf 62129722712109) (lf 3391829)) (node (lf 169328817668132) (lf 66526426865737) (lf 140203773485231) (lf 3506557)))) (node (node (node (node (lf 145138219417609) (lf 139648178307096) (lf 145138219417609) (lf 145138219417609)) (lf 136352328261800) (lf 16711885001) (lf 141303419363561)) (node (node (lf 120407194837147) (lf 125358956118106) (lf 120407194837147) (lf 120407194837147)) (lf 1630405) (lf 122610245099727) (lf 141304358969585)) (node (lf 10773348923201055662114) (lf 120410416455883) (lf 131407143297191) (lf 3162411)) (node (lf 4228259887) (lf 1080978823360118984) (lf 139104127639781) (lf 3391845))) (node (node (node (lf 148439304618014) (lf 1736788) (lf 148439304618014) (lf 148439304618014)) (lf 68723839311917) (lf 120960977551514) (lf 9445818464106941382832)) (node (node (lf 14832345243) (lf 138554169589866) (lf 14832345243) (lf 14832345243)) (lf 15369609413) (lf 14966988961) (lf 3162371)) (node (lf 26940786663461) (lf 7315529805) (lf 132506789388489) (lf 3211583)) (node (lf 16040583343) (lf 12544200348022960848916) (lf 1957999) (lf 3342701))) (node (node (node (lf 5704491029) (lf 128655746220096) (lf 5704491029) (lf 5704491029)) (lf 1432179870104141854) (lf 14832853149) (lf 136904768684216)) (node (lf 10805829783) (lf 127007486189767) (lf 1153042465383121056) (lf 3178765)) (node (lf 8560081976655523119240) (lf 5436465223) (lf 13355938164705535475786) (lf 3424585)) (node (lf 132504104607919) (lf 122060287959238) (lf 132507192090855) (lf 3424633))) (node (node (node (lf 84628054252200188107210760) (lf 119860995244116) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 11806208974138999439392) (lf 69825364451415) (lf 69826438225983)) (node (lf 12953329823) (lf 12101460473106039078920) (lf 130307766132933) (lf 3522841)) (node (lf 4094009381) (lf 14966972615) (lf 68726792478797) (lf 3539285)) (node (lf 1515577) (lf 14564384981) (lf 9372026984762366017710) (lf 3408255)))) (node (node (node (node (lf 11275534473) (lf 116559507521576) (lf 11275534473) (lf 11275534473)) (lf 12819341467) (lf 1794139) (lf 141303419347177)) (node (node (lf 1286173) (lf 128658162139236) (lf 1286173) (lf 1286173)) (lf 1613893) (lf 140202699612319) (lf 141304358904001)) (node (lf 15302230181) (lf 129207314784459) (lf 130857387475110) (lf 3211569)) (node (lf 4228243495) (lf 6107619411) (lf 139104127639725) (lf 3539301))) (node (node (node (lf 13825851550) (lf 1884262) (lf 13825851550) (lf 13825851550)) (lf 11658900736126696652828) (lf 68725718605909) (lf 2039929)) (node (node (lf 14832345237) (lf 139654083887216) (lf 14832345237) (lf 14832345237)) (lf 125908377247941) (lf 14832836769) (lf 3227907)) (node (lf 10920724715757726105608) (lf 14027432139) (lf 128108474212521) (lf 3473729)) (node (lf 62126769446959) (lf 990910679573102740) (lf 62129856897103) (lf 3408241))) (node (node (node (lf 14228324501) (lf 139650862661696) (lf 14228324501) (lf 14228324501)) (lf 17114341567) (lf 139103053766861) (lf 68726792364093)) (node (lf 12819095707) (lf 15503909063) (lf 7181492323) (lf 3293453)) (node (lf 1400875) (lf 6375989323) (lf 130857723322570) (lf 3195211)) (node (lf 132504104607913) (lf 122060220711062) (lf 132507192058063) (lf 3539321))) (node (node (node (lf 101715631349909) (lf 131955623329876) (lf 101715631349909) (lf 101715631349909)) (lf 106115691323553) (lf 69825364418639) (lf 1720444884026638398)) (node (lf 12953329817) (lf 128107668906181) (lf 129757943210148) (lf 3178785)) (node (lf 11611234469) (lf 1712209) (lf 62129722662957) (lf 3473751)) (node (lf 3825541145) (lf 14564384969) (lf 9372022478413690945710) (lf 1245208)))) (node (node (node (node (lf 630813) (lf 126455112319016) (lf 630813) (lf 630813)) (lf 1564827) (lf 12765570287955625000986) (lf 132507057660081)) (node (node (lf 2214830101) (lf 139653278580836) (lf 2214830101) (lf 2214830101)) (lf 55531042086981) (lf 14967087321) (lf 17249050865)) (node (lf 56628003266595) (lf 15772377291) (lf 128108608659625) (lf 3391797)) (node (lf 11879702695) (lf 48933972369429) (lf 139104396091565) (lf 3457383))) (node (node (node (lf 10109185061857406386195) (lf 2064508) (lf 10109185061857406386195) (lf 10109185061857406386195)) (lf 16980091053) (lf 68725718556749) (lf 206716306915384)) (node (lf 4228128799) (lf 56630151028807) (lf 14564335777) (lf 3449251)) (node (lf 128104447402149) (lf 14027432133) (lf 136904835670185) (lf 3195205)) (node (lf 11216124826914795126824) (lf 990910679573102740) (lf 69826438324327) (lf 3359091))) (node (node (node (lf 1252047977422454807) (lf 125357748158536) (lf 1252047977422454807) (lf 1252047977422454807)) (lf 17114325151) (lf 14832803997) (lf 1711436585126035516)) (node (lf 14966841503) (lf 44535120453701) (lf 59930162520133) (lf 3244303)) (node (lf 15772016811) (lf 7449862223) (lf 1941613) (lf 3178833)) (node (lf 4094107685) (lf 48934106603545) (lf 140203773485287) (lf 3391869))) (node (node (node (lf 7969822190145161576596) (lf 119861129461846) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 141300197728433) (lf 14967070927) (lf 140754603065534)) (node (lf 2886000675) (lf 8560262138234951729288) (lf 1892455) (lf 3309861)) (node (lf 12685025453) (lf 1513271052884099148) (lf 68726792429613) (lf 3195229)) (node (lf 66524816023593) (lf 119311441666201) (lf 1657386792662171728) (lf 117657945423896))))) (node (node (node (node (node (lf 17314365458) (lf 131951596797976) (lf 17314365458) (lf 17314365458)) (lf 136902151184537) (lf 136903762026697) (lf 141303419363565)) (node (node (lf 50029725442067) (lf 136353804124246) (lf 50029725442067) (lf 50029725442067)) (lf 9445602264933595480224) (lf 14967038111) (lf 141304359002361)) (node (lf 55528357437477) (lf 1486237360290627659) (lf 1612349146650951718) (lf 3424553)) (node (lf 8707709976289488486564) (lf 132505178579145) (lf 139104396091627) (lf 3342687))) (node (node (node (lf 13691617436) (lf 139649252048936) (lf 13691617436) (lf 13691617436)) (lf 4362575917) (lf 122610245001371) (lf 9445818464107210014896)) (node (node (lf 6241624093) (lf 139653412798566) (lf 6241624093) (lf 6241624093)) (lf 14295834821) (lf 17248805081) (lf 17249018049)) (node (lf 15436415143) (lf 7315497035) (lf 136904835915945) (lf 3277117)) (node (lf 16040452267) (lf 12544200349672429731908) (lf 8855504637150434525356) (lf 3457387))) (node (node (node (lf 1946361877) (lf 119859653066816) (lf 1946361877) (lf 1946361877)) (lf 1564735) (lf 14832853205) (lf 140754200363224)) (node (lf 6375596055) (lf 14430052551) (lf 1153043565163249824) (lf 3178761)) (node (lf 128105521160357) (lf 15906611405) (lf 9150666052579047833768) (lf 3227975)) (node (lf 132503030849709) (lf 12617969311018801217558) (lf 69826438291535) (lf 3252619))) (node (node (node (lf 1253401) (lf 138551887888456) (lf 1253401) (lf 1253401)) (lf 11806208975238779568176) (lf 9298154428528259072156) (lf 139104060407996)) (node (lf 10805829789) (lf 12101460473106039095364) (lf 1603340847750594596) (lf 3227925)) (node (lf 3288703013) (lf 13893198023) (lf 68726792478821) (lf 3424597)) (node (lf 169328817668116) (lf 48933972287513) (lf 140203773452495) (lf 3539325)))) (node (node (node (node (lf 145140366901257) (lf 1376296) (lf 145140366901257) (lf 145140366901257)) (lf 136352328261784) (lf 14564270233) (lf 132507192074449)) (node (node (lf 14698127515) (lf 126458467762266) (lf 14698127515) (lf 14698127515)) (lf 1663173) (lf 140202699612375) (lf 17249067257)) (node (lf 125905692598437) (lf 129206509478091) (lf 130857454854342) (lf 3195179)) (node (lf 7449485359) (lf 5839167571) (lf 130307900350669) (lf 3424613))) (node (node (node (lf 1433759) (lf 1753174) (lf 1433759) (lf 1433759)) (lf 68723839311901) (lf 122060489179290) (lf 9445818463007429755056)) (node (node (lf 10805813397) (lf 139653681234026) (lf 10805813397) (lf 10805813397)) (lf 15369674949) (lf 17248805025) (lf 3187075)) (node (lf 31338833174565) (lf 6241755205) (lf 132506789388457) (lf 3277119)) (node (lf 8781505959783715651750) (lf 12544200349672429617172) (lf 62129856929895) (lf 3285391))) (node (node (node (lf 10182981046451145187346) (lf 131954281152576) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 1432213955031851038) (lf 121510733455565) (lf 1153058409375531192)) (node (lf 12819112095) (lf 127008023060679) (lf 6913040483) (lf 3195149)) (node (lf 8560118005452542083208) (lf 6376005711) (lf 13355938164705535475754) (lf 3457353)) (node (lf 106114751766697) (lf 122060287959190) (lf 132507192090831) (lf 3449251))) (node (node (node (lf 84628054252200188107194376) (lf 125358553464916) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 106115691421873) (lf 52232909938719) (lf 210015244632158)) (node (lf 106113677893785) (lf 110514274869385) (lf 128108474179749) (lf 3162395)) (node (lf 7315234853) (lf 16040714439) (lf 68726792478765) (lf 3359063)) (node (lf 4362543145) (lf 119311441764553) (lf 8855513644349823500462) (lf 3441023)))) (node (node (node (node (lf 13423018121) (lf 117659019165736) (lf 13423018121) (lf 13423018121)) (lf 1548459) (lf 52233044189259) (lf 132507057856721)) (node (node (lf 1946378261) (lf 131956697071716) (lf 1946378261) (lf 1946378261)) (lf 46734412161093) (lf 140202699579599) (lf 17249067201)) (node (lf 1368103) (lf 14698537163) (lf 132506789404901) (lf 3309873)) (node (lf 7449468967) (lf 5839151123) (lf 132507057823949) (lf 3359079))) (node (node (node (lf 1543675923) (lf 1917034) (lf 1543675923) (lf 1543675923)) (lf 12953559213) (lf 51133398294557) (lf 25233924184)) (node (node (lf 14832607389) (lf 138555109113976) (lf 14832607389) (lf 14832607389)) (lf 1026937276964864197) (lf 17248788689) (lf 3260675)) (node (lf 10920724719606218145800) (lf 13758980293) (lf 136905372803273) (lf 3522881)) (node (lf 62126769446957) (lf 120960776315028) (lf 62129856897071) (lf 3441009))) (node (node (node (lf 14228357269) (lf 116561655005256) (lf 14228357269) (lf 14228357269)) (lf 140200686117039) (lf 139103053766813) (lf 208915598770268)) (node (lf 14966579355) (lf 127008023109831) (lf 6913024035) (lf 3326221)) (node (lf 1342097980676988962) (lf 7449731147) (lf 130857723322538) (lf 3244363)) (node (lf 864788446912544936) (lf 1777753) (lf 132507192058031) (lf 3187075))) (node (node (node (lf 101715631349897) (lf 136353669906516) (lf 101715631349897) (lf 101715631349897)) (lf 106115557171377) (lf 69825364418591) (lf 1720444884026638398)) (node (lf 864779649745649816) (lf 8560262142083443769540) (lf 1062977070777794724) (lf 3211553)) (node (lf 12684992683) (lf 62127843434569) (lf 68727060930637) (lf 3490135)) (node (lf 8120639529) (lf 16711885015) (lf 1974385) (lf 105563317338136)))) (node (node (node (node (lf 147339658756124) (lf 128654135607336) (lf 147339658756124) (lf 147339658756124)) (lf 12819194011) (lf 12765561280206010400794) (lf 141303419314385)) (node (node (lf 4093911069) (lf 128658296356966) (lf 4093911069) (lf 4093911069)) (lf 1459212463857270853) (lf 14967087313) (lf 141304224686273)) (node (lf 1324083581899038754) (lf 1053962173398221003) (lf 136905372803303) (lf 3424565)) (node (lf 12819243183) (lf 46734814781461) (lf 139104127590605) (lf 3539303))) (node (node (node (lf 1220629) (lf 2080894) (lf 1220629) (lf 1220629)) (lf 16980091037) (lf 68725718556701) (lf 206716306915384)) (node (lf 6375612447) (lf 56630687899719) (lf 17248755873) (lf 3482023)) (node (lf 101716705222823) (lf 14832771277) (lf 9150666052579048063176) (lf 3227973)) (node (lf 11216124835161333678124) (lf 1761367) (lf 61030076833871) (lf 3391859))) (node (node (node (lf 118208171548823) (lf 126457259802696) (lf 118208171548823) (lf 118208171548823)) (lf 1144019871287591070) (lf 16980353229) (lf 139104127525053)) (node (lf 8191210140627843104918) (lf 48933703852103) (lf 59930162520101) (lf 3260687)) (node (lf 128654538801323) (lf 14027448523) (lf 62129722712165) (lf 3211601)) (node (lf 4094107669) (lf 66526426882121) (lf 131407411994831) (lf 3416479))) (node (node (node (lf 7969822186296669536392) (lf 125358687682646) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 141300197728417) (lf 17114587355) (lf 140754602934462)) (node (lf 1351717) (lf 8560262142083443769480) (lf 61029808365639) (lf 3227943)) (node (lf 15906250925) (lf 14027448521) (lf 110016382146554406048989228) (lf 3277149)) (node (lf 66524816023577) (lf 136903762043033) (lf 1657386792662171696) (lf 119856968712216))))) (node (node (node (node (node (lf 1122313) (lf 136349643374616) (lf 1122313) (lf 1122313)) (lf 136901614182553) (lf 119311307448473) (lf 132507192107217)) (node (node (lf 1270031589472165906) (lf 138552827412566) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 9445602264933327044768) (lf 17114587343) (lf 17249067261)) (node (lf 6778331173) (lf 1486246156383649867) (lf 13208364209366475784230) (lf 3457321)) (node (lf 1433647) (lf 16174948557) (lf 132507057873101) (lf 3514795))) (node (node (node (lf 647199) (lf 1572928) (lf 647199) (lf 647199)) (lf 4362575901) (lf 122060556427466) (lf 8892402629997261095088)) (node (node (lf 10805813403) (lf 131957099724906) (lf 10805813403) (lf 10805813403)) (lf 15369576645) (lf 14967054497) (lf 17248952513)) (node (lf 15436464295) (lf 5436448837) (lf 128108608430249) (lf 3309885)) (node (lf 12819226791) (lf 12544200349672429731860) (lf 9298226494919463764140) (lf 3195245))) (node (node (node (lf 46731190542357) (lf 125357211287616) (lf 46731190542357) (lf 46731190542357)) (lf 69823350956079) (lf 14832853197) (lf 140754200363192)) (node (lf 6375858207) (lf 15503794375) (lf 1153043565163184288) (lf 3211529)) (node (lf 6789194545579406164104) (lf 8707854109071898132676) (lf 9150666052578913616040) (lf 3342663)) (node (lf 106114751783081) (lf 12617996333166656798742) (lf 69826438291503) (lf 3375481))) (node (node (node (lf 18143619751945) (lf 139651399532616) (lf 18143619751945) (lf 18143619751945)) (lf 11806208975238779568160) (lf 1826911) (lf 1153060608667254972)) (node (lf 106113677910169) (lf 12101460469257547055112) (lf 1603336999258325028) (lf 3227927)) (node (lf 4094042157) (lf 14966972619) (lf 59930565189709) (lf 3473749)) (node (lf 169328549068820) (lf 66526426865689) (lf 140203773452463) (lf 3359103)))) (node (node (node (node (lf 145140367032329) (lf 105564391079976) (lf 145140367032329) (lf 145140367032329)) (lf 136351858360472) (lf 16711884953) (lf 132507192074417)) (node (node (lf 14698143899) (lf 131956025983066) (lf 14698143899) (lf 14698143899)) (lf 1663175) (lf 122610245099679) (lf 141304358969537)) (node (lf 11544101029) (lf 14698520779) (lf 130857454854310) (lf 3244331)) (node (lf 3154468903) (lf 6107603027) (lf 130307900350637) (lf 3457381))) (node (node (node (lf 1695903) (lf 1785946) (lf 1695903) (lf 1695903)) (lf 8389107757) (lf 1810525) (lf 811091)) (node (node (lf 14832378013) (lf 136355548954736) (lf 14832378013) (lf 14832378013)) (lf 125907840344261) (lf 14832836817) (lf 3195139)) (node (lf 31339370061863) (lf 7315497029) (lf 136904835899593) (lf 3350935)) (node (lf 1450033) (lf 121510330671253) (lf 69826572574827) (lf 3309935))) (node (node (node (lf 117108525703317) (lf 136352327729216) (lf 117108525703317) (lf 117108525703317)) (lf 12953575599) (lf 139103053766869) (lf 1153058409375531192)) (node (lf 14966595743) (lf 14430101703) (lf 7181475939) (lf 3244301)) (node (lf 8560118009301034123400) (lf 7449747535) (lf 13355938164705535279146) (lf 3490121)) (node (lf 132503030833321) (lf 118761685827734) (lf 132507192090799) (lf 3473785))) (node (node (node (lf 101715094462613) (lf 126458065109076) (lf 101715094462613) (lf 101715094462613)) (lf 106115691389089) (lf 69825364451407) (lf 210015244632126)) (node (lf 10805813401) (lf 128107132035271) (lf 130307497435301) (lf 3195163)) (node (lf 7315365933) (lf 16040845519) (lf 68727060930661) (lf 3408215)) (node (lf 4362543129) (lf 136903762043093) (lf 9372026984762365821102) (lf 3473791)))) (node (node (node (node (lf 13423149193) (lf 119858042454056) (lf 13423149193) (lf 13423149193)) (lf 1548443) (lf 52232909905995) (lf 132507057856689)) (node (node (lf 4093878299) (lf 136354743648356) (lf 4093878299) (lf 4093878299)) (lf 55530505183301) (lf 140202699579551) (lf 17249050873)) (node (lf 56627600613411) (lf 15772278987) (lf 136904835916005) (lf 3326257)) (node (lf 7449600047) (lf 6107586579) (lf 132507057823917) (lf 3408231))) (node (node (node (lf 1812111379) (lf 1966192) (lf 1812111379) (lf 1812111379)) (lf 12953559197) (lf 68725718605901) (lf 25233924152)) (node (node (lf 8117414157133615939732) (lf 139654620758136) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1630279) (lf 14832771233) (lf 3350935)) (node (lf 10920724719606218129416) (lf 14832738507) (lf 136905372803241) (lf 3547567)) (node (lf 62126769446953) (lf 118761551593620) (lf 69826572574799) (lf 3457393))) (node (node (node (lf 1237015) (lf 117661166649416) (lf 1237015) (lf 1237015)) (lf 140200686117023) (lf 14832804045) (lf 208915598770236)) (node (lf 12819095703) (lf 1035945575865450695) (lf 7181459491) (lf 3162383)) (node (lf 11745468587) (lf 6375989319) (lf 129758144315562) (lf 3293515)) (node (lf 1080961229026328744) (lf 48934106603593) (lf 140203907735759) (lf 3219847))) (node (node (node (lf 6789122479188201341064) (lf 138552693194836) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 106115557171361) (lf 12913148743045081579550) (lf 140203773386943)) (node (lf 2617548835) (lf 7969930299079227113608) (lf 127558718357668) (lf 3277089)) (node (lf 15906218155) (lf 62127843418185) (lf 68727060930605) (lf 3359067)) (node (lf 8120639513) (lf 14564384921) (lf 62129856946225) (lf 109961363914776)))) (node (node (node (node (lf 1417373) (lf 131952670539816) (lf 1417373) (lf 1417373)) (lf 1400987) (lf 12765570287405265141786) (lf 141303419314353)) (node (node (lf 6241394717) (lf 131956831289446) (lf 6241394717) (lf 6241394717)) (lf 1459221259950293061) (lf 17248805085) (lf 17249050817)) (node (lf 1324114368627269666) (lf 1679437) (lf 132506789404873) (lf 3473717)) (node (lf 16040468655) (lf 51133264076869) (lf 139104127590573) (lf 3359083))) (node (node (node (lf 1677893651) (lf 109964048269376) (lf 1677893651) (lf 1677893651)) (lf 139101174472877) (lf 12839352759550854397980) (lf 141303956185305)) (node (lf 4228112411) (lf 56630687948871) (lf 17248690337) (lf 3514795)) (node (lf 101716168335497) (lf 15906513101) (lf 9150666052579048063144) (lf 3342661)) (node (lf 11216124835161333661736) (lf 52232641470535) (lf 61030076833839) (lf 3424627))) (node (node (node (lf 10604445847) (lf 128656283091016) (lf 10604445847) (lf 10604445847)) (lf 1581121) (lf 16980353181) (lf 140754468831452)) (node (lf 35736342749209) (lf 44535120453641) (lf 55531981545509) (lf 3293455)) (node (lf 1417261) (lf 14027448519) (lf 68727060930667) (lf 3342673)) (node (lf 3825508373) (lf 48934106505241) (lf 131407411994799) (lf 3441021))) (node (node (node (lf 7969822190145161576584) (lf 126458199326806) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 7121298999747529801888) (lf 14967070879) (lf 1153061708313116862)) (node (lf 2751766563) (lf 8560262142083443753096) (lf 1612349146651181126) (lf 3309863)) (node (lf 12684992677) (lf 132505178595529) (lf 110016824881924623630434348) (lf 3342685)) (node (lf 66524279021593) (lf 14564368585) (lf 1657386792661942320) (lf 125354526933016))))) (node (node (node (node (node (lf 40134926082057) (lf 138548666662936) (lf 40134926082057) (lf 40134926082057)) (lf 105565532782744) (lf 136903762026649) (lf 132507192107185)) (node (node (lf 10671595675) (lf 139652339056726) (lf 10671595675) (lf 10671595675)) (lf 9445602263833815416992) (lf 17114587295) (lf 141304359002305)) (node (lf 6778363941) (lf 13893214411) (lf 131407277777095) (lf 3522857)) (node (lf 3288719399) (lf 16174948553) (lf 132507057873069) (lf 3375461))) (node (node (node (lf 647215) (lf 1638472) (lf 647215) (lf 647215)) (lf 8389140541) (lf 122060556427418) (lf 9445818464107209818288)) (node (node (lf 10537361557) (lf 136355146301546) (lf 10537361557) (lf 10537361557)) (lf 14295867589) (lf 17248805073) (lf 9482770506747171700928)) (node (lf 1384489) (lf 6241787981) (lf 136905372803301) (lf 3162431)) (node (lf 16040452263) (lf 12544182333624451366932) (lf 9298240007367613317292) (lf 3309933))) (node (node (node (lf 5704458261) (lf 126456722931776) (lf 5704458261) (lf 5704458261)) (lf 69823350956063) (lf 16980353243) (lf 140754200232120)) (node (lf 10805829787) (lf 118211393167559) (lf 1153043564894748832) (lf 3227913)) (node (lf 8560118009301034123428) (lf 1695823) (lf 1925227) (lf 3408201)) (node (lf 132503030849705) (lf 122609976533143) (lf 110620845065368920025317422) (lf 3408249))) (node (node (node (lf 84628054252200188107210772) (lf 117661971955796) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 11806208975238511067168) (lf 52232909938767) (lf 2089087)) (node (lf 10805829785) (lf 12101460473106039095304) (lf 1603340847750348836) (lf 3490073)) (node (lf 7315267629) (lf 16040714443) (lf 59930565189677) (lf 3490133)) (node (lf 169328817504276) (lf 66526426767385) (lf 9372026984762366017742) (lf 3383707)))) (node (node (node (node (lf 110512261243017) (lf 109962437656616) (lf 110512261243017) (lf 110512261243017)) (lf 1564861) (lf 136903761928345) (lf 141303419363537)) (node (node (lf 119857371906203) (lf 126459138850916) (lf 119857371906203) (lf 119857371906203)) (lf 13557612740) (lf 140202699612367) (lf 17249067249)) (node (lf 15302197413) (lf 15772262603) (lf 127558852591782) (lf 3178801)) (node (lf 4228243499) (lf 5704933395) (lf 139104127639757) (lf 3506533))) (node (node (node (lf 1695919) (lf 1867876) (lf 1695919) (lf 1695919)) (lf 8389107741) (lf 51133398294605) (lf 24831082578)) (node (node (lf 12684861589) (lf 138554572243056) (lf 12684861589) (lf 12684861589)) (lf 125908377215173) (lf 17248788697) (lf 3219847)) (node (lf 10920724719606218145828) (lf 7315628109) (lf 136904835899561) (lf 3440961)) (node (lf 62125695688745) (lf 120960776315076) (lf 69826572574823) (lf 3375473))) (node (node (node (lf 10470228117) (lf 138551351017536) (lf 10470228117) (lf 10470228117)) (lf 12953575583) (lf 121510733455517) (lf 2072701)) (node (lf 10671579287) (lf 15503843527) (lf 6778806307) (lf 3260685)) (node (lf 8560118009301034107016) (lf 5302214727) (lf 13355938164155175485482) (lf 3162443)) (node (lf 132504104607917) (lf 999917878962077846) (lf 140203907735783) (lf 3506553))) (node (node (node (lf 101715631349911) (lf 128657088397396) (lf 101715631349911) (lf 101715631349911)) (lf 141300197744825) (lf 69825364451359) (lf 210015244501054)) (node (lf 12953329821) (lf 128107132035269) (lf 129757943210180) (lf 3277083)) (node (lf 11879686315) (lf 8781650092566125297862) (lf 62129722662989) (lf 3424599)) (node (lf 8120705081) (lf 119311441764505) (lf 9372026984762097385646) (lf 92369177608216)))) (node (node (node (node (lf 368669) (lf 125355600674856) (lf 368669) (lf 368669)) (lf 12684976283) (lf 12765570287955625001034) (lf 141303419347153)) (node (node (lf 6241361947) (lf 138553766936676) (lf 6241361947) (lf 6241361947)) (lf 55531042054213) (lf 9371950412022486253726) (lf 141304224751809)) (node (lf 56628003282983) (lf 129207314800843) (lf 128108608659657) (lf 3375413)) (node (lf 11879702699) (lf 1744981) (lf 139104396091597) (lf 3424615))) (node (node (node (lf 1812127763) (lf 2031736) (lf 1812127763) (lf 1812127763)) (lf 16980123837) (lf 68725718605853) (lf 206716306915384)) (node (node (lf 1302559) (lf 139654889193596) (lf 1302559) (lf 1302559)) (lf 47834058006599) (lf 17248788641) (lf 3416479)) (node (lf 101716168335525) (lf 15906480331) (lf 132506789159081) (lf 3178821)) (node (lf 11215908654132681343016) (lf 120960574849172) (lf 69826572574767) (lf 3482023))) (node (node (node (lf 47830433718291) (lf 119860189937736) (lf 47830433718291) (lf 47830433718291)) (lf 17114325167) (lf 16980353237) (lf 208915598639164)) (node (lf 14966579351) (lf 1646665) (lf 1876069) (lf 3211535)) (node (lf 15772000427) (lf 7449731143) (lf 130857655943338) (lf 3342667)) (node (lf 1080969475564863656) (lf 66526426882133) (lf 140203907735727) (lf 3375485))) (node (node (node (lf 7969714099905612644488) (lf 139652204838996) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 141300197728441) (lf 14967070935) (lf 140754603065566)) (node (lf 6644080675) (lf 8560226109437932765320) (lf 129757741613220) (lf 3227941)) (node (lf 11879686309) (lf 1513254010252525640) (lf 68726792429645) (lf 3391835)) (node (lf 35737953443865) (lf 136903762043081) (lf 62129856716849) (lf 116558433779736)))) (node (node (node (node (lf 1679517) (lf 136350717116456) (lf 1679517) (lf 1679517)) (lf 104466222497946) (lf 122610379350219) (lf 132506789224625)) (node (node (lf 4093878293) (lf 136354877866086) (lf 4093878293) (lf 4093878293)) (lf 1459221260487196741) (lf 14967087265) (lf 17249018097)) (node (lf 127005338443943) (lf 5167996997) (lf 132506789404841) (lf 3506485)) (node (lf 11745452199) (lf 48933972254741) (lf 9298240007368016167116) (lf 3391851))) (node (node (node (lf 46730922074131) (lf 116561118134336) (lf 46730922074131) (lf 46730922074131)) (lf 139101174472861) (lf 12839492372788972978204) (lf 141303956185273)) (node (lf 6375596059) (lf 1468220762757857351) (lf 1153043565163249872) (lf 3547567)) (node (lf 97318121808009) (lf 14832738501) (lf 8855486620552901755048) (lf 3162439)) (node (lf 97318524526761) (lf 12617996333166656897094) (lf 69826438324303) (lf 3473779))) (node (node (node (lf 14362542231) (lf 131954818023496) (lf 14362542231) (lf 14362542231)) (lf 35738356260913) (lf 139103053717709) (lf 140754468831420)) (node (lf 1297054836638056472) (lf 48933703852101) (lf 59930162274341) (lf 3326223)) (node (lf 3288703019) (lf 14966989007) (lf 62129722712141) (lf 3375445)) (node (lf 1387141674337337364) (lf 66526426882073) (lf 140203773485263) (lf 3473789))) (node (node (node (lf 7969822190145161560200) (lf 128657222615126) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 9445602264933595545776) (lf 14967038159) (lf 1153061708313116862)) (node (lf 6778298403) (lf 1663051) (lf 1612349146651181094) (lf 3326247)) (node (lf 15906218149) (lf 16174948559) (lf 110016824868412175078228012) (lf 3211615)) (node (lf 106115288604825) (lf 16711885013) (lf 1657386792527724592) (lf 126454038577176))))))
set_option maxRecDepth 524288 in
private def p2312686 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x29761f683b291ef0a5c47b84e111ce1efa52dc0d507a1296626584cd11351c0638081308dab1f4c36a4a5789fa262c27049f98c5e27e41df4a558202294e11181e094a308642154a4f8ac6194a526c1b50bfd292e2b68a4a8ec71f2c3b14a4b852e230e1d188c30ec51e2e3e5878a8f331e643f64a49840e1922523c56d12de285432947498f961d221f5c3eb11952916168805d07a1290e265856d13852906319892b925619aa51fc7970cd528f62d4855094770e444e04a398cda28de4958634946b27dc31d47b58f6e1ed2519c6950c8528c61f089778c66265c1d147678a5225da38fc3a50ece1c7c0f14a2f8ab628aa4c7c5af0576263c3354a2d8a5218aa515c4cd09c51b6636c8028924f249c319409381260212514c51309dd289e15d8a25877e1dc43ccc7b70f3213f2511c2510cf528862d48626943f07d431b4a1d8aba194a50dc95f137925ee4bd81e0943307bc31a4a178f2a1ade35b87bb0c5d1f2631a856d0f91285648987d694271f8c39081e08fcb1f94508c7e70f5d283e2f78550941b264432b4a0b8ca62644335495f92be1f72504c5ab09a213f2503c03b05220ed2502c105121d280e1288678825304a42fd4a0192261d7a477c3f70c911ee602381e48f2f1fac38bc7cb0f2d1b062c489ca873f18bc3dc86c10e2e1e1c0f2839f09c91d86477876093ff1f1c31b49fd87ca011c4dfc9bf0c7127ee1f281fb0c6d27e63b687db0f7527de4c687c493eb06d42fd49f38b5219aa4f8c42d098927be1c583a293db16b433549eb89c627a63c389e78d821ee431749e58442198a4f1c38b0749278647884e2917f18bc45f863893bf111c330473393860a5c49a46bf8d7e1cca4eec5b909f92306460878a93b716e427f49d98b5213fa4ebc29509c127562b1865493a70e3c46a49d1899a159414c84e0939f13344e6c55b09c11ab63ea86ac91bb237401449cb846e197a382c0470e091b26364801a9393119426247c991861f224e3c38b138b011c1d249c3852e1382355c93509c11aa635586a893830aec1df49bf8f9e1af41d249bd844e195a4ddc04703c5253627088c30f151eb62ae86530fb21adc3e386328f1b0a5c270878d0745171e01485c70dba1e043d6474f8fa61d3a2cbc69b137624ec2cb894c9377198432f846112c925d61c28974927708fc49d49b9867a0ce427749b5936a26de22d859b0cb926d64a889b38cba197c22e893a936319dc33d82551201266e169899a935f0b44285850f0ba604824d6c3f310f526ae2e98628935307c4003806a934f032406a828291c3114c470467f8bae19fa4d2c1ff01e201f24d1c40b098d23be4778638920f174c48349a18f9a18d24cfc8f10c6526763f586b90c651d2e3db874a9337174428549998f8e18d249cc9390c69265e49887c68ed71b043b583be932b0fec32449938ca6264649487d6931f24741df476f8f961dba4c6c7e70ed5262e48987868e5700a412486db0f561caa4c4c4d10f070aec27e434d86960d3236fc7830d6b00a435a86de930f08dc33049858b8619aa4c1c4650cdd260629c820692ff164c01147078d7e1c1a381c7cb0e0525f6494878692f725cc32b497985960f324bbc2af09dd25d62c9862a92cb165c4b2497391821c6a4b8c8c10ec525be2d7896d899613f2280c4cb0a011c063c4870092d7178c33b49698596142a4b3c1a50061239647287e4869b0d3433547198fb61c623c4c7db0f1125962cc80228dcf1e1437349638a66190a4b0c2cb079d14162dc850492bf18d435cc6b90f911bae3e986ea92bb19bc1ac866c92b710b42134959890219ea4abc3bf06ae19aa4aac5b50cd5254e0e882848e0b0e2c1d346bb8d761c124a8c59d0045253e29182010c89253622f865c9297195c4a4c7c7128f1f6c3ec494587e6250e3518642928324a438b493f87e612041e5493d8886109a390c6bf0e4124ee11e802292731f1c49bc7db0e32079235ec6bd0ecd24d61d3878d8f1a1edc3b249338ece1c7e3c2871e8e8f1d1c498c7db0ec124be15583ae925b19b4495c7c512531f9c3f2492789fa249648987c492471f243e587b29243122c1e846fb89961392376c74b0f6e1f3236bc7c30df51abe01486d70d5e1bb4042491f8a2a190a3a6c6bd0e9924763b787cb0fd51d0e3e1874288cf0e4423382bd077d246e34983f10902131a48cc8ef0e31245e28d89158d3e190a489c7e70f25244614b84e4921f132c271490d881a191a47bc38d0c5d0cd619a88f6921713d427883410b2a008a480c36b12012426266855b0a95241e2e88030920b13342b18548920713342b188cd0a921f5c3cec7e70f3924060d4803091ff0cdc0ba802291fb0cdc21448fb842a10a247cc367084923de19b865c91eb085421348f382aa087a478c78911df1f6c3e348ed8f6e1e62463c8c7000523ae0f080fb09ed125612c84950d0123a601d81e491cf1aec3c648e58d821d7a471c4f709de14bc08648d38006041c46948e188a2008a46fc23b0b1d237636b88db80361b2e35786ca8d531aa400148d98632155246bc0410092235600188d380361aa43e986c88b1f16442c7802291a3123c21248cf8ada2336113865491970b2c1e448c986260a3a463c0290d5a1f5436b48c58dae00a2461c65311831ae43ee48bf8f721f9c3e248bd8516154245dc82707b620aa45cc1ef1049) (q (ReplayFast.packedGroup 6 0x16bc2b68191031229c43c985fa976f26c41e44bb5819e01725d9c355176303144624baf807a078a5d6c22703da2b0a5d5c531001e0be25d4c46d13092e9e2e4850c974b0a241e64ba387ce0f744414ba185220eba514c2b114512e7e236866a973b11a443d4b9b870a13225ccc1cf05052e5e1c68418972b073c3134b9387ca011c50f89199232078a07bc0f702112e463518aec971f15b42fc4b8d8fae1ba420b4b8b8d7a18ba5c4c0f1098526ee0f689ba970f0e2c4084b8586b60e225c1c44307652e0636f847496ff1174330435f898613241af8388945f0414517493392660e9a5bec66b13da16bc44d4b1b88122c6a5bac75906ed08fe11f845d16e92dee4e7897d92fa27b25bcc5b70cd925462cd895096ef115c1d94b75847e2ad411ec23d08b504c609a8131030e06ea5b9c37700361d725b8c2990ade2c3a5b7c42f07452db602383a696d706b413e48cb87e2232a5b4c4fd0c5a0efa5b3c5750ca904a6538856d0252243a5b2c16b0ca92d8e2b5865496c310b44f24b5f89a6045427f4b5d85160eba5adc0a7076d2d6636386cc82670624099479992e6078a15cc5c305721e644c24b5787221ada5aac3f711952d265a4842496a716042774b518eee15525a7c3750abe17e25a6c419064210725a5c00705c92d260698428814f029c0274b478a2e25a25a2c5890cc52d0e19788da81fb03f40f24b418b1213da579c5b715e52cfe2bc810293232644337477b818202e403446e3887a1acc3bd404b8dc6012a59ec8c10ca900ce019839307812cee0e7862a96730abc2794b37855e0eba59ac0fd11a92cce1c780410749255e238895696630d5c1df4b2f87f620aa2cec6610cbe16744704b2d8a3a25a2595c4cf0d592ca61c5888692f30fe44bc4b27852e0e8c31689108327062c0c9812e964b0a5c2734b238b5e211a590c8930b5a224258fc4cd10fd2c7614b83aa963714b432143fb84060fea58cc38b0db52c5e02481e2962b152c191854e9627001c1744b118a2613c2587c10509cd2c362e4850a961706b42fe439b83ca18b41cd84e496130e3c3544395872a1ac2583c57d00361ea2503c7890e32139450381e4960b00ec1da4b03822e04544634b0187de0eba57fc92b0c692bf627a84ef02fe043257dc2ab09ed2be63a786c88ed71dac3e24af78a4e13c2326c2030c992bd628a850a95e706bc2fe4af18a361912576c40715d91b8e37186cc95df148432149b3847e118422f858f13650a761a483a50746010416c832505392bb61018646847f1974330823f0b1d0a7614e87370e7e1aa426982c095d70cd41478341067e1972574c29907452b9e26586b695cb07bc0f9880c95c707cc4054ae1901607f43f84adf9066158c4174add83fa001c09a49db89a2276a3edc7db136b22ac2b188988fcf16ac2a447db91561f2c44c47d594b21f4e2b184e08f97133427047c38f8622942b1889283ef202c0fb87f08f8715742b688908f830ed405883ae8f7f05bc2a947bd85160a9c3d5c5510ef2169a3d2c1eb0f0b04140f0478186320a3a3bcc55102ea155a3bbc1710219040e081890e8e5b1a744da401b8e5a006a38ac72d0e291bfe39686fe80531e0401447558f021d52367c7ab0d9d1ace3d586b280071eac00146b18f861ac237bc7c30ded1b963e186e48dc71f0c37146c78f861b1a3bac7d50f491dce3ea87788ea31f543a8470b8faa1c2a393c7d30e4d1c263e987088db71f2c36d47358fb61dda374c7e70ee91b8639a86e880731e1401c46dd8f0a1dca317c7c10c5d1b6e3de862e8da71efc31740398dc200e2014c6dd00511b3e36d802880371b4c00d46cd8d9a006a359c6cf0035000e35980028d631ac40014adb899a23da1e2c3db0789295e2658a5695b307d44fe4ad78b562622282c4d10a09272e34b89ca95ab003c03e4a638fca19b23ddc7db0f76298a569c36d06be18a2568c62306c218aa567c2d90bf128e62d78a388f6f055c2aa47a38f6e1e8a566c7d90c6d2b2e3ee86b90c6d2b260458426958f003c03f4a7f840229fa562c92913d92b0e0f0871b8f961c6a560c7c70f3f1f6c3cf4abf923218da55ec15503551f663ec87c695770e444334ab9870a131255bc5850b0e008a55ac58f0cbd1b5636a8028956705d40ad4ab188f619ea53dc2bb14f50a7e14f82e8955f08bc32b4043808608bc0f14aad8142078a368c01b0f021b42555c55d0ca92aa625c862a954f188c19e8628954b02b401143fb87f6191a551c52f0c912a860778282953f132c4354a9d83a214dc53c46ad8d5a000a365c01b0d961c4239dc7c30e752a6e01d81e28e731f5439c4a998ab621ba54bc0a700a52a563f285fa9527264432a47d98fb61f6432a4a918bb21a02547c4ab04f92a361c084c0951716e43354a8985860f32543c22104fd2a163498958950703a404680da950324943194a7b94f613f253fc52f0c8928462b686548f2728443c94a7d8a72192a434c39110d129ee31683c294f31a941c3862894ef17ec32a8a75928e1ec24bfc2ad09dd16862ca897e8b3f167c01085a08e7f1f4c39f4a738536139a538c4cb0b5e13fa537c01f003a168a1e2c2bb0c6627dc1e24a6d88e619ba535c1a302b529a631b891903c1299e230845f0045116e22d845d004529961a483be94c71344317478d89961e32530c5d704ae19e252fc3f712c5) (ReplayFast.packedGroup 6 0x16e43364c8b8ba6322a679c3e916ed33c6525882699df043427b4ced93ca0782675c03d03c933265bc8cc899d30a2c2124ce78eee154a109c213168933961138a1299c708143244ce18a2a192266fc22717862f8a4d0c8e7134133761328269031206e207ac4cf01ea138a66dc5c50cda06446684c7598ea0eca66cc38b13cd335e506866c99ab059c0b6826899a705940dc4cd1899613fa667c1f90c6933362b886c894c716b453189f4999704440a74cc98b6e17f2663c09d04c933161c8846913811ef615587bc998719bc1e0c0c1078133061c58976997f08ac65ec43b0cad32ee21c8293074531e60d88c789973105c32982ff19712cc602381de86b30d645984957931a24a44ab4cb98ab215424b8c97118690d2e1a583590bf132de18c8424996b06d41344a2789a2289a659c29719612e4e0fa8b928beb1a1433042638ab217d4331822104c532c631988f109c92a061ed8a80995f158c2714a69845e29a24a6c56d1299230e2ae88c2995b10c43294cab824a0522654c7b1194f251c50e4ca58f2e19b2651c297129932863c4876c993f24a44aa4c9d80c201f264dc2fb05120bf264cc58b055215441b5828e992f07443114c958ab615225bcc18916f12da6489898d16d1271e1ec89c6944f0f745134c938ab6270a648c3ed075d25962ee85e1106204a441d40b3868602cc01146af991e117422d89650472197a04bc41d082e02f404b86ae991f198432e823b12c932361c383fd097d322e28f811f0a19275e2bb89d6991308b412487270d91321e12a867a990b179412986789907035c02e418b8cda257405c818b118930e61f08c3899030e1c35284c898ff006c3d4857a98fb136c0f04c7b8c6a23c44e74c798366237262bc10718ad31de05980a9043d31d6576804e95032a0456b4c73876e02bc0274c7187fa2cda637c4690cd531b6292850e98d7303c3194c698ada243a633c0ab05052ec61a58bb08ce311cc123867098cb1a1432e473985321ce2631c117032613fa11fc69d047d318629984090c85317e2048aee932f265c1d34c5d808e24d262dc5350c9531662ee8bf898af08b45344c5588d227b2302c605098924d614b89351221314e111810703bd31462388984989b0e446264c4f8226052a626c4690781312e12388dc989311a433740bb884a0db42a840b9817202ec3374c478d02182433d4c4587ae18da621c1b5044e29da620c0c50e5530f60c88c3c987f03d40f04c3d830e098a61dc34906f130e614b89c30c5a0e9a61bc4310cad30d61c684310749058e0b1826298670d5427e4c3187c218da617c1590aad30b60d4825a9857089c1314b3582022cd258bc225162d0ade23882b7077d30a62d6866c984f148c3244c258cde25745c04c2389a218ba610c535040d307e32386430a5e081a58ec3e31639307635085330c95244608289109837048428845bf8b7e1b5260cc577161e305e1958652982b00d40424b67845a2d9a1e1c9f707851c8e11886b30e45304e21c8652982318d4607c9e70f8930362fc863305b613f21f7c3ef00b9302e0ce81d498130e341d249b18d0e26c24f1c3d713c5026e133809b04c5301e3428676980b0c9419389ee9807300c132809d0132278a601c0a3013e278a600c0ff03c92ffe11b8bfa970b03c426184c508162e125fec2510d262ac25fdc69d0cc1294e0838a5297f305642a94bf5928e2fd432943a1874207925fbc5c916592fd649886b709b20e8a1ccc1f3020a133427187870f22239c4f387210f9a07941cc863897e703c41424bf181e20a1a5f7c10513c3278431a4933899e1aa2488c29712220794316893297db08143234beb890219da5f4c1b5025d2ede2408bb697cf16bc53b4be5844e1e1231ec4c50c7a13025f1c7dd0ca92f86128868d0cf52f7e0248bdd853223525edc9e70fad2f661f483b297af041c5154bd58b1a162c0114bd3803e00742d24bd18a660bf25e7c2bd118d2f3611c823b14ce008c1a0865c97971134330865d047208ec1a0802296db0e2c1ec8b6c97930e1c17d4bc78bf2248c31a418d831a03e40a94bc5836a17f25e1c22703d604145614bc1899a16b42708bbf93ea2ef63c487b093d313344f48a2e97771954329822b04520c9c5b94acf9706110c0538a47863210a2469c4570cba19840c088d300460cf425f84c904ea033606680f291a702bc5bb4793863e0a6a3a0c9e909c11ce607f88d2877b08b42bc865485b3133c35b41298ada132c2d781290cda1e4c16c84fd14ae291c3ca871706561e244a387b3121e19542fd80a302d21b4412f8713140a06da16cc5af025219ac265856d05b20d5456787b30f621e2c38b8947121e138453886530e721d0415f83bd0db51ce619580f50e721ab414d838f0db52b3e2d781290cd60d5416c866d0f260314265856d0bf21b543ac8acf09c2239c3ef865317730c9c1bb4acf86aa0c941bb41298b5e132c2b687eb0fd21fb43c58717128e1ed448784e114e204a432986550bf605a419581870146236c38888cd036d0b662d784cb0ada0b6433587eb0fda1e2c3da8acf09c11ebe1f683c885b30b642d784cb0ada1ecc3d887af0f16251c494890f09c2194c32a866d02d20a5405187931767236c5d942d98b5e132c2b685f90bf60dd416c84e10f0e239c49487df0cda194c32a87931766028c0b288da8f27))) (q (ReplayFast.packedGroup 6 0x123c0184e0b86de00c2095c0d908f204ac0184daf81b236ba58fcb1f10f538263e387891b45381e5da83ce9c0b229c430889f115a220c4598a1d142a2b5a245c48b1c06240433b4e0389160f22700cdb502ae154c2aa83170bdd37fe419855d106937f62ae85ab188537b61c58dec9bf711240114df990ea0e2c4424df78716230a6fac8611be70f544f7426f9152218c44288a115ae22ba136c26d04de131a6f8c3e507ae1fe26f7c76113dd30563498c149bdb0f5c4bb4d5f8352357a6f5c6a1172937966dc8de49b5f0344660c28b08552f0644a88b3129a22b24c8c86b19822252478c78f11ce1af43e6863310e627bc44147d390322f04447412b88ca090c4788897115222dc4598d95099a147429b88a1104228fc3e9812b1b5d23c60cd81a908ca10b41218477093a189c6dc8d930ca626444784de9898e09b43234de794b2194c3ee87d70f1624a46e284e11b3619b26f2c789128e194c4e64de386da00c26e5c895116a22cc6e5889e8f2f1e5c67a4b4b90ba206c44d887f169620026f0c3db07ae214a6efc8771bbb21941ea8886944b22ac43288b1110e228c15d838b09a216ac5124b4b85762d2a6edc8ab0aba22c26ecc841107a211c56b884a9baf08646be4d15912a229c45988611106227c2b18d149bab22a46e9c5b91141374608781829b33226445584cd1b31306e2918c1a9b9f22e441b4dad9a9a0f8442a47d39b5a371433787eb0d7218d43e948f1910e22d46e688f11a99373644c88ab139e22c24e6c8971152273445747c38f8619526e5c1291159372643a8d4d1109371e42e83e110dd37163ed88b685df0bbc19c82b29b870ce43134dc1844e21126dfc899116221443ed88c1119d36f60da88449b731f0c6dc88969b77119452c883b105e19bc3f5878b09c21f0c6dcc8a90ab622ba6dbc1fb0c692f0644e889b1782211a6dac1a90342154a6d9cae30c6936c635286269b5f11942728cb10f0e24a43378b7f96fe21da6d6c78711ce24a43e6866f0c6a22d26d5c9970c6536a626884fe9b4f21c41c588809b4b1e2c38b8da11b4729646ce4da1912221ec44788591b3f0aec4ee4d9d89ca1f54082881a8fa7229c44a87d31165366e44885b9111d366645a8823113204146584a5994b22244268888e9b2f229440e8893115a13345f7499d933a19ba6cac8af116e22a45bd88969b2721ac43b886f16f621c26c8c87b1102273c43f4d8f915e213c454889703de31ea6c6c3270dc5362e2ac86529b13069412d4d87819e0182317c8a10862222a171c2bb07160b8c3a6862e9b0b1a9460a492599a2249431a4b7f87ae11dc443472d8d3a2dfc3964d83822e16f62de84fe97371a945cd4d8186720cfc2644d0389a2340a6bfc1d10a3e05326bec28b085135ee1db83af00760f4c55f81e29af3172c2e680309aef02342134d7583de257c46749a3870e268a6b6c3fd1ad90fbe16983d107de0f226b9c5110a1614640904d7180b600c26b7c55d188535b628b8d3a9ad728bc2ad8bbe876b0ed43e0804e9ad3128c24e83ae9acf0f941f087f49acb089c1324d639912143a6b0c47f0711357e0cd8626987717742ed803098570b9461d82e89687008c15883ae8157007c055838909812a960bb81d4811311f404445838b9a071c312415b86861a5c0ad8283015a008c0ba821f018e111c047415b868605ec0118c77032e07542c1815a8b83080413f828103962a922dfc5c10b7d0f0e1eb838b0786353220dc4310835184630e86110305062e213842501160c440114167844e1cbc3ee87eb1856099446689bd02ce062c04e8b428beb115c2fa41fb8fe207ec41240cd8992033425f4a3f8b7228fc4ed4d5d88b22ada6adc4d1182135662f286789aaf08d411980229aab08ec6a9c23900453546330865d04762542357c6990d5d353e336895d0b8d058e0b48162981f0e2c6078c449a9b0f5c3194caf899a32ba6a5c17d02212ebe0f68bae9a93158c64c4d4787c218ca6a2c4c3098e0cec1c44d438902256433b825912020f2252fc69f14bd18162c785528c07180c3024a7594ea17e2380c7010df53506287850b1a7f069c0904d3d88aa11640114d3b855e2cdc27784f50f820d0c0bf802298b708043508c5a862b0c540ad40898622008c2248089084d34e6291850c9a6f179434046178986185c2604d35815603ca698c0d91a6134ce289850c9a6303442134d2f82ae154a651c537194534b63528c969a570e3435b4c1581e2131a05fc41b082e02fc60a4d298baa19da693c5370c55349626688be9a4715641b886209a430e2425f4d1f8f6a17ea68ec4a901de2adc3134d1b87e60f2268cc29714ad345e1b489669a2b0aec2dc8a568fa713343e94d138a660e1c2048c1d040608040088bd105120bea688c2971a1f0aec52b478d87160f543c64d0d8a6610241794d0b97b6194a684c1eb101533e633d8cf90ced341e26584e09a0b1d241714d03942e2822680c49319ff177c33b4cfd8bc219e267dc1a90bd533e606a890099ef003c0a74ca3801e0532644c1a700612f0e5e18818853b18b414e4bd7844e32225e0c55b17811f562a387d48bd3159c5eb45e78bce00bc2f44c89845e322264cc4cb1945289e2d58a26860f0c1c64c4cb387c232ca5f7c1f317dd32562668c9494ab07ac52a4a298b2628a24eec4d113b9324e2668c9299eb) (q (ReplayFast.packedGroup 6 0x8c5438523037e179c6e1822113992a1e0aa853f042a043c0c187db833a2dfa30ec46505221a8c6f1861d0a4608040e28a871399187663a8de30522187459488b70fb6239c44c88ab099a1b4a30ecc750c391c163e58b0f103518766f18db90d461194087861d0a4208543828641094a0a02382c2b30d460a446c0864701e207a438288e5099a1f2c3a08787158a369a472c85d103621fc43788010716367462e4705912221ac43d88930ffa36544f688e50e0918766f182910a7e273415082210c39378e27582a91ba7355c30ec61d004531d635183ff18e937460e482829b5f08546e84d5382721a7c32e8d529b5b367442a83e30ff136761ea83d90fe9365642c886b07c61ff26a9c47d08f200c409c828b025638446a94cd994b220e44178d9d105220ac66c87869aa72ac428d84770a6a14cc2938465052220ec41c8da51a2b1fac547c8310cd625f62dc883282730a2c09c84248a8b072401841f98cc60a9c6a94139851610a410a866308f60a2c05d8429169204e40fc82911b1e15142328e131b5d15166c782a7052211946ca8db90a8a08846ab86551b7e34543eb454581160a9c0118d8f054615141488db902562a3c41d84651b5a229c44a88ad12fa1f2a6d6c46508f200c408f8155037e06ac2d48e46951f072c23c80310c3a050c547827e9b1f146441d883708ca36cc3e28d1592521f524fbc2330c391f5641989ed106918760aa8e1c83f304e414580bb08ca0a440fc8a591b7218743f58e49107518763c584e1105d07e614580bb0272179c214808b169204ac15282a90a8611e40118031037e08546e14139851602ec5a48429027208540fc851f0a3a144c30e808b05221f541538837002a36cc3e3878912621a9423b84a30956082464e8df1041e37da3eac10f0046363c0c141f9811608540fc421b9b5a18ca0fcc21b0c3a1824095829103f214dc23c80311b86008c1538daf08ca1a9423b8d1513ee1f5471085b91142089c42347d59c421f546cd49f790ba21bc43f8de313ee35323eac7d51ba5378e437889b10fe371c6efc38b1381370e0aa8e43030507e610d8541021e0a840fc4d8f82aa378a10dc4eb055207e623c802300620554308413982720a2c5a484290116377c28f8215021e0a2410d8023067207e42e9862716ff0664288421b83f2070c10d818283f300c40908e4482730a2c2148b490176377c0458465052211e423b803102720a8415185370046043c5bf81550386060c1108d5703f2363a09cc28b017610a4045812b0271086e0aa81a31b86008a09cc541038e0a4410a821d043604e40c180230672189c2d48d1515fe393c6e741398272050c0d5827f0b5220dc723cdcf15fd377e04584eb0552008c23c803102aa070c10a81829b33391c33588a710c2227c44187eb09a21c5c3c140bb969202ec7088030944b377c51246898d1229824e6ca591c9a086433587eb0fd21e2c4a387c313992dfe45a8b7f1b31393e3528db10b5219ac57f87eb03d21ae4142863301e2267a726c89911561f5445b41f99c961f1c3c48a5903f2367472084e49c972b9431a4e49843219aa6c7c8a711661f5444a47d99b72363c3ec86349c7f373c31a87c70f9a1ae44a388ed1c7e08644188da9106538fe45188ab116e38fc6d44e4795ca2bfa54ac9ed0b5a2a52722c36906da1442500c26f140237da721c1390355390608288209c7f38fc4588e3b10a138fe2d6866902ce212a71ec79f0a9538ee1138aaa9c7316a457f4e378b5627d23eac7d5118227520fcc895102e21146cd81f89c6b22dc45188b1104621444558ddb1c6716ac0da8a769c63216c1ed887c83f307e457f4e2f8aa238442f74a25944a21da507ce110176283a558c68b156138b64ed88a69c5720fc6f688409c5321d46f688849747187c142499f933e2e8c1ef88549c4f027413446ed8dda2c4a712c55d0bf5388e10c8afe9c432bfc33581ef0fd6210441f8e1f8d723532594cb2910ed02ee18b80ba9c3b07040c14b239646212a6f8cdf1110621cc1ec88049be337c443383df0fed32d64238cb51031386e15d85029c33209c4e0883098cf02bc6334e17808e36aa70acdab014225da6decdbd102d246648c86349c2720bc4198b7b106938462a881a30aa938360fa87f09bef221443a8705100d375e01585ee843722d4443821b07b621926e2c82f025220d26ddc129109536be45a8b7f0435273e0748c80933f1fe41ed87f491c3226445588b71b8a2304527420f841e20ba10dc8b5133e3712107c83315be1f2a095cdd7067e0a2c6d7812b09d6083a10cc2190b5e16b444d4219913a16e4452412b9bae110c10d8daf051604ac6eb833f05220acc29985390a42273c10c842d048623846dd4de788f20dba6ddcdb91bce20e2470c9cb0472096c08781a08433090c4708023011636ec215412b825613ac6d7828b1bae0cfc107c44900460864107842b0342378e23c8030834306840cd81829b6b21cc4538861115a220c45983d51bed273e7068a5093231574425412b8436375c221812a84370a2c2aa8db5117a086c21580d91bc504ae6eb8447025523c6478899110d621c44e7886e932323c46c889911bda229c4e788ac825736bc6eb833f05660bbc1458291025629425e0c895114e13345e04e0f89c2239c3c487df0f6217ec4578a4f114904ae0958e0d84ae) (ReplayFast.packedGroup 6 0x8b45b1460983e618d22cec93d075e0edc20080a689d70c4c018436f972a008a178c3c907ea0172136c37f04d906fe1bf80308257055416682a8817704ac0df80bb067e110c6cc42a98062023421541bf8176111c63a81bf01760cfc144812b055210b4148828b05660bc428e83c9158a112401187b7178218446dc86530fba1e2c35c8d910f96353443541bf8176110c09585130a32145c15480bb067e10b4148828b051210ac054802308561edc0468139158a36d46d987c7128e184450e885f10e20f842ce413987920fd4522412b8176111c09581bf156231d405d833f09d60acc0df85391b260bbc1458289055210b409582910856112404680230f6e179c1b7803102aa04e42f38db914b223846f282190fa61e543d884ff022606ac0d68e0f0bf6224a0dfc12b01760cfc63a84eb05520a240df86090892008c145842b05660bc4177842d052202343db867f0dbe30546f888f08dbf2b145e08dcf1c56089c3ec467f9c261a3c33f80308a7b089c42641bf81760cfc63a84eb05160aa422480230f6e2964215808d05660bbc144842d02560a4436f8dcb0a7a179c6f2836f0f8e00c431a81bf1b86355c6e746df8a6e20dc41788391c1236ca2a1c449096212bc5cc802289d704ac2758ab10a86111c05d459d915a21c46d389768a870a94275859d18ea0aa405d833f085a04ac148828b0a860a2421580a900461edc30487430d26355c41481cb050609fc07881e91be21d4c70286351bde1f1c4408ca710fd1846714887e8c1325642578e0289d716742758c75055202ec19f812b05221844297852d05160a2421580a9011a008c3db84470152014c2f38023002a10b468d8d870c12355c6e9803106de0dc425684b500ee354c41a81ad0ea61b7c2fe85ff0432376a36fc7b30f621d244a38a1d10ba21fc43783d5169518262f38123085a014c36f836f006205540d581ad107218243ee87170542089c71a88350432273453b46df802a10b41b884ad096a01dc41a86df0ea721d45008d9d11091b7e30487dd0fbe1c5c3da82a1044e38d410c89cd0bf1184605d8447055202ec19f86110046022c6604611854a31d405d859d055210b409582910516150c3db85e71982023436f86110e8736d45628e2b0c1207bc4af4611825602ec154828b0b3a150c3db85e71982023436f8289085a10441dd86108dbf0a2400e833f1aae378c0e5803106de12cc30dc4b5050518462a188390c22086441d46118bce18243ef87d70f6a24a441d87d5106a18440188155037e06ac0898e3f106d184633680c5068e0dbc1b885fd08ea2de436f46098cae194c55e822713211676154812b0a4e311c27582a901760cfc1458289085602a404680230e8608e42ce861b0c123764308474398ea02ec19f828b055210ac05480230f6e0234144852b09d610b40958291082222d41dd81231c4226242d4860d10721d4c32b822103061d0c4de88468ea71f7435c8e4b106d1d0e3a9815d02a205543a1834700611d4e3ca88ed128e1f3472589bd10991d0e41b8db30f8e24c44a3879f0cae2af42688b1509fa153c18187530e9e1d0c41482bf07c20eac04f86c8957b26f44244989885602347058de7157a00c245acc750a520a2c05d833f055210ac05480230f6e14ac275842d02560a445628e23116a16a46fa8989113e37b44364df591062b94716498993121e5447689310f9a392c6fa88729c5b220c50d8840931338a44c488611bda214a714c8a71bda21ba6d4cda90a060aec42e48b581760cfc154842b0152008c0468289085a04ac7058de7006205540d581830226088432b87dd0e2e1ae4725889f1c5a22d26f3c37f1bcd382e30f81c31c15388e19f80230a56388635281cf1aae0a0c13f80f10419387626587829c27175433e861b06dd37660aa8e0a9b7f073c6ab81829b33145429082b29b27149c29982b2855311dc1544d8f9aae087a24dc81110de21ac6b5883e85530aa40958ab109350aa605d84470551354e141863f04f90aa61548d53093602ec20f8465067e10b41488443054e0acc708852111c229647248de50fd10aa624d85151aa602ec20f84650256110c224847908fa38bc018852f0551354e05d849b0a4e0cfc2998443056533660d1819f0a21126e05d844709352dfe11c88f2893731d45bf8465017610b4148847b08ee126c66c8d93178223846f6887f11022dec43d4cd9852202ec216849b16fe11dc63a82a51b6a11ec22482a708ca378c6c78dcf1c46289224dcc7501760cfc6a982b30a6e0a9c24e849b0892008c0e186270ba62dfc23b829119b1354e05d833f0892008c15381c3093a126c313852b054a174c2d48b7f08f611dc2328de31b3220ea63ac44301752dfe05d841f1c220a9a562ce29116502ee1458ac501761092562c8fb0cc518761b685ec854f11e423e80308543376442441399bc6043c29f82a11ba502ee1458b4908f200c405d812b02722ac423b84290116354c23282910c3a0a9c56285390a5e148c6dc8a59144a39243f5878b0e2e13846d04ac585162d2423c8031156211dc214808b08ca0a441548465150e1f546df88b6950f36e43f587e90f16251c38288971126224471d884485530a9428a82a90bce289409180230faa08640aa87eb0fda06ac38b87b5035a09bc41a85fb139b157441942a785120a4415582a3054e)))) (q (q (ReplayFast.packedGroup 6 0x3aa63368cf5157a37524cac20513291e5e3cb89dc9d4f20bc419855b1069250641988310fe22a2c4a087b89d4b042c2784ea3976a10aa750c3c9051a1092506ca0d140109060c082409d3b0d041594a0f941e3a7421447998f32195a74fc763138d3a760458bd49c67223c4228817112e38cc44849b7907e21ac438887710de26dc40846d38da621b2183c58b06220c1c7174e9b840e191274cc6c30d92002c08081348923124412c867a9c6b38d46aa4bbf977e2812671c02b09221f4a207c40f0a72338a74bc5e11d2b056418c85569d27095c7224d999c86078236fc3171b321b7a707ce0f10f537166e288388da71b4c43b4e91881a327265fcdbb1089298e11388cd197e26f45b3832f14c53a3e3518a7e9a1b132c316887b112621641ea898e94fb080453e491d923a343260ec64d01e2080c2068c1d0a6a005464e4a178402285c62d49bb90a226ec4044def838e37ba746ca05103933f61298cfc983b080c2078c1c9c5b07b43f842e3904e0b8c4174def8a6a188a68ec40b01ce130a531c6c90d9a1aa437b804103c6079c0f58108939715c4083890e936f156c53148d38d2a234a0adc15b1395106e1c6841a8e5b1a7439689b71275192e29c840f0c95285e3528a16993f11c464f48d387fe234a03ec07d0c992ae63528ab882730b4409c4543888a150a32dc3d71bdd02ae05880aa82b7196c0ad44ab8956347208cc4d30231382e2558e0a9b7f00846df41f187c607c26c1c4d11b05287e1f38a1e9bbf10047164d0d87aa377a643c487190d301e1c38d0c81fb07cc07e4bb78d262eda4cfc47b180d18c6318899e862b00bc18a4303863e0c0a360c69d0d8102ce0c080b299ef07fc67b45b38b1213c208cc5b3023213fa745c3370b453a26206864a9c2716045a8c4ef09e20a2c5a8464b840a192a691c4d10db50b8e1ea838b09960b8a326c6a3081a193262ec87d1b3a21f440c87ff10b60e2c0f8c1f118b9285e0e8814f1a960444143817f155106960e8814d024a069c0d2862909720a12171ca1705c5313e38b8bad0a0203ec62746d39c2621aa171c38b09961b4c47382971c3a0b8c27085a91a452c7641e87f3008e2c72743c343067618aa3c6c78d11393a1643d8841102635ac43f4b8b97160e8a741c1f10fe13a0674088129cfb2e1c40788131cfa206a740c8411ade21fa73fc6a3081a03c41018d45005a327273ec4d11cf7285c3c1478d910221c4449878d10bd2e8e457889710c622145d18e79915e16bc45b4079881a01e425b86469baf00b46eb4e778686169a73ac1c1035539ce22183ff075d0d6e1ad8e7186620e22731c29710c92e8e1c5829707aa387468787950ae215bc7314a7594ea194a03ec69f0a6614d400a820301e2103403e84c7193a03545d14e6f87aa0f743fb4b87970e204a731c9311cc627ba6d1c2971b45398e73183a69cdb21742dc88649cd7366c44c4e6990de16e443b4e6782ee05f41414e6587ae21c23b0c3d70ec2278a71ac59b1c69398e050843e9cc3042c0c14e438092390a72fc25304aa00c258ccb191105397641f87b90fe5359e1958d669cb70dac1b3828e8bd700b401585ea990f1a4c64340898e92022421247e789a21f9a72cc3170ef1395e06580d500f91d563aa81b69cab072c13e46df956e1b7a729c38b1a9a39463dd87c69c9f21d41eb88848207159c0814e4d81de1312723c1ff0509391612c803099a323b43da85b319a2061c2fd445388a61142721c0410e711146228865c8eab1d5438944538b1e114c46f86609afb029c6be4e3f8e322c5a228c4511aaa197a71ac4510cb938b60268b829c57163c3314e2983de211a711c1cb1aae09f2710c3710bf91df615183ae887f006c3be843e9c2721c409488749c1f2204094888497cb1f1c38c8be4957308cc6ab87491571382e0e485cd1a39382614887409c0b0e2c4144e039aae0934141439b8f121c641cd86b69bf71c240c64dd98d8a37626fac44d075d337604e8cdc9bdb33043644de593ae18b465d4de39612279a4e9c3ab074601244e94dd980120ba25f8c1ff17e1374e2c389909ba302c40114d99811610aa625c7dd02ce2cfe1228c4a857b170c15e84fc91832cfc4608d989b97002c09a4349869213f26e1c04701bd36d62e681c9049a34741414189832619b40c48191025d36662bc82290ca9364e08b85c519a1359e19784e09a5311141a24cc78fa21afc3e389470456331c32b4c17928e1e242bb8c171a0d330658486b6997b055c46c4ca7865a194a63ac22f1979312e65f8c4a988f0a642bb84e095f32be418149a38d4a03c44d140c780920792052c0c7014a03ca5e0c38707e212fa5ccc18d0a9d2d8e1aa8c409697041465743258b561f743ef87170d721ed41928a08962b359c3fb83e710a52b1644e89db11490c961928632955711f42134a778f461fb2192c2db0bf10b9e1a583550f661c5c4ee42e58d6a1d741724133822e04ca172c2e505ce0c941bc4a4797aa16340458749148d280633588350b5e20c229ec53d1555234618988d0939b123c69449938baa189a4c8c749031526264c9866c927b24f43a48426927b022c01188e1861a22d63a484248fb3109c212808b061a008a13dc4bf04f613023e9c0310f97023418c842a8ea717345fc4749888a37ea3a1c3f51b091b7e18b85cb0aa119fe1268dd08c23) (q (ReplayFast.packedGroup 6 0x34bc4138829105e014c14b80771b4a31743ee87eb1d51074e34f863d098e189c216840d0ab2209c414882f193231720bcc07b0d5e0a8404482a70b4a1a7c0bc860b038e12dc21688390062172c4138829105e0a5c6d1878f0d7a37cc415417980f61abc1508089054e169434f88391076250412081d302f6187c0bc816f0aa6087c4138829096e10b453f882f052e158c6d287dd157909060df82a70d3e189c2ac8dd3104e20a45e982411566087c53f84b7896e103425f4a7f884200c46f382b5106220cc2dc8d19105d2506150807b054e20ec41388290d5e1f2c046842b05fe296441888330b723a044a045a5811201ec34f85a51d3523ce4428875112e218c41088f3100d240e41f8847108220f4688884491e70e2c0f845a58f3601ea171c82b1052209c1ea8a7e838f00b43e585f0811301ec34f85351d12022423c847d0062004c15081c6839b18a42508642838f071c23e84790a6a1a7c32184a10c5218ac6448149014b05fc088408980f602240e3802b0d3e14d4744801305421abc0528c2d1b1237bc553814902fe1d240c585a4814b01ec04481c7005600bc34f85351d12004c15086af0c86073404580a511e62adc1718c890c0605240bf874885c718a4256842505fe0b8c436883f10de39a448148f3838e1a7c29a8def0c5616a42e684ad084a0bfc47949b5936a32f2479c8f3107e21bc481c875120621aa4a0c87f108221ec481888491e71a7c171c82b05c620c20e6c1cd084e1d2405988f2839b071c29a869f1bde18ac0d184ad11ea087a044c07b0d3e14d47448013011200c41bf84b70e920734568817f1955022603d85350d3e00b40468941019602242f88a2515561314310862902f61d22555c4ad1555289629a8914811301ec5128587011129fe4158839105220944188827105e059c15d82971a09289603d869f0a6a190c51281cd01112896046869f0c5612b42134941811a1a7c29a8e8900be036c32184b115550a8603d82a114fe289403d42a180f60a8434f85271d12004c23e847900622b24232869f1d1220ec01881c70c86191425081e90c5232240a480fb128220a2564c5810ea50a8603d85270d3e0a845648a251d352b261bf85270d3e3a2425b84490e9216840e68ad0896f13140528426854301ec15084b715912df60aa87d89593289453fc5270d3e3a6a512c5270f371a7c2068642896f149c34f8e89002600c40e38975096e112456444b7838e149c2d080231bde042c64481488543149c34f802d0056190c3e58d770be2112425685a10c4101ee03d847908fa0a8435184b7093e11143a480310da7070470144b785421a8c4c38b49054201ec23e84650f3612dc4148a25106a2df43f5876f10560e2c6ce8e18896f193410180f1081a32742978014883f080c0788e90854301ec23284110da6111c25b86d3088e1d2403d8449083e1194150855582ae2f542aa46d380f611943698a2514fe20bc68a88290f1620cc41a8c93104d290e2068bed0a7e190a369ca7f00f611942088cbf096f1b4c25b8d0d1146221c5948ddd10ca22c444c89c11942290a686c6d3140238043f587e90716251c36d8d0d108e223c467889c997f1a542294a7f941e01ec232879b0543289441c8a8f0fd61c5c15087e9128e37fc4664a0f8d2a38d4330479b8632283a03dc07b08a22d22183ceaf09de0cdc011407b9c1e10b403d86a314fe005422883071cfe1e6c53ace0510551e6e65f879b1076086441a88271bfe0dd453a4e0f80f6383c127824d09d61092707c07b0d4629fc18385e71c1d1e6e65f879b1075289e73d88528f3720ac4188835104e20cc6ff87f110160aec56b8a271d06001c3cb87950f3611cc4a387070caa04cc5eb4e0f884e10946748123011a022c10e8e0f004639d42754e0f80420cdc4714cbf914222dc4548dd509a23aca183c451060e32fa700ce0f10f90c1e03d8cb7060e11243a48bd502ae38043db84211b1d01ee228807b169132fe18c8cb7088a0acc3d587811cb60b5265ec8a3110e21946888898918732fc423407b80f61d242168cbd08a239f4297810b1d5e13c414885591d6a21dc5948ddd116222ac46188b69d6b086441888351066134475986530fba1c5c4158ad7104d3ace442887510c63a061c58e7a9cfb20ec10c8839106220d441980e31cfa3a042ae82bb188620f250ac55d1579038e41888351066285450e407b99d2109c045842501c60184189830d0fb20e24757852f0c7a2a5c00a80f3081a01ec31f84be997b32dc224874917aa32f2758c0b904c93abe27a817f09dd038e22880e316912e8e0468aaa969320ec6e28830896f2e8c45040e388a2023475780e30f9612dc121883b104a08645a444b7811a017c06d84b1084d038e2288eaf011a038c41d8219096e090c4128b498cda1fac3f48717128e09bc55585ef885a26f225bc08d00be036c21384b7183d038e016802b0bde0c1c5a480e317aa34bc0114eaf881a00b40738d45011a10347568015084e10ac224828b00a62bf431f807e9d5b08145514b49805a00ac2f7830707121304224874917aa34ba228c695088e277c22889870476355419e8335098a12fc5a4840d01e538ce6dc8e3311253aae00f801d0b4d285650a89dc82b71a5c0ad898699cb04146724a8980ba2a224c5c98b13b501ae023806a9d470f241e5828d1d45) (ReplayFast.packedGroup 6 0x21920fbc7d9084a060c14687da8343148c28a810f08a2167c2158427051a1d240fb81550342087a2b1c45100a201f428a8db90a42148c110821511ea10ac21682ff1072195c3ee87df0fae1e2c3da87a3125216942b180888b4b20d42fd8dbd120a20ca2b1c7050a12158c4db421180fa1144028821105a2114c144828d058a11142248749055210ac029802b096e1694757859f0b961a8c4fb8d570b82043a2e5c4510b3e36e4028850d033a1d240aa842d042a060c07d810f1b0e01e4009814d03d2172c41c86530fba1c6c1138e5c8b9725ec41c4079840a01e22d2c1550332047c57e859f1b5d158e14b886510be150e2d6885c8a1320d412d887716523774525886484b719a43ea40899642226203ec45100a201f44c8808904b6163418c80310bba1eaa275c5090c4912f64098a2f10fd12de0e9896712021432256c54914ee19b2229c425084e023414681d285c70b3c46442d582b61a5c4a742a1964a2172138c87710ca208c40481f11131096e3e5821798b200c2108c50f0a16069c2f641f78bda306a0ebc5ad10dd074e2878c890a15071e1b383630a1506ae286836b0a1d062e1568d5480a3014423d8ab10d1619dc749836714a105be1ae84c682a3355c140412b9cda216a071c69f0a6a3a2203ec021088a062a028c05100fa11dc1f983cb1a361a7c32186471d420a3429385350e9210ac0958ea300de131c309861f1b5d01f6028847708a22d2423b84511a360ad41f98ea1051a10b422487490aaa20e4071883a80a3014403e8d1300fa1a8c028840902a2093c126803108f20dec6f4415180fa1a8c028840914fa056c5a4807d0d462c6c028407d80a2102403e869f12c5048e06584c6819b13442a5407d80a2048c121807d019a05440d581c702de20ea0e3c695088e198432e8d55042223f20d5c07d197e2d22066c07d019a01420a8c409001e081472b815082df36e410c816f0cda1fa44a386551b82089c6dd884682df228444b88af109e2efc410412380a201f4066807d02462d220a8c4090a72003c7448205193612f464e412382a201f40288695088e198432e84530c9608e42f38e8b03ae085c09140cd819a2d220a8c07d16920a9c22840cd88121a542238661047635541c080cc80fb01f4028852d054a13bc75785590e921f64232883b140220e43f48947119a2092044c47d0f9501f62238a0e80f714b41528afc80a3022403d86af00a2093c1268151034a005441c807d00620a9c414816f0b96374c171416f907612dc0d541518d3e149c018847902a20d9c12d8ad10b2a16843a480ef0c0505461bf84790c52073c13887490989014603d86af011201440158c1d02de0694479882902a216a42e681ab94b2209c2568c5d1b461e1c48987831055054603d808900a205bc0d2802f00563074357882911e60b540e4869f03a6071c2ac883b09d609fc0f482ef0a860a840fb811302a206aa2a1cd9b0b723172275c83b0ab2355c0598337042e06ac08982a1096f12dc6cd42a1904e296415084ad18ba262c6d144b792fa3172150c89b10fe34444484217842e10a20e3c1c91b620e1470180ef095212d40118b7d09d505be0e4869f0a4e25d470180ef0b422aa4321405180f61abc044869f00a216a40b781a5002a20e403e82a7038e00c41bf83670b960a84300860d017634a46ab8d5304fe03bc0f4802305de13ac0a88829136a07de52c81f7104e1e8425b854a89d7043c6df44b794b2158c256c87b1d02223a150c07b00a2022434f82a7038e00c41b382a1084a150c32141f783ee209a177c8e511210a8634f8ab904ea19120b7c69f0a4e1934009816f1c2617c423c836704b625d45688d571542168212dc1cf1169014603d80890d3e01440d2801504b60a8403e82a700be2a0c01882e30ab218541778d5704fe07a42758de7056a20a441d8a59104e12b443d888f1cd63a02256cc5d11ca16e468c42ef80422382171c37f1bd624f203ec07d08fa107a150c2a70dbe1f4a12dc69f0c9a0a9c02f8a8300620dfc31481cf1279069634f8535142e3a2400940518d3e149c326801302de01440d2862315ee073c08641a5870a355c2ca85a10c321d24077808b18ce02d2028c6290c42073c2c985a10e92355c077808b00a202d20b7c69f0402069462d408982de01ec35782a1011216a42e68839104e20a4417882b10622b7c68841cd8d3e07320bcca930cdd02260bc846502de00bc16a808900f61abc15081d3107220ec4138829151e07dc3f541d382b2154c2c282b30f0105e60b7808900f61abc150869f02f2090c41c883b03a60dc417141d39076357c2ac8dd3104e20a40fb825b104905e60bc816f005e0b54044807b0d5e0a840e9861f05de1e0441c883b104e20a40fb87dd104a17bc5be812283ef1e2c38b8da31b41074e34f84b70e9205540e9417982de022403d86af054220ec0bc837103ee090c171c8251a120b8a12dc7dd119907de0bc83850d3e07dc120c4ad0c8507de5be84270116008c0e9c1c30247048c0d541798d3e18a40e18749096d05be153817902de071c12d416f82f201ec35782a101120a9c2d2869f1072096c06582410c7a131c0e9842d0e9210340bd816f104a07dc2a98827105220bc4728d4918b9090604482a100f61abc2d28839107605e412d80cb01aa090c00a8613174610b42248749095a))) (q (q (ReplayFast.packedGroup 6 0x188a087c17b03020a0a068c0d1021e177c23d8e591321043e0688e9705c5034641b82f1021e11ec24880d112b2122c33b40d19066043c06882f10356124401889cd106906ae0d5844d068e2ff441488411ca6211a1a3c44d092206ac0188347105220ac1eb85aa85e3169408784af011a00c416682f0835f06bc36a478187b618ca340c34b14ca17e230ac573182516ae2ae88310b562a0431987c70f9a251c3da86148b4b1694415844d07ae20a22d2c83301a21a3c2d2842d0f5a20d22d2c8d10b49174e43783d710fd169641580d1021e00c4419844d0d1e20a441a85a51c3e1f722d2c08d08f6256c50e40d1821e11ec2d285d312b219dc068848b806224041b3848b124210ac1fa8bb48ba7043c2d286810ba606ae23d81ab0d2f391433d46818d02043c018847b088e23e44cf468188f619ec2238d308ba722a4450844d1b921f1c44285d310e916963428838892b1564566410f821e11ec24a453d86ee06dc38a875c895f11ec21385a5095e0f22087c6970d1e22b434288b3114e1a04349802b08f6043c44f82f1056a14f436fc7dd0e2e282234bc8330d1e20d4349802b0d020bc415a8697141223b43e686bd917218d234bc47b021e20c2178c47b05e22482340c6810d2e229c34788ad0d0a22cc349884d089a21cc44f84d116321f7471d469790561a1422686930d1e20a41eb88b90c6e1f1c4a388391066209471d88348d0311ec087464b81ca391a322c5950c4918f6289850a81a3035406885a51241189e49887191b320e8a30fc4cb13cd18762668c6a8c2b2eec2fc4613836615842fd460d8bf617e46028c788c03134460745ef852e36aa2f6c83d192621122f5c90b0216008a2f3c1b51b95174e1c587ba8ba307bc56589bc8b9b28bc42245cb90be270c44945c190ce21c44298ad710d91696146842a8b3b003c64d4563912e25b445045438bd60344340450983fe2b52274c8a9099a225a25bc01105ed12c612985e10cf912a634389b2894b10045c444a18d26288a24ac2570cf5123e5e6866087df043c24a83ef0061114e44b8bef104107ee0fd8636826f072c13e81370305114627480ba889b11ec2218ce90b39070611981c104f9108e3458642883f100c2968d3a85df370471942e399c600c216ac5df00610b3e1458556854f101c5f64271979637d2120c22703c107362268661179631ca0d5c48f12d5067e12b8d58821f095c69b402f805e0144345847b1562017e4b58e92805f00bc028810f0a361a8402f82a70ba607244d58aa70952380a087c05f08fa017c087819f00a1043e017805f00a2043c16a824d006218741b48c1b0439043e02881cd0a461454087859f005e017c23c803113ee1d24017805100be11e4018824d0d4611dc0e685150b3e02ec6dc85210a4600542328241051a10a40458023068a128425482150c8e107c14181e9035606b41778a95165209c2120c24d19b20a3c211830d1b1d0736028805f043a12dc01882a903a600bc14686a3039a0a0c2528642839b00bc6ab844511f500be028802f00be11f428d821d0062174c15481cc843b0da41b6850a805f00bc108c695088e277c6aa8215061a10a2017c05100be00bc0cfc19f054d00be02f8051005e148428a852308ca20e412087c31b8236e4466883f10a208443ea40618ca6195c2b68dc0805f0144017805f08fa074c153819f00c20a2457e84f509de03ec2ac821d10710ace2068eac843b1194159840d0946087432242b395463ab410ec1e90439067e2ee8e9480c30144017805f08fa074c018819f05120b1414682a900c2043c2cf8db900be119412088390ca61f0c21682210852060c045802305420d12154c19d03321432150c4a1094e190a120c7dd0fae1e2c49487d510ee22c44558899192621920cfc19f03461432030c05f0b3e36e4028847d005e00c40e98465023e34e40ce81a305120b1414680610852022c10a82a10c8a3a240f48013107209040a442a188ca128c25386491a5207a410280231072060c120c0fb043b20ec3ea87eb0fd21c6c4a388cd1cb9018624c849d0c8500be028805f06d20db4285802f1835017e028805f00c2146c34f85d106fe071c314862102f622d2108cdb90fd22a1c4a3829703af233441e41ab90e2369c4498803103a07c442f413d83ae21c203ec29710aa271c3fa406180a2017c03e845100c214542cf80bb05c501e614b8105101d0186228805100be00bc01681ab038e109421584450e922a5c10e82cf051e142c1b08121052210b40308079107204f4159810b09e2156432987dd0ec620a44158d9d13dd04f620482fb027a192203ec3170bb6396445a405f80a201f434f851b08a624f4222805f1aae073c1088031049e269c541405f80a201f428d893d08a60844154828b051a301c02f42118d3e146c0e182411355017e028807d0a36114c216893d043a114434f850b03a6143c2d485d3011a0aa41458eaf0242190c07184b11072017c06d82431076335c3368829044e37043f58763163907de0ab85870aa5068665782a080fb114403e8051042214542cf8523021e08740fb893d13ee08cc018808d034108761688d1a83ef1144028807d0422148c28a810f0b3e36e4290856310720684046821d006207dc2168749030606b441a86530fae24a43ef87b50fba1e2c2fd80890e0a14244db82970a86) (ReplayFast.packedGroup 6 0x1fd43ff891d0ff50b3e02380451059075e0cb852f0b1225144ca855903ae13d407d8839157220920ebc3f3051201720eac1d508d220b20eaca010fd61fa43b789471c3207541ee81d683ab23343f9419780f6065c590875f0b12291c2c68bd50b1616042ac883b10722ca407786a303aa222c436885b195a355c3ee8a8d0ec6080c3ff804707c630d20eac1d50b5e20d20eacb290cda1fa44a38af50dc220d20cbc35f04862c845ea86a301de16342c585811aae0a0c57e81d51816065c167435f80f6090c590858d17aa162c2c08d5701de354c0ea81970d462a3463b864106bd2ca6351845907fe0d7e077835e964316243af85590b022c6a58ecb1917a92c6e41a8839107620c441285af1886202a58cc45911a91d7e3458b1504b2095c3af4b158d1619ec33c85e1150d2bde234882a95eb20844088cad102918be317886c83370a1c0cd82808ed70e2c1eb876b18892b561c583d712ad2a96078840b0981066e0cd8aa4911b22344584acb8d460fea48ec469123a3122242c4c3099212141c4488d81a2223255ac66108c22ad2564c391099a27ae08289ea958f094414048e18a2a23824eec4070c8d25ce29083c682cf059c1138ac28f4b25cc3d240bb817639ca3d7ca8b13ba119415a87ae8a1b2cf4273447b805e11ec28647d3858a142a286c7d31ce6110c6be447b880e11ea1e3c3c712d104ee286813b0c512ae646682271c5a284a559c2d10a1507360178271080e073202fc05f0cf5230e047821e8b7707ac67288ce8aeb230c427436189160d842dd40ad815a032e0658d4481e715d41148be6815b351405680f29513190c61086468bbf177c2f0803087ef0fdc16183c9079a035c54448d387fe234c32342f78fde0a5c17b41f1911e216c40c81f10ffd2ac6445838d10d92aae41583911059056e121815a9553202c41487f103e2209a553c81b101e367c4094a99973a22223c2c785101506660d381990c450f1e1fb852105962d541b683c68d1b1a3450140ad9a8a007c0568d20952f03c43528286952703c420584c892d725ac3fb4a7d824229f2543c485150d238657e828911c12a36140828703360752543c48700612a0e1b480d700612a061ff891494ff0aac57e4a7d8a1e29de1448afc926f07ac08289368b632e3432943498b620d242fc46038166180a52dc227166125c63ff8c23100123561ff892e808b25c4656403f871a0f8c61a8cbb008a00fc46a4a518d4a3932430c2c505460bca402c2d1079211fc1e3c3cd078e0f22318c631110620141ee8860949f34f45a140c981921302401c80307ca21c2525c21d03a5290658a880510e60f8c4304a17849e00c20a0c141050d283e06c8a5a93ef147c0e8814693bf17242c283850c4927361878550936f16141c28620936b355c12782828a1303c420585089367103448b49ab8d3a24ec140499f8ff2204c42a886703e221ea4c8c693190924f6205800f127916ee2dd84be80970e34685400181fe000460081e1013e012a02ecd1b00ba0f324a9c4570cc11dee33581950cdd1da60ff89528ecb321c3458cfd0ebf00c42428cfe8dc3209c41485f30dc226445a446e190521a8c37083e307aa2cbc3f846e19052014441686a3107620c42d7892110560fcc4cb83fb0c8e20e43f881e90862001c0238c350ebe1d943b4876312521aec37087dd0cda04cc32b86150ef62f5a02ec48300b9265e34a823b826e254422e823b0cc12646413882f052e20c4265839700a220b41c6869514861fc41f18983008e3a9c355498f907631bc415498b87e628ca4c1c695070525f61a083ae92d70a5c3fa496390b2156c42e4961953221aa4adc1e503c2027c0b6872292b3090c4c14383870604da04bc39108d20c1404b494b83de059a4a0ca1f008e265a49ec3870a6e0bea1c1c8df070524861c88469131d14ce20485331791241602680ed00ed23f62fa84570302319247dc01d02ae181247cc3f112c123d6200892e91cb115454643c7878e035c0e948e195ea34fc28748d192f22cb402d8906919316bc52048b9897e131c2ddc0ad01e50c0618085bb0a9122d6351840914f921a64a586348223251c498838d186e194c1d1816d013e0cb4364801b0f5224c41d1832d16660444354441b806a106c5cb87db86a20c12228c4511ce51f665618be28fa70ffc5c147cb8fe220a41ec8047186a1efe017882c8d7b2ca4068864b8c961af443347ad90c60a5c44b464b8d7a21a2307c84f086220fa247c457091d16461e68c83079113561f684d489d70fb45d244d5876a2e9402e80d705121eba1dfc56f19990e0e330859108b50bde02383e3074d08e634a81378cbe197411c845a82230b642bd84d50d6d039635a874507160b041df4075801e07fc2d581d11afe33dc01880e500ea05fc0b8817d049e04da03ac00f03a207fc6bf8cf7070603942d5802302220b1415282f709d6192c14380d5015e01d2275c60f1ae50e0e00f80210706044415685a109d60bda249c493079103ae0758ac68d7b0e341c588788b57047c0e2814c8b4b07d467545878f1232bc07f85e9128e133452789d51ace08bc35b86cd072a1b8a257c51709dd124632e833d0991122e1b0836d098d11ee1028c26889b35c41e543478e720e9a178c7eb0d721af2171c84107ae20fa0d5c8771cc62262068c44d005e03420bdc5870f7e)) (q (ReplayFast.packedGroup 6 0x20ca03ec75f10fe01cc34580ad033e108c2978813123e21f432382031082149c41a8dfd00f9032e24083c902de3512056c0ad0d16067c32380d1190e2f8454382570d1a068c06580ef04ea230a065c0ad17c22a1c346819d04ae067c039868b0902149c41a872d0eca20e406882830442048c41980cb0d16067c0568be100e61cb43b2891f0902108c2968465107203442168143105210c443c88571cde1a820a1c8d500e5048e0cf868b00e6247c41840cb89a2157432c87dd15561b6a056c68b033e307c039407d932e2212039c0730b82067c345807d0b9e17942f18533150e00c401680ca80fb17040cf868b084601f433d81a9015a17543058123006102b6345819f0c8e108c03985c1083614fc10080ad005a0d8203ec68b033e191c21180730c5e17042438a870cea17842eb841b0a7e080403e81430d1601cc20d8a590c5e20bc0c1882904de09643a0426f852e25ac42a83d904dd060e0cf80730836296441789771b722e843a0414381a2192c1d983af1a6a3604242407d80e6170454385d7083618bc243868b033e191c211853f028608042f08a590346067433a81e90b5220bc216836b1b72167c41c807d1a7a060c11086590fba1e2c38d84e105222c140f1407d94b220a43c68903119e25343ee876300f90dae068845d08b6023c5bf40738c5e0344555836b0d1617040398a870bc2179452c85d7105e09644f5436b8806202a12cc559026e36e2039c68b144619dc2e0836b033e100c3458aef18c2191c317882f0cce1d7c12c8239093233ec52c82071202156435e837b091601cc70482f486d7067c3458aef18c2191c33b85c1105e1d7c749825914b20dec245836b097e22e4039842d106a0bd4148894d107119de345867a8c5f1a2c240893f19f2346a2e0c68b0a6b19e433b8257150d126622b868b12a625dc0cf8647091e12466aa83b900e212420cfc75f033e18bc52c85350932096412b80310d162a1c33b85d50b52199c1f983ff0d7a102420683d301a217044178689047215643558a2710d91aae41382971a221aac02387fe8d1321d445088631b721eb4687462f8a6a265c41c45c187e610241ff885510f2219c43f88850472265c2ac8adb135914d624c825904ae00c43458a870cee17543af819f0cce0fcc1ff86bd01a214d43ca8947106a17043dd88328b83193c44d862f143914d624c825904ae00c43458a870cee175441a8409033e0fcc24c825904ae00c43458a870cee17543af83ff0b8214d441545c18b8221ba29ac19f0ebe14d44198ad7106114d6204819f07e61d7c33383ff0d7a034442e885710b6157421884d11a1512661f983ff081210341e9868b162a14d40cf86890cf61264137c6670d7a19ec2328e190ee223b43b689310dba20a4350826f12e235445b6882f052e209a350c6670d7a38643b689310dba20a40688971138e10c441646898d161a24369453587e620aa299c68b1ab21b4a0cfc68b00bf017c0cf8a868807102429c842287db27d43f28c6e82bf277456f882f10660fb448a83ff1062316c0088b55107616e40af8827070e14cc5e882b50522295a0afc7f107fe316c4058007122a20c4350825d0be616e432383b503d204145a582910f0e1e44380879d0e0e045c066813502be06340dd870b0e210fb64ee83ed040e14d454043ed904a20bc4ee87f115be2e3429a8915106219241f684031056209c00982bb119a313c3ee49dd905e2b7c4ee8203040a2e365c6882493bb1a7c4ee4b8d99be202a088c43102212e261a88b990a092e0e1238eb096fb17143fd4b558d421a245438a2296872d5c3e34b3d8d4a07441c38d26955f10dc5574b31885a21a2597cb951a792cb669e84a496530e441ed88be93271a3c5308a870ced1a4634889928be3188c56885f0964334f457ec1cf1369292e1e683c900b6292a57ac40b19012ae62398cc28cfb073c0114199950e19f2090c1990241033e067808e951b0fa416983c8930b1b241df810709cd170e4c285c3186529b619783270c9a2c3c6ec42e9852e0f843168cb11386041408380ff16121b0c364832f06520eac17480470011296e05c80e0929318cc4a48c74948f10041d84a0b88de091c337476981e21a943b44995844e30da1d0c4dd07410e8e4f183a316662f7a4aac69518bd250e07d897a922f1034519491587fe245a320c3ff12850ce619c864088e311c44aa45278a4e24524bbc68b11a5106e3458a42810b03fc37082d8804b0e3420c84170836021401283049283042c22d48f98906016c47c491d988a1f1c4a38439194e196a45acc1719b62372445c24714d9210e2db87fb848a19b2088c931022230d23e5c04103c91b86316839a8da72a1c33d464d9656138c07f86ac8c830e241ae847f0791162e22a8d3d093a127c369434989960d222a1c3e512810bbe32782ee81a7034c2a141d587c2075227ac1ed14b50c06268830086bf17642a842cf8c1e210a0ebc3e51c2d07561c6842f052625da0cbc3e9125d01165238bd50b1616242c08559032e2c740eb875f107214bc02288350c9a20ec41885af03aa210c420860f08d2282a0eac8cd0fae24a44c7882c808b011445a8825119a1f743b187cb1055011632588291076011435181d5105501166d6883b059e0d7c43c87f9008e01121afc2430c96075410080ef02a10b3e41d82cf0ff2) (ReplayFast.packedGroup 6 0xb9e36887a70afd0b6e2ad8844815702ac0274261803a19140bb890a80af015c58141878daa2dd20b0c529167104b602680b4819b058426885af025a061c4f680cd0f421e7c38b86b90f6230320c3c7eb0fda1c5c35c87b51819058626885af05ce19ac3f587e90e2e1e7c27e834f0fcd04b62d782db095a27b406687a30f3e1f7c3d88653177217e2066c18704c2031436c86d7118a16bc3f380cd02c21f743ef87170d721ed44ed86350bf603e4096811a82c3195432980a302c20c8446d44ad8fd21fb44a3879f0f6a194c3f385f906420dda16dc261030e16bc3ac875d10ae1b5438a866b15fe28fc54a82470fd204b44a3879f036e19540b080cc84c3061c26885af0cda26243cb8a39095a1fac3f487ed06420d3c38b86b9128e1e7c3da89db0c66195406685fb0bf20584130812d05b614f242bc73f0daa031423982bf0f2d061e26885af030e1fb46148b79031e215c71241878b5e1ed447685fb030e276a469c5af0f9a1f143da892916f217ea461c3c905a6351245cc0a30dc522260ab8d8e90f32b7c32945698ad615a436448579c7a1ec240acae3106d1f9620387fe8007000c3774799953e21b2317c62f10f9175e23482bb09961fc41ee89f8896f102c25b43f99a7a2f621e6c0f107f2175c64040cf819e0f322d8ce6511010b063a282c0863f10c41c6856d0b62194c3eb89290dd227b418f84188baf0e1c6c285d70f2b11fc24180308f1b03c457a477188fe2a323b2c513093d1d7e34e8457130d18f6168863c8e8f149416583f914951d06039883a84e301441ff869504e11cce414872587ae20aa380cde110aa0f84433408782ae021c18780228c971c0441c42cf84f2352c0a740618e4a1fa44a3802f00c20b3c467864a8e4b00bc29a470199e220ba376c43915d100365ac800c837f1a94141862901d206fa36fcd570bab11545cd40cb8d26032a0a1c68f132629842ea81428cf3094434986788dbb34f459b46db83a207fc65146d3885a0d0c5108cd68d8f14ac4ba46ab808e0f8c4d446a185a20172340cb79036d0d5e45b8dd50ac506be2fd8681035d04565af81150a020d5c15f469781d212d46bc8db08d1b072c011468b89de13c4158810b1632008a344c3ff0a4d19ee22188d483fb0f9c37681fc8cef0ff4640460386fe2b443148ad30c05196657188250ed2383216ac69319fa0b52258c4810d2612c432c46758d26176450142d58d26280c64382d48cb31a4c6808c870061192e4358431111118be265887a8c1714ac64b420184022a8a2f3c649076607a454d44db8a3e325a07bc4db01ed179621b88688baf072435280f1152e0a140598d5e8b9f257c32945c59c0600c2118c397005d067e31989230bfd05f615f834f06aa105a0b2c10503e605f40cf816512663a620bec6d10d9a1c9436385e7046102be0be80af004514d629a866a8b83364c2e2824519490c7e2b686530fae24a43ee87630cd619bc3bd85b5017a23143a885c1063e0c122e0c94d075200d4595459b8d46317a29acaf7105914ce1c082ad05f913ae29082c51a81127e15584ee83f30ecc1d7804d0b1e07e2036cc9114ba01b427544998e8e2c4a248c0e9136909c61388050891f1a7c630448587c61212243c07307f620ea242c0470e650fee1fd883481bb091c06e8d6488470ffc34a864708ae123c4a9849111a5106e16885908807080c48643fb8b5a20ca1ecc85f10ae2174407885910aa258c56443b5813223721b6ce7911410dae41a8833141220c21b0c5ad19290d761168b6503c10ce63dd89fe83fb07f431c427594161b542df8b9e84df1b7c50e42598b6a11b457f4257957e077a0cfc57109c50676010859b19dd060e4bc83f905962d1c28b805b07920db46b1416f85a20f2202fc68500bd050e543869682470b44288407d80de017414483f300de0ed202ec3f300b901c6412880b106220cc6ff8ca91c6d01be1f9806f00fa1a543238a4300e21a541f9813704223a741c182d107922bac147847f063501c634a83f319e6115c03884c90672324203ec07d00de2b2c03981230a462d22091c06f106a20e441788250b76202a03ec07307e601bc4c58805169101be1f98ead00de01f41f9880480fb262c4a28073163615645a8816e80df0fcc756883500e6145403786950d46048c03e83f3104a20e41138d09125e0aac216894309ed02b6216892e80fb01cc28a8839163615cc0288825101620b441482271a1210c43cc897b0092010459a406f8a2a0fcc756801500e60fec03783cb079a119423f828d051201f405680ed093e050c27b88e302fa199458d87b702df37fc41c41438ab2254458d40ad8a2a20d40398077099210b4058805308ae34f405681238ab22c6a056c5150f6e20e441d8a8f0fd22c6c4a38a1480fb0e2419e802111c501be1f9864700de01f42328d45098e0d7468d407d80e60fec41a83f31d5a191c03689970a2a135c412880b106220e441d85af044e280450687eb0fd210b438d8717128e29744148b5f14c501ce345819f00e6149c21186470a5a02b403e893f00de032a03ec68b015a067c3238203104a1a2c29a85a900e6265c091819f0a4e20d4211852f123e01f440c8d6f114101f6039812300fa067c2938835084614bc29680d10286203c40a82bb0722340a0a1c123033e01cc2938997106a37f441c41238ebe))))) (q (q (q (ReplayFast.packedGroup 6 0x1072090c25d00bb01740ad40e384a60954018826b01661a4205dc529055e0ff41c3807b05fa042c008407b87fa1b72038cd55168a25042d9406f83a22fc2036c82500bb20c40718071024201bc1ff869f0c8e017403d80bb085a01b205dc227137a20bc3d2880a80f701bc094812107fe017405d882d0d3e191c0f480e300e2123c039883b044e20bc40588271056132c4608cdf0b82041423482b90aee01ec4de84370d921b54123816681770ffc34f86430176377c55b412180e601c4090412980e201bc1ff864f025228941a94129827601cc41d807115be23343eb89290fba1c5c3c5806f034a123c17781291d1906960d28a0510361ebc55341a591221ebc6d0413b80e22b7c46687dd111e2f0c071c07100de0ffc1ec80e300b904863278b4880e301bc038813b024220c209dc52f163a1a2a090c06f0d1220d4039883b00de20cc268855d1c761f7c3eb87a3125219ec3f38a8f105a10542098d0a81e7089c3ee87eb137a195404a84370ad101c6037867b00e620ec0378689044e0ffc416892f085a116469e8a0d08ca11a441583c9051a20d42aa8070812b282c5d486d480f707ac509406f805e20a2030c047100101466178030808b06cc079403f80620dfc23f8742805f0144351840300a21a8c02280730c9e00fc017894f169100be01f8051008a01ec1cb802f07da2514350853e807f08c44168431071a01ec022839700a2069401f87dd0ec601843fe8d95138901861c68397155100fe022805100f60694118882d08620e342f98cad186e05b401f88790a8e0e5c63a8aa9072e365463f832d171500fe118882d195a30dc0b68559072e011421888790a8e0e34028807b034a17cc351806103e231d426584d310b21ff46ca881718fe00fc19683290931018628d812080a30e5c030806f0d3e025454483f3081a20b4028851b15e21724103817b02761d241508cb6812b01bc022839713660144418882f105a132c1c682f680df011403d839700e620ec41a809500de00bc18f882c812b0e5c41a802f00f6193c416838d0862209c3f883e30c95018604a804500f6193c1cb807310760734037883507f601820e6c095008a2b7c03d83971366014452c8827105e23dc4164095808a0e5c03d8adf005e073202ec69f15110116039883b046220b4218809507e6149c02e8e8f106a0b3402282b30fae24a45478465106220cc68d82b504dd0116166807b012a0fcc293806f00890b3604a83f300ba14bc40242b3943a2af202ec07b012a0fcc293806f00ba0c0429e405d80f602541f9852700de08c44168431008a0acc3ee805c856701ec04a83f300e620ec118882d0a4e01bc02282b308ca346c15a871706d50ace2188e490fd2251c02ecdff0ca501161f9852700e60114166805c812b08c44168431071a01ec039883b056623841e3852707a620ac2348e190eda1dbc4a387350fd630dc04a8652878f08c441682b3078e20aa159ce8f056610321e3c3d5046223841e343d580f620ac1ea8826878f20d403d882d00e620ec4188921104d01ee1cb87bf08120f1c03d840f11aa0fdc206c7f1086220944ca87dd1d3e20aa1f6c073105a0fb441d43c780e620ec1cb83c7091e00bc41683ed906a0c7e415882f08d20c7a1e3ca5f0c9e01cc1f68b490a720f1a1f6c397005e20b4218838d07da2b7c4b98a591a150fb61ec85210596166c47789690a1e081c2ed88f919110f66327835380e62d22191c9290dd219bc335877b082e106405e83530e55024e01a8092812b05b420c8095082e0c8c337866b0ef602f41a988dc824304845d342f784e22f6c61b4271844e209211cc5a90fa5084617b880e839b09c4416415b9072056c34a81cd105a08e42ac8983132e108c1088271906620bc3f888271052133413843019d1e2382138c38d0909084634a86af081a01bc41a8bed0c8e080c4cb8271042220b4180880d10820e444f4898310910c06357883500e620ec4cb82710d2a1034323820300de2fb441689830472108c24383d90ab2126c74283ed052e11a45bd881a84e31a54206864704061abc0378bed106a36f4039883b0d2a260c11c81cd1122156454c8a9482b720e434a86af12aa102451986470a5a14e40ad8203106a20bc40588250d2a191c0f482710d5e260c11c84870e4215645df415b82b620e20bec6b10e19056e2048a330a7224e40ad86af106a24e411f8833081228cc29c893910161024519852d105e1abc4aa840904e201cc519852d0a721a5432381e9047e1c842438a59105a0b5c41d855b145e04143c387911252244c3ce86e90e0e19cc4b68c6306c20c04234846f0d6a1054209874502f91c864478819113a226c0828a2f13d21e44558872111d22dda49cc6950812191c4c08a3292470a6421789ee923f282c3bd88c49207240c06f490d92661392481c6cf0de9240614d84e48137026c5b948e39a7a0ec2228c4510c812356100807a90af1c2c46247a7886a1b22075c04d01d51c5644c88ab18f622c20f9c1f30e2903ae0ff80ea8f43355471547978f8e1d762658b5686fb0b241be82fa8e2b041449c414b829605dc0a642298452335456644919b620dfc1c28491006119162da88c48aff29345de8b0e859b0a34166453d840e3382166c2cd1c5d034e0ba80d11b1e034c04744ad8db21b5c08d434f8802293a06cc0d91a2d) (q (ReplayFast.packedGroup 6 0x3da1ffc80307fd123e0a1883a85c70b8c20443f39c520fca243ce4f07f512166e3840688f738c41f944619176100a215c2a517551016215882c855f1d9c15784050f8216820afc3fb03de213a017c02f02bd117e017881488a300bc3184423805e290220fc02f1b2d105e0178dce882b00bc4784413805e37c2207c02f0d4d1036017881e881300bc4264407805e229a105c02f041508260178208841b00bc1064403805e20da1ffc02f11590fee01788b287ef00bc44143f3805e227a1f6c02f0a750f8e017889487bb00bc2a043d9829207fc00943d5851a142a1e3c5370b390ee629b800f0816326a043c553010e15421dac2d11ae50ec65438a9087071a3c26243539af207da1a7c4bd10f5066e4b1885e828305040cd415390ae054a1a1cdfb0a090c8e40685cd1091033e0ab821f0f6e236414680ce86430d0c4be430f8aa222f418787c100450c7e2ef8c2c862b07bc529409f820a2fbc0f981e1013e0efa137c26f179d0c0e31684dd1b550b9e0b587c70e321f1458b86c905ce132c07f8de28603028448c42f7820a0622069c597046e12a43438251130e197c533845f08c2034a177c1910e550b860f786351c7e1f1a0ebc1ef0c6a1f343a587c70e3224c43c48a5307c20a5c17481d71b5628c40208a6d087d0ace3e289290f9a23b415942cd9c2a012426f81e485730f5c4f18c53074e0cac58b86c8856716bc23882bb0f06140c26984ac854f0ff41c388608543188c253862484df0e4c35b426b8c6a1f1c3c489cb0f9a23b43da879f145e156c63d85490bf60d2466887550605007e010801f069d098e0e886c684ab0e1c29486208473360c26885c319ea31045454231957216fc462866b0cda063c118408782b2055c0438315006108c62a6832106a22be2103c69d127626ac13f80ef0d1908161bf8203849a285a100c6931406264464385e3006107c61c08a9281d71004078800f0a4a03ac472814b004507ae0e88a96839b17f42fd816b0652236a0dcc70f037106963e2898d0f9a1ed41ac834b14ca2f1a068c0d11059059e31b87c512ae247446e415f90ea21cc2e8883e82b7241c69940c981ae032203ec4cd165101ce29582ab16a501b6342838280bb23342ac82ab11d500be3a0815b005e20c4036864f1b8a1a7c6308827034a0ffc0af882f00ba2b3c41684d510562aac2eb406d80ba00bc0d2807d00e6107c41387f102ce20ac1ee883b107220c4344806d08a220d4490882c82cf069402e84d480fb193c0ad402f834a059c2758397005e09740f5883502ce202c02e88271d06056c0e6882f0ada01f4100829103e108060b3880b020a15b403987d9045e08b402e87f110560f740038b0f0f0e1e3c3c888e712521d3438387df162604d43298d8d0bee263a0f8c82b00e620ec1ff8e73075e20b4555842d08d207c432941cd860200be0f5815b104a20d40b3880b039a01740ad802f10520ffc0b38a4883e30c8c3eb41eb8d5e20e401789151051059e0b3852300ba1fc40ad8073005e20ec41483ff122a19046138835104a07a40f5882f119e1f8c35f80dd03e225cc0ad8167005e20a448a883507fe148c320882503d620bc46787d7125201cc41d820100ba1fc461381e90fc61afc06e823903e1080623d853483e3056c113805d0fe220d441788cf0fba1c6c5d787d7125200bc4148073107601f44158bad108603fc64f88c683d7059c02e86a102ce148c0ad802f10521904039883b104a1a2c2ac88cd0fae24a43ee871b044e24540f584431a7a14d42c6848683d70ffc2f34167834a056c03983ff144a193c5a4820100d901760d2805d1722209202ec25d03d6059c31f81a5080e07c4613805c83e309740f581670c7e069420381f119c201720f8c80b03d620bc0f888390b761a7c41a4167834a101c0b3864883e31a540f5c1a5080e0a9c4058aed104a190c0ad805d0a3620d40e6c5150b7620ba0d2c829005e056a0c9c2990f1224dc4e588d682cf08144058203104a245c41c879b106a16ec53f882e827700ec1d84121871a1eea04ec22b1c4d00f601e8121113d00f6093825d007a1c643e38e4a807b00f42ac888f020a07ac216813b03d602665f28634807b00f4447810503d6027456187dd0caa026204ec22701331abc450403d911e04140f58127113a06d401e83270242227c31a87c70f9a1f443c487190d761afc5298be9026a0264051801b0e7a02745f78b0f05c20e8414d409d824e07ac08283270c6a1f1c38c87d10d7e294c3e686bb17d202642dd809c8133097404c409d8ab22d84450403d913a06d44478127020a07ac216825d02ce00f438e87190f6a1aec3e385fd149a18d40c985590ada0cbc2b8889f1142197433182630d0608844518cb50b6a091c04e88dc807b059c44e81b5111e04140f5842d034a17fc2bf87b305220cac3c586b91586138c31a80a30446133c1d0889f0d9a0794358886d007600f43f283b8834b04140f58127085a09742ac856d065e15c445081a50f661c0c5f486630442026661e8098834b06d408281eb024e10b412e85fd149a15641978571034a227c31a87cd0d762fa40c989e5013332d40ef8c3f0132047436b86cc834b156412e865d0cc6098c3418221032a228c65a81df0b6a091c1da4167913a223c08281eb085a1cbc398871b0f6a29342ac856d027733b44504129872a) (ReplayFast.packedGroup 6 0x5ba02cc46501d6048c5a4883b00b202dc23981391055016620180eb106a048c41d866d0b6e25740298827105e20e42b6808308be049c20b825d0daa01643d987b10d72251c3c080d50ca6309411787a68107100c0ae83bd045a041c3ee850d0e361ae414882970c6620a41e98d3d0276079a02cc66d0b6e257436c86e50daa1c3c462856d03ea06f42ff837511b608bc32a87dd0fc21e2c35c87810c66309402c82df09c214343168b2b03ba020c01c412388060324706841703d203c43498ac681d7100c70681e90192105c0f5845e81c70c4421240c980a6100c706845f082e0884064883503a207bc352824301c620ec11b883901d60cec6ab40eb8d4a03c40758465040a1312075c4030486267412680ae81c7383420b80f104a62a1c72f837f01c60e0a064c417046e105c06480530be60fb42018e0d01e20884413882f107203543ee87df0f161ae43da87810c6620ac1e980cb107603ac419820f0b5a0b7c5c740eb8be6014c20b8403104e088406a87dd0d721e04415863307a6351c41487710fae24a43ef87b51072117c075812306e20e245c78331067a28f2091c27b0f2a047c4b2812281d7117c20b80b31a7a072c0b980eb093a0f24283855281d7014c20b84031c1a03c4065883b1186256425e40c98442014c4138403105e105c0758831028a20d40648839169215b406a87dd064a1ae44198781096220aa0a2c45f082e07442018e0d03de03c4352814481d7100c706841701e2117c20b81e901d6071408f8d4b028d03ae1108053104e100c4178e0d082e03ac34e86a5107220d42b686550fba1ae43c086331a8e20ac1e9814b90521e543b8844c81d7100c22f841701d6137c0e881458c06080a075c0530806383407583d308c204961688a4a81d7100c41a8221105e18cc3e38947019203565088838819308dc20b40b18b5a17ea057c3d308c21e54261407f862e1542029c4031c1a100c20b81e901e2153402980af070201fc41d869302a101fe201805306f61534057845f001e105c20589a501e207a433380b100fe1d1c02d88310062071406a407f8cce02c4201854d08be105c0f480af00a60e04103840b00fe31b42158b4880ff117c007840b03d2105c078882b0806014c1c089a500aa01fc15a82ed0296008c02683c3105102c622f841703d2100c2a680af00a60e04103840b01e202c4064845f001e105c20589a50806014c1bd81e901e215340578381040e02c4018805b00fe00ec075852505f20a441518829093229d46d540eb88be105c205840300a607a4078854d015e0e0410381250163003c015811f193a03ac5a440539c1a1534057845f001e105c20580f103d2053441d80b100a600ac0e2811f193a0a14418869d1b8a03ae161842a80a7003c20589a501e2014c06b87951939014e205800f01e201fc02980c9858a0492058c40b001e03c403f89a5028a20c429287470b56052c17d82fd193a050454180c901d602c419f84630a590536706841704a62a1c60a41458816003c07880d5039605046e285311935050634e845b099103560a682850a621a746e240af881607a422f800f082e03c403f89a501aa32743a388310aaa050448d82fb05ea014c41d853108fe1e546e28967038a1a746c080ae8283117c20b81e907020dec0188e5f038a20ec4b380af829a051429880af1b8a1a740a040538816003c55282f501620eb4029455588be003c20581e9082e03c44d280d5058632722a6ce0d01b3117c20b84df134624f406c86da8a93022c214454188d2232229fc447084914f62168c09088d14ee2688355171114563ee87eb0a2914e6010801d08c514d63bd8274851f0b44147452f8966188a296c4450892008a1b7c0e9120d0d9e352837f06ce29441b742638d4a098a293c445089219f43528ad10c56080c30d452386fe11e42624521811a11f4213417d841a0a0207cc62d071e109417f854f031a03e40be43d9870e28b20d4c52b0d4a074407489751369069e101828282931a94037852b03a2182c00985f1034e05220d1c1d107b227da0c7c52b0c5617c431181a90346087c04589b9094d054e0c781528a3714647524515967e33d2246c2ff0849122624684890061143e1ca86cc85b7212c16d884887f721fc2ad887a87df258443842af910a0fec3b5887482c312041f740bb89a230f42de407b855e02ec03d859502c114161f483c9125e0a3424b8d3c89ef10c41c689470e6a32e2275c4ef09ee14c43bb44df9c1a1da422f44a18902128226ac4811445094e22f869304a6071425ec1e917e638320adc96702b512de2fd83290bf906f634081bc819b15740664497803a1552208c411092d118e2088462811f1044047431b88220c6a214c42910591096212882c884f109c4164313862620b2225c44b1059113e227882c88431084416408b811620b2046c08d10590c36186882c891b1234416447d88fa20b223cc479105911de23b882c889311244164447888e20b2222c4451059110e221882c862f0c5c4164489891220b2184c30910590c6618c882c86230c4441640258862009219dc33b0da50b3e313871e84ef09dc16741ed8b5a35aa06ec1ed01b912a62ae8a9488a7114c1fd44a78a5617aa0f7c1ef0cb10bce25b82f280eb149403a437d8a3a0df224dc4011209070612681c089331ccc20140f782d6))) (q (q (ReplayFast.packedGroup 6 0x7c2d183411af500de3578403006e01f422b8037009e2c04200801f107618d43e289290faa119414483c8810311dc040404f809e01f401b408196ba109203ec457080207e2027c01f0c6a1f14494883b006e100422b827d075e0a2c21284650fa900de01b83fd08ae1df201bc6af0806115c01b83e9075e0a242c84037809e029c22b803700fa2d1201bc04f014e00dc03ec83b003e114431b87c51252355446f882b18de16a44e64037803e114431b87c5131a24a43e387350e32013c05384570c9e38ac55a883b01220e5c01b8835076612ec05a808110560e446378469157210640d68b4d0ee6110201bc091003e00ec41a81e303ca05a4415839118de11a46268c6b157206b441784cf0d5a236c01b8b4c809f029c027807d08ae065a03ec01f08a218dc3e2892904fa20ea027c0a7003e115c03e8cf30076013c1288662809f29bc027407d803e1144151889910ca22ac03e8886814f093405384570cc2094c71540a7849a029c22b86610cc62544129c08b084e0b146b440a7814e093622b8d5504a60cd45e68b5b0851029e22b86610cc6029c412415382a62422053c83314de156400f825b04be090c12680a71af609ec1d9425f85f220ca12dcdb70f8a24a43e687b505f220d412f85fb04b620ea17ccdb70f8a24a441d8c2910690bb656288b085bf22c4624888085a7268427342c5851610a2016c28f063600b41b28a4482470c4c09142a38c760a063e2892904fb20ac23487d484f7128c145842484f303c420085d484ef03141e0425384a6029c2148427066635a2129c3b3076e128c199842484a3088448c413788b6166434c8136849b10a447f821e809710c4025424b8af2041c271420f89161242103c69d033208f45498381127508160ab87b7040610846c741ef862e080a0f3c1590bc2154a0bcc3f502f107761fa817283b7072c11981571cc103560788145040603540ecc52d038a0c440e3c0cb00450716708803108fa10920a2c317092e05120e0c02708e906de18c8550835b16dc322407f8bb601fa0cfccad0ca611dc21683c9084a13041698e7082ff05fc2a840af881602ba0ccc69d17e219940e5845a830315440fb817f8622008a0bccc5902e71e542264087811a35e40434151854a12ba0a6c69d088e19920a5c0f108021b7a007c00f0a6e332c0bf814e828300ec52340eb8b6e06da071c0f101c6167a06bc747001e03c42058509193a395c06b80eb0166395473b40eb8a4a130c2608277070239542d340e38d3a014c2d1833d0281032e04580c9863210a2057c2c50855014e0e5818117e100e618b8424803f100c22f8039003e20d420b81d11c1a07a454b82631aad007e2018e0d082e03c402988270be600e40f4801f1076094c3968839015e1e04319882b07a6032a057ca870d261f1c3e689470f6a09441408285033206b406485a91c41007e00f803908be02bc614866d0cde20cc2d485af08ca20c428c80e3105611a407541478116109a075c3d50ef214b421240e38a322aca057c0e31072100c706841701e2014c413803903d21fac35c87810c66351c41583d3105201340e080af0f2a20c406685051065038e2018e0d082e03c400f8053104e17cc01c86c10d3a20cc61487eb0d721e043198d4710560f4c41484571602129426482b11ac1007e01c84170e5a100c41c82430072383420b825d08be07a4078801f01c618cc3e387c5128e24a44c680eb0502395413e8693035a071441d84a90cd61dec41985a90b6a1cac05b80c10062051427b8c4d105220ac200804c828b14b409dc317024711e421240eb880620e42f980391c1a105c1108d570caa15646ff80eb105230dc0688311107627cc2a840eb8802020a071c4031c1a105c078803900a6209c22f81e907a60f840718460803f100c706841701e2090c02988270072117c0f4801f0f0218cc6a3882b07a6038e414804d01ab0084711404d949e01341fc4083846608d4527401f818a100c706841701e220e4121825d03d21f1c4a38b67003e20ec12580d10d261ca4557828111b60c746ab401f90721f1c4a38b670f8a24a4062845f024e105c12e801f16f206f412487270e1d007e334866710721f1c3e687b5128e031423284031c1a105c078824300a6209c2f9803904ba07a42fd85fd0ab237fc1b9872b030a0644041827d0442355c32b801f085a20a461b80e281071f1449487cd11da100c706841700a6209c01c845f0396020c4188503056a0aec41583f50791020e28c80828193088413c89f10cad020e04180310bb6071c2a8408380b2263c296852080b30fd4402403980a6209c2018e0d08be105c0f4882f019203ac41a8123107603c402c8243050209f434e81ad038a20e45a4856d010602bc31980390f9a19a468f40af88060f4c1f0814b08c100e641c856d080618cc0cf87c70f8a1f3c1ba8789128e24a406a877b03b607641178bd709c61b2405e80c10c5a00e449940598806383420b80f101d620d4091883b0192014c22f80590d3a2fc40d681cb038a116c05786650ab2067c1b884c5027311944ce40598806383420b80f101d620d4091883b0192014c413882f03d220e45a4856d00b22674337817907c211843f587ed03b220a43c587b509ce1dc416f820316d617fa02cc40301d6048c5a48053104e119402c87eb0d721e04319882b07a6) (ReplayFast.packedGroup 6 0x28645e38aff14721f1c3e688d317621e7c3da88ed0e16152c309818d09fd044e10c8113108e105c1358635071a05c2089c2f1043219b44218247082e2f1c63d834d0532061a002c3f105ae0b2c0cd815308060b6c1f78e4b15ca1f1c3e687c50f121c643da86bb1252031c0ea8891103615c42b781b5020a2fa409a8113000a14442d48bc506e20bd414881b309c907562d6855b0abe30a44218dbd048e17f41a68186818f1c643c488a5112620742b384cd020a02143e584e5018e2f720a9c41f02a6102420383e303da10320a9ce4b15ca07343e387cd0f8a1e2438c87b51252054c424889110360c545f7810516e206ce26788d703c9054e3cf87890b5a17ec19181b31b7a02140a9419b87e21494402413d806600dc09e81d5033622ac458855b113107561fd88808337193c01b8033027a105c1f782db033607542018c450f8a24a43e38719112202242b0855f0ce22b544218b1711b907562018c450f8e1c643e2838b07ae15c42b782cd12522b54421888b11b9066e2018c450f8e24c43e289290e320e2c1eb88a51126159c2b282d907460b34364843f08d214d209ec13d080505c63e387cd0f8a1e243cf82d90f6a24a42f48152827b04f4455887711321af444383d70c3904f609e887f110221ec58f8280827b04f441f8849108a0b8c1c5861c827b066c16b882f027a07341eb838b1a9a1f1c3e687c512621ed449485fb0bf219c40d88c05082e05c20e6c28910dd04f609e8417034b35343e387890e321f144948931071616dc2da888b035a1b5415c80410c99066e45288711126133420b8c0e82ff21041718541108d05c60d28186806700cc2014159888e0be418d847d08f200c40ac81398632155a019c83b104a066c0198139106a0b140b88245048e00dc41488271a8e1f14494866b08da1b3c46286d50dea351c3e886bf0f9a1ed40ea83e1003e0b843648c79039a088c1348dc304ad00ce09c8835033605fc1518033061b0f84413403380660a8c31987c70f9a1f1449887b512520914123882f104e0a5c189827a82ff00dc0cd88350272091c01981ad105220bc4138d470f8e1c6449883e104f605fc170831511b500ce1228247006e1c04319803305461f143e687b50f8e24c401b830c8637177410dc5db03ae086a186c8270e020c32189c38d02fe19ac70a846d0daa31e41df85fa861b20bc4158a75052e327c70a86d504270efc30641d788fa00c2019c7010c661f144c687c70f1216d433481ad0daa20a4380882f1056209c53a82970bde385401983bf061904e60cd8037027205c433687eb0d72075c41441718b1216a42a8855305162d040b8845b042504e609c82a3125a075a17ecb730bf90a8e01b8828843717742ed8163806202342134139906a066c01b8829027220bc0eb87c512520a8c0b141d79a8e209a0bfc38d05322dba0b1c01f0b6a16dc36a81ad0776209c31a87d10d7e1f1c3c483e1052e30941c681d51c2a236c1df8163164904e601b819b106a20a401b821b0f8a24a42d4813905fa21ea09cc21b0f8a24a42d48139104e282c32788fb02fe02440eb413984361f4435f87c512521f1c49887890e0216dc2da831310aa312409c82f88627007c3278313180631240eb4313852e1b54612838d03aa38544c2430d9656270a0bfc58f02fd0bf6624844705f211f423c803102b2032c30242f9863214fa162c589028a111c10a81c506223552151ca0b04f711dc22381ab084e0c4404587a0842b111c331419b8336100a0d5c4770a7d066e0cd8037106a06ac455884910ba21bc6a387c50fa224a435f827b112208540ea8a0b1086105c17082590d9e31e446e86f5044609a45c980de84f700dc0d5886f106a21746a387c512521f1c38c88491156193c20b82e1062a075c0ea8a0b04b2236c42188c4835706ac41d421588ee08520d5c835035600dc41488271a8e1f1449489ed08ca08546a387c5125227b423685ad0f9a1ed45a7827a842b111c0a38663042a109a0d5c83b106a00dc14482a3104e351c0ea87c70f9a1f143c487b5125217b44f6846d03550a8e01b8835051216b40cd8477088e109417f82a310b2105c64a8ac10c690a8e6a387c70f12324c417428992c221ac2668281882e18d44f087c70f9a1f1408380ff0f3e1ed449481528337100c41d803703361c041408632833720cc41580370e0218cc3e28929106a111c0cd89ed08ca051c3318d55063a20a43e687b508e209ee41281ab93da30a406285ad04f5051e0a38950833700dc32784030e0218cc3e3841703561f14494871912620a240cd825f071a31ac58f84cd124611a456a8849123e0c5458b88da8337105c0cd84cd1092217443782e103ad0a2620187010c66105c0d587c512521f343da88451122216443d889310d602245a7888b15aa09ee42182e10c2623720cdc7010c661f1449487cd0f6a1f1c3cf87190f1209ec0cd83ef19660a5c0b58d91082a0e2c19782cd087d09ee271810701fe09ec0a9885d138621ba0a9c9ed185216b41a580c502a509ee2e58870835706ac38a425f90de21c462a886684b70d8c6b9425390fe28ec42e425181fe32c2126c225077d07e616c826e816b03fc1ca40a78622021c214407d861a0d1201bc6af006d013e1f48d42806f100c22b803718ca17d446f803708ae1a146a880370bea088422b8c6511fa)) (q (ReplayFast.packedGroup 6 0x22ac2ad839881c70014103823f01c5043e002872d021d04d643883e110bd043e002823f021e02ac1e980050d3a086401b801f106a18d43e687c50f6a24a409a80f110662bfc0bf8465047a130a09ac82907ca1fc2087c005047e054c055810f006e053400f86350f8a24a43e687b507a6001434e823702e220a41f2838d026a03c4419817f8b5a27b461484650486131c1418371161504d640081350ff9053600f83d31126229440e8871099a04141f0885f059601041c6839e821f02ac01b8701082636cc3e387c51252043c09e825f07ae2c7c35b410f800a08dc078869d088e05340f88a930b460dec101810e82a7001411f80ab006e054c00f815907a6001411b882907ca05c41c6817f0ffa18d409a880082ff0014071819882e306ac146804082b30f4c002870102b2104a0a9c0370b6203e643883ff07c21d1c42f40ab800a1cb4002823f0156226445888ab0ab600dc43b8005003e18e43e38789126237345158e43046e14f45fd40ab905e00dc05580050d3a08dc414838d030d02ae0bf815304322964055803710e2224c452801f0c721f1c3e6839b02e21e7c4768107071a03e4176415382a620ba0c3c4470cc1054e01b8835003e18dc3e289290f8e1e7c49887890156061c414838d02a5061e41a817f803e18dc09a883282a7001411b869d088e06ac23b814d02a6232c2ac833710ba30e45c2806082e33494449415981c6081a0a9c9ed06c2119424641358ab605c2055c037000a0974327801f015610b4223845b027a057409a8877110e226431c87610cb61f1c02482990e460b3a09ac037003e20d44178639026a054611f8004827b0e3455d4135906629d4753817081572ffc00240938ee20fa41f580aa806f1d7c00240039262024c5998002800b0014342823b006d01b646b830303c900de201800500da054409a83d3000a105c3428667006e350c35e813d07ae21fc6ad887c82a300140368005026a296420b80d1006e18e43e38d2b105104f64378d5b10d904d602f8004825717240db4093871a24c404940718f1201c426680851981024e39a83a501262e5a038c9d100e1048618c8404819f011c5d7834704ad026e1c68d2480e317a436440338b52095409540058d5e100c04d80050066048409e81351bae0c7c038858907e205445a2845b08ba033a0a8cd55055a0672090c01f1076209441a815101360eec01b8829106218d43e687c511da24a4547883306d630a41aa8843048e2e041c6812081f3111c23b80f882a300cc04d83f1000a145c40240718b1214c44bf8070828f30145b9409b803e100c04d883a826b162447d855308b613ac0c58b448137026c09e8005058a00dc09a817f109504d604d8005058a00cc16b8037105220d409a882a827b00142c48151006504d61eb8c4508d223243e2876b12522b5444588430269026e41d8037013620a4418882b071604866ad88328137026c51b827c813700cc002809b088e20d401b8829106620ac62287c5125227b42328146813708540c584ae800b100c00f80051049010623b83c8800b20ec002809b04f6010441780370c6a1f1c4188829099634aa020c82f000a026c41a80370c6a1f14494827b1086282c3e38041105103d606f8cd481cb099c66982648137026c41d40c7896e0bf204dc403000a00dc04d883f108a21041718d4d0f9a1f144768929131a031c6378159108e105c2658925057a0e2c3368ab905dd031e01b883f109635343e2898d12520e2c59185b50b6e05646248ab90e55026e00285470c9e031c072809b01ea21ec1eb84170c6e1f144948c6f02b2223c1eb86370f9a1f1449486710f6a1f1c38c893107162b5442188c518d62c5c269860d0d5a1f2c599832f05cd03d604d80e5018e001409087c70f9a1f143da88ed125203d420b87890cda210c0428247008221f431789250b8612b408281930df5010638c8315126205641c68259118a34ac5958b170f96010446d84dd085e0ea207ac03305ae24a4338838b07ae24c456a88430daa1d6410980191c2a0ddc2fc84d90d6d026e07280c7000a00cc16b803710d6219c20b86350f8e1f343e287d10e321ed447689290d7e0c54637867102b21e644368925057a027c12281b10bfa12dc04d409f8c6a1f1c38c87890daa027c25680f5049a30fa072c0c7000a00cc16b85af0b6a16dc15180e510f6223c1eb841702b218dc23487c50ed624a450581358d6a0b02072c1210f8a24a407241219a9a20aa072c5b70b6a16bc072887d07e60f5c1c58d4d111606943e386d5077e1c6416640e58b6e16d42d782d702b220ac50583d71a9a11a43e2898d01c9031e002803710e2224c4408da707ae105c31b87c70f8a24a40638c6f0ce2056444e84cb124e2df40fc40c7912622041eb86370f8a26341ac89290f8e222c063811395ce2272063c54709f205642e3824505bd001641d8033027a0eec01b800514b20864089840305b60fbc20b80c7106618d43e387c512521f34476855b15fe19b4421888f048e170c0908b80818f100c31a87c512521f3447687c704322964449889d018e0bb4336808516fa049c2e182470959044e01b8033027a001416b88350806054c093821914b20eec0e681131092224444d84171432278449287cd01fe1ed44768cd112de0d2415f811b0dfe1d12089c21914b2044c422888f082e) (ReplayFast.packedGroup 6 0xf4c09a84230ada03c40cf40858e020212024c01f009220ba02fc6370f9a1ed43e389310f8a0e2c56a814715e6059a024c019010a0f9406b818b009210c43e480f900be2072024c00505ae22bc40386350e8e1f1c3e688211c821e2438c86bb03c22dc40f987cb0092059206bc005010a0f5c00c8487082616c42b686350f92017c3e38431073a204c3c482d31b2214940ff80fb19ee035c03f81cb03b102160c380598c6e1f1c498871900b101b6218886880b3315c03686370f8e021402c406d8c5a133c376806c801f003c59e40198032100a007c1d103fe003a059c091155e08bc55b847710d2021c0a640098c661f3447687c51252336c2e187c7128e0ef43a582bb18d60e4c28080b3116a1b541728b0301161b0c0fa8008816711cc4ce80c10789006600c882880eb0e4c03a408b845e0c04434407580361b2439e86a90536094200cc143003100de0458ab7010d006641785f3006e01d4059801901b2007c31a40d989961f1c06c830d00b1036600f80848033216c1f082970c6600643e3862d099e1e2449889470bde37941de88d6816700142f988630f5a2284265801987c218cc65987c70f9a041407f81070f1224c435b874b05d22c2400c86c30eb2274c61580a31726002203ac0750166061c06c80370c6a1f1c4a38085077a31d402f81590996305c6f6415990320b0c49e40b380ea036401b80b308160e1c31a87c7010a017c0ac84cb00b20f5c1e3881282b3102c1c383c7103102ce002807502b207a40af8ae303d61e340598b3c82b3001401b88a1099637e424388be80eb00dc00f818700ea228c40484cb07ca18e445f87c7071e1b843c48719010a1ac40838c4700861b3208dc4cb0b8622d203ac6350f8e1f343e286b9128e02144768929077a31d402f807507ca1ffc3f784cb0b86305c66d86d118961bf43f9811b13b22a72067c3f1070e2f042648e0b0f2901d631987c7128e0ef44988949010a016431684cb0dda2fd40ac87fe80b318cc3e38947077a1e244a48c470d922c24635404b80f218ca01bc403028620a4002804b003e00dc1f0807511a20164431885900be203a03ac499006d017e08286090f8e1e244a38719010a0ef463a8c190f961b245ee890c806f007c025803711a2016431c87c700be0fd42f9818c80bf001438c89310f12225c43187ad010a017a02cc51f00b1017e00288211c8224445878b2703c20cbc0b688d6806f20bc0678187003e017c2e4804b107618dc3e38947077a1ae43e280750d4a00dc03784db0442125201bc6370f8e251c63a83bd0f8a24a43e686bb126200dc04286ed02f6059c409885511ae24d20b3c6370f8a26344948ab902cd05ee17b880a819f061c02f882f003e17cc31b809b0f8e1f1435c817b128e0ef441d80759056247456a8c4b1049017e002804b00be0f4c1f0849911a2218c42c848515be13345f780cf101d017e00f804b0be6017c1fa8075031b18dc3e3811100e1033e28f8124813718dc03cc1110f8d01d600288a9000a225c1fa809b00e311dc0b7405f830e2b7c2f9805f1122226443d838b123a18dc56687c70f8a08b411789470f3e0444494898d15aa236c364823110f1017e0c3804b00be01c456f8acd0442089c41281ff03d501c656f86390f8e1e240d080790e09017e56f804b00be24f4164807504e22b3202fcadf0c6e2b343e382270f12251c43c842d0f1a21245a5880c8097050c2018829000a007c067804b0b922fdc211805f112e1ff402386370f8e24c40fb8c350a5a11dc18c842480bf033c0258bf70846172400f85f3030e017c3fa8c310f8e04440db8e9d06320a3a02fc047003e18dc3e38931128e1c641de8c7518021ee4181805f071e2c2439c86c908720eaa030c51f05a22c32025c82f019e061c56f806107a6108c1f282cb10020104266804a80c3007c0c38adf0c6e2b343e3822f0f1224c44a38cad08ee232c0388060831711dc465415982b21b22067c0cf080505461bf813781de043e11a81a6819f20a4417883b02a2007c20981870fe2011c08786370f8e251c63a87191262209453a80ce821f1a94209801f0c6e1f1c49887890b9230d40bd813709b61564087417b8d4a172428e838714f226dc0bd81c9004614b40778a510a46075a0c3c00510710546414801f0826054456f801f159a18dc116822f0f8e251c43c84390d9220bc3f881598c6e1f1c38c8931008e300458483a70742017a0a8c00509d2201c6fc805e819f089c0674137800a104c479894915c218cc3e2898d12521f3435d87c7128e24c401b8211077a1bb44cf81050d922ae44ab81890da9034e34b828280bf0f9445f4037970e04143704005800a00dc09b869b191d00de20180050e5a20d400280370402054452c805f0cce056406981870d7a279c414878707ae0d3a0acc03702a200141008687150a013c2408beb030e26c467d83d30925017e00280370d0e034c02f8151030e0f4c6a18158830f00dc0a88a59003e199c31c87c7030e1af435b418789420012069c037000a034c02fc05f006d05fe1558b5a82e3081418b849682c703fc5034153891200e20a6c42d084d00e601c816280c3224442e80611871043e41787f1104e011c61c40e3884a109c1468e0681570a342124037800a1cb4002823f021e02ac1e9803710ee0f9440483e110ca038c41188991162)))) (q (q (ReplayFast.packedGroup 6 0x1f3435d8735020a2fbc0c4862d126600d436a4053800a00643de80eb1d56106c190816f1ad2014c01140eb8ee231640bc85530f2a024c0ab88e2810b0e4423483db00c3312413b877b0e5501661ca86b6807318d43e3894716ce2abc3e687b50f1209646ba856d0f9210d436888db0d9a1c4c3ad873b06ee29cc5c785ff020a03aa005c113001600e402c80851126001444b8dc100c2216407d80f9159903ee28f83d307b60f9c43d81250ff902160428005115e00e442582270032002c22186350f8e251c32a87c30ab20652050c07f042d021602c80390016061c28f8019088614844838061010a04ac55b809987aa1522042c019072e2b7c04283d3100a1182042c637159a1f1c113818c80c3051c00c4059905e001401c8059115e207404c884a80b300e40058019072e061c07c86350b9e1f1c3c48947119a0ef432a880d183222e201cc82f00b2002c01c81870032110c1cb86350f8e00144a383bd0332194c32a88b9063a161c45281950b4e14840ba8c3b027100e60c380190a3e041c0978443026a147c12e84f9072e18d42e787c70f8a1e244a38929077a19540308587010a22e4316832b05a603ec0d1811f105602843bd883308ca00e2050c6350f8a26344948ab912ae1cac6a740598032002c0508893000a205c44b839708861a9402c88590c6a1f1c4a381990b9e1954110822d045e22e46c6832b03fa1ff407884a50a4619fc0eb41998ab2065456f41938c6e1f1c4a386550ca60ef445c40a18032002c050819308ee0fa40b740a1800a00640058443072e22bc40e8635020a1f1c3c489470e32161c1de8c19114a06542ac865301421b8a0cac1b718b2086a0c9c01908860e5c02c86350f8e1e244a38187077a03e432981930caa22e460c881307b6203a0c9c6350f8e251c1de878903262b3445c831d052a1c142e481f7038d064e31a87c7128e0ef42c38789101e21740828c190b9229a40db86e31b15002e417800b0227123c45840a58c6a161c3e3400b801618d2030c6a50ca619542168221026a01bc228400b830e002c3e387c5014a20d44a38019072e044c0308adf119a06362c38848822713e400c83970b0e051c024c827009220aa052c18700161f1c4a383bd155e1f1400c83970b0e20d449480190a3e074435281070ca619542168435044204d446d8bf102261dc41f480a508ca11b423783cb118a269c0c28030814b074428f8aff0cde16a41218d2d037e029408f81a282271a9427c8451028221fc2e481f7022505064c68929072211a4637895715721dec2e341078a3e041a097c3e91009002e005882e81b3263449483db0722036413b8c488017001400c8397025e22dc41181050c6a1f1c3e68789128e1aec55783bd18321b4436687130e76002c66f85cf05a629cc098842d0522001c0f981411011002e00288b7104618d43e38719020a002c12088508017001445b88230c6a1f1c3c48b4b115622c42e485590aa20bfc4a38c19077a2abc46d86c50da21c4c36487cd0d761c64082839704ba04c4000886500162fdc2d2888712662d0a000c6350f8e1e244a38c19077a2abc35986ef0d9a1cd438c8105000e00040f981e1072a05ee32880be825f0064097817b030d057e505815e82f713e41cb86350b9e1f1c3e2842d128e233432a858704420474406881d103613e402c880f0092204c1f4816f02db1a946da8794823b173c21b86350f8e1e2421a8947077a1b3439d86d10e261bf446687c512521f3435d8719023904be00c8397025e061c27c86350f8e1c640b682270f0905b62bc85770c6a1f1c4a38aaf0d9a1cec36887130dfa1f1449487cd0d761c643c4811d1019059631a87c512521f1c38c8165044a07820b2ca0b160e1b240afc5bf0ff609d2097c4f900320e5c12e812f101605662bc86350f8e251c55785770da21c4c366873b0dfa1f1449487cd0d761c643c4811c825f001472080050c6a1f1c3e28821115e09742ac84f902be05644318565065a0ca402488a903fa2214403877102f104760828189037604bc08e8001099e2b74480415f8d4a147402c8387167634f20acc71912b5028605080a303bd05361218aa0828f147c15341358cee0dbc54e411393be18a40a88022820f156456f85c91a5903e62ac812b15bd036649480490b7e31ba042c0a309c6359c0b486e280b314741fe878d139e0044483837d0a8a29e2024c98d12520f6c1c88c4918de2ae415b81950b8d00662018019105100d60f98305006a11bc20e4019905e00640248059010a034420b86350f8e251c06c8431132a1f2442540d9800a18d43e280d1071a187c4504085800a105c31a87c70f9a1f1435c88ed1252021406c8d750aea214206cc947077a212c458889d182e132c2e18c4a810b001420b86350f8a24a43e688ed06da22bc45b88a1010a249433684cb16fa170c123809e80b300640248187000a105c02c863507c21f1c4a380d91aea1f2441e82e30c1e062a06cc3d71096220409a899503150126417801f0032012406c80d1071a1a4c0c384310f92044c3e3863909aa16c2013c66d018a0f840138b79032217f427f850305760a74218847481b3006402480d6818f009c5bc80c681af00145a44085800a18d43e289290f9a23b41b688b7114219b42b1866b19b62d8a024c82f003e006402486350f8e251c042818700b2) (q (ReplayFast.packedGroup 6 0x2212014c0051041006618c84430849005e4a389bd119a0cbc39a87190f8a1f4435c89290d7e252c628888b16fa231436a87510ee61dd4378857b002e33540b5843d01be169404b4001800220ba007c6a50155002601b800903de10a2004c009006e363c0ab80230632113c2144009889616140534001801600641cb800101a2003c014803d0c6a1f1c4a38719030e2abc00483bd109623342bb86cd048202d4573403d8032000401e83e9176d00f64cc803d000200a400c800b001e03441cb8ae707220024440403d80020064005800f000a1a4c068803d0996304201ec391009e2212014c1430001003e00283971142050c44e86351aea1f1c423858705aa226a000c00b0002035a004c4cb0c6a1f1c4a383bd0f1215b43e48ae718d219546b380ff0146143c45c4001830e000400c8009001e20ec31a87c70be6049c1cb803d088600a42c38849006e0322014c6350f8a24a43e688ed19b61f1c60b84cb0f12251c05287d10d7e00a405c8247198e1b2c07240298996170c66d811b005208ac3898cdd10d100f631a87c512521f3447684cb19b61f1c60b8789128e02940448824801f00240c389990016211c1138019072e251c4ea83bd119a26f444d85590aee10b400786e30a4202446bc8180801f002c4238947077a23342bb8aaf0d9a1c641138c7d048203fc02c40098002006435281d100a2020403a800f088600244328041110e0f6c31c87cd11da387429080370b52021a007c0750102014400081870032010c3e38639001e221c01e80528087132c3c48719006a202404e888707d200f443289d70086092c037404380862022037c4cb00dd02761ef87970c7101d604080510002074435281870032027426586350f8e1e244a380a50f8a24a43e688ed0b8607443528aaf0eba22d405b8d79105601d4055cbf9092102962bc865502d2138a04fc3db198902762218521006e35e4043c427085212ac23c83110b890206005883080df01bc366407587d22adc22c80ef046a05b430b406f8d6e058c1ca405390ca287c40480358d4a00d2007c3df07b62024007886480a3061c56f801900a60fa402885cf0c6a10b43e387891742341a029c18715be002c52c8019072e01442e786350f8e1e244a3890f1ace19540b488b90eba161c43f4051830e002c00c8397014a226a020c44308ee02ac1f48040807b1a940678d5d167900261fe8a9d139e35e2000c83b0016014403780d7001618d43e38947077a1f4435f87c512521f344768019000200f40048053101a02cc1138b830235014e38c810504822092004cc170996170c66d85f3128e0ef41cb8081020a014c1e9840114d2046c004884101ba1fe2004c4cb001201d46354081928e0ef4409880d111626f445a86d503720272029c7190f12041437d8241052221043ae8443075d00f64238819007a26f2000c6350f8e251c1de87890f8a24a43e688ed072e1a9400080810996170c60b80871af2014c1ee80850ab22adc2e7890f01221b8c07f80590d99021e1f48947077a02dc0748483116a130c5578442810b1a946bc86210c460dfc2a2408180020fa412e85f3072e206404f8080800317cc31a87c701f2132c00088130eba021440783db0011000631a87c70f9a1aec3e289290f1203e460b84cb11da170c352825d0be6251c2a38397140a156407d80bd07ba21540008443010d000608283bd155e1b2446d874f0e220c140008130817b1e2408286fb182e251c1de8735072e0b5c0428aaf02361b24366846f0e7e1cec33781150f2602f409440fb8f8e1e2450285590d4a1d74221808507ba021e29080871af2109c31184790a8903e612e85f3128e1e241cb88191832027c2218521010a35e423d81930ab206da04fc159023902062218080811318d43e28929012a1b2411585e4810b1a942218521191a19dc23c8e0b0061014e352805280df01440058019072e2b7c52c863517de1f1c2c3881a80a7033c6ae8387165e033a028c0050016228426588b71c82208400c863508a61f1c3e687c50f121c64476892919b6170c0288053115e0db451c8a7115fe031404f872a80a700142a388a11042390437d832d0996170c66d85590be6014c427806f1116282c442844308ee021c213406f8d6a1ea452a857c80a700144508e410df60cb412e895a80a3001445087890df60cb426588b70b86336c6ea835711522bfc3368b5f0206156c062872b04de05945c04035829601ba005c82f001600641cb80350c6a1f1c0c38d750b0e014433a882480a308044244035806a002c00c80d1072e18d43e389470e32161c0a188a50cea17644258161044e23344408c7d16ad00d6002800b028622ba005c83b105e001401a8051030e002c2f98019072e15b43e486350f8e1f344a387b516ce195411788b91b1a0c745c785a906321eaa028c187006a002c2f98019072e014404480050be636e431a85cf178e1f1c193894716ce22e43e140518c6a1f1c2c3883280730c64091842508fa30ec0284035905e00d4093800b0be6061c07586350f8e251c5b38aaf0f8a263449487cd0f6a096400c83971aea15b401c8587010a236c38881bd0bf616a44128019106620ac1f48052806b061c0058019006a20ba075c573086a173a01ac6350f8e251c5b38aaf04b20e5c2b687c9086a161c364880b0e9e18d43e387c51252) (ReplayFast.packedGroup 6 0x1f144c680410e0201cc042809f0222214a042c11110cd010606f80a5035218d43e38947155e1f144c689290f9a23b400a825d0be600fc2288041049e06a407486a50b0202cc0538099139100fe07486a504f22bf4055400f8012000c008800f007d01ce088886c807f037c380803e8067026c414400f8012000c00880df014a00cc052802908a209742f986370f8e1f343e2894711da24a44c68aaf001e0106020887d10b6226c06c861101790106553823910fe11a4129400f8b0235e4059800f03ee15442328d3d06160d9a019c6a504c601cc0e88d57008211640778e030065010613185a10046042c0a4403383a214ac13186a50062129c1bf8ad314a100a63528401006a03c413c80151aae02ac33f8595039e083c01840118006097400480a509ae004405b81a9049e120c01980850146014c020802900a2287c023838d0f8e2b6438c843301fa0382051c423014a06a407486a504ba135c2f986370f8e1f344a3874b155e044443680b90a8e028c04c89f08147108c42988110fee21a42e7822d18fe0cb41948b128133093c07486a5070a021e6ab817c810b120c07486a507ea016c3a184c301b60e1405480a28067120c07486a507d2175459084c28023061c0018009002200cc211803f8c6e1f1c2f981111051003e6bc86a50062072409b85a1001d00ce35283f501e200fc0e4867f1c0608845988b9a80231a9405283e9010600440cb84591a7a16840e786350f8a24a40198081096a36c42d4866d048602d2040c20d050d00ce35280f1152e19fc14180310f2a09b2008c3e90a5603ec49740038d4a002405283870a5201ec019804f00a2004401e808708d202642c08085167a095405b80290b5218e43e387cd0f8a24c44768b6916be0ad400182f3085a0a443c6808081330294008807b010e01441c680d3009d01e64958c44802303fc0084033814a01ec00485f3006603fc03c80ff049e02940d480e90a521a9404c86350f8e251c61b8cad0442156414181cf021a0a94279409980f61a9412e8867017211a42c08e3904a900ce03d85f3002200cc03cc86d00f221f2019c0110a52021403d82d70d4a09744148431013218d43e387cd0f8a251c4768929195a15640198c6f10fe08e440940998d4a098c59e81d1153a355c2ac85a10b5205344c440118a521a9404c8103020e00441e681051aae09cc743410781320fc403d8529070e1a9417d8533058e028c01881c9026d041635289a301e219fc3ca410381320fc403d86a504c6074454e80a301de122c09b40ff81d21a941c380fe81c330c43e786e70f8e1c6402385430f72078c149816911b61b4437986f901c21aac084407987ae01e462240ff89060fc426340fb88b203e62d0849e81cb116448540e38a52160427840df809e00f402080c987b628d4662409987e20e1c3528c81097e03bc3ca85a103920f62004c0a50012144c04c847d011a1484202844905160c1a04cc513120e037c0188099089214b42d081c30c4612cc3124099920e144c01880c90132144c2d082a90541037e289837f08f20324130852c81930f5421240b5841a09fa01bc44311e90026201883b0012029405a803701be0324027889b108e21b443e8227123a0f5c6228acd0f8e1f1435c856b128e2b5459f894a81930324028803d0c0201ba064c4d70be603240728635044e1f1c3e687c50fa21ae44a387190f3e23b449486bf18ea23344de8b7d17060cbc07185b90c222a2c2b485150e1214ea071c5d310fe31fc0718ad50452018c48140e59082180442440c9907e219c43780c9044e1f1c4a38719119a26f4308832f155a1b8a06fc83101be061a071c80118fe05ac27a40df8c6a002405a803710520eec3e3894718ea1f4435f87c512521f34476879f151e209411388cd16fa2e0c6128b81106619a41a8835509a218442b483430a9d00de05a8009014a16040a280370ea600c406f887d009e211c43683d70ba210b429040df814a02d401b8009030e135c2a380e30be6037a071c5f3107e219c00b80c98c6e333c2098de10192204206fc6350a8e1f1c4a3871918ea209446689bd065e033e1ae8c7e81930e1c1dc4017802e1f1a01bc03708ee048205ac831014a033c064825d0c6a1f343e288ed125202d2069c33900dd02e640880b910dd033e2c081b71af2148422281710a590326131852b0192355c22485a10a4d00262018009014a0e5c069804310a2089c43486350f8e251c466832f019e22ac2b580d781161b8a069c0a50c6a1f1449480cf08862a3c23288f502fe109a067c4430a4216046bc81b680fb110c1f4847711ea038a004c0a50886002406486a5088614840678031039204dc10185a111ea0834142827f0106355c25c82b100f9033e221837f08f2294421285a106120d9a064c1d104c61a946ab818f0b4203bc291810e810b160404240bd8ad21b2421a8652817318d43e687c511da24a411c40b5906608e440540b38b0219ac2d481f7021a2bea055cd3d01e209e46ab80230936361c096408f811e087a01cc4430071029e3528d3d039e08cc06940a58002100a002c0050a71028e0028462813b0014157402f800a00ba04bc0050c1d021e0028486810300146fb4075800a103a037c00511510166002884e80a700144034051800a21d2027c0051141010e00288b680830014431403d800a))) (q (q (ReplayFast.packedGroup 6 0x1aec3da87350e3203342d78a3904b219ac06288db0d921b443668729118a1bac3a786f911a604640168395021207840f2830502f50066068883b002e18d400a80011472033412e801901161f1449485af0cd603143e3894716ce1f3447687b5004e00c446d88670ae63144469872a804f16bc33580c50e5200bc12481911c36031a00cc7c5125216bc33580c508ca26343e688ed006e110c013801918e221fc42e88011b521144628805714f5009e3e289290b5e19ac06284650f9a23b4221801918e221fc42e8da903220aca00ac831094200d400b825d002a20ec31a87c7128e2abc5b380eb0c6a1f1449487cd11da1aec3da880b11b61ca401640158942000441d81270c6a1f1c4a38aaf16ce1f1449487cd11da1ed438c893101d6135c12e80cd0b5e28e412c866b08ca11bc419872b002a236c4698cc9018e03c41fa877f0ab20dc401384c103b634f441440158fe21cac08c8014806b20c40688001002e20ec1dd825d006a01f44144035947216bc57f86350f8e251c019c031005d00161c6800480632d9c30a8c7511b500be06287290efe0704124402d8b5e28e457f846f0492332408b80c702660b7428140298a4204ec018402383fe03542c68bd50a5a032a00bc0031069005636886cd0df204242d286b080270c1405f4003803e050c0014009882604f400a863708d21f14494898d12ae0182001c0090026000c20181870be612640194015827a0fdc01e87f910ce001621889fc8007004c052800309f200242f98d6d000a00a410480150046024428980f8802b35b400a80168053001405280031ada28a400984f9001217cc253809108b223d4011c83b080611440fd87c70f8a251c4948187104e012430880bd02be03644204017805228a428989070802327407685a11216008c0bb82610a5e23d2002c003014a28a400986a5002e03a400281a9049e021a014c02b0a2629f200bc6a5014a000c51480130a26002400b80291aae1d942d0845901de19fc04080310c3208745284029814a000c48386a51452144c0e884a702a218a200bc9070a26142c00b83690821005e20080f10d4a3614596803f06fe056c7334013814a000c28989af080602940018009005e00d400b80290a26120c46580130416108c31b87c7128e01042c085931566181c0a784ed0059010631e85c905a2283c1e88bb50a3629ac10f8187044230dc4144017802e029201fc5131622039430b40358a2604ba017c003014a005c28981a9135d00a601585131336077200bc513133600c40e98c8b14ed001603d80350052005401f40038806002405284d70be6000c00280410086013c380802f0c6e17443e3843100e6005c43b404381be010a027c4d70be6013c4518851110e2194113839107b61e044348acd0f8e1f343e287d1086a10dc4a3871911da263435f8467138211ac02888c506ba236a028c2270176033a027c5f3009e089c028887d10b611ec31b85d1159a1f1421b814101b215a2028c04f072e135c2f9801700a6114200bc2270c6e174456687c70f9a1f143e886b900a210d421b87190e9624a435f8ba916fa025407987370eb21b2400b837902d63354032885480a7013c031863500a31f1c3e287d1128e24a435f8aaf137a23345058b7d012a10d437880f50d91013e4238841019220f2020c00500060024052807b0082010c428804b910e012c43b404180f60104027803d00a211a404e807909f6303a025c3d7001d01062f9807b005e026421887250ba100be171809b107d0016002883a801f10c42e84005801e00140018009030e17cc31a87c7128e00bc4ca8828805f20fc41e83e10221003e41883e9014a000c00484d70be6003c0c386350f8e1f1435c89470e3224a45578825044e26f44668b7d085a10d407983b318fe202c01d810103bd003e1f48005000602940208187014a20943f8882707ce02b42e84005830e029403d8529070e003c0018009000a089c008c06d105100161f88483012e20fc1c689fd0fe6039c02d84c1079e001400882eb09de15642e740118a66374403b400f907620c4017800f0006002405281870be6012c31a87c700a6108c088801080a718d43e289290d72014c4128b7d01e620ca029c3e90b0235e41a9830e809717cc02980110862286c41e83e10095014e1fa804d02ba2094113863510d21f1421a892916fa0222017c831001e000c0048187014a135c2f9805300b2108c31b87c70f9a1f143e889470e321d2c49486bf175204443fb883f10a600bc06e8227119a2df421a86d501121cdc3ac822902d60de4032c1df00ca0a7a02cc0a507d2209411380ad10d1014e05285f3008220a4186809a808323d422a8459094d003e052807b00060024007805900a6061c02080a480b3013c43688470ffe10c41f285d080a7021403d809f00b20144029806f13f60e34728409f813210c41c689fd0fe1026603d8828810b0fc429483870b02038c6bc85830aa218940188363027e0bea007c831030e02940048003001e010603d80110c6a10c43e387cd0f8a251c4768929137a32b4406855904722af40718d7919cd004641f8811044e333c43487c70f8a10d438c892916fa2954044400f80f614a41c3893d058e00c40078831030e20a41c68825132a20cc69187dc801f16042c14003907600242f980030022037c00786350f8e) (ReplayFast.packedGroup 5 0x1420b801101a1003e0c3800d800a105c0008009044e28643e38719128e0172005c8710b62003a003c403107600144128017030e20c41138005082e16bc50c80451472001c57f88690f8e1f3412284390876251c38c87b511da1b3446d8bb3119a1bdc5d884fd178a03dc0f04007844e001420b8a19008a21a43e387c5128e24a40038573119900260028824800f210c04480d6800b100c00a8201030e007c41d8007001200540058005002e003400e40079076002400280170026000c31a87c7128e2d9c3e2898d12521f343da8931002a002c4158461104e202c0118a75105232ec55c80311292059c0d686c916f219b40d78007048615640a280a103b2023401088888027005c004801500160014006c2d71ada18d43e3894716ce20ac40584991052252402f40099076006c00a800b000a000c00680091ada007441a4009801a0974004400d84ba00540938017001a114431b87c7128e2d9c3e289290f9a1ed449880031056209c3f88023105229d40188c75138e059c009842d030a00a2011c397007237fc41985cf159a16b45a788b8801b00540058017024e097416b8d6d082618dc3e387c50f9e251c49486e716ce20a4018861518ea1bcc0068a5b00d61fc200dc83b002a001400580af002e006c00ec63501d61f1c3e2882b08c2251c494898d07222d9c557898f1572236c0d6401b802e005400580af024e097400180370e0218dc3e387cd0f8a251c3da892910522d9c018802300271c440de80079bfe02c44194005803e006c009801710760054005801d04ba1fc440580050c6a20a43e387c50f9e03ac6b683e9128e24a4373882716ce2abc1f3800711b61bcc52d89a900d200ec02a8bd90796162c3ca401d802a002c28c87f1000a04bc414401b802a004c016818b002e0eec41d84230c6e1f1c4a3825d105200c431b87c512521f1c4a38c750de6296c3bf87cf0dce1fc40238067005e00cc061895d08e9004e00a800b030600ac00b801310ca18d4075808b0f8e251c39a8b6700361acc3ab86ef003a21dc1c6843107c228744df80bf0fb60092009c0150016060c01a863501d609643e38947155e2d9c35986ef00361d5c39a882710520f841c68431137e28740094035802a0074005402b87ea01c400a401d87ea1dc40268083040605cc00e81550056023a017c6f30c6a1f3c37387c51252296c57f899d00ce03040d6402d88ee000c221809317b1009e62c81528033096407588dc802b061c00f8831002a18d43e289290032009c41583911ab6263c16a8832804f006412e80170002135c01385a90cf220ea013c6350f8e251c55780eb16ce1f1449487cd11da)) (q (ReplayFast.packedGroup 3 0x21a43e38947119a38ec2ac801501a210c4007886e802b00240018005082e18d43e38947119a156438c822710d210b40088013001a001c03a88770096376c050807f137611f407381c51a3a0d6c262400b80162232009c011002e001c0068009044e001420b80010c6a21a43e38947119a38ec2ac801301a210c443785d918b20ed2009c559085a001c00188771bb610c40134011802e00241138005082e001c31a886900221f1c2168947119a38ec2ac8195106500460048227000a105c31a88690f8e1f143e88437128e24a435f8b671706210c00c400f86be079c2ec83b104b63a4a003c403030e001c0048227001e) (ReplayFast.packedGroup 0 0x403030e000c004800d002600440058227000a105c00080070c6a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2312686 : (runProg 6 (evenMask 217) (s2312686,get4 s2312686 0) p2312686).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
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
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1557 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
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
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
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
  intro h27 h48 h52 h58 h59 h61 h64 h89 h93 h112
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u25 := (R u89 Z1216 89)
  have u29 := (R u93 Z1428 93)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u89 Z2934 89) 121)
  have u123 := (R u121 (R u89 Z2938 89) 121)
  have u125 := (R u121 (R u89 Z2941 89) 121)
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u105 := (R u121 (R u89 Z2944 89) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u90 := (R u121 (R u93 (R u89 Z1249 89) 93) 121)
  have u91 := (R u121 (R u93 (R u89 Z1255 89) 93) 121)
  have u81 := (R u121 (R u93 (R u89 Z1260 89) 93) 121)
  have u73 := (R u121 (R u93 (R u89 Z1261 89) 93) 121)
  have u2 := (R (R Z3909 u27 27) u91 91)
  have u66 := (R (R Z3910 u27 27) u91 91)
  have u3 := (R (R Z3949 u27 27) u91 91)
  have u67 := (R (R Z3950 u27 27) u91 91)
  have u8 := (R (R Z3985 u27 27) u91 91)
  have u72 := (R (R Z3986 u27 27) u91 91)
  have u26 := (R (R (R Z4048 u27 27) u90 90) u91 91)
  have u97 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73) u81 81)
  have u33 := (R u97 Z1640 97)
  have good : Claims4 f s2312686 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4027,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1419,(R u112 Z2262 112),Z2886⟩,⟨⟨Z580,Z4128,Z580,Z580⟩,Z1636,(R u112 Z2414 112),(R (R Z3263 u123 123) u125 125)⟩,⟨(R u26 Z856 26),Z1866,(R (R Z2618 u52 52) u59 59),Z3509⟩,⟨(R u70 Z1103 70),(R u112 Z2048 112),Z2780,Z3756⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4046,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1481,Z2311,Z2906⟩,⟨⟨(R u6 Z651 6),Z4156,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u97 Z1720 97),(R u112 Z2466 112),Z3308⟩,⟨(R (R (R Z945 u67 67) u81 81) u91 91),(R u6 Z1914 6),Z2681,Z3570⟩,⟨(R u71 Z1150 71),Z2135,Z2801,Z3805⟩⟩,⟨⟨⟨(R u26 Z431 26),Z4092,(R u26 Z431 26),(R u26 Z431 26)⟩,(R Z1533 u90 90),(R Z2355 u48 48),Z3098⟩,⟨(R u7 Z703 7),(R (R Z1769 u3 3) u33 33),(R u112 Z2483 112),Z3341⟩,⟨Z990,(R u70 Z1950 70),Z2697,Z3644⟩,⟨Z1191,(R Z2193 u59 59),Z2821,Z3840⟩⟩,⟨⟨⟨(R (R (R Z526 u67 67) u73 73) u91 91),Z4110,(R (R (R Z526 u67 67) u73 73) u91 91),(R (R (R Z526 u67 67) u73 73) u91 91)⟩,Z1598,Z2374,(R (R Z3207 u122 122) u125 125)⟩,⟨(R (R Z763 u8 8) u48 48),Z1812,(R (R Z2562 u52 52) u58 58),Z3408⟩,⟨(R u6 Z1065 6),(R u71 Z1994 71),Z2757,Z3708⟩,⟨(R (R u26 (R Z1291 u25 25) 26) u58 58),Z2237,Z2847,Z3878⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z4031,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R (R Z1423 u90 90) u91 91),(R u112 Z2266 112),Z2890⟩,⟨⟨Z610,Z4133,Z610,Z610⟩,(R u97 (R u65 Z1670 65) 97),Z2419,Z3295⟩,⟨(R Z868 u2 2),Z1880,Z2639,Z3517⟩,⟨(R u7 Z1118 7),(R Z2060 u72 72),Z2784,Z3776⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R Z4066 u27 27) u91 91),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,Z1496,(R (R Z2327 u105 105) u125 125),Z2910⟩,⟨⟨(R u70 Z668 70),Z4160,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u97 Z1725 97),(R u112 Z2470 112),Z3317⟩,⟨Z952,(R u6 Z1921 6),Z2685,Z3608⟩,⟨(R u71 Z1156 71),(R Z2142 u58 58),Z2806,Z3817⟩⟩,⟨⟨⟨(R u26 Z440 26),Z4097,(R u26 Z440 26),(R u26 Z440 26)⟩,(R (R Z1555 u27 27) u29 29),(R u112 Z2359 112),(R (R Z3102 u122 122) u123 123)⟩,⟨(R u71 Z717 71),Z1778,(R u112 Z2487 112),Z3372⟩,⟨Z1000,(R u7 Z1965 7),(R Z2721 u61 61),Z3654⟩,⟨Z1198,(R (R Z2217 u105 105) u123 123),Z2833,Z3860⟩⟩,⟨⟨⟨Z552,Z4114,Z552,Z552⟩,(R Z1613 u64 64),Z2394,Z3231⟩,⟨(R u112 Z775 112),(R Z1825 u52 52),Z2579,Z3439⟩,⟨(R u6 Z1074 6),(R u71 Z2002 71),Z2761,Z3715⟩,⟨Z1375,(R u112 Z2250 112),Z2854,Z3882⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4037,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u93 Z1457 93),Z2276,Z2896⟩,⟨⟨Z633,Z4148,Z633,Z633⟩,Z1693,Z2424,Z3299⟩,⟨(R (R (R Z896 u66 66) u81 81) u90 90),Z1886,(R (R Z2646 u113 113) u123 123),Z3546⟩,⟨(R u7 Z1127 7),(R u57 Z2076 57),Z2788,Z3783⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R Z4071 u27 27) u91 91),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R Z1505 u29 29),Z2335,Z3052⟩,⟨⟨(R u70 Z677 70),Z4164,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1736,(R u112 Z2474 112),Z3321⟩,⟨(R Z975 u52 52),(R u70 Z1935 70),Z2689,Z3617⟩,⟨Z1172,(R Z2165 u105 105),Z2812,Z3827⟩⟩,⟨⟨⟨(R (R (R Z471 u66 66) u73 73) u90 90),Z4101,(R (R (R Z471 u66 66) u73 73) u90 90),(R (R (R Z471 u66 66) u73 73) u90 90)⟩,(R u93 Z1564 93),Z2363,Z3178⟩,⟨(R u71 Z726 71),(R u97 Z1786 97),(R u57 Z2499 57),Z3378⟩,⟨Z1004,(R u7 Z1973 7),(R (R Z2747 u113 113) u125 125),Z3663⟩,⟨Z1207,(R (R Z2222 u105 105) u123 123),Z2838,Z3864⟩⟩,⟨⟨⟨Z565,Z4119,Z565,Z565⟩,Z1621,Z2399,(R (R Z3236 u59 59) u64 64)⟩,⟨(R u112 Z784 112),Z1839,(R (R Z2589 u113 113) u122 122),Z3469⟩,⟨(R u70 Z1089 70),Z2011,Z2766,Z3721⟩,⟨(R u26 Z1389 26),(R u112 Z2254 112),Z2858,(R (R Z4017 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z4042,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u93 (R u89 Z1466 89) 93),(R Z2299 u61 61),Z2901⟩,⟨⟨(R u6 Z644 6),Z4152,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1710,(R u112 Z2462 112),(R u112 Z3304 112)⟩,⟨Z911,(R u97 Z1895 97),Z2677,Z3564⟩,⟨(R u71 Z1142 71),Z2121,Z2794,Z3789⟩⟩,⟨⟨⟨(R Z391 u25 25),(R (R Z4075 u27 27) u91 91),(R Z391 u25 25),(R Z391 u25 25)⟩,(R u93 Z1516 93),Z2346,(R (R (R Z3076 u52 52) u58 58) u59 59)⟩,⟨(R u7 Z694 7),Z1752,(R u112 Z2479 112),Z3333⟩,⟨Z981,(R u70 Z1944 70),Z2693,Z3633⟩,⟨(R Z1186 u8 8),(R Z2169 u122 122),Z2817,Z3833⟩⟩,⟨⟨⟨(R (R Z499 u3 3) u27 27),Z4106,(R (R Z499 u3 3) u27 27),(R (R Z499 u3 3) u27 27)⟩,(R u93 Z1576 93),(R u112 Z2368 112),(R (R Z3183 u58 58) u61 61)⟩,⟨(R u71 Z732 71),Z1800,Z2547,Z3385⟩,⟨(R u93 Z1045 93),(R u7 Z1978 7),Z2753,Z3689⟩,⟨(R u26 Z1280 26),Z2227,Z2843,Z3874⟩⟩,⟨⟨⟨Z576,Z4123,Z576,Z576⟩,Z1628,(R u112 Z2410 112),(R (R Z3259 u123 123) u125 125)⟩,⟨(R u1 Z804 1),Z1849,Z2594,Z3495⟩,⟨(R u70 Z1097 70),(R (R Z2035 u8 8) u48 48),Z2771,Z3743⟩,⟨Z1393,Z2258,(R (R Z2880 u52 52) u64 64),Z4022⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u33 33),Z4028,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u33 33)⟩,Z1420,Z2263,Z2887⟩,⟨⟨Z587,Z4129,Z587,Z587⟩,Z1637,(R u112 Z2415 112),Z3291⟩,⟨Z858,(R (R Z1874 u5 5) u33 33),(R (R Z2619 u52 52) u59 59),Z3510⟩,⟨Z1105,Z2049,Z2781,Z3757⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4047,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u26 Z1492 26),Z2317,Z2907⟩,⟨⟨(R u6 Z653 6),Z4157,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u97 Z1721 97),(R u112 Z2467 112),(R u112 Z3309 112)⟩,⟨(R (R (R Z948 u67 67) u81 81) u91 91),(R u6 Z1915 6),Z2682,Z3602⟩,⟨(R u71 Z1152 71),(R Z2138 u58 58),Z2802,Z3806⟩⟩,⟨⟨⟨(R u26 Z433 26),Z4093,(R u26 Z433 26),(R u26 Z433 26)⟩,Z1534,(R u112 Z2356 112),(R (R Z3099 u122 122) u123 123)⟩,⟨(R u7 Z704 7),(R u97 Z1774 97),(R u112 Z2484 112),Z3351⟩,⟨Z992,(R u70 Z1951 70),Z2698,Z3645⟩,⟨Z1193,(R Z2194 u59 59),Z2823,Z3854⟩⟩,⟨⟨⟨Z527,Z4111,Z527,Z527⟩,(R Z1609 u64 64),Z2380,(R (R Z3209 u122 122) u125 125)⟩,⟨(R u112 Z769 112),(R Z1820 u52 52),(R (R Z2563 u52 52) u58 58),Z3415⟩,⟨(R u6 Z1069 6),(R u71 Z1997 71),Z2758,Z3710⟩,⟨(R (R u26 (R Z1292 u25 25) 26) u58 58),Z2238,Z2849,Z3879⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R (R Z4033 u27 27) u91 91),(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R (R Z1424 u90 90) u91 91),(R u112 Z2267 112),Z2891⟩,⟨⟨(R u93 Z616 93),Z4134,(R u93 Z616 93),(R u93 Z616 93)⟩,(R u97 (R u65 Z1673 65) 97),Z2420,(R u112 Z3296 112)⟩,⟨Z884,Z1881,(R (R Z2641 u113 113) u123 123),Z3519⟩,⟨(R u7 Z1120 7),(R u57 Z2067 57),Z2785,Z3778⟩⟩,⟨⟨⟨(R u71 Z311 71),(R (R Z4067 u27 27) u91 91),(R u71 Z311 71),(R u71 Z311 71)⟩,Z1497,(R (R Z2328 u105 105) u125 125),Z2911⟩,⟨⟨(R u70 Z670 70),Z4161,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u97 Z1727 97),(R u112 Z2471 112),Z3318⟩,⟨Z953,(R u6 Z1923 6),Z2686,Z3610⟩,⟨Z1158,(R Z2143 u58 58),Z2807,Z3823⟩⟩,⟨⟨⟨(R Z443 u2 2),Z4098,(R Z443 u2 2),(R Z443 u2 2)⟩,(R (R Z1557 u27 27) u29 29),Z2360,(R Z3103 u123 123)⟩,⟨(R u71 Z720 71),Z1780,(R u57 Z2490 57),Z3373⟩,⟨Z1001,(R u7 Z1967 7),(R Z2722 u61 61),Z3656⟩,⟨Z1200,(R (R Z2219 u105 105) u123 123),Z2835,Z3861⟩⟩,⟨⟨⟨Z553,Z4116,Z553,Z553⟩,Z1615,Z2395,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨Z777,Z1829,Z2583,Z3441⟩,⟨(R u6 Z1076 6),(R u71 Z2003 71),Z2762,Z3716⟩,⟨(R u26 Z1386 26),Z2251,Z2855,Z3883⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z4038,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u93 (R u89 Z1459 89) 93),Z2278,Z2897⟩,⟨⟨(R u6 Z638 6),Z4149,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1704,Z2425,(R u112 Z3300 112)⟩,⟨Z898,(R u97 Z1889 97),Z2674,Z3550⟩,⟨(R u7 Z1129 7),(R u57 Z2080 57),Z2791,Z3784⟩⟩,⟨⟨⟨(R u1 Z370 1),(R (R Z4072 u27 27) u91 91),(R u1 Z370 1),(R u1 Z370 1)⟩,(R u93 Z1509 93),Z2336,(R (R (R (R Z3073 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u70 Z679 70),Z4165,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1745 u66 66),(R u112 Z2475 112),Z3323⟩,⟨(R Z976 u52 52),(R u70 Z1938 70),Z2690,Z3619⟩,⟨Z1178,(R (R Z2166 u105 105) u122 122),Z2813,Z3828⟩⟩,⟨⟨⟨(R (R (R Z472 u66 66) u73 73) u90 90),Z4102,(R (R (R Z472 u66 66) u73 73) u90 90),(R (R (R Z472 u66 66) u73 73) u90 90)⟩,Z1569,Z2365,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨(R u71 Z727 71),Z1789,(R u57 Z2503 57),Z3380⟩,⟨(R (R Z1025 u5 5) u29 29),(R u7 Z1974 7),(R (R Z2748 u113 113) u125 125),Z3665⟩,⟨(R Z1210 u72 72),Z2223,Z2839,Z3866⟩⟩,⟨⟨⟨Z570,Z4120,Z570,Z570⟩,Z1624,Z2401,(R (R Z3237 u59 59) u61 61)⟩,⟨(R Z786 u72 72),Z1846,(R Z2590 u113 113),Z3470⟩,⟨(R u70 Z1091 70),Z2017,Z2767,Z3722⟩,⟨(R u26 Z1390 26),(R u112 Z2255 112),Z2859,Z4019⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4043,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u93 Z1468 93),(R Z2301 u61 61),Z2902⟩,⟨⟨(R u6 Z647 6),Z4153,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1715 u2 2) u33 33),(R u112 Z2463 112),Z3305⟩,⟨(R (R Z919 u3 3) u27 27),(R Z1902 u69 69),Z2678,Z3566⟩,⟨(R u71 Z1144 71),Z2126,Z2796,Z3792⟩⟩,⟨⟨⟨Z421,(R (R Z4076 u27 27) u91 91),Z421,Z421⟩,(R u93 Z1517 93),Z2348,(R (R (R Z3078 u52 52) u58 58) u64 64)⟩,⟨(R u7 Z695 7),Z1754,(R u112 Z2480 112),Z3335⟩,⟨Z982,(R u70 Z1946 70),Z2694,Z3635⟩,⟨(R Z1187 u8 8),Z2170,Z2818,Z3835⟩⟩,⟨⟨⟨Z507,Z4107,Z507,Z507⟩,(R Z1585 u91 91),(R u112 Z2369 112),Z3204⟩,⟨Z735,Z1804,Z2548,Z3386⟩,⟨(R (R Z1053 u69 69) u81 81),(R u71 Z1988 71),Z2754,Z3690⟩,⟨(R u26 Z1281 26),Z2231,Z2844,Z3875⟩⟩,⟨⟨⟨Z577,Z4125,Z577,Z577⟩,Z1629,(R u112 Z2411 112),(R (R Z3260 u123 123) u125 125)⟩,⟨Z845,Z1850,Z2606,Z3501⟩,⟨(R u70 Z1099 70),(R u112 Z2042 112),Z2776,Z3746⟩,⟨Z1394,Z2259,(R (R Z2881 u52 52) u64 64),Z4023⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z141,Z4029,Z141,Z141⟩,Z1421,Z2264,Z2888⟩,⟨⟨(R (R Z601 u5 5) u29 29),Z4130,(R (R Z601 u5 5) u29 29),(R (R Z601 u5 5) u29 29)⟩,Z1638,(R u112 Z2416 112),(R u112 Z3293 112)⟩,⟨(R u26 Z860 26),(R (R Z1875 u5 5) u33 33),(R Z2620 u59 59),Z3512⟩,⟨Z1110,(R u112 Z2051 112),Z2782,Z3763⟩⟩,⟨⟨⟨(R u7 Z296 7),(R (R Z4064 u27 27) u91 91),(R u7 Z296 7),(R u7 Z296 7)⟩,(R u26 Z1493 26),(R (R Z2323 u105 105) u125 125),Z2908⟩,⟨⟨(R u70 Z661 70),Z4158,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u97 Z1722 97),(R u112 Z2468 112),(R u112 Z3310 112)⟩,⟨(R (R (R Z950 u67 67) u81 81) u91 91),(R u6 Z1918 6),Z2683,Z3603⟩,⟨(R u71 Z1153 71),(R Z2140 u58 58),Z2804,Z3811⟩⟩,⟨⟨⟨Z434,Z4095,Z434,Z434⟩,Z1543,(R u112 Z2357 112),(R (R Z3100 u122 122) u123 123)⟩,⟨(R u7 Z706 7),(R u97 Z1775 97),(R u112 Z2485 112),Z3352⟩,⟨Z998,Z1952,Z2699,Z3651⟩,⟨Z1194,(R Z2195 u59 59),Z2824,Z3858⟩⟩,⟨⟨⟨Z538,Z4112,Z538,Z538⟩,(R Z1610 u64 64),Z2382,(R Z3210 u122 122)⟩,⟨Z771,(R Z1823 u52 52),(R (R Z2565 u52 52) u58 58),Z3425⟩,⟨(R u6 Z1071 6),(R u71 Z1999 71),Z2759,Z3712⟩,⟨(R (R u26 (R Z1293 u25 25) 26) u58 58),Z2239,Z2850,Z3880⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z4035,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,(R (R Z1425 u90 90) u91 91),(R u112 Z2268 112),Z2892⟩,⟨⟨(R u93 Z622 93),Z4136,(R u93 Z622 93),(R u93 Z622 93)⟩,(R u97 (R u65 Z1679 65) 97),Z2421,Z3297⟩,⟨(R (R (R Z892 u66 66) u81 81) u90 90),(R u97 Z1883 97),(R (R Z2642 u113 113) u123 123),Z3521⟩,⟨(R u7 Z1122 7),(R u57 Z2070 57),Z2786,Z3780⟩⟩,⟨⟨⟨(R u71 Z312 71),(R (R Z4068 u27 27) u91 91),(R u71 Z312 71),(R u71 Z312 71)⟩,(R u26 Z1499 26),Z2329,(R u57 Z2926 57)⟩,⟨⟨(R u70 Z674 70),Z4162,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1731,(R u112 Z2472 112),Z3319⟩,⟨Z956,(R u6 Z1924 6),Z2687,Z3613⟩,⟨Z1163,Z2161,Z2808,Z3824⟩⟩,⟨⟨⟨Z460,Z4099,Z460,Z460⟩,(R u93 Z1562 93),Z2361,(R Z3104 u122 122)⟩,⟨(R u71 Z721 71),(R u97 Z1783 97),(R u57 Z2493 57),Z3375⟩,⟨Z1002,(R u7 Z1968 7),(R Z2724 u61 61),Z3658⟩,⟨Z1202,(R (R Z2220 u105 105) u123 123),Z2836,Z3862⟩⟩,⟨⟨⟨Z556,Z4117,Z556,Z556⟩,Z1619,Z2396,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨(R u112 Z778 112),Z1831,Z2586,Z3443⟩,⟨(R u6 Z1077 6),(R u71 Z2004 71),Z2764,Z3718⟩,⟨(R u26 Z1387 26),Z2252,Z2856,Z3884⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z4039,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u93 (R u89 Z1460 89) 93),Z2287,Z2898⟩,⟨⟨(R u6 Z641 6),Z4150,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1705,Z2427,(R u112 Z3302 112)⟩,⟨Z902,(R u97 Z1890 97),Z2675,Z3551⟩,⟨(R u7 Z1130 7),(R u57 Z2083 57),Z2792,Z3786⟩⟩,⟨⟨⟨(R u1 Z373 1),(R (R Z4073 u27 27) u91 91),(R u1 Z373 1),(R u1 Z373 1)⟩,(R u93 Z1510 93),Z2337,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z682,Z4166,Z682,Z682⟩,Z1746,(R u112 Z2476 112),Z3328⟩,⟨(R Z977 u52 52),(R u70 Z1940 70),Z2691,Z3620⟩,⟨Z1181,(R (R Z2167 u105 105) u122 122),Z2814,Z3829⟩⟩,⟨⟨⟨Z474,Z4103,Z474,Z474⟩,Z1570,(R u112 Z2366 112),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨(R u71 Z729 71),(R Z1797 u67 67),(R u57 Z2506 57),Z3382⟩,⟨(R u93 Z1032 93),(R u7 Z1976 7),(R (R Z2751 u113 113) u125 125),Z3668⟩,⟨(R Z1212 u72 72),Z2225,Z2840,Z3868⟩⟩,⟨⟨⟨Z574,Z4121,Z574,Z574⟩,Z1625,(R Z2404 u48 48),Z3257⟩,⟨(R u1 Z795 1),Z1847,(R (R Z2591 u113 113) u122 122),Z3472⟩,⟨(R u70 Z1093 70),Z2023,Z2768,Z3733⟩,⟨(R u26 Z1391 26),(R u112 Z2256 112),Z2863,Z4020⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z4044,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u93 (R u89 Z1471 89) 93),(R Z2302 u61 61),Z2903⟩,⟨⟨(R u6 Z648 6),Z4154,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R Z1716 u2 2) u33 33),(R u112 Z2464 112),(R u112 Z3306 112)⟩,⟨(R (R Z924 u3 3) u27 27),Z1905,Z2679,Z3568⟩,⟨(R u71 Z1146 71),Z2128,Z2797,Z3801⟩⟩,⟨⟨⟨(R u26 Z424 26),Z4090,(R u26 Z424 26),(R u26 Z424 26)⟩,Z1522,(R Z2351 u48 48),Z3095⟩,⟨(R u7 Z700 7),Z1763,(R u112 Z2481 112),Z3337⟩,⟨Z985,(R u70 Z1947 70),Z2695,Z3641⟩,⟨(R Z1189 u8 8),Z2181,Z2819,Z3837⟩⟩,⟨⟨⟨(R (R (R Z521 u67 67) u73 73) u91 91),Z4108,(R (R (R Z521 u67 67) u73 73) u91 91),(R (R (R Z521 u67 67) u73 73) u91 91)⟩,Z1587,(R u112 Z2371 112),(R (R Z3205 u122 122) u125 125)⟩,⟨Z745,Z1806,Z2551,Z3388⟩,⟨Z1057,(R u71 Z1991 71),Z2755,Z3696⟩,⟨(R u26 Z1283 26),Z2232,Z2845,Z3876⟩⟩,⟨⟨⟨Z578,Z4126,Z578,Z578⟩,Z1634,(R u112 Z2412 112),(R Z3261 u125 125)⟩,⟨(R u26 Z847 26),Z1851,(R (R Z2615 u52 52) u59 59),Z3505⟩,⟨(R u70 Z1100 70),Z2043,Z2777,Z3749⟩,⟨Z1395,(R u112 Z2260 112),(R (R Z2884 u52 52) u64 64),Z4025⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z161,Z4030,Z161,Z161⟩,(R (R Z1422 u90 90) u91 91),Z2265,Z2889⟩,⟨⟨(R u93 Z609 93),Z4131,(R u93 Z609 93),(R u93 Z609 93)⟩,Z1639,(R u112 Z2418 112),Z3294⟩,⟨(R u26 Z863 26),(R u97 Z1879 97),Z2626,Z3515⟩,⟨(R u7 Z1116 7),(R u112 Z2054 112),Z2783,Z3775⟩⟩,⟨⟨⟨(R u7 Z297 7),(R (R Z4065 u27 27) u91 91),(R u7 Z297 7),(R u7 Z297 7)⟩,(R u26 Z1494 26),(R (R Z2325 u105 105) u125 125),Z2909⟩,⟨⟨(R u70 Z664 70),Z4159,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u97 Z1724 97),(R u112 Z2469 112),Z3312⟩,⟨Z951,(R u6 Z1920 6),Z2684,Z3606⟩,⟨(R u71 Z1155 71),(R Z2141 u58 58),Z2805,Z3816⟩⟩,⟨⟨⟨(R u26 Z437 26),Z4096,(R u26 Z437 26),(R u26 Z437 26)⟩,Z1544,(R u112 Z2358 112),(R (R Z3101 u122 122) u123 123)⟩,⟨(R u71 Z714 71),Z1777,(R u112 Z2486 112),Z3353⟩,⟨Z999,Z1958,Z2700,Z3653⟩,⟨Z1196,Z2214,Z2829,Z3859⟩⟩,⟨⟨⟨Z550,Z4113,Z550,Z550⟩,(R Z1612 u64 64),Z2393,Z3211⟩,⟨(R u112 Z772 112),(R Z1824 u52 52),(R (R Z2567 u52 52) u58 58),Z3437⟩,⟨(R u6 Z1073 6),(R u71 Z2000 71),Z2760,Z3713⟩,⟨(R (R u26 (R Z1294 u25 25) 26) u58 58),Z2243,Z2853,Z3881⟩⟩⟩,⟨⟨⟨⟨Z187,Z4036,Z187,Z187⟩,(R u93 (R u89 Z1455 89) 93),Z2269,Z2893⟩,⟨⟨(R (R Z628 u69 69) u73 73),Z4147,(R (R Z628 u69 69) u73 73),(R (R Z628 u69 69) u73 73)⟩,(R (R (R u97 Z1687 97) u105 105) u113 113),Z2422,(R u112 Z3298 112)⟩,⟨(R (R (R Z895 u66 66) u81 81) u90 90),(R u97 Z1884 97),(R (R Z2644 u113 113) u123 123),Z3545⟩,⟨(R u7 Z1124 7),(R u57 Z2074 57),Z2787,Z3782⟩⟩,⟨⟨⟨(R u71 Z313 71),(R (R Z4070 u27 27) u91 91),(R u71 Z313 71),(R u71 Z313 71)⟩,(R u26 Z1500 26),Z2334,(R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u70 Z676 70),Z4163,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1733,(R u112 Z2473 112),Z3320⟩,⟨(R Z973 u52 52),(R u6 Z1925 6),Z2688,Z3616⟩,⟨Z1170,(R (R Z2164 u105 105) u122 122),Z2811,Z3826⟩⟩,⟨⟨⟨(R (R (R Z468 u66 66) u73 73) u90 90),Z4100,(R (R (R Z468 u66 66) u73 73) u90 90),(R (R (R Z468 u66 66) u73 73) u90 90)⟩,(R u93 Z1563 93),Z2362,Z3158⟩,⟨(R u71 Z723 71),(R u97 Z1784 97),(R u57 Z2497 57),Z3376⟩,⟨Z1003,(R u7 Z1971 7),(R Z2726 u61 61),Z3661⟩,⟨Z1204,(R Z2221 u123 123),Z2837,Z3863⟩⟩,⟨⟨⟨Z559,Z4118,Z559,Z559⟩,Z1620,Z2398,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨(R u112 Z781 112),Z1837,(R (R Z2588 u113 113) u122 122),Z3446⟩,⟨(R u70 Z1086 70),Z2005,Z2765,Z3719⟩,⟨(R u26 Z1388 26),Z2253,Z2857,Z4015⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z4041,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u93 Z1462 93),(R Z2297 u61 61),Z2899⟩,⟨⟨(R u6 Z642 6),Z4151,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1707,Z2434,Z3303⟩,⟨Z905,Z1892,Z2676,Z3563⟩,⟨(R u71 Z1139 71),Z2117,Z2793,Z3787⟩⟩,⟨⟨⟨(R u1 Z379 1),(R (R Z4074 u27 27) u91 91),(R u1 Z379 1),(R u1 Z379 1)⟩,(R u93 Z1511 93),Z2339,(R (R (R Z3075 u58 58) u59 59) u64 64)⟩,⟨⟨Z686,Z4167,Z686,Z686⟩,Z1751,(R u112 Z2477 112),Z3331⟩,⟨Z979,(R u70 Z1941 70),Z2692,Z3632⟩,⟨(R Z1184 u8 8),(R (R Z2168 u105 105) u122 122),Z2815,Z3830⟩⟩,⟨⟨⟨Z478,Z4104,Z478,Z478⟩,(R u93 Z1575 93),(R u112 Z2367 112),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨(R u71 Z730 71),Z1799,Z2541,Z3384⟩,⟨(R u93 Z1039 93),(R u7 Z1977 7),(R (R Z2752 u113 113) u125 125),Z3670⟩,⟨(R Z1215 u72 72),Z2226,Z2841,Z3873⟩⟩,⟨⟨⟨Z575,Z4122,Z575,Z575⟩,Z1626,(R u112 Z2409 112),(R (R Z3258 u123 123) u125 125)⟩,⟨(R u1 Z802 1),Z1848,(R (R Z2592 u113 113) u122 122),Z3491⟩,⟨(R u70 Z1095 70),(R (R Z2033 u8 8) u48 48),Z2770,Z3735⟩,⟨Z1392,Z2257,Z2869,Z4021⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z4045,(R u70 Z278 70),(R u70 Z278 70)⟩,(R (R u93 Z1478 93) u125 125),Z2304,Z2904⟩,⟨⟨(R u6 Z650 6),Z4155,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1718 u2 2) u33 33),(R u112 Z2465 112),(R u112 Z3307 112)⟩,⟨Z931,(R u6 Z1912 6),Z2680,Z3569⟩,⟨(R u71 Z1148 71),Z2132,Z2800,Z3803⟩⟩,⟨⟨⟨Z425,Z4091,Z425,Z425⟩,Z1523,(R Z2353 u48 48),Z3096⟩,⟨(R u7 Z701 7),(R (R Z1768 u3 3) u33 33),(R u112 Z2482 112),Z3339⟩,⟨Z989,(R u70 Z1949 70),Z2696,Z3642⟩,⟨Z1190,(R Z2191 u59 59),Z2820,Z3839⟩⟩,⟨⟨⟨(R (R (R Z524 u67 67) u73 73) u91 91),Z4109,(R (R (R Z524 u67 67) u73 73) u91 91),(R (R (R Z524 u67 67) u73 73) u91 91)⟩,Z1589,Z2372,(R (R Z3206 u122 122) u125 125)⟩,⟨(R (R Z761 u8 8) u48 48),Z1810,Z2560,Z3390⟩,⟨(R u6 Z1060 6),(R u71 Z1993 71),Z2756,Z3707⟩,⟨(R u26 (R Z1290 u25 25) 26),Z2233,Z2846,Z3877⟩⟩,⟨⟨⟨Z579,Z4127,Z579,Z579⟩,Z1635,(R u112 Z2413 112),(R Z3262 u123 123)⟩,⟨(R u26 Z854 26),Z1852,(R (R Z2616 u52 52) u59 59),Z3506⟩,⟨(R u70 Z1102 70),(R u112 Z2045 112),Z2778,Z3752⟩,⟨Z1418,(R u112 Z2261 112),(R (R Z2885 u52 52) u64 64),Z4026⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2312686 ok2312686)
