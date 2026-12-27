import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2473042 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 9445818464107210014928) (lf 286725) (lf 286725)) (node (lf 29140078370853) (lf 105563317338136) (lf 29140078370853) (lf 29140078370853)) (lf 95509714816837451367415836) (lf 52232641372183)) (node (node (lf 385055) (lf 3277077) (lf 385055) (lf 385055)) (node (lf 58827831894059) (lf 138550948364346) (lf 58827831894059) (lf 58827831894059)) (lf 106115691323553) (lf 123710025195727)) (node (node (lf 47830836387863) (lf 3228003) (lf 47830836387863) (lf 47830836387863)) (node (lf 35737416622121) (lf 16107159664) (lf 35737416622121) (lf 35737416622121)) (lf 13893165251) (lf 66528037642341)) (node (node (lf 12684861589) (lf 12482723847) (lf 12684861589) (lf 12684861589)) (lf 35737953558569) (lf 5302214727) (lf 132507057873125))) (node (node (node (lf 73733) (lf 17249050861) (lf 73733) (lf 73733)) (node (lf 125906229502117) (lf 109962437656616) (lf 125906229502117) (lf 125906229502117)) (lf 139100905971869) (lf 423388398255423514)) (node (node (lf 270353) (lf 3227941) (lf 270353) (lf 270353)) (node (lf 1053944579064422562) (lf 123158724870216) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 1597507) (lf 17248821465)) (node (node (lf 252219172996694036) (lf 1106053) (lf 252219172996694036) (lf 252219172996694036)) (lf 106114751766697) (lf 128107668906181) (lf 15638012073)) (node (node (lf 12819112095) (lf 15704342535) (lf 12819112095) (lf 12819112095)) (lf 94298575369917379513745432) (lf 8781650092566125297862) (lf 9298240007368016167116))) (node (node (node (lf 1630343) (lf 141304157569216) (lf 1630343) (lf 1630343)) (node (lf 1384489) (lf 12080300084) (lf 1384489) (lf 1384489)) (lf 34638576148511) (lf 16980336845)) (node (node (lf 10134659219) (lf 3309881) (lf 10134659219) (lf 10134659219)) (node (lf 15906218155) (lf 14630469718) (lf 15906218155) (lf 15906218155)) (lf 46734412128323) (lf 57731139264581)) (node (node (lf 17044376608787) (lf 13422362629) (lf 17044376608787) (lf 17044376608787)) (lf 33538930286643) (lf 129206375243971) (lf 495455339819909162)) (node (node (lf 53330676293657) (lf 442385) (lf 53330676293657) (lf 53330676293657)) (lf 279256166205636634) (lf 123709085573321) (lf 16175194347))) (node (node (node (lf 9887797121271134814212) (lf 3227913) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 97318121824393) (lf 15301640246) (lf 97318121824393) (lf 97318121824393)) (lf 105015844126878) (lf 69825498701915)) (node (node (lf 86321931657363) (lf 3227975) (lf 86321931657363) (lf 86321931657363)) (node (lf 4228243495) (lf 128657893703776) (lf 4228243495) (lf 4228243495)) (lf 125907840344261) (lf 130307497435301)) (node (node (lf 981886983818403986) (lf 983045) (lf 981886983818403986) (lf 981886983818403986)) (lf 101167217803412) (lf 486432745389113412) (lf 68726792478821)) (node (node (lf 2617548835) (lf 15301640209) (lf 2617548835) (lf 2617548835)) (lf 33539064504365) (lf 5839151123) (lf 4169459615997977296944)))) (node (node (node (node (lf 9518817198302440767492) (lf 9445818464106941382832) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88253503491431971867082756) (lf 119856968712216) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 139101174472891) (lf 51682885550102)) (node (node (lf 1302673) (lf 3227927) (lf 1302673) (lf 1302673)) (node (lf 102816082665643) (lf 12885606464) (lf 102816082665643) (lf 102816082665643)) (lf 141300197728441) (lf 123160269275294)) (node (node (lf 47832447049751) (lf 3309933) (lf 47832447049751) (lf 47832447049751)) (lf 62125695672361) (lf 40136939708425) (lf 66527500738601)) (node (node (lf 2214846487) (lf 13422362631) (lf 2214846487) (lf 2214846487)) (lf 66524279136297) (lf 7449731143) (lf 139104127639781))) (node (node (node (lf 1122437) (lf 140754468831420) (lf 1122437) (lf 1122437)) (node (lf 8412526040113556504708) (lf 123156577386536) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 9298023808193998979228) (lf 423388398255423514)) (node (node (lf 1319057) (lf 3227943) (lf 1319057) (lf 1319057)) (node (lf 4094009387) (lf 13422755912) (lf 4094009387) (lf 4094009387)) (lf 6644342851) (lf 17248821409)) (node (node (lf 119307280507029) (lf 10200743941) (lf 119307280507029) (lf 119307280507029)) (lf 7084346957107568115856) (lf 8560262138234951729288) (lf 132506789159081)) (node (node (lf 14966579355) (lf 983047) (lf 14966579355) (lf 14966579355)) (lf 106115288604825) (lf 62127843434569) (lf 9298226494919463764140))) (node (node (node (lf 79791760533807327459983364) (lf 3187075) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26940786647049) (lf 128654940913716) (lf 26940786647049) (lf 26940786647049)) (lf 69823216672815) (lf 15101239453)) (node (node (lf 1220629) (lf 3309885) (lf 1220629) (lf 1220629)) (node (lf 12684992677) (lf 16107044950) (lf 12684992677) (lf 12684992677)) (lf 55530505183301) (lf 59930430971973)) (node (node (lf 10404224882845128286226) (lf 704517) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 33538930286629) (lf 129207314800843) (lf 130307900137643)) (node (node (lf 106113677910173) (lf 12885426193) (lf 106113677910173) (lf 106113677910173)) (lf 105016045559963) (lf 132505178579145) (lf 16175194287))) (node (node (node (lf 1286277) (lf 3260685) (lf 1286277) (lf 1286277)) (node (lf 128104984289445) (lf 16912449590) (lf 128104984289445) (lf 128104984289445)) (lf 35738356162593) (lf 53332690001951)) (node (node (lf 117108525670547) (lf 3244363) (lf 117108525670547) (lf 117108525670547)) (node (lf 11879702699) (lf 15033417824) (lf 11879702699) (lf 11879702699)) (lf 8412634141899923931268) (lf 127558718357668)) (node (node (lf 4093878299) (lf 1032197) (lf 4093878299) (lf 4093878299)) (lf 34638307680279) (lf 15906480331) (lf 68726792478765)) (node (node (lf 2886000675) (lf 16107044881) (lf 2886000675) (lf 2886000675)) (lf 68723570860061) (lf 46734814781461) (lf 132507192107185)))) (node (node (node (node (lf 1204359) (lf 679987) (lf 1204359) (lf 1204359)) (node (lf 99517145063587) (lf 131951596797976) (lf 99517145063587) (lf 99517145063587)) (lf 139100906021037) (lf 123709622395033)) (node (node (lf 1433735) (lf 3244315) (lf 1433735) (lf 1433735)) (node (lf 129205167038635) (lf 128655746220096) (lf 129205167038635) (lf 129205167038635)) (lf 141300197695665) (lf 6510329936)) (node (node (lf 83573018345606) (lf 3285391) (lf 83573018345606) (lf 83573018345606)) (lf 91882494582086001678942224) (lf 468418346611163144) (lf 62129453998121)) (node (node (lf 4228112411) (lf 704519) (lf 4228112411) (lf 4228112411)) (lf 66524816023605) (lf 14027448519) (lf 139104127639725))) (node (node (node (lf 1105927) (lf 8523595838) (lf 1105927) (lf 1105927)) (node (lf 30239724216359) (lf 11275272232) (lf 30239724216359) (lf 30239724216359)) (lf 35738356244511) (lf 122060489179290)) (node (node (lf 1543675923) (lf 3195179) (lf 1543675923) (lf 1543675923)) (node (lf 7315267629) (lf 119860995244116) (lf 7315267629) (lf 7315267629)) (lf 6644392003) (lf 7181475939)) (node (node (lf 119309428007061) (lf 12080021509) (lf 119309428007061) (lf 119309428007061)) (lf 3557187619) (lf 58829979623499) (lf 61030211084363)) (node (node (lf 8191210140627843104918) (lf 1032199) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105565532782744) (lf 62128917192781) (lf 62129856929871))) (node (node (node (lf 7379382255801213173892) (lf 3252619) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3837174995301750325284) (lf 12080627764) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 96114251527134608856825886) (lf 16980287645)) (node (node (lf 46732801122323) (lf 3309887) (lf 46732801122323) (lf 46732801122323)) (node (lf 1433647) (lf 123159932829786) (lf 1433647) (lf 1433647)) (lf 97926681079912863791333380) (lf 486445941139456068)) (node (node (lf 102814874558611) (lf 15033171973) (lf 102814874558611) (lf 102814874558611)) (lf 270246767524986900) (lf 1053962173398221003) (lf 1071986469458493610)) (node (node (lf 106113677893785) (lf 14227767313) (lf 106113677893785) (lf 106113677893785)) (lf 855787295844155546) (lf 8855446076609906966672) (lf 1974385))) (node (node (node (lf 1679517) (lf 3211535) (lf 1679517) (lf 1679517)) (node (lf 8560118009301034123428) (lf 116560715481146) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 292768064398032928) (lf 69825364451415)) (node (node (lf 117110136316053) (lf 3211601) (lf 117110136316053) (lf 117110136316053)) (node (lf 11745452199) (lf 138553766936676) (lf 11745452199) (lf 11745452199)) (lf 47833655337027) (lf 1908903)) (node (node (lf 270233571774644244) (lf 1187975) (lf 270233571774644244) (lf 270233571774644244)) (lf 252231819058266134) (lf 1679557) (lf 68727060930637)) (node (node (lf 11208532131) (lf 16912449553) (lf 11208532131) (lf 11208532131)) (lf 68723839311917) (lf 46734747664404) (lf 132507191877809)))) (node (node (node (node (lf 1597587) (lf 8389492796) (lf 1597587) (lf 1597587)) (node (lf 125906229436579) (lf 98967321215016) (lf 125906229436579) (lf 125906229436579)) (lf 139101174472885) (lf 123159866572952)) (node (node (lf 1695919) (lf 3244321) (lf 1695919) (lf 1695919)) (node (lf 129205167022243) (lf 12885934144) (lf 129205167022243) (lf 129205167022243)) (lf 9445602264933595545760) (lf 6510215200)) (node (node (lf 18143619768341) (lf 3187075) (lf 18143619768341) (lf 18143619768341)) (lf 132503030849709) (lf 119311039013063) (lf 15638241481)) (node (node (lf 6375858207) (lf 15033171975) (lf 6375858207) (lf 6375858207)) (lf 35737953443865) (lf 16040714443) (lf 139104396091597))) (node (node (node (lf 581639) (lf 141304224686273) (lf 581639) (lf 581639)) (node (lf 11342766243) (lf 102266661453876) (lf 11342766243) (lf 11342766243)) (lf 69823350956087) (lf 15101288605)) (node (node (lf 1812127763) (lf 3178801) (lf 1812127763) (lf 1812127763)) (node (lf 3984766962290204688420) (lf 131955623329876) (lf 3984766962290204688420) (lf 3984766962290204688420)) (lf 111063963566275) (lf 7181459491)) (node (node (lf 7969822186296669536392) (lf 12482723845) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 3691405331) (lf 12175328513094859710530) (lf 61030076801099)) (node (node (lf 53330676293663) (lf 11274616849) (lf 53330676293663) (lf 53330676293663)) (lf 33539064487963) (lf 101553901350691461298487312) (lf 69826438324303))) (node (node (node (lf 630801) (lf 3326211) (lf 630801) (lf 630801)) (node (lf 97318121824421) (lf 14227767350) (lf 97318121824421) (lf 97318121824421)) (lf 105565935583406) (lf 1135030265628426396)) (node (node (lf 46732801187861) (lf 3227973) (lf 46732801187861) (lf 46732801187861)) (node (lf 7449485359) (lf 14630715482) (lf 7449485359) (lf 7449485359)) (lf 125907571876035) (lf 486445941139210276)) (node (node (lf 120409073901723) (lf 15704342533) (lf 120409073901723) (lf 120409073901723)) (lf 101716973625493) (lf 7315497035) (lf 62129722712165)) (node (node (lf 8264866511433774596240) (lf 14630469649) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 35738222026805) (lf 5704933443) (lf 62129856913457))) (node (node (node (lf 385041) (lf 3326223) (lf 385041) (lf 385041)) (node (lf 8560118009301034107016) (lf 125356808634426) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 106115691421857) (lf 69825364418639)) (node (node (lf 1237015) (lf 3277151) (lf 1237015) (lf 1237015)) (node (lf 16040452263) (lf 138554169589866) (lf 16040452263) (lf 16040452263)) (lf 12027664488512367419398) (lf 16040648871)) (node (node (lf 1286299) (lf 12080021511) (lf 1286299) (lf 1286299)) (lf 35737953558581) (lf 5436465227) (lf 110016382146554406048989228)) (node (node (lf 1351717) (lf 92369177608216) (lf 1351717) (lf 1351717)) (lf 95507501207548606221221916) (lf 14295802005) (lf 141303419314385))))) (node (node (node (node (node (lf 286739) (lf 9445818464107210014896) (lf 286739) (lf 286739)) (node (lf 55528357437477) (lf 109961363914776) (lf 55528357437477) (lf 55528357437477)) (lf 106115557187765) (lf 51682885648454)) (node (node (lf 647199) (lf 3326229) (lf 647199) (lf 647199)) (node (lf 58827831861283) (lf 12483280954) (lf 58827831861283) (lf 58827831861283)) (lf 141300197744817) (lf 123710025195679)) (node (node (lf 47832447000599) (lf 3309923) (lf 47832447000599) (lf 47832447000599)) (node (lf 62125695688745) (lf 16912449656) (lf 62125695688745) (lf 62125695688745)) (lf 927851487757353094) (lf 62129454227529)) (node (node (lf 1286293) (lf 12483354682) (lf 1286293) (lf 1286293)) (lf 35737953558553) (lf 6375989323) (lf 139104396091627))) (node (node (node (lf 172037) (lf 141304224653501) (lf 172037) (lf 172037)) (node (lf 6641602578041397330052) (lf 116559507521576) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 7084401006900703232156) (lf 51683154083866)) (node (node (lf 401425) (lf 3309861) (lf 401425) (lf 401425)) (node (lf 1417261) (lf 125357748158536) (lf 1417261) (lf 1417261)) (lf 4765294659) (lf 15101272225)) (node (node (lf 252215324504653832) (lf 1187845) (lf 252215324504653832) (lf 252215324504653832)) (lf 132503030833321) (lf 8560262142083443769540) (lf 132506789388489)) (node (node (lf 14966595743) (lf 15704580202) (lf 14966595743) (lf 14966595743)) (lf 106115288703145) (lf 1712209) (lf 9298240007368016167084))) (node (node (node (lf 1122313) (lf 141304157438144) (lf 1122313) (lf 1122313)) (node (lf 26940786663461) (lf 119858847760436) (lf 26940786663461) (lf 26940786663461)) (lf 69823216705591) (lf 16980336797)) (node (node (lf 10403094675) (lf 3178813) (lf 10403094675) (lf 10403094675)) (node (lf 11879686309) (lf 15033172054) (lf 11879686309) (lf 11879686309)) (lf 55530505150531) (lf 59930162520133)) (node (node (lf 50031738724379) (lf 13422862408) (lf 50031738724379) (lf 50031738724379)) (lf 33538661834789) (lf 129207314784459) (lf 486447590205374506)) (node (node (lf 87045020344130017658339344) (lf 1187894) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 270248416591036442) (lf 132505178595529) (lf 132507192090831))) (node (node (node (lf 1286289) (lf 3178765) (lf 1286289) (lf 1286289)) (node (lf 128104984289447) (lf 15704342582) (lf 128104984289447) (lf 128104984289447)) (lf 1581121) (lf 53332690034719)) (node (node (lf 99516071190675) (lf 3342663) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449468967) (lf 131956428636256) (lf 7449468967) (lf 7449468967)) (lf 125908377215173) (lf 129757943210180)) (node (node (lf 1286173) (lf 1089656) (lf 1286173) (lf 1286173)) (lf 103366241058964) (lf 14027432139) (lf 59930565189709)) (node (node (lf 2885984291) (lf 15302008932) (lf 2885984291) (lf 2885984291)) (lf 33539064504349) (lf 6107586627) (lf 508967238280806448)))) (node (node (node (node (lf 1204357) (lf 9445818463007429755056) (lf 1204357) (lf 1204357)) (node (lf 88255274378863047984037892) (lf 123155503644696) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 103916399665325) (lf 123709622493385)) (node (node (lf 1433745) (lf 3277079) (lf 1433745) (lf 1433745)) (node (lf 129204361732267) (lf 119859653066816) (lf 129204361732267) (lf 129204361732267)) (lf 106115557105825) (lf 122610177917086)) (node (node (lf 84022336846697872777953286) (lf 3342701) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 62126769446957) (lf 44535120437257) (lf 57731139051561)) (node (node (lf 4228128799) (lf 13422878792) (lf 4228128799) (lf 4228128799)) (lf 66524279136281) (lf 7449862223) (lf 130307900350669))) (node (node (node (lf 1220741) (lf 69826438225983) (lf 1220741) (lf 1220741)) (node (lf 8412526040113757855876) (lf 125355600674856) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 1564735) (lf 14967070923)) (node (node (lf 1450129) (lf 3309863) (lf 1450129) (lf 1450129)) (node (lf 7315234859) (lf 138551887888456) (lf 7315234859) (lf 7315234859)) (lf 5033746499) (lf 141302345441441)) (node (node (lf 119307817394327) (lf 10201636888) (lf 119307817394327) (lf 119307817394327)) (lf 8855234388183685070992) (lf 8560262142083443769480) (lf 1080992018976014504)) (node (node (lf 12819095703) (lf 1106040) (lf 12819095703) (lf 12819095703)) (lf 105565532881064) (lf 62128917192783) (lf 9298240007367613317292))) (node (node (node (lf 79791760605864921497911300) (lf 3195139) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57727649128485) (lf 131953475846196) (lf 57727649128485) (lf 57727649128485)) (lf 69823216672799) (lf 16980385997)) (node (node (lf 29138736029715) (lf 3162431) (lf 29138736029715) (lf 29138736029715)) (node (lf 15906218149) (lf 983126) (lf 15906218149) (lf 15906218149)) (lf 55531042054213) (lf 59930430971941)) (node (node (lf 10404368998033204142098) (lf 1089622) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 33538930286613) (lf 129207314768067) (lf 131407411765419)) (node (node (lf 106113677910169) (lf 12886089792) (lf 106113677910169) (lf 106113677910169)) (lf 105015911211163) (lf 132506252353741) (lf 16040943823))) (node (node (node (lf 1417349) (lf 3293453) (lf 1417349) (lf 1417349)) (node (lf 101716168319113) (lf 1032246) (lf 101716168319113) (lf 101716168319113)) (lf 35738222010401) (lf 69825498701903)) (node (node (lf 117110136283283) (lf 3293515) (lf 117110136283283) (lf 117110136283283)) (node (lf 11879702695) (lf 128658162139236) (lf 11879702695) (lf 11879702695)) (lf 8412670172895966150788) (lf 129757741613220)) (node (node (lf 2214830101) (lf 1089662) (lf 2214830101) (lf 2214830101)) (lf 34638307581975) (lf 14027432133) (lf 68727060930661)) (node (node (lf 6644097059) (lf 16107315312) (lf 6644097059) (lf 6644097059)) (lf 35738221977645) (lf 5704925252) (lf 141303419363561)))) (node (node (node (node (lf 1335431) (lf 6577340466) (lf 1335431) (lf 1335431)) (node (lf 125905424130211) (lf 10201530392) (lf 125905424130211) (lf 125905424130211)) (lf 139100906021021) (lf 123159866671304)) (node (node (lf 1695879) (lf 3277083) (lf 1695879) (lf 1695879)) (node (lf 102816082649251) (lf 131954281152576) (lf 102816082649251) (lf 102816082649251)) (lf 141300197630113) (lf 6510329888)) (node (node (lf 86871620378758) (lf 3309935) (lf 86871620378758) (lf 86871620378758)) (lf 91882494649641645491191824) (lf 468418346611146760) (lf 66527500509225)) (node (node (lf 6375596059) (lf 1106006) (lf 6375596059) (lf 6375596059)) (lf 31339638497305) (lf 16040730831) (lf 139104396091621))) (node (node (node (lf 73735) (lf 69826371108926) (lf 73735) (lf 73735)) (node (lf 10846892702916925472774) (lf 138549740404776) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 69823350956091) (lf 15101288661)) (node (node (lf 1812111379) (lf 3244331) (lf 1812111379) (lf 1812111379)) (node (lf 4094009381) (lf 123159530176596) (lf 4094009381) (lf 4094009381)) (lf 13356277955) (lf 6778806339)) (node (node (lf 6789122479188201341064) (lf 12080685108) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3557187603) (lf 58829979639883) (lf 61030211084331)) (node (node (lf 1318945) (lf 1106046) (lf 1318945) (lf 1318945)) (lf 1531963) (lf 62128917192777) (lf 62129856929839))) (node (node (node (lf 7379454313395251101828) (lf 3260675) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 3837174991453258285064) (lf 12482723894) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 96114251522628260181950494) (lf 1008926177527169180)) (node (node (lf 29139004497941) (lf 3350935) (lf 29139004497941) (lf 29139004497941)) (node (lf 3288719403) (lf 125358956118106) (lf 3288719403) (lf 3288719403)) (lf 97926681115943859833552900) (lf 486445941139456036)) (node (node (lf 120407060603027) (lf 15033475168) (lf 120407060603027) (lf 120407060603027)) (lf 252230719546621972) (lf 1679437) (lf 129758144315562)) (node (node (lf 123705863938201) (lf 14228267092) (lf 123705863938201) (lf 123705863938201)) (lf 103366643761306) (lf 8855446076609772716176) (lf 62129856946281))) (node (node (node (lf 1679533) (lf 3244303) (lf 1679533) (lf 1679533)) (node (lf 8560081976655523119240) (lf 12482953274) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 292766964886405152) (lf 52232909938719)) (node (node (lf 117110136348821) (lf 3342673) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819226795) (lf 15301853284) (lf 12819226795) (lf 12819226795)) (lf 47834058006599) (lf 15637995687)) (node (node (lf 10805813403) (lf 10201653272) (lf 10805813403) (lf 10805813403)) (lf 279253966913847318) (lf 15906480325) (lf 68727060930605)) (node (node (lf 11476967587) (lf 16912621692) (lf 11476967587) (lf 11476967587)) (lf 68723839311901) (lf 5704810516) (lf 141303419347153)))) (node (node (node (node (lf 1597603) (lf 1024060) (lf 1597603) (lf 1597603)) (node (lf 99517413531813) (lf 11274731560) (lf 99517413531813) (lf 99517413531813)) (lf 139101174472877) (lf 1794139)) (node (node (lf 927837191354318982) (lf 3277089) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 837765199746654370) (lf 116561655005256) (lf 837765199746654370) (lf 837765199746654370)) (lf 9445602264933595480224) (lf 15101321433)) (node (node (lf 13745439023113) (lf 3219847) (lf 13745439023113) (lf 13745439023113)) (lf 106114751783081) (lf 114912455614601) (lf 15638241449)) (node (node (lf 3468267126628559306774) (lf 15033491552) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 66524816023593) (lf 14966972615) (lf 139104396091565))) (node (node (node (lf 1122439) (lf 141304224555201) (lf 1122439) (lf 1122439)) (node (lf 11745435815) (lf 105565196386356) (lf 11745435815) (lf 11745435815)) (lf 69823350956079) (lf 14698586317)) (node (node (lf 3422740499) (lf 3211569) (lf 3422740499) (lf 3422740499)) (node (lf 11879686315) (lf 14228062292) (lf 11879686315) (lf 11879686315)) (lf 1613893) (lf 13060772240729089523746)) (node (node (lf 7969822190145161576584) (lf 12483338298) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 3959840803) (lf 113813212455107) (lf 61030076801067)) (node (node (lf 35736342732825) (lf 11275477032) (lf 35736342732825) (lf 35736342732825)) (lf 34638576115755) (lf 114912858317001) (lf 69826438324271))) (node (node (node (lf 368669) (lf 3350935) (lf 368669) (lf 368669)) (node (lf 101716168335525) (lf 704566) (lf 101716168335525) (lf 101716168335525)) (lf 105565935583390) (lf 1826911)) (node (node (lf 83417800140907063963435012) (lf 3342661) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3154468903) (lf 138553095848026) (lf 3154468903) (lf 3154468903)) (lf 125907840311491) (lf 130307766132933)) (node (node (lf 120409073868947) (lf 15704563818) (lf 120409073868947) (lf 120409073868947)) (lf 103915996881045) (lf 5436448837) (lf 68727060930667)) (node (node (lf 8265006124671624773776) (lf 14630920282) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 35738222026797) (lf 5704933395) (lf 62129856716849))) (node (node (node (lf 647185) (lf 3178773) (lf 647185) (lf 647185)) (node (lf 1400875) (lf 128655343566906) (lf 1400875) (lf 1400875)) (lf 141300197744829) (lf 69825364418591)) (node (node (lf 30238247673875) (lf 3318163) (lf 30238247673875) (lf 30238247673875)) (node (lf 16040583343) (lf 15704506474) (lf 16040583343) (lf 16040583343)) (lf 113812943986883) (lf 1630375)) (node (node (lf 10805813397) (lf 12080701492) (lf 10805813397) (lf 10805813397)) (lf 31339772813353) (lf 5436465223) (lf 110016824881924623630434348)) (node (node (lf 29139809902627) (lf 98966247473176) (lf 29139809902627) (lf 29139809902627)) (lf 95509714830349899919687724) (lf 118761551593620) (lf 141303419314353))))) (node (node (node (node (node (lf 548883) (lf 8892402629997261095088) (lf 548883) (lf 548883)) (node (lf 55528894308389) (lf 116558433779736) (lf 55528894308389) (lf 55528894308389)) (lf 106115557187757) (lf 51682885648406)) (node (node (lf 647215) (lf 3162391) (lf 647215) (lf 647215)) (node (lf 10994520702001000833058) (lf 109964048269376) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 141300197744801) (lf 123160269373646)) (node (node (lf 30238650327059) (lf 3342691) (lf 30238650327059) (lf 30238650327059)) (node (lf 62126769446959) (lf 1032312) (lf 62126769446959) (lf 62126769446959)) (lf 1646665) (lf 62129454227497)) (node (node (lf 1548445) (lf 12885426183) (lf 1548445) (lf 1548445)) (lf 66524816023607) (lf 7449731147) (lf 132507057873101))) (node (node (node (lf 303109) (lf 17249050813) (lf 303109) (lf 303109)) (node (lf 8412490009117514285188) (lf 11274993704) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 9298023808194401632412) (lf 51683154018330)) (node (node (lf 663569) (lf 3162407) (lf 663569) (lf 663569)) (node (lf 3288703019) (lf 128656283091016) (lf 3288703019) (lf 3288703019)) (lf 5033730115) (lf 17248821457)) (node (node (lf 252219172996694024) (lf 1089553) (lf 252219172996694024) (lf 252219172996694024)) (lf 132504104607917) (lf 7969930299079227113608) (lf 132506789388457)) (node (node (lf 10671579287) (lf 16107044871) (lf 10671579287) (lf 10671579287)) (lf 106115288703129) (lf 53331750412365) (lf 8855504637150434525356))) (node (node (node (lf 40134926082057) (lf 141303352131776) (lf 40134926082057) (lf 40134926082057)) (node (lf 26940786663433) (lf 123157382692916) (lf 26940786663433) (lf 26940786663433)) (lf 69823216705583) (lf 15101239501)) (node (node (lf 10403111059) (lf 3195197) (lf 10403111059) (lf 10403111059)) (node (lf 12685025453) (lf 15301640278) (lf 12685025453) (lf 12685025453)) (lf 55531042021443) (lf 59930162520101)) (node (node (lf 50031738740763) (lf 14227767301) (lf 50031738740763) (lf 50031738740763)) (lf 33538661834773) (lf 120410416439491) (lf 495454789460115498)) (node (node (lf 87046200935750735069642768) (lf 12482723857) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 279255615845777434) (lf 132506252353743) (lf 132507192090799))) (node (node (node (lf 1417361) (lf 3195149) (lf 1417361) (lf 1417361)) (node (lf 101716705222821) (lf 16107044918) (lf 101716705222821) (lf 101716705222821)) (lf 35738356260913) (lf 53332690001999)) (node (node (lf 117108257235091) (lf 3162443) (lf 117108257235091) (lf 117108257235091)) (node (lf 7449600047) (lf 15033368672) (lf 7449600047) (lf 7449600047)) (lf 125908377247941) (lf 129757943210148)) (node (node (lf 2214830107) (lf 16912449541) (lf 2214830107) (lf 2214830107)) (lf 846777897163456660) (lf 13758980293) (lf 59930565189677)) (node (node (lf 3422855203) (lf 15704342545) (lf 3422855203) (lf 3422855203)) (lf 68723570860085) (lf 6107586579) (lf 508967238012370992)))) (node (node (node (node (lf 1335429) (lf 811091) (lf 1335429) (lf 1335429)) (node (lf 88255274414894044026257412) (lf 125354526933016) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 103916399665309) (lf 123709622493337)) (node (node (lf 1695889) (lf 3162395) (lf 1695889) (lf 1695889)) (node (lf 102815948431523) (lf 123158187999296) (lf 102815948431523) (lf 102815948431523)) (lf 141300197728433) (lf 1843297)) (node (node (lf 84023517438318590189256710) (lf 3162479) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 62126769446953) (lf 468418346611163204) (lf 66528037642313)) (node (node (lf 6375612447) (lf 14227767303) (lf 6375612447) (lf 6375612447)) (lf 35737953542185) (lf 4058707078566841499718) (lf 130307900350637))) (node (node (node (lf 1351813) (lf 8523726942) (lf 1351813) (lf 1351813)) (node (lf 1368103) (lf 128654135607336) (lf 1368103) (lf 1368103)) (lf 35738356244535) (lf 14967070875)) (node (node (lf 1712273) (lf 3326247) (lf 1712273) (lf 1712273)) (node (lf 3288703013) (lf 13422805064) (lf 3288703013) (lf 3288703013)) (lf 6644359235) (lf 141302345375905)) (node (node (lf 101715094446217) (lf 11274616837) (lf 101715094446217) (lf 101715094446217)) (lf 3691421747) (lf 8560262142083443753096) (lf 1925227)) (node (node (lf 14966579351) (lf 16912449543) (lf 14966579351) (lf 14966579351)) (lf 105565532881048) (lf 53331750395977) (lf 1957999))) (node (node (node (lf 110512261243017) (lf 3219847) (lf 110512261243017) (lf 110512261243017)) (node (lf 31338833158153) (lf 12080578612) (lf 31338833158153) (lf 31338833158153)) (lf 96111964126363120197550110) (lf 16980385949)) (node (node (lf 46730922074131) (lf 3211583) (lf 46730922074131) (lf 46730922074131)) (node (lf 15906349229) (lf 16912449622) (lf 15906349229) (lf 15906349229)) (lf 55531042086981) (lf 57731139018789)) (node (node (lf 102815008792731) (lf 14630469637) (lf 102815008792731) (lf 102815008792731)) (lf 33538661720085) (lf 981897982156300482) (lf 130857723322570)) (node (node (lf 123705863954585) (lf 13422362641) (lf 123705863954585) (lf 123705863954585)) (lf 104466222637226) (lf 132506252353737) (lf 16040943791))) (node (node (node (lf 1679493) (lf 3326221) (lf 1679493) (lf 1679493)) (node (lf 128105521160357) (lf 105565599039546) (lf 128105521160357) (lf 128105521160357)) (lf 292768064666533936) (lf 69825498701855)) (node (node (lf 99516339658901) (lf 3342667) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819243183) (lf 131956697071716) (lf 12819243183) (lf 12819243183)) (lf 8412670172896167501956) (lf 1958121)) (node (node (lf 4093911069) (lf 1187847) (lf 4093911069) (lf 4093911069)) (lf 279253966913945638) (lf 1712333) (lf 62129722662989)) (node (node (lf 6644129827) (lf 983057) (lf 6644129827) (lf 6644129827)) (lf 35738221977629) (lf 5704925204) (lf 132507192074417)))) (node (node (node (node (lf 1597575) (lf 2072701) (lf 1597575) (lf 1597575)) (node (lf 99517413499043) (lf 138548666662936) (lf 99517413499043) (lf 99517413499043)) (lf 106115557138605) (lf 123159866671256)) (node (node (lf 1433759) (lf 3178785) (lf 1433759) (lf 1433759)) (node (lf 129204361715875) (lf 12885884992) (lf 129204361715875) (lf 129204361715875)) (lf 7121298999747529801888) (lf 53332622835744)) (node (node (lf 86871553228934) (lf 3342703) (lf 86871553228934) (lf 86871553228934)) (lf 91882494649641645356941328) (lf 114912455614661) (lf 13282160193960214593576)) (node (node (lf 4228112407) (lf 14630469639) (lf 4228112407) (lf 4228112407)) (lf 66524279119913) (lf 13893198023) (lf 132507057823949))) (node (node (node (lf 188423) (lf 69826371108926) (lf 188423) (lf 188423)) (node (lf 10846928735012479320070) (lf 11275321384) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 35738356211759) (lf 15101288653)) (node (node (lf 3422724115) (lf 3309867) (lf 3422724115) (lf 3422724115)) (node (lf 7315234853) (lf 125358553464916) (lf 7315234853) (lf 7315234853)) (lf 13624713411) (lf 6778806307)) (node (node (lf 7969714099905612644488) (lf 442373) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3959873587) (lf 58829979607107) (lf 59930565173323)) (node (node (lf 35736342749209) (lf 10200743953) (lf 35736342749209) (lf 35736342749209)) (lf 34638710399019) (lf 101553310987325458780586000) (lf 69826572574799))) (node (node (node (lf 237585) (lf 3293443) (lf 237585) (lf 237585)) (node (lf 3837174995301750325256) (lf 12885426230) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 106115691405487) (lf 1135030266031079580)) (node (node (lf 46731190542357) (lf 3178821) (lf 46731190542357) (lf 46731190542357)) (node (lf 3288719399) (lf 128657491050586) (lf 3288719399) (lf 3288719399)) (lf 112713432342723) (lf 468429893160960036)) (node (node (lf 120409073885339) (lf 15301640197) (lf 120409073885339) (lf 120409073885339)) (lf 270245118056103956) (lf 5436448843) (lf 130857655943338)) (node (node (lf 123708011454621) (lf 704529) (lf 123708011454621) (lf 123708011454621)) (lf 104466155389082) (lf 5839167571) (lf 62129856946257))) (node (node (node (lf 918828892453732484) (lf 3260687) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560118005452542083208) (lf 119859250413626) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 106115691421881) (lf 69825364451407)) (node (node (lf 7822122132367603810436) (lf 3162463) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16040452267) (lf 131957099724906) (lf 16040452267) (lf 16040452267)) (lf 47834057990211) (lf 1958087)) (node (node (lf 10537361557) (lf 11274616839) (lf 10537361557) (lf 10537361557)) (lf 279253416822489110) (lf 1941709) (lf 68726792429645)) (node (node (lf 11476983971) (lf 1032209) (lf 11476983971) (lf 11476983971)) (lf 68723570810925) (lf 14564368581) (lf 141303419347121)))) (node (node (node (node (lf 873787397950718084) (lf 8389492796) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125905692598437) (lf 102265856147496) (lf 125905692598437) (lf 125905692598437)) (lf 139101174472861) (lf 52232909905947)) (node (node (lf 1187857) (lf 3178789) (lf 1187857) (lf 1187857)) (node (lf 1053937981860438178) (lf 13422477384) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 9445602264933327044768) (lf 17248821471)) (node (node (lf 18143619768329) (lf 1105925) (lf 18143619768329) (lf 18143619768329)) (lf 132503030849705) (lf 119311039013061) (lf 16175145161)) (node (node (lf 10805829787) (lf 15301640199) (lf 10805829787) (lf 10805829787)) (lf 66524816023577) (lf 16040714439) (lf 139104127590605))) (node (node (node (lf 1237127) (lf 141303419248833) (lf 1237127) (lf 1237127)) (node (lf 11745419427) (lf 109963242962996) (lf 11745419427) (lf 11745419427)) (lf 69823350956063) (lf 16980336853)) (node (node (lf 5570224147) (lf 3244337) (lf 5570224147) (lf 5570224147)) (node (lf 11611234469) (lf 138552693194836) (lf 11611234469) (lf 11611234469)) (lf 46734143692867) (lf 1876069)) (node (node (lf 7969822190145161560200) (lf 12885426181) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 3959840787) (lf 129206509478091) (lf 495455339820105802)) (node (node (lf 53328528777241) (lf 12080021521) (lf 53328528777241) (lf 53328528777241)) (lf 34638576115739) (lf 123709085573325) (lf 13503521126143666798638))) (node (node (node (lf 630813) (lf 3178761) (lf 630813) (lf 630813)) (node (lf 92919941079177) (lf 14630469686) (lf 92919941079177) (lf 92919941079177)) (lf 864796144299262110) (lf 53332690034775)) (node (node (lf 83418980732527781374738436) (lf 3162439) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4228243499) (lf 14630764634) (lf 4228243499) (lf 4228243499)) (lf 125908377182403) (lf 130307766132901)) (node (node (lf 837756402579759250) (lf 16107044869) (lf 837756402579759250) (lf 837756402579759250)) (lf 103366442524836) (lf 7315529805) (lf 62129722712141)) (node (node (lf 8265006124671490523280) (lf 15033171985) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 35738222026781) (lf 6107619411) (lf 508967238281003088))) (node (node (node (lf 385031) (lf 3195157) (lf 385031) (lf 385031)) (node (lf 58827026571307) (lf 131953878499386) (lf 58827026571307) (lf 58827026571307)) (lf 106115691389105) (lf 105784551419033653416149022)) (node (node (lf 47830433718291) (lf 3342687) (lf 47830433718291) (lf 47830433718291)) (node (lf 8781505959783715651750) (lf 16107110512) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 13490512067) (lf 130857454583974)) (node (node (lf 12684894365) (lf 442375) (lf 12684894365) (lf 12684894365)) (lf 31339772813337) (lf 6376005711) (lf 110016824868412175078228012)) (node (node (lf 55528088969251) (lf 10200989720) (lf 55528088969251) (lf 55528088969251)) (lf 95509714830349899919687708) (lf 52232641470487) (lf 132506789224625))))) (node (node (node (node (node (lf 548899) (lf 9445818464107209818288) (lf 548899) (lf 548899)) (node (lf 55528894341157) (lf 10201251864) (lf 55528894341157) (lf 55528894341157)) (lf 106115557187741) (lf 47834259308566)) (node (node (lf 9961593105864873607174) (lf 3211543) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 10994736874783114616866) (lf 116561118134336) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 106115557171377) (lf 123160269373598)) (node (node (lf 47832446984211) (lf 3178857) (lf 47832446984211) (lf 47832446984211)) (node (lf 35737416605737) (lf 16912466044) (lf 35737416605737) (lf 35737416605737)) (lf 44535120453701) (lf 66527500738633)) (node (node (lf 1302559) (lf 12886007872) (lf 1302559) (lf 1302559)) (lf 31339772715033) (lf 6375989319) (lf 132507057873069))) (node (node (node (lf 565253) (lf 16980484285) (lf 565253) (lf 565253)) (node (lf 8412526037914533249156) (lf 119858042454056) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 9298010295745849426076) (lf 50033282596890)) (node (node (lf 1187977) (lf 3211559) (lf 1187977) (lf 1187977)) (node (lf 3020251173) (lf 131954818023496) (lf 3020251173) (lf 3020251173)) (lf 5570601027) (lf 15101206689)) (node (node (lf 252219172996677640) (lf 1187973) (lf 252219172996677640) (lf 252219172996677640)) (lf 132504104607913) (lf 8560226109437932765320) (lf 128108474212521)) (node (node (lf 12819095707) (lf 16107233392) (lf 12819095707) (lf 12819095707)) (lf 101716973658265) (lf 53331750412361) (lf 9298240007368015970476))) (node (node (node (lf 79790579942186610048679940) (lf 3162371) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 57727649128487) (lf 125356405981236) (lf 57727649128487) (lf 57727649128487)) (lf 69823216705567) (lf 16980386005)) (node (node (lf 84672462880915) (lf 3277117) (lf 84672462880915) (lf 84672462880915)) (node (lf 15906250925) (lf 15704342614) (lf 15906250925) (lf 15906250925)) (lf 46734412161093) (lf 55531981545509)) (node (node (lf 50031738707987) (lf 14228168788) (lf 50031738707987) (lf 50031738707987)) (lf 29140480991253) (lf 129206509461699) (lf 131407546245291)) (node (node (lf 87046201075363972919820304) (lf 12483436602) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 105016045559979) (lf 123709085556937) (lf 16175194319))) (node (node (node (lf 1679505) (lf 3244301) (lf 1679505) (lf 1679505)) (node (lf 97318121808009) (lf 983094) (lf 97318121808009) (lf 97318121808009)) (lf 35738356260897) (lf 69825498701911)) (node (node (lf 99516339626131) (lf 3195211) (lf 99516339626131) (lf 99516339626131)) (node (lf 4058562945784431853606) (lf 138553498501216) (lf 4058562945784431853606) (lf 4058562945784431853606)) (lf 7822338331541218279556) (lf 1062977070777794724)) (node (node (lf 1946378261) (lf 16912523388) (lf 1946378261) (lf 1946378261)) (lf 34638441930775) (lf 1679563) (lf 68726792478797)) (node (node (lf 6644080675) (lf 15704662122) (lf 6644080675) (lf 6644080675)) (lf 68723570860077) (lf 1744981) (lf 508966138500743216)))) (node (node (node (node (lf 1597573) (lf 811059) (lf 1597573) (lf 1597573)) (node (lf 95119098552483) (lf 128653061865496) (lf 95119098552483) (lf 95119098552483)) (lf 139100906021045) (lf 119311307448473)) (node (node (lf 1302663) (lf 3195163) (lf 1302663) (lf 1302663)) (node (lf 129204227498147) (lf 125357211287616) (lf 129204227498147) (lf 129204227498147)) (lf 141300197728417) (lf 53332689952801)) (node (node (lf 87421443301523) (lf 3211631) (lf 87421443301523) (lf 87421443301523)) (lf 91880723694654925561987088) (lf 468414498119122952) (lf 66528037642281)) (node (node (lf 2080595991) (lf 14228185172) (lf 2080595991) (lf 2080595991)) (lf 35737953542169) (lf 14027448523) (lf 139104127639757))) (node (node (node (lf 1613957) (lf 8523726910) (lf 1613957) (lf 1613957)) (node (lf 30239321546787) (lf 131952670539816) (lf 30239321546787) (lf 30239321546787)) (lf 35738356244527) (lf 14698504347)) (node (node (lf 1204243) (lf 3162411) (lf 1204243) (lf 1204243)) (node (lf 4094042157) (lf 14227783764) (lf 4094042157) (lf 4094042157)) (lf 5570650179) (lf 9445746397715736690848)) (node (node (lf 119307280490633) (lf 11275378728) (lf 119307280490633) (lf 119307280490633)) (lf 3959857203) (lf 1663051) (lf 61030211084387)) (node (node (lf 14966841503) (lf 16912539772) (lf 14966841503) (lf 14966841503)) (lf 101716906541208) (lf 62127843418185) (lf 69826572574827))) (node (node (node (lf 6198790635083801870468) (lf 3227907) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 2066251531580122365960) (lf 138550545711156) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 96114251527134608856891422) (lf 16980287693)) (node (node (lf 29139004465171) (lf 3277119) (lf 29139004465171) (lf 29139004465171)) (node (lf 8707709976289488486564) (lf 1032278) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 97926090784102505085681668) (lf 59930162274341)) (node (node (lf 120407194837147) (lf 14630821978) (lf 120407194837147) (lf 120407194837147)) (lf 270246767524986916) (lf 1053955576194228418) (lf 130857723322538)) (node (node (lf 123708011454623) (lf 13422960712) (lf 123708011454623) (lf 123708011454623)) (lf 104466222637210) (lf 8265082710607389065360) (lf 1080995317913600174))) (node (node (node (lf 1417373) (lf 3162383) (lf 1417373) (lf 1417373)) (node (lf 6789194545579406164104) (lf 109963645616186) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 292768064666533920) (lf 52232909938767)) (node (node (lf 117108525703317) (lf 3178833) (lf 117108525703317) (lf 117108525703317)) (node (lf 16040468655) (lf 15301804132) (lf 16040468655) (lf 16040468655)) (lf 1630279) (lf 1908935)) (node (node (lf 4093878293) (lf 1105937) (lf 4093878293) (lf 4093878293)) (lf 279253966913945622) (lf 15906513101) (lf 62129722662957)) (node (node (lf 3615787041520735256611) (lf 1187960) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 68723839311925) (lf 46734747664404) (lf 141303419363537)))) (node (node (node (node (lf 1335443) (lf 1024108) (lf 1335443) (lf 1335443)) (node (lf 125905692565667) (lf 10201579544) (lf 125905692565667) (lf 125905692565667)) (lf 106115557138589) (lf 119311240331416)) (node (node (lf 1695903) (lf 3211553) (lf 1695903) (lf 1695903)) (node (lf 129205167055019) (lf 138551351017536) (lf 129205167055019) (lf 129205167055019)) (lf 9445602264933595545776) (lf 53332622835744)) (node (node (lf 1253401) (lf 3252619) (lf 1253401) (lf 1253401)) (lf 106114751783085) (lf 128106595147973) (lf 16175145189)) (node (node (lf 6375596055) (lf 14630838362) (lf 6375596055) (lf 6375596055)) (lf 66524279119897) (lf 14966972619) (lf 132507057823917))) (node (node (node (lf 319495) (lf 141304224686305) (lf 319495) (lf 319495)) (node (lf 96218610196643) (lf 12080037940) (lf 96218610196643) (lf 96218610196643)) (lf 35738356211743) (lf 16980386011)) (node (node (lf 5570207763) (lf 3326251) (lf 5570207763) (lf 5570207763)) (node (lf 7315365933) (lf 128657088397396) (lf 7315365933) (lf 7315365933)) (lf 13624729795) (lf 7181459523)) (node (node (lf 7969822190145161576596) (lf 1089590) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 3691405347) (lf 12175256455500821782594) (lf 59930565173291)) (node (node (lf 53328528793625) (lf 10201735192) (lf 53328528793625) (lf 53328528793625)) (lf 34638710399003) (lf 101553901283135817486237712) (lf 69826572574767))) (node (node (node (lf 368657) (lf 3318163) (lf 368657) (lf 368657)) (node (lf 3837174995301750308872) (lf 13422362678) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 106115691405471) (lf 1135026967093543068)) (node (node (lf 46732801155093) (lf 3195205) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228259887) (lf 131956025983066) (lf 4228259887) (lf 4228259887)) (lf 117111478853827) (lf 486444291670442020)) (node (node (lf 102815008776339) (lf 15301910628) (lf 102815008776339) (lf 102815008776339)) (lf 270246767524872212) (lf 5167996997) (lf 1941613)) (node (node (lf 123708011454617) (lf 1187926) (lf 123708011454617) (lf 123708011454617)) (lf 1548349) (lf 6107603027) (lf 62129856946225))) (node (node (node (lf 253969) (lf 3293455) (lf 253969) (lf 253969)) (node (lf 8560118009301034123400) (lf 123157785346106) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 106115691421873) (lf 69825364451359)) (node (node (lf 7822230220957683957892) (lf 3211615) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12819226791) (lf 15704457322) (lf 12819226791) (lf 12819226791)) (lf 12027628456416746422278) (lf 1958055)) (node (node (lf 12684861595) (lf 11275395112) (lf 12684861595) (lf 12684861595)) (lf 1515577) (lf 1695823) (lf 68726792429613)) (node (node (lf 93469629776035) (lf 1187966) (lf 93469629776035) (lf 93469629776035)) (lf 68723570810909) (lf 14564368533) (lf 132507057660081)))) (node (node (node (node (lf 1089541) (lf 8389492796) (lf 1089541) (lf 1089541)) (node (lf 125906229469349) (lf 105564391079976) (lf 125906229469349) (lf 125906229469349)) (lf 139100905971885) (lf 51683154083914)) (node (node (lf 139273) (lf 3195173) (lf 139273) (lf 139273)) (node (lf 1053944579064430763) (lf 119860189937736) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 9445602263833815416992) (lf 15101272273)) (node (node (lf 18143619751945) (lf 1089543) (lf 18143619751945) (lf 18143619751945)) (lf 132504104607919) (lf 128107132035269) (lf 16175145129)) (node (node (lf 10805829783) (lf 15301927012) (lf 10805829783) (lf 10805829783)) (lf 66524279021593) (lf 16040845519) (lf 139104127590573))) (node (node (node (lf 1368199) (lf 141304157569248) (lf 1368199) (lf 1368199)) (node (lf 783718705347707014) (lf 116560312827956) (lf 783718705347707014) (lf 783718705347707014)) (lf 34638576148527) (lf 14698586269)) (node (node (lf 3025491222364862709779) (lf 3309873) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 12684992683) (lf 14228111444) (lf 12684992683) (lf 12684992683)) (lf 55530236715075) (lf 59930430972003)) (node (node (lf 1269787) (lf 12885991488) (lf 1269787) (lf 1269787)) (lf 1482805) (lf 120410282221763) (lf 495455339820105770)) (node (node (lf 53330676293661) (lf 12080783412) (lf 53330676293661) (lf 53330676293661)) (lf 279256166205636650) (lf 132505178595533) (lf 13503584176538449985582))) (node (node (node (lf 630829) (lf 3211529) (lf 630829) (lf 630829)) (node (lf 101716705222823) (lf 15033172022) (lf 101716705222823) (lf 101716705222823)) (lf 105565935485086) (lf 53332690034767)) (node (node (lf 83418980840616371454885892) (lf 3211591) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 7449468971) (lf 125359358771296) (lf 7449468971) (lf 7449468971)) (lf 117111747322053) (lf 128108474179749)) (node (node (lf 981871590655615122) (lf 16107217008) (lf 981871590655615122) (lf 981871590655615122)) (lf 103366442524820) (lf 7315497029) (lf 62129722712109)) (node (node (lf 1335331) (lf 15033573472) (lf 1335331) (lf 1335331)) (lf 68723839311931) (lf 5839151171) (lf 508967238281003056))) (node (node (node (lf 647175) (lf 3227925) (lf 647175) (lf 647175)) (node (lf 58827831877675) (lf 12483231802) (lf 58827831877675) (lf 58827831877675)) (lf 141300197744825) (lf 105785658228184424664121374)) (node (node (lf 30238650343447) (lf 3195235) (lf 30238650343447) (lf 30238650343447)) (node (lf 1450033) (lf 138554572243056) (lf 1450033) (lf 1450033)) (lf 13893181639) (lf 1908841)) (node (node (lf 1319069) (lf 1105974) (lf 1319069) (lf 1319069)) (lf 66524279136309) (lf 7449747535) (lf 110016824881924623227781164)) (node (node (lf 55528894275619) (lf 102264782405656) (lf 55528894275619) (lf 55528894275619)) (lf 95509714830349899919622172) (lf 47834326425623) (lf 141303419117745))))))
set_option maxRecDepth 524288 in
private def p2473042 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d644f5414193ce216c4f581411385079600488a70337246c425414190ae277c36686cf048207e44b689230156029c04e89d703ca08b40f0827304de1c844e78619099212fc2d983a90fce1f744e582ad05b21ec411988a5114e22a4424884d10a2218c425887300c2002404381bf020e05043348437033507964eb86cf03f202ac05480a7165a03e408189b703ca0ddc1bf8279026626fc39080f10c2507964eb81f90d9e1b345968103136e03e435881e506da11941d489cb087227da5a2c84d098a2d1259fcb3f010d119621589df015602a4053827902661c8406489cf0c2616cc07887e7137e0d441eb8465092a272a0f2c24103f225b44918335065a0da40f289c7137e0acc15683a717da11b44e54b2d93ae277c5968605189f199c4fb4b2d815602a4408837106ea0ddc1c2837f0856272c4df849507ae106445bc81913e5215e36686cf04821ac44b68923116e1c844e78c51099212fc4e9860d136e275c1c5810310ae0dc4408832d0c0e079428382ad0fcd215e081896d124602740f088570c0e141c28487e70fba048c09282ad05b205ac1198061165a229242bc96d124620442f0836f00120b8442a823310ae22aa45bc4bb03f202b405580a704e609e411688b690b707e425d80ad0156029c38f827304f208b44e1885b13be22de63484cb139e184429389b713ae13bc2ea88af8206181a42dc9e713ee1b3c35880ad015622bc42d87ad101220e44e58bff13ad216e39f873d105a20bc59082a703c60b7414284a50aae19ac33088b70a6e216c47648af8d9e211e40b89f283cb079419a8339041222744248847115e0024252873d189e1d0a635c2b3055a11ca634c9d306ee25b4491860b0c1a273c4db89d7097e040c1b8881103ca0ce41968607001226fc28488470746048c0928849139606ec43d80de98cf16cc3ee4c65865a0dba631c7450e7e156429b4c6181a60d425d5c0d71755317e1ec846e98bb26fc1d189ca98b70e4419783d9069d312e2778c4b0da13166431806098af1d6c40b4c558baa314e06b85ec98a31c1c6214b1996322192627c2df0509313621583cc989712ec2934b3590922cd2624c42b07ae126a623c3ef1035311606b83509887132c3684c41810e1ef443b88fb122530fe13f82830c46187c0a181470a6a14c459848e59232239261ec4b50aca13aa61dc8391872193c5c94c39905219445e24bd38b962f4a5c9c41d172530de2b7856b0dc530d63258ba7105219345c94c338ace1532618c57500ea19343d44c2f8ae2139a616c57109d530ae6128c298f3e2d0a613cc250f362d0a612c82908362d0a611c393184301140934b438c862d0a60fc6110d5d307620c835e96bb1f245ae4c1b82fe2f1260cc327092d305e3ab86e2982b1c7c4024c138cba1a4a608c22d06d9303e2218bb8981b25643b0895498170b642384c09859201d2603c439105d30164a28c03975e2522600cba312692ffe3338bfd887220c25fdc30d04ad2fe6043844d10ea24444674bf7843e1c9437248c5923623125fac79b083e20a25f9c21f0e4a1e043724bc78afa2f1a5f8c3a317652e761d18b9c91eb246447a4bef804e00843868be297db100c1ae4beb87460c9c24a4be991fa21e6043885b10f12f9e2d9869697cb177432e862297c716cc2894be18b66196c34b4bdf8f2a01d25eec78110092f6e335883297b31d5c40c4bd789c61b8a5eac79910152f4e3ca880a97a31e4c4144bc58f322f125e7cbaf12892e96012802317492f3617b809a979719d43dc8834979319ac34b8bc78afe20b25e2c79b00e92f0e1eb83ce911b24644464bc1835e117a5dfc8310b1620ba5dec087029621c45ddc91b111d2ee63338830976f180c2c4882c976b1ed44164bb3864e12725d8c40f079d2ebe013802317552eb62728074975717542f74ba987be206a5d3c79f00e92dee013802316f52e961978352974700940118ba1865a0d4a5cfc66110612e76193849e973710645ccc3a306b92e5e1ec83be972b152c3184b93883601d25c8c02500460d4a5c7c3a3043e09c25c6c21f06b92e2e26c801c97131dac4aa4b87922e22a25c2c4e30a592e0e3c4882897030094010825696ff21cc5bec91711c12dde5bb893496f7175c2f74b79883220a25bbc10312912dd619783e5069d2dce196837b06a52dc62b8807496df132c36a4b6d8ee21dcc0304b6b8bae204a5b4c1e710de21c4424884d113a212c10586b300112d9e169828496cb239448c88d496c71ba437285730f2e01d25b0c6e90dca15cc2734b598b3a2d625afc6b10eb21cfa5aec7c701352d6e3e0875496b30bec04d4b579416035c5224b1b963600225aac0c90bd92d4e0a683ce96a307e43754b4f830a0f3a5a6c457079d2d2e26286d09693040c1b74b47899617aa5a2c84b00112cbe0048207165d2d0e320807496831d3c3aa82cd0ad201d259fc871167b018459dc84d10c92ce611d82fc966f21240688b35908e0022599c54b0ea52cc60048b2f80c2211c596c91910c52cae38086d2965321bc48c88ee964f0b041e64b258f221e3c03a4b2388060f3a590c443105d2c7e1f78818963b132c55044fb89f615162a284b89637021c425891b10e12c664268b1790e2021a58ac4b50e992c4e078836096230e4452a4b0f94aa2c361cd8a1a96172c2452a8391146d2c261bf83851475) (q (ReplayFast.packedGroup 6 0x1984653896d013a20b43db87b50d2620c40c5808710e6245c47086030c3e12ac27b488f93ae27bc673864713be27dc4ed8c9113c604c44b680a9014e02742ee865d195a1c7c38e89bb139e20b464e861f0c461a4c41889b70c0a161405c818f02ca0b9407c8087026a21c443a80f1123624444df888f113608140a48c5b038532b6673864713be276c32e8cad0f5a20b44fb4cf7815a02ac3ab8761100a1f044f34ce793b627cc4eb89f7102e206c3ab83d7138d33560228252993f1eb44174c9193ee324466a83d7193d33564eb8c9113e6276c65f89c69923339c64889eb0e2e32b2648c13113b632444e78cd50c8e274c2eb8719015a029c66f852c938f19c42ee89c699ab32444e7813100c6019c3298719170933462ee865d0c0532463e88cd1104220944ed89f719aa277c32389d30bae271c33889d6938f32443118831027e10ac1de89c699ab27dc346866119aa2112668cce70262276c34d80ad0152018c03386af13be194c66889eb19f22e1467b89ce970b02b40538b8499a302b40558cd099f31c644e780ad01521abc4ef8cf793ee33d63308ca699e719c46424cf1990a27aa674c5b30a19339e4f78ce90116023467387890f9d339e67489eb0f5a04c44ed869b015a02a4031806713ee339c4e986530bae1abc41d89cb19be1b8c37586ff0e321c6c0fc89cf13760e6c18685eb0fca142c12b4ce78c8e339a677c71917ad33b632e8ca699d71c8c5eb4ce98f261eb44ed80ad01561c5c40589f7106e339e4ef8ce58cc220b2098c13113ad338e10f8ce18e361ba266fc4bb0bd53376219882e99b71c8c4054cd98d621b4a669c71b0dc5331e43980868263276c098867113ed04c609889db0bba1a844b6809d124627dc30f8623105a20c4301860505ca16240ca84ab0172021c438891b111e21944738cd313a6191c4f98cc7102e206c4f5816916d9334e63e85eb02ce155c0a4853919570ef439c88128cab1c5c371413193b6018c03389df0ca6195466d89f713ae197430789cf022e336466985dd0cba2ee40ca882d05ca25b404e861f0c46180c2c080b9010e21d409889111072222c4e58bfd021504c605680ab19561bfc38b89e30d2220b430185070f5a201c3ab878302621b62655c0ad015632ac4044cdb99b627da64ec0ad015602a46538693105a20c44f581c10f5a10ac4e588391939336e4ef89b713ae18642828bb90cc220b417285dd12da02743498691036e2f1c043887110de246c48c88e711de187c3018555095616dc642853899b319844eb85dd0c09335e3d6880699ab20e4669cca713d5327664e880699a31e4c4034ccf8bba19743024c738032056c6394ccd8ed61b42665c5dd191933261f2881a8d371a6c04680890d1218cc3454cc7815a02ac4168cc5902e1eb43ab880699871dac40b4cc181e204f265fc757102d32f6196834e997704fc3114cb98eae20a2659c0c9196532de1d8836088cf119c3494cb5875603c41d84cb3897617ea658ccab100d32be10f8278995b02b4055880910422012655c7ad10592dfe5bf80869953035c1a94ca78b661a42652c205069d328e21588309923187c409882d0a5e1ce43d6874d13cd1a6e04680890d121a6c64849c7879e271a650c3d90781326e27786029923274c4eb8c910cb6326c4db85d5191a270a64fc81b13e53276413849a993702a405381351933032463e4c9783821a4a64ac3d71035324e10283569923274c32d80f913ae323e2ea8604991b040c3024c8b861a1f7a644c7ad1009321e2ea85ea990b1ebc4164c838d621d643694c81899617ba63fc70716dd31f62ea85ec98f706dc34b4c79866a31de2ea881298e7153c3184be38cce20b2596c4cb17c5215e0818851866a0dba0a0c5b30fcd04c64f38141137608144df885107ae04c463989ca8263279c0a089bb10ae21440988463076104c61eb8205137e1ac459683a51396270c1eb837703f204c42078811138e10b41b6824308d931a6078836290a305044dd8205137e07e4428836298bb132436848518bee2142589c5df1669215e0a089bb040a26fc0fc835d10a2275c4f781411376279c1eb8b2d03f208144df8b13136e0e7c42b89df0c16273c02283610192048c45bc1031385215e0fc8c5c90a3275c0a089bb040a26fc0fc89d30baa21445aa836090a3279c0a089bb040607f410289bf13ae27bc38489d3116e1ac42ea81f910ae27cc09889b718de31a42f684c510a1215e4ef89d318de175435887610da2314426289cf0c22215c4db48b78d62274c2ea81f90d1a18542f585ed0d9e03241b0836302620f5c45b484d867a204a098c13106c621344e14c758ec2205a639c419165931c606485f298db17642ed8b3098bb31741eb841918da272a637c6b10ec613343684c6d873e07042398249024d31a635886d10ec617cc2f585d910a131760648360965b27cc42dc7611031215e2f6885192da248c04e80cd01aa2cc2426c40f138e0cd44094849820604920a0c14113dd119621c836c828307e44f380ab014e022c032814108ca09cc1168239053a09e44f386bd08ca1b344f589f706ee270c05680ab011602240338065109221344e5845f08720db441783350f5a271c40288090f52208c1e6484d875226dc08189d690930ddc1b9837108720cb462e46cd8d621d6438086d088cb1ac437f871f0da2) (ReplayFast.packedGroup 6 0x2ae46ce82ff048227444c687df0fce1eb42d1857f157e1edc4398609189613bc13086fc90e719ec415808706e60dbc4398337122e22a41194d5b9236235a5b4ca59092e12741eb8403036628fc6b4832d069e35841b84b29956a1aac52c8aaf0a0a09044e88945131a251c0268b2905fe0c9c55c8d9d0e4232445598abf0cce1f7c3f387b50f6e168c2d88c4b0212041c04388711236235c69c81f904ea2fb437d8a3f0a4e081c25d8b690da1312e3028609101a312a648c04d1922356a6cec7570ed6360655e8d6f881220a2594c6ab1576013452c849707ae100c51f832d06fe2ca26b0c1f91ac135563ac8ab6992318440eb813d1aaa1262594c34f03f21c8413c46ab94b22abc282894719222aec35582ff064e124c2468ab9079e35bc3938d47147e0cb41bf8d9d1b2a2814081836f06e208b455f8d8110762af45948d9b8f5a20ac6cd4d9d818605d407b4d6f8d5612341e683271572124c19082ff14b22abc55d8c9108c627444c68947156a35bc1af8a3f065a0dfc6ca8a0502060dbc1b882e1045a2afc22587211b2e09d40218d690246034c6c0868d1076071c55e88950ed624643ef886f0f6a021a6c0cab31b02199c3d68d9b8c12366627786fc9b2f07cc1144d95809a04ca6b7c6ab091a0f341e783210636263c4e98947018605d407b807517da084414e8d6f09aa358e2a08d4f89fa12e2355ca59155e2aec64889d3128e1aac55a87271a8e28fc196837f1a9e28140818371045a09dc6b18d691b2706cc24a4d4f8e4e013413c827703f2084c10e8353069e03241eb8133079a0744178829d0d5b01d43c58d408d5729645578abb1b262814081838b157e1c843558ab9107a2acc30a8d810f5a353a355c721157629644e987d11b2a20ec55e876b10320f5c24a81b30d561ab46b4852b0df609da6cacd73081220fa6c9caaf1922274c4a3804d1ab62acc55f86670e4209e413b81f10dee08ec6c98ab91a9a06cc24781d10d2e0f342d182bd053a20143c280749b272acc3e8883f081212546c8c1b30d252ca63ef87e50ee22ca26c7c1f50799363614e83cc9adf35bc00e4d87865a35ac13c4d83820628126b4c043009a2814081838b024932464c78d831ad21c9c4c789d3128e361c55e8c9107ae101c20280751b1313845ec86e29b07263c6b48ab5157e263c55787211b06263c6c38abd128e1f443b5883f1b12044c0cf8d8b9ab212526c4c04d0c22075c09e84951aab03046aa4d878812324624a8c91033e04526c2c2bd0799360e55c883d1b021eb46a6819f091e324408a4d69891a32446b481149b032f8c5594d7f845a0dc26bec829157935ee4e9894707ae10242038405069e35ec55e4b29957e27444c6883f0d1a20b44178bc70b6a06642248b289af701d40fc84e110321d5c3734d7987ae10242038405157a01d42e488190eae202a6bbcd5f079d2ca659480869aeb0a641e64d73879e357c24a4d718cb620b26b7c0c3079d35b61eb8d6b83f20d3a6b4c1a5079d359e26c86e29ac70f5c2468d629acb1dac3ef881905fe0f5c24b4d63869e07e41384d61845a09ba6afc19d02e607626aec1b30d2d356e02681d70c2204ea5c5c213171535661eb88189aaf1dac40c4d558806101c07b4d538bba2ac26a8c83d0b9a20226a7c6670c1213bc6a681b3024a1a5c02185a30a5535364e98947093a125441c83d7080e101455e881900ea1d5c2e488049a971e143a64d49947e351e10f8bec9a8b14f42a38075003a101c6a1c151079d350627086e29a7f0f541e68177168134f61bb837f147e100c24a4d3b8eae1f9a5efc7570e9d1e8e3cb8bde8f431e8403987a291bb246446e4d398da61b6435984ce9a6f1c146454d35866a110c1e04d33964220bc698c43314a9116e038806f0f49116622d809508b134be08186089a5b206c695c16d0d2534a62258d278cf620c2692ca2915c62ba453b830d086611b2691c5030b2216744024d2185ea0a7268fc6510c9e01d268ec64b0c9a01d268dc661192d346633286971a2f15ec3014d1594f60f7c5484b6196c200bc3744d13866a10b41b64d1184261b925e6c03f1799343e015802f0bf5313e2eb8b4688470b14211490d865e0cb452948e1923221ba46fc4b50a9d1bbe4fb86ef13e6278c4eb813111be277c31989d30baa17ac26589cf102e1dac4f5871d19ed237e37789f313c6275c04e89230cce206c40b86910d262f8c5dc816d056e1dac3b08775178e0b9403087bd10c6212e48c890c8ddf278c098863713ae18f44e985d5015a029c2f5884b0976132c30a89cf0a4a1bbc296484b93ae04c431e89d30baa18dc4ef85eb0976133426584c50bda313c06489cf022e25b405680a9014e027449186030c0a1a4434984ef01f202c42bd818902d6149c09984f70e420ddc46f88e11376246c48b886510fa212c44c806101b600240e1820107d60cc41a74d0d810e042c43a89111115342e197834e9a13132c2864d078f5a2f8a682ccbf1009340e18687e697bb02b405587c117b934063338ca699ff18042884b73840a2dca67ec6e313c533ee624882e99f3035c2f94ce78f5a1d3a656c3a90929327624a842b105d324606283ce938f10ac238488f83821a62098c69b015a02a4031806713b604c444786530cae1abc412882113ee271c4eb488f93b6339c32389df111e27ac4fb89d70bba))) (q (q (ReplayFast.packedGroup 6 0x2c66417844908962c6246bc50914b22aec6be8a3f06fe0cb46c98ab310e61aac4c789d3128e125c24e840903ae2af40288d6516521c6c55a45099afa28fc6c98ab313a6251c6df83211afe364c5598d7d147e36fc190831b05fe2afc3da87b714b22aec1bf832d10e61aac54d824113a225144c685090faa1dac3b88aaf1a52021c438886f1236246443288d710ba2db402384d28a131ebc55b87ad131e274c4a387e710320f5c24c81b303aa073c0eb80750136281429e85090e9a1e2c55a4dbf94b22aec1bf88730d562cec5574d7d9b262acc55d8abf10e629643558a9b0482263c4e984031a8e125c24c8ab505fe0c6c0d981cf03ae026c5028dc30a121f7c6b287571af914262bb89d1131a1edc3ea8509155d364e55d8abf10e629644e88945131a274c4a38dbf15720c9c24b849d07ae100c2048407080a06cc51f8abd00ea0cb41bf8dbd069e20642a982b51b6636c44178bc91b25238647080869b7f296455d86ab15362afc43989d1128a26342d98dc3147e0cb41bf8dbf0fba1f9417f88a9092e127420481b3157a1a5c3358dc49b7f29643558a9b0b66370c51f868d157e21cc4e88945131a274c4a387ad0f6e1ed43d78ab71b7e0bfc19087e70eae1d346e28abd081212640bf85671686194a6e2cdb3163336c458c4dbf9b7e12726e1cabf10e6263c4e989470806125c24c82ff06360c843f287e716461eb43d78757033a05cc55b809b00ea370629e874c9b770b0414e4d81865a281423189d1128a16cc3ee87e50eae0ac4454830f1176246c4328d8116db034c5b64d7f9a3a2af259dc32d131e274c4a38497093a0f5c0eb834f140a01440fc81031afe09ba439ca590d562a6c4398ab9107220f455f8abd15662cec1bb83a90746281451f88171b7336c41968db3048227444a2898d1b7220bc41684490cd6021c438891b10ca227c6dd881b07ea01842ae855f0d32144c08e811f06e20d4c0f0820a9b7336cc6dc866b0afe1a426dcc32d1b6e36c44e88945131a021c4388877123623ec432891310360fd403087670f792cee52c887315722afc41e8ab310722af46d9832713a225144c68db9105e20b4224866b010e21c448d8865167628fc6d8881710360fd403083d70aba12546dfc1b30d312cee4c789d308062fac6a38b3b16460f3455a82f5033a205c3b0809b0f862ada6dcca59157621cc55c8abf107a2acc41c8abd064e1eb459d8a3f1b7a06cc6dc4dbd9b620cb41bf8db70f5a36cc4e88945131a2f2404388711236219440b87571b762ad439288050b461a62269c5110a26128c2694dbb8eea1ddc0304db785ca0b8c1b64db388963516336883096770c9c4c789d3128e100c5f58d47156a205c3ab8761156e0f346b9829105320a5c0e5809b1a8a1d32439ca5915761aac54d8463048227444a2898d10e60ddc1d483a3140a28fc1968abf155e040c1b783710892112c1168db70d1a20ec55e80d31b5e20b459d867916332c645b64daf88961124081824113a226343da80871b3621d438d8911156a226c3b581c70a11218e417844908962cec3b980d316da218c4328919123621bc45d8087061e16a43f240d381a60fdc1a84d9388922cfa439ca590d562a6c231824113a225144c68abf155e21cc6c9883b157a34a4417882d089219e4043887110de246c48c8865117236bc3b58b6d156a351c51f8db187ee206a6c9cabf0fa22acc41f85b30cce10243f2869705fe364a439ca5915762abc55f8db113a225144c689d3128e1eb43db87b50f5e2adc6d9883b157a34a40438871123621944398321102e1d5c3b58b6d0e9a2ad40b18d4700ea28fc2b2832d06fe0fdc6b5cd6b0dcd21ce3da87b714b22aec355887303ae36e664a849490e709044c789d1131a274c4a38a0500a2040c1c5827710e608b4646881106e136ce6d98abe9b6f34045594da79b4e026a6dac1f3079936c655f8db1157a20ec6d9cab30d562a6c6808aae9b4f369c1e74db18e36312e6618ab4967720643ee8c4b07ee0fd42d78b3a90d7018447d886a9b5f20643ef82af061d36b63388dab8bba180a284c1030716049443986090c0a14246d4c80d0da1369e0ab801c9b4b1d5c3754da38eb620626d0c8030ade2022625c7df10320fd418746ab8d560ea450283a3147e2964196824108c614141bb8abf155e040c1b78371045a26344a289d10892112c6cf8c4b1059367e3338679010e21d443789111232226c42e804b0246049406981c69af3274c4a38d789b3b075424d419b833600226bbcd770935361e06580be9adb1d3c1488805052e17242e1807516a6026a6b4c22d157e312e3908d9a96d30c3c59dc061167622ea46cc91711b122a616b82d506d91aae52c89d3128e22a43938d47147e0cb45b48a0506fa312c19086ab07ae101c1a7807503f2358627086e88d5729645578b69140a040c4548d47147e0df419686ab0e4e312c1908abb06e208b418d89d3128e12641e783cd036605cc6b4807504ea138410986e30f160a72625ca591152351c51f8b69140a0df455787270d56125c24e83d70366361c6b48aba96d329644548d47147e0cb439386ab13a6251c0268abb06fe2ca418d832116d201d427086e30dd21e2c0fc8213053a0d3c1eb83cc96d3101c0e884989653125c6b6827891531c843558ab5155e29645948a0502062aec1c58b69064e) (ReplayFast.packedGroup 6 0x34f46a48ab5080628fc19686ff1af5352655d87011a911c5638a883d19712e2e5028d4d14b11c5655d850915721c0455a81730dfe263c4e98947197220ec6b98d6d06360c8438a8b8b079a35ac1098dba97171c546b58b8a9ae72afc52c8abb0a122ae43808ab518361ab41d483a3140a353451f4d6b8f1a1d1c3c587cb1ad60f426b6cabf1576296460d86ad1a8e125451f81d7140a35362828463048227444a2898d155e040c416867b1b3e350e224882e97171c546a686e89633013409e47158dc61b946a184e1043a01d20b9c6ad0a121bfc4e989470e2a05cc54d8abf15761c343838ab9156a0c9c40187a3080e126c0ea8b3882e71ab452c89d1128a26340b983d70806102451f8abd17160c9c55c8abf155e20b433c8b1910312e2e0b98409157a10144e98947080e01d41eb87150a121bfc6d08ab915761c046c48ab482e71c5428486ff131e274c4a38b8b064e0c6c1908ab9079e0f3455d8701156a05cc14e823904261bf437484ff09c235ae04d814d00e92e2e38a85090dfe274c4a3849709360ea455d8d771aa2075455c8701156a35b46b980748e2b142438a832715722e2c54d8d618e1a2aea6a6c4e10f4d2e2e55d8715064e2ae42848701156a251c4c786ff091a0c8418d89d3079e0f346a6883b1b4e0a745c582131ac135365578abf1572263c4e98947156620fc3338d93190a2ada6a1c6e30dca13641098d4300391c56356850915761c5454d870d1a932ae441e8b39157d306e1bb837f1a911c5628486ff13a6251c38a8409080e1224247840500ea353455d8abd07ae1bfc55c8701156a35946d18ab68e2b2afc38a883d18351c5655d87150a122ae43808ab5128e263c37f89d3079e32e441d8d6b1ada2e2c6b9c4e10aea1b8a5c5c0750f4e05443718b8b0dc935b61e682c110dd35ae1e683cf05320a5c1488d7f0dfa096c6b286e900ea13640a8801c99732afc60dc6ad167332e455947159576142455c8701156a12543548714920f19c4558486f843a1b9238ac5090dfe0f344e98b391ae621bc026823b047209e410e829c8d5b142437f898f13a6251c3d68715120e0c9c1908ab915761c343808a9b156a2afc3d78ab702e6101c35641739a7e0a64190831b1afe0f3c6c086fd0f16097c03a81730931241e28487150f5a1bfc483840713a6251c20280751b422ae43e98d7c920f142438a849707522afc1d18a3f14b20cb450283770dfe2abc081837106de21c61168d9a8e2b1eb428486ff14b2274c4a38c1b15720c9c55d871507ae100c2038489091e101451f8d3d00ea0cb44388a9b0e0e2ad43d188050ad635aa438c7ad1a991c5660d8ab9157e20e455e8abb14b220f455983270f5a142437f89d1128a26344e987150a0a1c1c55a8d6d06ee0e8c51f832d1b6636dc4328daf156d21966d887b9010e21c448d8865120e205a6d7c7810e9a20142c785630b9d35b62848c1b15722aec38a8707156a20f45598abf10722af452c832713a225144c684951a8e06cc51f832d06fe36c46d98bc91b6e021c4388877123623ec4328913102e1ef4483c7690ece018238aca9b18362ae441e8ab310722af455f850914b235b455b87bb0f721c52437c277009a35ca38ac24113a226346d9808710de246448388170ec21c526b6cc1b157220e455e83270f5a142437f898f13a6251c65f8d6c98371eb428486ff131e274c4a38c1b06360c842468abf0f5e2adc55d870d0e022a6c55a8da79b021e2c03a83cf079a054414c8749003a35fc26c84b89b271e246c0c3cd0dca0a6412c86fd1aff13fc27e8da6983714243e98c1b1afb0f5c2048d6990322af26b2c78b0e9a15943714c1b8a1229645578abb0e1a2a6c6b2837707520e8c5028a3f02060cb460d4d658a121eb455f87af156e2ce455d8701156a1c3454d8aaf14b212546a381d7147e2814196837f0206306e1b88d6906dd2ce63e8850913a6251c55d883f0e022ad43c483cd0e9a159c148807510e705e41e741a983520f3a431c5dd155d142643989d3128e218c55c83271836325455f886315720c9c2848cb9156621cc4c789d3128e126c0ea81cf1672263c4e98b5c99732f8c557450990c62ae4193887313a6251c2848c1b957a102424d86ab983620a2284c7ad10c62ae419386ab153614241d48a05074628fc52c8377157e21cc4e9894719720f5c2038405103201d43ab8db9100e172c5594cb98f5a218c55c83270a120e8c51f8abf10e62aec52c898f13a6251c24d81b31b7a2acc0ea81cf16731c7c4048da11006171403a809b05822ce246bc7850f0e01d2431c6ab153614241d48a05074628fc52c8377157e21cc231824113a225144c689d3128e235c4318abd081236045598cb9156e19345b64cb993a22634642882f033232e419687df0fba22a42d4808710de246445c830f055e0ab41a74b6d964a20a2594c2910799218e196886291af2afc43989d3128e1ebc55b88d7157a102441483cf02f22c9246bcabf15761aac54d8509075228141d18a3f14b20cb41bb846313a225144c680d311ae2abc081836f06e208b46d748d78f6a1edc6e288168a1321cc52c8abb0d56263c4e989471b262acc2848ab9064e125c24e840303ae28fc028832d06fe1c7c59445099b262acc55f8a590d562a6c4e88945131a274c4a38d7d147e142446b82ff06421f943ef85a91afe)) (q (ReplayFast.packedGroup 6 0xf644cb4dc99b92372c5688dcd8ce22b0a6e5c6610cce2b026e4cae9159e197456e4dc7866a0db26e2c28b0ea1370e2168dbf87be11b26dec2991a7d36e64b08ae5135227b457e8a130d261a440de81b70a4316c42d58b3e8a3b147429088049b5f03cc20b835e9b4f369c50d839f13f9369e1c5838913f1367e531876114c1365e1cf804504ad364e5798709146936265338a7f1a8e2c126c0c8d70e99165e04c85970eaa264c14d4d7f835a044a6beca7b1a8e298a6b0cd311ac135ee219844314a934c64188d471a6135b66b68d7995f61d845794d779a8e29946b9cc8514c535b657d8d4d15e535ae3b086d09ac329b45fe8a529abf24744888d4d8d621b424d9c9b315ea1d845764d47888620c2652c0950d111a1e016802b06c11a1634380970d0930d6382870f15dd014e053805296bb08bc1b849b38eb61dac57549af9412040c52e49ab830617ea4d3c32b058e268e15d874e8bff17fc1b8499f8e9a264c3d5498f83e6263a4cdc36106be0b241124997865e0e3465249938e9a0b043aa498f857a088a4c5cb1509ca15343a64987865a2d724c1c83b186900764af801c92ff252c4c3497b928e260a4bbc93f12fd25ce49b897a92cf259c4bb497192a625ca4b7c96312e1249e4b5896e923b256c48e491b9286246a48cc9331231245e49589169223255c4884905925e2412481c93b120524064a789008137249c04d48ff924e23fa47dc92511f500ee014803a8063247c01848d3803e234a490c02d1a8d014e0148052809f00a4027405180520142024c09f0091011e04f80468097027c025404980660122023c033008d012e019804a8137248404d4015802a026a009c01301350046008809a803b269c00e4987932600724c1c98f003925fe4c3801c92f725fc00e4977935e00724b9c99b003925c64d5801c92df26cc00e491d9346007248dc98b003924664bd801c922f25cc00e4911933e0072482c9770039240e4c1801c9203265c00e48ff92e2007247dc96f00390246048801c811f023c00e40418082007201fc03f003900ee01d801c806300c400e48d3923a0072049c093003900f601e801c80c3234c030400991a60022456c8d31159220e4698882810f23ec043485591f62152475c8fb11d521a6488886890b3244442c48539222214a43ac91710e9213e48b884e9143245c4504889922e222243fc91710fd218648b88608d77246c35d48e79236239a458c91b1161227e48d889e90fb246c43e48cb9232232a452c9191149221648c88848d7723fc35d4877920a1aea43ac9010d7521b648186ba810f21dc043486990ea021a030c86d00c1219e433806090b321a4030400990b2002242ac8550011214e4298008909f213c0044d498d622daa355c0a90d55348e0208d22984f20e46134ba386fe2e8a086c03502190c4e05183128623028c188431581460c520e1c0a10385071e05081c6838b02840e240dd8046037206fc02301bd0c3e051830e841b00941064209804a0822105c0250415042e01a810a846700dc1194235806e08d227cc03909f113de01c84f689a3009c26844cf804e133a2dac0a50b6901260108048808f008402345b9814a16e22dbc0a50b6d012e010804a81b7008c06d4d47857a365a69ec3a31a8d2f7638b8bdc985f00bc6174c2d805e30b2281c0410a05014e01d80528ba702b42e945cf815a173a2e8c0ad0ba103d601580f481ef00ac07b432b81560caa194c0ab0651013e01d804e83bb02a40ee4051807601425b3c2a516cd076605481d896b301045ac4113807a044a088c03d022108fe01f823e822b00f408a44e7805e139a115c02d0455076e05481da89d700bc27544e9805e13a2276c02f09d908a60168228844b00b41124227805a089a111c02d044532e60548d5e91bf159446f4c3d805e30f25aec80f066e08243694b3b83820e3c237471590722cea0b9c715064e05cc55f898f13a6115422b809b08562d7438f8aaf1a7a20242e28cb89a7b2abc0b98abf0e2a10ac41e8cb997722aca5c7c04d02751c565c78ab902e62afc4e9842b128e1c5455e840910522abc60d8ab31a3a1e4455b8c918f5e20ba60dc42b17711c5655c8173157e263c4e9845508ae026c2158714971f2ae40b98abf131e274c22a8457013610ac5c78ab310762af438acaaf102e20c441787570eb619c43d68715156d2e3e0b98abf08562ee45574b8b8a921d4a59dc4090d56127a59cc78310511c5655885490e991ab60e8849e8a13200c2c9880a84d715243e5874c84cf0df45a441738a12099c54d8173064e358455c417384ce2a6c0b986ad0a121bfc52c898f13a61bdc55f8abb155e1c343838ab9156a1f1c3e08b5d18362e3c51f882d0cb6199c3388ab3156220f45e981cf1676056463983a9022206c2133c1730d5a142437f89d3128e3244203840500ea09ac1938ab90dea2afc55d870116722ad42e384e10a4e099c374426b99221c5428486ff157609ac55a87011af22ae2135cc91080a274c4a3840700ea05cc28486ff09c22e2c37a86e9186e09ac2934b8b957e1ab459c8c91157e100c51f8a5915760dfc4a387150d5a2e2a648cc91074628fc1d48a0506ee1ab452c8d4d157d3246284871515761ab452c8947092e0c9c55c8701156a306c6a38a3f157e32e45c5cc9117151c5638a85090d5a123452c8abb091e) (ReplayFast.packedGroup 6 0x3a0610286d89cff18f455f4bbd85be2ef273ec351078211b459d846f0166059418080dd10fe331a73dccd9156d39e64a389d31cf22ad46158e31150d39e64a389d3040a265c5438c2715721c146418ab71bf719043218dfa9ae31eb46b84e778cee19d47268e758d72066c73a8b169c3f175c2f586230c3e20c441681450aae161470f4e75888a39ce3dd882e9ce31ebc5904e6f840a3752736c2ff0fc939ae1ca8e09865e3822734c3531ccf20342f486d49ccb351c52c4e6383f608046364e618bae314a72fc5d90bb62cd272ece311475396e72688131cb317944274e57996620343114e55927e272c54888290ca22c923bdc77b00c2242a729c5b31ca31ebc3ee4e4f8e262a8a659c6d519660d4a726c6b70bc6204a725c1c30d3139260df86929c8f16b43484e458366126a125cc5b049611b2721c6e90dc60b2c1114e41986e173a71fca311c5e2bf271bc30d08d938261f08de784020d3a6f2c25704aa078411a48dd91ba2352619cd1f0f3e20a416482bf0dd61d3c3a984dd0b3230ca4c0c53911ca316239ccdc913021ce46f28abd15b62b9c52789ad13e22b3458385d51bcd379635e8dc91c122ba45678abf15ba37945284e099b92382455789d513222b045208ac30bae379e2f686231062035c0a28de69c6b351c51b4e099b92382471b8e351c77351c52f4e35905a1eb46bb87931002168c3484e099c7629145218e0919ca29243d68e349c7738fc71d882d0f5a38d45708717190a2b8a71fc82d0f5a38d456a8717190a2b5a71dc5dd106220b4223844508661eb471a87171c7638fc38c8e3d8f5e38f271fc9e9134a375a71ecaa5194e2bd271dcab7190a2ae26ebcc531bad38d63c4874d1052159c71a4e39987e0efa71bc78910521b8c2b88e35830a194a719c853111538c621988309c5f0c341c6846c9c57110c1b74e13991a299239cc9810d7a372439c8adb15ce293c5818acd14662c1c2ee832f1c0a204a39cc73914a229145218a411c2626fc4998dfd149238ac5258e2d8f5e3392715c933137e30ea704cce50f5e1c5c52547399b921ce45828ae9146a2b3c56e8e0918b607e471386e50dd21d5c3c984e316022ab4714c70f1c2b0c340a04e098bba0cbc57488130c0612b430289f7136225a44b58a991c121ae461d8b0114d6041c70a800911c6329c27b4e278e2e1c645808e25994e2ab239ccdc90e72386e6a38a5a8e73372439c8e019a8e286a39ccdc90e72380270ac5ab0d211ce635e83b31a8e362452e8395174a20c42198445088e20b44068e05133227744a989df151a37f457086b70d721ce43dc8629198e051c4274e05872a2e944188433088a111c416880d0c0618147018039095a16247038cc703f6381443a4e01865e204c2ee8d4714b926066e483b3130238045788a4715e638545694e1986061f9270acac50bba0cbc56f89e1133a255c515895513c6204c3018605106220b42c484ad032a11142198cc7151e381c6fe81fb15d6381642787391c0938061d989811b92380456d8ae7149e2b345198b070bba3862700cdc91c022b2c4a58acf144a25244eb89d5132229041ca8709040a265c1978a891bfa0d3c418882d158e0f8c1f08447088a1ac43dc86d3162e1d8c59e4e019b9238045288a45126225e44de8a430bba3854672881306760cf43018605106216240ca8445077a331c31484ab109d38066e4832f1c02386c56e894d132a27644a78a2713b62b641028997072a1c245458dfd15aa1b4c1a78831105a1ee43b187651c470f8c710c4471c3f111459f4e1b865e38362ee88129c0338046e486b11c1a386c4a78a2713b62b546fe8997151538367068a349c371ac470d89bb125e28b46fe8e11143d386610289971c3138764b189ef1bfa2bda70dc997040a203470cc8310c06381c3024e01865e254c4ef8a2915a2265c2ee8e009c2f037442988809c2b26fc49986b1149237f4709ca3b1c2310cc5dc4e0f828e2cc2706c9971c11382e43f88669c0f06547018039088a20b42c488691136188c34981431c0d38264b589f715f637f454c4e07876e070c1c98d0a9c0b02e43144b7f80721114416858916fe13da701c0a501421a5a700ca8d1bfa2b846ffc6b1102537f6328864f1bf72c945c988289be3188c6f8861e9bf3276c00a8011002624026f2c32f1bc937de268800911b537d6256857b0bd6141c2ad8dea9be70cbc4094df18c0618146f7818f10260524198884f112137be35a8dda9bcb177440985eb0c3e12a42ab86031bca37b62c08deb89a223546f4c8dd09ed379e22284331bad379630185070d21378e2228d0c9bc322246634ddf8386377642c889a9bb700e42c084f70012238a6eac32f10260d4c68586b30d6a036406883e1166a31646e7c4cd0bd526066e48d891bb637246e78a7714e226044e28a3914ea29cc2eb8ce518fa188c30f860510621a4406c80d11ba9373e6ed8dc91b9d376e6e48b0515e625a44d889f5146a2a0c5678abf15ba294410285dd072a0cbc2f58813099a13142f6834f0c461ad4059816707c22cc26ecc8950385375e2eb86910d262f1c434889b038605943114dd5831e05242bc82e517762c5a6e9cdd307360e4450c4dd3943e0e5451d4dd19ba20e241ca8a369ba328641bf8a1a9b9f351c4188a5914b6286c51b8a6114ba17541ca832f040a0d3c1db8622932f)))) (q (q (ReplayFast.packedGroup 6 0x291478f8e349e4720c422284471036205c348873907ce3c862ae8b3e9e3f199c5204f1d8ac6173a78dc3df038211ba78cc9bf0022005400989189e2f1ce44708f01112a15747254dd99c061ce434988e102d6376278ac4e30bf53c4e0bf813c831f063c05c814a9e2301140924f0f832a062c0924f0d9776052a785c01312093c2605980dc9e0f004c4b74f05974624d2705ce0b01b93c0e05885e10c093c0659e8739162d3bfe192880a9dfb226c0e14efb8e6e0a1a77cc02300422ddc0914e7b886611142238e7a9def00e401a86089deb07ec5984ef39c122cf273dce09167a2c5c3358897162e2f1c73d4ef183863462777c4c715591cee39d82869d770cbc74e835101a2052a085ccc902152ede33c8bb6984b162430147398cd63aea085c739021629445278c250c7a28fa612cc2514993bb629086909dd71ac45244ee9978a20a2773ca490f5e292a614cc29105130965228a19184a2ee45204c25949e26fc4998447088a10cc51d8c2b148e1c246124ee591c22c5c7728ee10bd93b9606a80cd18b213040cd4c25937e24cc6158a47137a25e430d8c25184e37ec3ab8a4b14921ac43d786cd18de1cf464284c50b0614dc76ec8e7162d2d1676a88130daa0cec5a24ed58d6a1acc0cd4ebf8d6a08d2692c667191d042e39c810b15ce349431e8ab29a4b28a45748ed5151a10cc1c683d91d062b7c4ee8999076620bc4188ebf0f26349275fc58b07b23afc0c6846e9dab277c4a98c2b15be08146138c251bf62b8c3ab8ae10e0a3362762c58b0baa19ec40986b50d663b1273ccae30f5e2b82085c7391cf2042c5198b071daa3b7450a4ee398a63b862ec85db03353b7e4708cc7109e130462c4edd81ae0e4c4f889ad065e186c1a98eb91d913b6e0fa829a9dab28cc76a837b14d1378e2238de29dab186c5198b0313e226b476a8a9708663b667648c5a9dab25944f88463135a045c21185ad1d73110c53444239c123a740fd8ec91d72111c222882b1d79042e73c87390846042a767c3d91675042e51a810b160938ce2ea8ace89eb2a642168a6a821727dc4fa89b112d225ac197861b072a3b0474e8e0915e630ac54c83d918b60d440fd80d11cde042c751814b0781042e1ca832f13ee25ac4fa89b112d23b045798c2b15320f641a880d701a2316c0fd8e091d3a10b421784311d4e2b3c33285d50c0a180c08584f51c6539be4488893109e130442c4423884639bc73acdd1146139be211837b072a299a6eac879198e238c444810b01a2320427b4423865e186c21184631baa3b3c7378b911d3a3824685835307ae034406b8ed51d963b342d68447088a0ed475e866b0cce20ac4708c591cea2b145c1895b13ae30aa75ecebd03861a4a2d6c32f06a6035c0688e091d3a2e4441788310cda19ac76c8ea711c22c5c42e8895117231645dd81c302961a641e285ad0b6207a40248313049d3b6616c82df05c6093c1e2825102961c4c4488ed790c2012276ac32f17221c247688ec11da700cc01b82529da3027c05182569cdf3b3c7374ea189961c2c2f5880d16dd39be1978e6f06a53a7e16c82e304a139be74f89ed135227bc4b189611d4239ba767c61b004a08140fd82011d3a3b2c7668eb91d9220ac22384451d763a9a766c91f12da30ac4ce4ec9906219ac336882f1d3a07ec012832f1d913b2e492809d1856278275fc61b1d7d3b267578ec50bb217ac763c4a910253b16429884f1126331c0a58ec49d3f258c4f78c2b15dd375619789b9137624b44978975185628ac74f83531baa3a8640685e90dae1d5c6124e9f937624bc6158a2b12ea24b44dc8ea103fe3a7c75c4ec585be0f12761c8e118b213342f94eb99d3a20b4417866d0cd61114753c8e1198e31642608eaf109d108e75c8ea70cce108c5444ec1865e08143848e691ba93afe74e832f10520f5c1e083bf177a3abe2ed80d10bd913062ec84c10bd5108e75c8ea70cce10cc1ec882f08463a0c4eb8eae88470f646858eb91d4e19b43358433105e0ecc414864308463afa6f0c36f1b6e37840864ebf840a1eb41ec8433065e186c74e835101a20f041df846f08da052c16f80a1061a224c434899d134a1c5c4014eb38bd612ec3754ea7865e20c422384450866272c4e489851d3a1a4c75e81c31d4e3aca75ec89511c23aee5e386909d730cbc30d89b912ea287c21983d9105e20c4336866b1d3a0d441e083bf01a22ef275bc6eb12ad3ad626586d89d5f3ac46148eb10c862f147574eb390520f5c6224eb192ae1e243c9895b0f5e257a757cb251d5b2bb43d78aea9d572a443d78a929d531ac45634ea78eae190c49f8b43164a2f143cf8a9115262a3c35882050e0a1b4a752c28f0e9d3a7e49789bb184e28bc3d78e9e9d470f640dc846e9d430f8449789bb065e081c1538a2b077e30ac2198a1e9d3f37ec5164e9d865e0f8c74cc0d906a139e639c8e791d322c1a0d1c1a309353a6e00a8011007d3a667448e978cce2b3274ac04504a939d674986b71ce93a4e39f85590e893a463c08e8a9d1f1e343754e8d808a144a745c7170dc93a266a38a689cf339fc31e8e7915753a1e3b685b10fb93a1635887630e7d39ee0e186949cf3288c1ca898d13a2251c4e98e790cda19ac5a18e7d150e106c6158829156a1d5c3c882050e1239ea73ec32f08660f6473e4cf199e2279a741c2051a15) (q (ReplayFast.packedGroup 6 0x42c7608af2821701f45838b0519662afc0858db90cb61df441c87931532316c0fc8eb30f2607e4412883915320f6455f89f712d60cbc2eb8add16861bac37287fb0e460b3c617827b096a0f0c09f86308efb01f45838cb315d228d45828abf1e5639ac197810b10423abc51a8b010e1e27d44d889690efa38cc75d477d8d7a27d44b48afb1c66204c2f584a909761bac4c7874f0f5a3b3c433886b11b22424268877d18cd3b3e2d8855f0fb93aee40985eb0d721adc25d884f0dc6219c38c8eee9cdf1ae44094db980fa2ba451a8b05157e27d44d88969021636e441c879315321a4c34881b9065e0e541ec835101a23cac7358c5b03f639bc0fc8eb318b607ec1ec8f2b1cd60e5419785d71cc63aec2d283c1085e3a9a72bc5d70bd5385e35b88129bbb1adc4274db9908a118c5808ae9146a2c1455f8db91e5639ac4fa8969159e37746474db99e560e544fa89b112d20cbc06b8f3d06a60f6454c883916023b3c6294cb380fa2c1c6dc807d15d228d45828b07021632cc41c8a990bce26c44b48c970c7a2b7456783d9072a0cbc2ee881318b60d446f1860303f63c0c2568e169c4f13c479d4cb380fa2c1c6dc807d160a28d41ca8b010e1e2c1c2f389b112d22ba41978e27142e3c7c57982051d060d4c1f1863d15ba329c556860f1cae32cc0a386b30d6a385a78fc07d146a0e545808ae9021620846538aad09c6285c307832f0bf603245a883529c4f01f451a8b05072a2c043878e6b136225a4574832f18c2389c579820506a61a4c34881b7023e148418182569c4f01f45748a3516022c14387839513ee045c0278e6b1e8a25a44fa85e718c21af47a38aad1e3e2b3c34885a30bba180c2778e270a4d3d1e2d98e47008a219c46c84d29e8b2c1c31e8adc9e8702c40864f1f8976138c78f8aac9e83186c6e44e57840a18f472b8adc9df738140e241ed83da3bea79fc5d519353cf61c98c449e77177c3014f3986121dcc3ef4f37896214e2290c0a50a413cd62ea86029e673b844094f2f895a13da779c39318c23bca717c3d91c5d3c7e2d98e8c9def1e04371407d999201f2776c6eb131e1d4a772c98f0dc93b6606c8c7c9d9f398c2d886909d7b1c5c3c986e49c772bdc3588aee9bbb1a4c3488189038616c46ee442388663b3a125c3d9049501f603e84231c76372431e8ae69d2f16bc3ae87dc9bc7050c31144238766378c6c484231bc63a22211cde31a8e108c50d4e0783863816434889a9bb31c4c0228f1e8847378c418843300fa0cbc085863d1d2e37642118ebd0bba204c70286030c0a08147034dd99a8e0e544be8e6b1c062e946ec4e9782163a5c6a388310866375a75eca8b10722b5a74bc39518c22e9473588311d2e380c22284471dd93a5e77b89909bc73a5c6dc807c9baf295441c8a64884710cc2114db98c7a3722211c44314ca20e4544407d80fa2b9c5728e3b0216108c6e44bbd865e0d441e083bf01a2064c5de44238c3628a455989dd12a226641978f2b1cd63abc2118a8d10722b8c6dc882f177e1edc6eb867b1585375e76f8b1710d22eec47c814b0cfa0f142ea81ed102536e62218a5e8d77111422184471e4a378c76f8cc710d22cf40038b7d11f219f42ea86070bd6131c27b44239d5e39ac795832f08660f6462d882f177e0efc1e081fb05be064c76f407d82161aec03e8831088e11142198423137225d45138a230bae375a211c831086611142238db9084639926ecc831088a111c41687b510d2226c219832f1db237641f183508847351c5338e031d7901f6330866d0cd625344ca89d9144e2b6c5588ad900fa39ac7958423088a10cc4348a8b113620e40e18ad70a421a6276cc1c30a421a5a73ecb1711620a1a4d4c44312fa3c9235dc10b07661aec6a38d89143629644e08f2f1d791aee197866d0cd6199c35d89b9125a25d45188a23143637442218b211d5e37846e38db701ae314c58b835303c23b8235dc66b0cda186c19786bb072626a455e89d1131a2aec52c8e6b08862c8473e8a8718c20dbc6e38db7107203ec1178b1715722eec45887af029639ee14383c49353186c2d6807d1606299c22189a9164101f6335866d1dca111403e46bb8cce19ac336832f1cf62af44e8898d157629641ca8443164239f45438de106de36dc41c8003000a02c405e8b1715720d4c40987af040a1aea73dc5ad0cce186c565832f1e5639ec2118035006e0dd44be4423872a2e9476c84229cf70e545d2866b0cda110c22284331af629a44be883911c239ec53288950b62392a797c831086611142238db9872636e455e894513a2263455d8a871cd620e455c8c611dd936e61c98831086611142238f2f16062a5441c8e09022e36e2798c1fb06a53cbe2d687391dc93cb63c486ea98c30cbc1f18c6093533b3c54a883915fa1edc30d85ad00fa19b433589a89d933cb41df49a993520e4c06b85ad162e2584197835303f63b8a03ec0d7072619ac336832f1dca01f476483529dcb035c1c9832f1cd62e941a981fb1dca00d401981229e5b09ec3a74ebd906210cc2228447072a39ac7958ba51d7a1a4c34889ad130a070c41c8897134a16c459e45ad814a028434c4423872a108c2d64f2b872a3a72794c3e710320aac1df4f278f6e3862792c447088a2c5a2d3c5a709e6144278fcbc70b121442715c3351c55042e0858e3594a2) (ReplayFast.packedGroup 6 0x20ba4edc95b0ce2276c346834d1d963db431b8ad49ef33b4410289e09edb19c44ed8f6c9eb30cbc5c8899d1eb21aea7bacb2114b13db67b68f751eef08147504f759bf62b4a7b6cdfb15613b2e31e8dfd15a90d363388395065e26244e68a9f154618f41028a9b06a6035c1a6495b8c6e0e5433889db12b61ebc41786bd1d9619e4735832f17221c3c54f89951d2e388479586471561276e31b89da92b7399456a895b18553da60c481c6915b042c4568f57876636227a7cc8515ed22b64188d47105a1ed44568dd5138639947a785e71da637f27a7ce6b072a0cbc5c8870f155e3a7453082051ebe3b444d4cb3d13513a26263850c9ccb3d743c4802d005e1baa6eacc85158d22b66a389c31d12191c1ca882d0f6a20c422284471a8e1c3c1978e650baa22b46478603006a13c453082051e9e3b446ea4f559daa204a744c82d0d7a3a24016802f1d621baa34dc69b1ed13b4e32389469d133d746bb4e7b95fe3a247044b378d661ad459b4e099a8e2992125c8410216382471f824b1cab2bfc7ab8a96849738fc1258e3f1caa2bf47ab8a949cab38fc7aa8f570e1e24f44e489851cd620c44168c850f5a1ed45488909151e3a0c1eb83e31caa38847af8a869c132104197810b1c123b4c73d896313de2c0c3268f6d15de18dc56c86471576175c7b88dff15ed3db63268f6393de258c4c14ecd8ce218dc56c4e7b82161c3c73d83951cd60cbc5c8870f0a0a042c7668f631d3a3db47ba82051ebe3b441a98b3d01ae399c42f881300921acc35a8253006e2cda7bac95713c619347b88aeb0f5e3dce5908a609ee32db47b7c41b1a393db61ca810b1ec63a74735832f17223d9c7b5c5d7102619d44a589d51322275c7ae8ac70f5e39dc41781471c4214c43134f69815202b43574f679296275c6158ac09ec70e543878f63040a3a0c1eb864713a6251c3268b6d19062ada7b1cac50c8e274c4a3864d13053b361ca832f17221c3c282868d0ce23d8c2ea88131d9a08147af86b30d6a3b4459b8f65807200d43034ecd8ce23154765834d1d9a26521a6c3951cd60cbc5c886bb19220d32765cecb13b10d3633886790cf60e54735832f17221c3c35d882f0f6e0d327b1c6471ec318dc5584ed395fe3a267448ac89d7f095c12982d506253a26338863715ad382675f8e8902160ecc7698d88966f0cbc7048e9d06a62cdc62c4f5f899a1db47404ed38a0a0cbc1ca870f172220c46a3882d190a1eb43da864714b222b47b08a61040a3b441a98e6701a23b4c5a28f249ebb2e0c7adc41d130522b64188445088e351c2ea88130c0612b427b8b7f11c6027c05188ad1bc93d3e1c98c61065e2e4470482051da20d4c06b898d1e4a3d3c7104f5998aa2ad275fcaff1062141475f8ac89e7b073c24d4ebf888e27a41978ebf0c06204c2568b7e9d7f17542ee8ab90c7a2b5a420c10b1d7e3cf44208d319c7e34c47ac8d7b1eb63d745444f5390d22c5c47c867d0bae3d4a7aec6710c6e2a2a7acce3f065e2bf44d2895d13d22a4c21983d91c12316c1a883c1077e2efc41781fb032602cc0b382df010e21a458b819b116a224c1438e4d02953d5e2198f5a9eab38c45494f3d88c620ec5818aff1de72aac7448ef3159a0e547048aff155625944f889ad0cf619e43388adb1e7a20bc3db8b170c662af42ea8e9d1ea72cf47a8c4c70bd53cf63388adb12ca27c44d6868d0d763d42779c3950e1e25944f889ad0d1a33fc5664ed7978e161c2884cff98c20114704867b0cf23b5c41787b710d22c5c44d8ef3038e16bc67f81249daf20ac71085af0fba157c7464ebf82163afc7a98841049638fe1ca838d1529092e7aa8d7b04963d6c544424b9af620bc33886790cf63d5479e8d7b0a0a1eb43d787b71eae18f471f824b1eb627244c28a87069b331c76b834c9eaf3d647af4f3d9eaa35ec7ab8393065e2e445df882f0f5a1ebc3db8f5d0cee3cf47ad89c9130a2a3c58b8f4f1de53d6e1ec8e369e7b0cbc3238f5b1e7a0f644848a909ec324245634f5d87260cbc7ae8f5f0c7a3d8479e80d707b20d4c1028a8e9ec32a1c4cb8ab49ebf2a2c4cb8ad29ebb18dc7ac4f5b92122ada7acc90915a93d5e3878e3e9eab0cbc3468afd134a27a4549839508660f647aa835107820efc5df882f08de05ac0c982df1df53d5654983d9065e3cf43238ab89ea720ec5818aff0e1e39ee75c8bbf105e1ebc3db8f53159a27c44d685050cf619c46638adb10c201247a8834d962e22c45dd8e6b072a0cbc2ea8e9d177a204c63e832f069a0344129814b03d639ea7a9cf5315991aee33886791d3a3abc35d4f538ce22b6c62a8f518c662af275fcebf1061092e1ca870f049538fe54a83d91c7d092e57e824b15253afe21984450886111c282832f105a1eb47a88a97152a374c549893d139226143878c850f6a2a447928cc7121221845c38a8f1cd6081474183e31c423d3c3b680490da63afc1294f51888620ec5344f4f840a1db41a986d301963b525efcbdf0fcd3d363db882e9e973b947a4cf4518b23d1e3b888169e8b0fa440d4f1f8ee63bbe18487e69dcb0f9c760c77310313aee25d8c869c6b0ad440c4db98ed22062659c33506de37842ed80b10bd9042e0858e3492131e2438c8ee50e9d1fee25a856509d1042e664810a8efb2184433410b80fa28d44fa89b112d22c141ca8cb3157e))) (q (q (ReplayFast.packedGroup 6 0x34005863712023f6e2eb85ec97b71ed45ed4fd991521f927ebc7b50cf220ca7eac47102da11b27e9c55b190d3f467e7846f02d631f27e7c16f18f93f361828db70fbd3f2e33c8bb49f9308ec18d82fc9f8f0f9440c4fc58b661a6275bc02f005a3ada7e1c20707d60d3a7e0cb3d162e3efe2248fbd9b6e20ba7ddc2970e9d3ee672d85369f6f3ecc40b4fb590261b1e36385ee99b31c2466c4fb390261b0c2f54fb186a61b3c2f94faf837a1a6266cc20519b13eb60eb849c9f4f00a40168fa69f571c2410286d29f5306ac0994fa7864e09e27d2ce5f113a08227d1c6b30d6a2cd27d0c13d0272067c0ed4f9f8f061d327cec5d5168d3e6e06c8f99899a13145984eb78eae1dac75b4f978baa32327cac77707e2207a7c9c20719b13e463c6878b00e93e3e083884e9f1b03c41af4f8b80e201bc3d44f8987ae0d8a7c3c41f084201d25b8c829083e10845b84c0990521b940c28c089f0b040c50b4f8382f20f4a7c0c2c107a53dfe1e782bf07a93df61e783d305e636ea7bdc21f0dc93dd6186870f0fc93dc61f981bb08e53dbe3698f6d901e0d3a7b5c557099d3d8e4ef8013002225c24c0c8130c46189c25887350cea15644c04b2f83fe2cba7b0c3f51ebb1ddc40c4f2b8d6a3bce19888129d0700e459e8e829dd30f941a84e85874a2fb2741c5871cef066458b4e2386de0b841b84e1f8bbe13c43034d4981960ccc1a84bad8bf606145d64bd18e4e013429444458026005401e43b59992110c72a810b076a11145348433065e2f4454a841d1c3e2aec7b18aef13de258c41b8c2710822b646a48af69c3f27bc4b18c3a9873139432a4bd187ae10cc1ca8e831c462a3c4ab89e31edd2d16052809f0a2627324c2c675105911162218a690886299c61c87d1088611142198e6b168a3cac1ca832f172220dc21586a30c6e19340988eaf17a22a2c49f89c9130a175c70f8b6d102639dc5484bd18c6e04c441b849b064a34745e88956987320dc2198e85127e272c61c8a869d0b20dc21586470d4618dc098894709360c9468e469b8ce22b121dac4431caa042c1da869b14cd388610283528d37110c7108a69072a0f5c74184331c4620dc34d8a8f12ae3dba711c32f072a0f5c3c98e229c430e542218e211d0629a45e88a609c470d3c0fc8e8a9c43110c53487d10886111421983e11c422d161ca832f0d7a08143848b9106a6388c0688e67168a204c45388bb0d6a3bca710c8370d362f444ab864d1dd12f4641b8bd09963175c31143b5886639541da896313de2c0c55d8c3b15290ed62198e5502160e546588f5d157a274c4a38a870c9a2f141da8e8313062ad21dacabd07ae0f8c1f083b51ec22ad441b8433150e251c4e98945131a27444158c2710822ac455b86751d0a38827b0c83708662a1c4a389d308563474192849b0d4e3d6e38b880a9d9b19c45664cb1886639546588925013a27c44e88c3b139132c61ca8433085639540858ecd1d063d8455e89d3128e2a1c55a87931eb620dc68e832509361a9c6584f6182163d76221864714d13d6619288069d9b0cbc7ac8ecd072a2e427acc9ad0c8e26327a9c7d10f793b3641683b707c20f8c22284470fa23b347a98e2110f224543de85310c493d4e41683b70b0a1892779c23506260942766cecb1ec22af2765c6470c662b6a764c70114553b160f3820a9cfb035c0914e7b877e1ccc4174e559992092a71fc10d06dd38062ea8a228a2f145c25984e89a633d5458b4cff81ae3202456c70511592fa65f4867c96ff12dc2ca850292eb1ae442748ad840a320a1a6cd4714c1092e197824b146626e44ba8a31145e0d3450f843307b220c44a7882f177e1eb43d78a2d115a28ac3c48ec8915b0f641978c5b077e0f040ff8207032639f21a6c24b145e25d449689b914660cbc085834d144238043238a23129e22b451584cb0c6e289c33a86770bae2c5c40985ef01a23b52456c83b12ea24bc49689bb13720cbc7ae8c2b145a289c2eb88131d5e39da1a6c24b1466042c41d8a2f069a22b45124b3791de16d2456c975125e24b44dd89b914660cbc33d86790ce2289c615863d1456288c2ea8813129e2c5c7578ed4869b28bc085834d144921063268f70869b141441d892f137626e41978841144617544568a2b1eba0d324edc4bb131303242f748ad90261acc3018831088e2dfa420c83b125e26ec6fe834d990a28b2125c10b049638fc6988e548497092c420810b08c639ec1a68ef316050d3608588ad069a3b34565495b8eb21f721a6c34d072a1c3c4ed8e231ef2253c323898912b620bc2238aaf1cd60e541978b910d1a3a747a98bc70b0e14342658ac492b70e54323870f1c463de44a78e6b065e2e44346858b166e19dc4ad8cfe9c4700cc01b899d040a094a67fc3950e1e3de4735832f17222ad44c68e83162e0f8c59e876d09923a0259bc647155e18dc7bb8ad293130cbc5c8898915462a6c1028f5f06a6399c59b881293b7191c4ed8f66974f029405187e493b70e54735832f17222abc74e8f6a92b73a747a9494f888a3d3235dc79d174d0d361ca8e6b065e2e4438784630d1a19e4338895b1ef21aec1a689db0f5e20bc74b894f0c7a3dd47ac84cb0d99253e1ca8ad3132a388c74146bb872a1c3c7bc86711cd60cbc5c8891f1286255c4a782051d0618f467f835307c6251c35d80d11d8a) (ReplayFast.packedGroup 6 0x61c1eb8587069e331c0f08c5f970e08ca034c06d127e24dc007800d001606cc62f80691205317e1bc842d18bd01a60d9893700da24fc1bc806907ae3912034c3ad12560734034800b1f8201b4034800b08be0bcc79083d29f830f3c790c63702bd01ae036893f126e0de41d6892b067e01ac034802b0052003c006800b12ce10a41f78f17026a06cc722ce4508dd3c5e49b832d00da24fc1bc800f001a002c07c8115034a0dbc0d5842d079e240a687c3ad125618346874ed3805600a40058139027a067c08a4c6b90622efc5f443ad8016003400783ad128e035c2f685d512fd0eb6036893f0016003c00683ad12a6191c6238966875b003c006800b126e0cfc0368117075a0cb449f8379005200b40e08c6b12ce3ac41b68471045a0bfc1378905048a049c06b897b0c7a240464b866112d53ac649b806d127e391621c896a98d724dc036893f03820cb41bc83ef01a60d3c59d8c6b086a10dc0e08925123e007c64b881f0d3215f47904be18bba19746464b7381ae38824b1c6671f2d01b603689628497035c5b9406d849600ac016806d1266100c1b149818f5e2d7a036c24b126e25ac007800d001601b4482898112ae39145f089669c971ee44704be1805e00b45f04e45801e003400589051302255c204806b00d200bc007800d001600b437586e90eae1e4c3c48eb10dfe00743ee8719105e250c21585b3079a0f3c4a9829d0c6e02540af49818766003c006800b1302259c2048e4511de230c44a800b001a003c4b382050e120dfc196846306a60d3c0b783ff00be0abc15b82571f563a047c986b3123a369476989531e2e365c2858e4a9e2f235442e804901ae133a769c00f001a002c346883b167200743f38bc70a1616d2722c00b001a003c4b3820506fe0cb4492891f003e0d4c1a78da51c8a3eac40686b50d662cd405980d1016225ec7698e230c7a254c47089010cc220b42c286289c8b05bc005800d001e259c2318925003e1d5c15b83ff119221ac3b6895f196720e44144981840a1c241bf832d0766118c492801f1ec20d4c1a783f71b0e2cf462c88671176223446c8da51302035c0658149196620347d586d50ed6129c2678d9711520c4a6d2c44b06de065c4184d878eea205a4c0c37f040a0cb4384834f07ee0d4c1d9888d13023386059814893030dfc7b0801f065a0d3c1fb8925102e1dd4433887f06a6118c48f898112a6338406e80b11c463c5a4c0c98119c3399c7d94981924a003c006801f001625ec06e80b7130218cc4804cb3865a247c00f88131e561acc59a80fb1b0d21c61fa8ec084c7112c07f836e813721c41b8406d80da25ac49b8cb3064e026c4a9883d04c5026e659837f065a249448f801f1036205c6d88db30e720fd43ab809b12ae1dd47e04cb3805e003c006800b005a0074661895717c3369440b4263805e00b413189570e4a1ba2131c00f001a002c40b87570ec224743e0871f1005026e017802d0e4a1b9a036c241126e0dfc196824b076625ac231800f001a002c4b384090136245c131895f10720c9c659894701ae01b431b8953188a17b42f983531b661ce41598be1118623bc1ff805d02da1a64093850b0b6d01b64a380d7128e01a40368fdd0ca532ce007800d001618f4480864712a61984418869308563912131c00b001a003c4b384090766118c1318953196625ec670863d12023f8e33088311f4f188c215813f079d3386007800d001618f448085dd12fd32ce1bf832d01ae31141a98c531b660acc39c8be110ba230c65981bd07fd32ce34c81270b66012a5f0c925123e007c72f88e103c2078c22488a91b6e0b9a131c00b001a003c13189668de70ffc249c859118d098e007800d001618dc48086471cc2251a04dc00f001a002c1d48fa7003a32cc4a9824b081224dc1bf832d00d601a40158029005a338409981b303961bcc17f84810636124c1e783cd053a026c5c1815f0a92255c380826304ea1c843e589430e9a16cc69d426385fe00bc014800f001a002c13187cb0e9a1d5c3f385a30b66246c27f85268de7003c006800b1f4e00744a9824b081224dc0358069005201b4016826f04f208b41b6842b079e0f340af82f1053a026c2a487210f961bcc4a185d317c216827d3c71f1f4d306641c8c1899c3092c204893706fe0cb400580f906de10ac1e781a5022932ce1258409005600a4005883b03ae126409984570229092e49b893b1fda092c4b5800f001a002c4b789671fc624641bf8ce11966254c4a5800f001a002c6a386711e6718dc4804cb38886249448f8bb91fbe20bc5df8cb299c325ac2218ed312a62ee44a5424b801e00340058967049625ec7f4864712a5092e4b5800b001a003c4b3896f07163f8c48c8443066a00b406b836d04963fc475e89568497003c006800b12de24644b5802f005a3ccc1258ce112ad3fc61a9822d005200b4102892f064e3fbe38f82729e67035c1c58443066a249448f801f06a6351c4178bbf06de0db40f081971b6e03ec58b8ed51e653fa64b5800f001a002c6a386611fd1215e22188569fdb24ec007800d00163fb466489189fdb00ac0168c9506c511d61b0847506c53fae25285369fd318f44804fe7821218127f2c33506e10fe642c88c707f13ba606b8ee89fc700ac0168fe188320d8a751c403079910c62188ea29fbf111c6a24fdd801e)) (q (ReplayFast.packedGroup 6 0x396e15e83629abf002c047818301ea18f4480815f0cc22ec46a38902877710644b788290776249a355c41910721aac3cd88288d57002c35583a311fe20e420c8829178a1e4c75b4cab82fe0762355c83908321aac193832510521e4c112835c8d57002c41c84190d56127a5b3c37f1979209e2be8e768a6f007448e87af0eae00c447d88d30d621c04642882f03321f745e386d30da21cf45af87df03c6156c25282dd10f2021c58b8cc711da22d40cd853716ce0cf472d43bb8016209c01d891d0eae23fc01888fb11a632ac35d8bc51222007435887010f5e1f746af86d316be1cf4642882f1d622f1c2ad81e305ba12940cc890310f2331c1dd88ed1f7132ae413803b123a1944326864302f225ec4b889011efa175c33089031962187c4188cab105900ee0058789122223fc59284210f1e1e443c180410076024c3288d1d1686060c4bd84eb0ba224041af83630bae089413685eb0a4e132c48d4fef981e25fa75bc22503060d8a420c00b10813ac600580911b7631344174cb7887225ca598c1e904652cbe33d843d106525ae333869092bf13342628b2e92af1f0437e49538c0e161c302494b820218140c68120908320ec4204947840607f4598493f83fe0cc41a9493b8206048249bc0d70d0d24ce3e68fba8d0f1c2c343492f87d6081c1ab492b87e6206a492c6771061247e6e4882c80d317740344687840a38844078b6e848b12fc35986d480db142c3f3406b8b46149a034c6710c0900be2e28800805b10f459f402b8ce220c2014c5d50c0d007e2cf874c801f062c0c68830801b0b8416a846c8017002c4ab8eb712be00bc01687170dd1002e007800d00163adc4af8eb1126e1a1c034893300da24fc014802d200611b417f82451236252c00f8729125e09e411683a71fe5007e036893f0d0e3ac4007800d001625ac801846f048a246c4a58cb708da01ac1588925123e007c482802b0602251c49d8fef125618444a981b91fee331c43386650aba1a427fbc00f001a002c4b789370d0e01b449f8eb1200611bc035846d0562091448d8cb712962414180802b128e24ec7f785d50e1201a448f801f10c221fc02480db0bde1b3c2628253045e213a7f7c5d51d6224dc343806d127e249448f801f020606d464683730c0e161c1178ede996f3ac449b800f001a002c343833906de041c4bf493b801e003400586871d6201b449f8fd112fd146619c85db102501ae007800b001a091448d868700da24fc758896b200611b417f8eb712be24ec116806b125e241412186d30d621c7448e87c110321bf44b385190f062012015c96b00d224cc036802b005a183c65b492f805200b43948272848b1a1c036893f1d62003c006800b12de400c2368eb70e0e091449d82d5125e401426486d903c2090c1198311117b2e1c45e492fa006091449d822d0d0e01b449f8eb108da0bfc75b895f005200b41838fef125d24ee49b800f001a002c3438eb100d224cc6e38903103240222dcc57b0b710916343806d127e3ac449b800f001a002c4b7900308da0ac4383846f00d224cc015802d1ff24014264855d0eea144c4b382451fee24bc1b0893b074e0cd448b811d06dd4016007800d001625bc8018ff90e0e01b449f86871d6211bc2369005200e25ea7fcc937001e003400586871d6201a44998dc71ff140267fb8966a00f249400f9009167a22ec015802d00d224cc1b08eb712d601b449f82d5062209041d8860d200e06e44a9500992d601b449f81bf0376254c306892aa00f00ac016806912660d8475b806d124a247c00f8c59167a238444b88bb0622090412283b1022e07142d3894aa00b003c006800b12de1c1c036893f0d0e3ac449b900308de249448f801f099617cc2f5816b1022176c2ec8e6710ce0db40f0884ea00701a4499802b005a3e22800c6990afa16da75bc00f001a002c75b800f001a002c036893f1d6224dc3438069126600ac0168ff706c20d8c49d83d7066a0dbc236830d125e0e9c48b810312fd3ffe25e8b309ffb132c6288ffb901a17ba4b5c069126600ac016836307ae24dc005800d001e25ac19a8ff992063fdc40d89669d6f3adc4b34ff7805600b47fac40f06c53fce48b8ff182060dca7f6c4c50bd53ade0348933005600b41b183d71d6e20624b5ceb112d61a1e034893306ee1a1a4b5c93706de03e4034893300da24fc0158029001e0034005802d06c60f5c23781b3026a245c081800b001e00344bf4069929601a44a9896b00da24fc5ff89369fd30c347eec5b30fc9379e1f58de69f8b0fac1a78fc1855a11b27dec0d1017d3c8602d83ed08e63f141884f1787da3bd60df846e80d3002c007800d00d225fa769c1eb18bd381617d845e9a1f08c41b64943865a0de421b810906dd0eb61008ef480d301a44b5424787da3a62035c2ff045a00a401686ff048e09cc4974069875a24ac03486111286343c4a385d5126e1a34196806d127e0de4492891f08720dbc7e881091c8a01ac237846d038a22a4702406b926e1754036893f06f2391421c8fd1065a0dbc0848925123e007c1f5806b162e2cf42638c869c8b19e4279860280d701b449f893706f210e41968fbc80d30cfc03683ad12563b4c1d582411a1e251c2ea8937075a24ac196806d127e0de4492891f005600a4005806b00d204d407c81151e2e388c1b886050c0e) (ReplayFast.packedGroup 6 0x41e61968370a0ef03fc09250138d6a078436947bfa0261efa641c70119051bbe35e86eea0eb16ac3da87dc9ebb0f9c7ae5073874a3e32133c32d04cd2dce1968b72a0e30ac415b8472a0df157434c506d855e0c42835c76f18b141a63d78d36a0cf09e413b81f10451418e3308bfca0b31edc3f24b518eae2d42660c60d198141061f78cf7865a0d4230bc7571ab104c630b89d30c6604c230bc6170baa275a624c83117bb0654302461793ee275c30b89cb208227cc62486790cf62f744f5883d015a02ac054881710361d5c1eb880720b2126a5eec9f713ae2f7482089f312da0274491881710360adc7e78c5911c241544e14c49a08227cc4eb89f717ba25b404e8923189227ac7e58817103620b44188605056e3f3c3db8195167d31264fb8617139641044f9883d015602a440d8c4910612f7682089f3102e157c64389d68c2f41044f9861720ce18444eb89cf0baa24ac7a8861713ae17544fb904113e627bc5db9063022e1a344b6809d124641a45ee8859167a238444d8cf7038a20bc16c906b08e12f761f888190eee1da43b989e313ce2f744f550698c2e27bc831904113e6045c346809d1246225462c81c520d241ae1c289c2a0d30fc440c82b108e5419e4fb850713ad418e4fb843d20c620c2832c0a9014e018c09e813b018203da831c9f70cf6275a830c38506e53b8e1828ee2a0bf036c0e2818d1e05417630f88170a5e1d5c3a6505b9f6e134282cc42b193d415e1c1832d208d41563db8d4291fb21e447e867e9d830fc47604cfd8ee6206415787de984b162c6124cf792da027421d843d162d2fee10c83628c2f275c2ea904113e6179c82a89eb13ee141c30b85eb102e12ec3ab871d19ee33f21ccc711008a0e645fd505593ae175482089f30bce17ac40b84bb0eae1dac4f186e313ee415428286170a0d41564f190538e32273a828c3df1031413e07a8362a09b0fc4236504b8afa162c3ee50498f5e3372823c439169141163db8b16a0871ebc60350418c6e04c281fc70f191540f6158846ca077321c4e9503982b60f4a81bc7610da540d630f873110593cc647885b698871c0c6214b859b1e08fa283c507138522de1988f308a0f22dc377850701f2029c0548103136e04d4064871713d62e144e7902b18fa274a819c4490f6e20ca7aac10706d23d5245bc6ef116e27cc5c289cf0a0e25b405680ab013a248c40b881b0eae0adc8198831105a06543d682e5100a27ac3da902b0ee22c5c4e98fcf167940ce45b89f3102e1d5c098866713be18cc4e99031990e40b625d86e2916f022c044808d116e1e243c989e713d6321433886671bf218dc4ef48b78a0e1b8c25d80f90152029c4dd89d30baa17bc0648135116e26da4ddc63d0261141e4dd89d30a0e40b2817c13d0276030408a502d8baa022c044808d00d234946fc89df0dde18dc2f589f3182f12ec60b88169377141c5c289cf015a02ac09886330c7a40ac4ef89f313d6199c41687ad1a09141e5c289cf0dde1c5c4f585072056274a283c6ef0e2e27ac38d89bb0dfe2e144e7896d013a022c0448923011a175430280690c0e254c692867b1bf2277c31b85eb13e6131c283881b102e0adc7e78b3d1e4e2c5a815c1310c6634044ef4123873e01140914b858dde02b40538719170a14b475d89d2a0531b5440783528b3b1e2c26d874d0b3a12e2813c3df14a540961938802a047103c1e650218eb21cf22ffc8110bfd407e0c18c2f003203d280ec2990ea540561b0835d0302405280dc35d2033102c2068074a02f0d841ae86e50dd206042b99015859a01d2809c87912294046333882d0c06162427b500f852e0f3417d874e9e9b0b5c7a6500d879e0f540c282bf00e9310e3ac8c42a01715d40c280749cb3178c72c50098676204a803c64d1a3a2f14802c411105131763ba8c5ca0070f941fa844d119631627fcc9c30026004400a89729fef20e4193880a9fe720bc5df800f05b22c5a7f7c027004a1b627dcc06112161de27c8c6c51ed9245e4db8013002a004448b4f87865a0de41b64f3b8b6225aa771c30b167d2dc62518f3a8017002c5b84eb780163e1a222c00b08891aee00586ba9d63002c7c84b6d80162db26fec00b1bf930260058c08975b002c5d64c29801630a26fdc00b1bf53a6e0058e9a9867002c6194dbd801636f2048c00b012136060058d80811f002c047403d801600f2049c00b012500fe005803e8083002c020471580161c5268fc00b1a3d1e8e00587a29a3b002c68e4d3f801634fa46bc00b11ad30c60058c30978b002c5e24c3b801630ea615c00b1855260e00589829727002c5c94c278016309a5a1c00b16852d8e0058b6280eb002c03a4b4180162d02592c00b164939de06b81c1127e049c7718d5f90be012a4b8c18502f20f42355c671105914de3078134877715942a6417782ee057201dc00b124e1aac00e808f012225cc1dd890308c200ec29b896f12e239c448e4971924e1d3c3d68b2092df0af414d45378832357c1ae403b9abe10641ae800b1abe249c4b786ab0832024447f803b05960d7c29b8911043e1aec195817b09290eee6af83bb124e20ec4b8841917da0d7c005808f11fe060c73b842b177225fa73bc00b17620f340af82bd1685357e1dd883b12e2249c20c83a508fe25cc7f7890300162ec404788ff1abe05e40af83cd1686))))) (q (q (q (ReplayFast.packedGroup 6 0x37ea619c063186536f60318dbc9b03018c6c0401380c6004a008c0630021005603180148e2b018c38a4d1f80c6347a3d1c0630f4534760318d1c9a7f018c69f48d780c6235a618c06318612f160318bc49877018c61d4c2b80c630aa4c1c06313052e4e0318b92984f018c6134b4380c62d0a5b1c06316c5013e031804e80a3018c0284b5980c62d6203ac06300e92d060318b40964b018c59250d5856e0fe2869c71d0f8e434627f86fca19f2b6c0158b06a19b018c0468011002a004c02086fca1971e0c3a850c980c618fc31d8074a06f1ac481b50c7859208a2862c38f1a91430e0318eb71052430616583629e0f018c00a8f06a17f018c68f87a6a02b018c10f8f7b0dd215cc80a50bd960210e4549501980c6406285dc2c92173061421250b781da0e941af50b58cce17545f188170bd634b4418881b0abe0b9415b8f00a167199c2ea8be31b621a4c62987391062003c17289bea163018c592874e9e17018c00a8f0aa15f05e468341a9835e06a2856c019002e13ac0398228a157018c322864900e942a621c8832a14f1d4c3a682f50535429603180130022005448150a380c619043218eb716d926ae03184e30dc61ba44d58575059601d2850c595096e153284fc01b0a8e0a7284ec0630a8618e403a4d07834a341a684c7071a11426e0aa83d2a1330a443a749f78e5227da848c38b146d414e41e9024914b229444e504787e240ee185846ca063316443388e11142261c7e6502b83ae1aba810c04d0c293386313861f03263382801c72910153e4e192849e9ed7018c40183251a393d7e0d580c69e37163c78e4ee9821e023a76dc10b14713a6e15d83289cc708e413a4e558b36029a728c831105a187c1728585188135ae3588d6a9c0f28e419a8a369beb159c2a74df18cba1a426f7ca79040a28726f3c63102f205726edc06f0cb1365e53e876b14f1341e062815c99e30e0c2168f1a99d31c0c2658ce8888b018c0088444997b163c2b185d0988b30f431881790ae21962621c063002600540088966987314a4295856b09d52f363ab874d13652ed6026827893ef013413b42f985f20236031808c93e720346fa49d387de274a1dac33f076927be1208e5493c70e5c622407d867e01f24efc383208d276e3b28f9293af17746f849d387ee400a1dac2410769273e3818c66928f00944a3495f804a257a4e5c33f1ca916760128e628a7714ec2ce49c3865e3ba24dfc0a11c0d26ee358902092ef0e346f3496f8f2a30e24b6c7051ebd23fe2558dda908f12c46f745978b3e165a413c7131b2d1bbe3588c428a0f029441342ab894a3daa0f6c2ab03d904c61788eda815b07cc4b740a980c6004c008801512ed029e0318bcc811b004c74d408b957a2c1c6928acc80cf12ec2f9406589761b9a031c9db00c627cc05689d680c7276c4dd80630eae274c033806513ad018e37789e300c61b8a033c6ef13c6022c4e787191386272c04589cf0dde278c09889d713ee141c03384e309b2274c05386150baa23fc1d28219137d019e09889df13ae199c37789e30dc602344238cf080c71bbc4f1808b139e138c25d813100c6019c4b68658814f274c4eb89c3139604c44ef80a9014e141c30a83a501c6426409949eb8886371a4f3c0c906bd270e4eb89c30262277c5ff89f693b71bbc4f1808b20a502b640b87570116273c37789e30dc602b427189d2937f1bbc4f186e913b60d82056c6ef13c602ae40b8757206102761bc8cbc8117275c4df813113be0274045808d015a02ac4fb88431a0e201a4dfcbb5097625b2045c9bf137627ac4f988170ee61dc409889f713be16cc848808a937f14144fb813113ae184c283409d93de27dc72889f7013a26fc4f389eb20561064659502b93ee2ed4098806300ce275c32c85f50a0d3d6e330869093cf04c44ef85b30262277c4b589d6813b27bc04e89f71ca23d6c4f389ea9eb727cc37789e3015a02ac41c8f5a93cf27cc4fb8e51176a141403389e720561eb458a89bb09cd40ae09889df205627da4f3c13113be279c4db89d69ca304c44ef8757011a211c4f589e70b661c34728496d93ae26ec81d492381960d4a04ec13113be27bc40b896d013a248c4fb8db1213627ac2d987710ee61c34044808b18b219b447090599e9a416284dc13113be27dc84d88170eae1bbc4f180ad01561c5c402509b8f5a40ae5f189d6976b275c09889df0dde278c81586e3011a27ac4238bb513cd41964c783cca05704c44eb85050dde278c38b89eb13ee141c8158612a08b1bb43a74bb593ee26de3338c84908f1bbc4f187570f12211a046c6ef13c61d5c3c98846811704c44ef808912da02744918d2d0d2e20b459e800f208902263358bb480cb023404580891e323abc40b89f318aa321c4db909b13d627dc25d85e70dde278c09889df12da0194491896b1e76199c2d98c8516e2279c268878911aa1bac8328b3503be088a84dcc8709761bbc4f187930ca9419637789e302621b8c375872704da184c8324e538e22394a84cc0f91a49425e06b837d06a142560789093874e0d82848c13113be199c4eb508f843e2e62846c4391f0d422e15982af04a142260648126892707cc112440189261002843c1f90be603241b2508585321d3a841cd59093d42062168850a0ff0e9c30780f1163141f6237847305ae0c4283dcda90bd5) (q (ReplayFast.packedGroup 6 0x3aa456251e38e2e478228fc0990a3e44228f0c5710e3a13a28efcc47152547768e48c2ca3972a245208c47159946c60d58444a2f7298c3ad8a648b2f2d0c2088c2888eb2a4462b8a9288bb45ec8b6845d003646c42cb81af002911768e5863308ba1b7c21591c90bf2116423a871b021629dc5418bb914e546c600c854b2361476e54d8ab3194e2ae28ecc10b150546764188aad15d2329c580517b88ba467426e917b0dbe15c425d87170e3647648878637238947660d7845922fa1184878868905e60bb416791d78c7201d28eacba91511474e55e85d5159945ee8bd919ca21f443c8de91991396321c51f51d1957a321c56651a9830646a28cec45d239647448ce517d812e45f28cec63d0c6617e436f842b0e36116423a810b14f62a0453e919d1505474638b845ca39f29cc08189fea39b43c489551cb88ba472638c8c2ea38f0d748e2c10b237b29c48dad15b0bd546be5388abf139628fa8d4c18506c5450e2cf801488bb11748a1862b235206bc230514388ba46bc8da85f909ae43248a191bd0dda3a928e0c9112382259a5c5c28f1716004a8dec1ab2379470e48891c1998600728dfc3e507be28ea8dec1a7018e023a8bcca7917522a3a852cc43214a2ea40545143a2da118222ed1430cb6117431e9178a3730bdc40b9132a2130bec88451b3a1e20d7a8a1d14322ee11828d7c5710ff646cc27451438132237c8d9845d0c6615c431e84bb09d210ac37f91550e3a450c418913da27a199c89c517d813211828bdc019096a46c28bbc097034e237c318445d897630f48be8c2d003246bc8bb8631035e196c5a191b9002a11742cf917b23770c948bf51b98c6e06bc04c8688a2ef10ac25d86ff22ee46d28dbc2f7102d46d661e8c2d236700648d8c631235f05e40d3815ca35b40641b151ab94c20e2c50651a985f61d328cec7af2339443e541910f160d469e58391a595f6468e62b8b00a2d729fc582916b14613b9e7738a50a343159425a84e6a33f2a045838a3313de293a8cec82f1506443e57d8b01221e29428cdd0f106c5466653989cb1481465e77c8928a32b29ec3ad8a7ca3272bec3ad8b00a323456c5398c8d13fd32861978ca0974b2e9449c518f8cb612ec8ba5179885612ec8bc4def9bde28e28c6ca69149e2b341338a14a31729ac1bf8a50a31312cc2814cd98ec233628c3c3a706bd147e28f91858ad6173a8c1c227059d2c46008801c96132c24533837915292c265848b10a2f710ac8bd518194f629e453f86cd14f945fe41c8806a2cb030c8b24997932e28ca8bec51f0ad613b2149c6df052545ee4189170a2f31bfc8ba5173861a2a3a17bc9b322e62bc2149c2f7052607da8bbc65b22eb20c48aa517395f21d6457f5171960a45be5798afb0d9a2c028b6c2fb05e61d3a8b5c9ef149945a641e8806a2cf414454c516582ea05728b1c75b0fbd458609c813b02f603da8afcab90baa2b228aecab914962eac508515b94e6175453851598cb6328a8abca91188e29228aacd6d160d42ce23390b2a2a7026404b836301ea3a1422f5151960e2b343338ae6a28b4514562514f96022b243338ae2a29b2b3c6438abea2872c045648ae30cce450a8a5cacb0cce2b928a4caf5145e2bb457e8cd91495451e57c8c8315e145163338adea28720c458051418d621b5289fcab5156e2ae43668abaa27b2b7c57086cd15c944ee4568a22a2732b2c5628ac90d9a2b1a89bcac918ae2b1a89ac32d06d944ce8998b02a26344c4526513395fe2be43668af0a263292c52486cd148d44be2b584e6a25b0adc59f509b80ea150c6c0502b8e9e1e1446b81a5a032426a062c1a5018a0452220c83d205510fe21f8441162d44ae10f83a306c9260e3268982a20f004c8835129864e1c7c13b5127900e200417482bb0e4a0ca2892cc870bd6175c560512389aa149c2b184b8a1e701d487890f2a24308447314c1f8b9a307a88ac60b2229447e10d8364a23b23442294e0f8286383a88dc39b1c6d446617b823ea22f30f429351158e3226aa889ca290e1e2b8a888c88d0291443e1f28da2a0fb22fc83e510d863609ba885c3d9150544261768806a20f004400a8926a20b03344a351039142219a880c011008143fe1eb835e92ff0054008801312fd43f60c180f48b73143c2dc851299ab0e7c66a50fb85860caa87cc5910a0543de51a8a5119c62bca87ac7c5114b0c7440242db83c20b6c15388a485d70bac1954e4b8f76392a744cfd31d1143ce076835e88cf199c40d8467177143c620b841500e9229611988a5041543be2088b28a1db43b4500838513f943b61ce838b14a943ae41490e78c9e3ada14fc2bf053d1e9620c835d10520b2c2ba87a4a1cb253c87290e721d31ed44c250e7888e3d267728f48a1cb253c7728831177e19dc7a4c8e11e910a5614a8012a1c70f4c0d3815ea1c3101c20280748827104c2088074a1bf14c459f50dd8822347a65ac35d196a0d8a803c837200d436e4178bbf188140f615b903c9f830acc7e050d987020cdc1178464a1af057c03a81a708220a341e6500b95e21c24519406380c6402a806c0632019406e031901aa00f018c803501780c6405a420c0631081002e031800a9d6f018c75b46bb80c61aea758c0631d612db60318b6c9bfb018c6fe4e6580c63992604c06318112eb60318bac9853018c6144dfb80c6) (ReplayFast.packedGroup 6 0x12ec11391dd2371089e62282a10c6205642b8910f0a2e18cc14990c90bf2361425d86ff22ca1c7438f915508ba006c11391bd21c20c9418b80150f8e16842d187f9093606cc34c8adf24562b828ded1b72456455c57c51b7a28a48da622d10f0ae20a8425d8c3d09da1c7462291d10c7201d48ee91b6a21f0a4c88790c909ba147c8bb910f09ba147c86487170dbe0a8431891dd02b61bc4913924f12cd443e38b871b0e321b7c15085710976468427380190c6205e491d9251221e053c8de523b80ea477491d5257952a0fbc5264d7b9af613d28ded1d1237a2ea490352558d4e126a929cc471511493e00e8c57123947a63b08a8ea38f0f7c54151778c5e3dfa615c32521c20b3a248d0e107a10a868f4917724a612ec89f92550c6e47a48bb8571052612ec92b82a1108a002c38d91c48543494c92a8637194a12ec1498571249e006c8f4925705421b7c5a18b9318560b3c1908491238d495e316900ca4ab47a492984bb22ee48ee8e8923b18ae486a8bbc57123d21c5c8bb51e9a4a618f492a924f09ba47a292ac62d0ae20a4c8065253a49e49463768b14a48b4914541524f8c5a15c4149900d0a3d1f3e2cf87cea49b49346a68a48a49b35347408a2ca4970f3417484969c0f1b7c26d90e1062e01d20bbc31f0935053e878817706c60d740a783a501e905de0bb8e06a4930e2452c524794d6323450b524597522a62921c7590f5e273a920ca3f040a288a91fc10320f148f6418922f190a488a91dcab9190e2b2218bc289062d48e65338439152948de5478bfd14c148d61029036961f2c3c919c3850712287a918c2e9079948be5488bfd14c548b653184391521459638e9164a45745046a68761228548a657b8aeb149228b4531820516cd489e14681f6923322b450d43cb9232244448283cb1239450e8a18a329bbb3774663522595fe1ebc5835223a17a2992905c29907a9361680c8d85235947fe2019072a3932a3c3b08a90a33f040c091504f88063a148274ca58132329228fc51f233e18f48e4519f8a3e1c5c38c8c2f0c6617e438d85710dbe467c8cd810b23b229bc53b8a7d2416329a8cfc7170e36467c319871b23fe325465a51ff95022c1c5668a971c222b9a8cfd19f237f206c8df91ff1471488640d88171a2a487e3ad921d94fa2ea454950a5811e429290dcac7190e2ada907cabf1c6617ba243c361090e0d8a6bbcd77241e29ea90cc0c906c5485e508875b141d485653e89cb1495484e0858a7689eb13d45415211887229b28a5d14b160938ce7198abea41f321453e4317862e0b3a00fc549003d483653b920b8cce29ca904ca5107222a62903ca87190e2a22902cac72407323450752018fca0ac43ee51ff87de29b25c8cb91126147f670189dca3f729dc5d48a8ca3f32a1c5d48a70a207440c1045173a2e628aa639c33514cd147e639851ea3ef2b3c55f8a6b1f2e285a8c8d19114a50306060803c93370ec44cd5181a2e235dc8c051e194c2298c53386cd14c9396e1d183608a3f147c72d42f58e9a0bd43a9504586fe0e5c4fe4f739ee629e272dd0451cb544f66a38a7c8a6f2994525837f06a1076e29b81390752076a72dd13d23c212ec61685f921921bfc8fb86ed0e9e0afc72d51f7a33e042c53c8def1b2e1b628bac21b06b941162b89044a27b478425d851f0dfe45548ba913d229d47d6536843914a547ce1f283c2a3e32a245f18a8ca2cb1fec3e0874c9c0f45941b1490d921a381a8f7cac715c2454c5dc51ed888629628f5c7c9063e45a28f4c65b0976467637f915522eb45d48ce91a79d722a028ced19d0886469a8f3c5fd102535ae8aa8d6b1e532a045818a69159a285419a84431b4e2d226b5cf2915de35ac57b4f299b4e2d148cb919d1e52469e8d38a78a33b46745304f29866a110c69a8b211c5636947948bbf07d236dc01a8b3ea34f35ac53d519d94c6367c6a6516194f210cc547515d950210cc54b515394f610cc5485143840a293a639c63d1859147e3198c2c88bb15c427443cb840a45021e4d179103631d468a429388ba10ac14984b50a3e1b7c26c83c9168618dc2088c2923ce211424182cf079646721e4c2930a3e137426c86df08ba450c63984b3096a15c425d91e723d2006408a863900ea10ac37f871b00a60f248f1801508be1a048d386310b461a7c1e582cf22a611f48b0915ca34f1a048d351e385e60bb416743c988560f24318865b106245328aed14d105e478c3d7915d159147a6215865902aa4676318865b2339479e38b851f88ba0a4c8a184bb0a3e479c31e91b8a28712d43a9916d162a0f2c31881af2285479e28f84bb227f44fc6439138a3cb00548d3c6ed0b41147e14984b508ba469c86491dd0a3d463e530837f148d147e8d3863d0976117414984b5096618cc86484d718e6006c21586ff0e3e147c22a8405064a00543e39155231e45d431885a10796168c16781f9044e41cc8f191412289478e5168aa51d1a283a28fc8430a3e117a8eec2910ea5469e2b891778e3a13b2822c72109d10a4e8ee863d0c66117421591e30526115422b91e509c64114135897f220e3d8c333919ca08b469c8ce914f105e1ebc563866715c10a4e8ee90c90c6611742b891e5208a0a4c22f8c73835e45da149c099012a0a4c3448c730121479622e91dd219218f48f184bb2372411614890449d53))) (q (q (ReplayFast.packedGroup 6 0x4cae5468bfd14bd4ca65068c8d14c1397672e8a50a64f20f418f87810f8a200a48dc011002a004c48d456f8ade1742992c321043a2ed2991c4e100e94c5e59a889511aa4c5c2ad85b309a12f562e48bd4a64303642f6531f96064bf457748658f7621920edc04d03b541a63ac9068a1af005c86b4cd58e26335285bc417216d4c762eb86269f7b0ccc7de4c338c7a30ca98dc83717ea3472818c64b17253c8e7f790309cef380c791438f871e39da790c1bf1e412ef62c58bbc98f7380c63d4f5f82b63d7a0edc60f03b53fce0518ff29a733fbc69c50d7a1ae05824c3cfef130d145e05185169f4b00947d2524b88aa492a98cc70d0281430e03990c293df0cfc4f74c2b80e630aa6c2c0731b093dae41e8f6a9f7b176c7de4dc580de3712137c32104dd46ee3cd91baa3e70cbc8f950bf8aea42fa45bc395116d35ee1d98d7aa4a3155c9284b09867e2c2284fc099213d3fae2ab8feaa03f17e480f4e65907639921ddc4b50775018e1668062976b0ea45da53178baa314c34886990cd2070a98ac0a1014611ca989c7890dc94c46334930f83721a4a622c78118894bf63c486e325fa1b92986c3d9013901ae277806a9c27457c5648a11229e384a985cacf1506285c54c92fb14d54c2611086e4939f1d644e75307901614242e74d839b062aba982cb2114e52c4e2f08b12a607086480b53018ae21b8a97fc1f906c9424e10f909296c308645b052fda34224de17a80ad0ea50e4e1c98936a5f710b419a838316914be62ea8fb681eb030c0ba80f4a5ef28d47158a1aa5eb20445aa835ea5e729cc5418a5314ee2ffc53652f18aea15b440552ef948e1d6452452ed948e286469b8a3a8a3f147c614cc290c823ada975cab7158e349457052e98aea1eaa973cabf159e315450b4f739ee62bca588c01316214b962658aaca5c70b0c1628362a5830044960434da28a0d32970c1f1007d38067008a24a5bf303c51251eda3da29c296ec2c30592126a1bdc37b149942be8578630a56f036495b52db820e0dba96cc79f042e1baa28fcb431042147a96bca91070a298a96aca7122b617b2969ca8718ee2a22968cc7d14b54b3e31c8eb0a59b0874747516d997e45b2212cb41057e1092965c1a1035604ea964d179102e206c6cb876b07be2a4a963c109254d46ce1d191b2a58b0c8424a51c3802a004400991c2a5870ddc1af52c18026005448852bf8752127295ec3a3173a05ec1af52bb81da461a95cca89175229ca81cc29120722ccc49352b781a2257a95ac76d18d94ace0c481c48b2732f42e885930e9940e61489038a56319042098828a55f190c59252ad936e2902955c611074e03b40e98b18a5530d1c36a510da2ea01d211bc23722194a9e1bf8c64a54b0a640fb40b7816e0372951c41522e9213672f884d166949ee3c2927aa543206c583529f85220f4a94ec2e9100d068e0d781a285e70bcc1e7529b8baa29627b1c0151ec5371646b87c51b894a668708455093539a67348812a52f005c07a426f8746086c137529589962d12949c3d9072211b2948ca73065e2902947c80d0bd54a363bb86d30566206272ece5d14714a2e62e880d1ea14a261a385eea50f0c9c1d1883d21e2125a636c5f30bd6036463652738f0e49ca942c40b22e94a0e1f388188b73217c47880470b714a0641e8b9c841f083c14782cea4ff0ea40eb849ea4fb152c4c9527b8a86407293cc18300e93d7e7948f5f002149de03a901903060d9293ac1a50a861d4a0d2c1a500e949ce20583230522086c167527181aa0482937d01d1aea150c870402d887600b263dc061167a23cc58b85b718f549b62db8690a4d7012412b5261a1c24982934c1592019499e05080a308e13c2e0088f0aa4cb23bc2db5263a03249861e783cd02aa413292fcc8715853a7e74f882f05ae0b84128504d852201d2183c307209949762af881689270af4249402d925600b292dcfcf1035496626687750da149462c18fea983f20f40eb8c1ea49f0cb4409523b91b6133a91cc39b073a27e2915c6371089489e5328a1b223629528f2ca7d164229928ebc0ed06c9474651e837f14ad471651f837f14b146f61ca839f13f546e650e838914a546766648a50964f101459351778cb63d3e57e8f4f160945962ba87a6a21f2c7c52850f3a4722c12832c22116853f7631783d29f77088c16490649e53056c7bf83cf0c62432468381850ace196227dc4fb01253c1e0a786ea9c0f10146c792269bb70e948794db980223c1a6b5c7c51f75341e31a91d6988b15243e1874c82ef11540bb47f987ea36e22e9c3f51035147e11086ea8a2f238445c831289cf01cc6ed445d879e0f4c179829c88530b24214431794a20a866238a9885274514579419d802a0564318414f833a18f42b8814f09da1c74149851f0976494489f414f833a18f431b82930a3e0a8425a8631003215c425d86df0e2e1c6c8e2800b029e2112149c19d0c7a2d0c2b884bb062e30f427691dd05250c5e0ce8b43082218f431b8643054215c438b87191852174c8d084e7108a18c42598e0702b24792113caad15d23f74580419d8542443c113851f24a215c425a863102f2341c00c815d033a04fc25d86ff062e17d42fc863309ae45548dc871f00a604d48ce91451ad6361c7944317897613b4149c71d227d089e1498c45219245dc622910f2192) (ReplayFast.packedGroup 6 0x50c431b865b0c5a33dc7c08fa59d5a3dca7c0c7011b1133de32d92b70cb633dc19f8f811f4a442e6bb8b049f4b196c6bb87590d62196c55f89b113ea29ac54c8ae922de2a0c26684c5190639247d24cf79f0233dc95b4f819aee2bea67bd4290eb21b3467b8d771532442c528462d908a18b49584cf79f022adc4d089e515ee298c96b8aeb149233dc5b34f819f024ade5798ead10593e06a1486b116162cac64291fd157e26c45358a5119ef4adc67b462d8c5a2d0c0318f80a5cb2afc9728af2a7db4fb455d5437a8562bfaa1acb0128672a4c5fe8a64a86350b4a17c63d15fd50b632d863d28572c1c6428af8a853321458254278706284a4d1c7871346200aa12c2c7059a126aa11d42318b2500419c8b349623005458854239fa61f74a10c55f190d507e38d8f7aa83b22d4142541b8c72341ca0cc21d16c5413e201904f27fe0f3248ec0150022004c48e5417870a296aa0aca1f073e2802a09c30311c1345e8258d170fb94e163939384a82307142384efb861a08c477d8470a57f018c9a34df583964afa6f3c7230b9d05760088df51bce00440ae854ea81f1e5c4024c4b957a312c55c540d94fa29e46618a80a66f4cdc2f541f583ea08fa986c1f926191a3e34787e4a8171314643540987ea207aa03ca5b06fe2902a02ca6506fe292a4bac8670d6e25d2a01c6b126694c5e1978c770d6e1ae498b540190ce316442793f5020e388a1e1cb35109e3164448827f07c2052c1e153179db23abc98b8c8680cb30a45a1882100ca321a9ffc2bd05394ff610f83a706b94fee185875f0fbd4fe65d38baf0fbe1f747e98ee29c331ecc70c53f78ebe0c243ef53f591c22cd4083895285b70f6462d8e2f05b60efa9f9c039006a00a44c853f18e1a1c3c51053ef899631fc2f781f9279f03247fa53b5898e2cfa764cc3515fa4f3c5764c35986a3b24518458d89e616329d9d3b315fa2bb43838aa6a7674ed49d98aa8a7db2aa42658aee963b2acc58e8adea04330f465e91172042148a9dac70127694fae19a8fb6a7d30e1454753e796c6087403a46698cd23f9a586c3851619445e65e9116a7cb499c7718b3d07b611b2935c3db16793d96186926a9e0f00d468641198baa34b463e8f35191e3d9434886930af60462213c7891e0e4c4a0bec497093a438487882cd02fa109a08cc189023226fa9f1cab7156a216c55e53e1915a2a3a7d2c385066a10b428c881306da3f044a390131f494efe2d984f302824efc34b53df8d6237ca9eecae115be29144568a28a7b72a9c6288aeca6b74d6c55953d9956631f456153d7864a200a9e3c7f5278d4f560268272a7a71e8c67553d1937a3de44dc53cf8e1228ba860c063218148fe5668a15149e29a41cb923e96132c245858a4ca123411484889fa971f1c647944b6587522e3a0aec0710a7e023c0ae41b7836e1482155c2ab16ca3faa9e6c55b0d214f2e57c86b115e13a3e1108e8ea79320441e053c785d21d3a9e2c7a3100a0b0c5b153c38646086c13c4c898b463222032c22100c94f0610b86e4a77f06e477153bd8eae41429ddc32304f20b2c4025371a1e24dc29dcc3a720294ede5788a4f1f5628ca9dac70d15454ece3818aee859f2bfc3808af084b70c8424a825b059d4ec657f8a3319162a5a9d7c6db029d451e8a38afea75b329c55545458a8a0052656c1cb19594eae57b8aef0ec22c0a9d4c7070e1228829d3cae1194e2a929d2c4fd0a454e8e8d6840b057a0f4a9d0c7cd0ea94e7e54b843914d14e7652d929b0c054e6e564915f0c054d169a283d4a71b4e3455c4d37960228d469b8af2a7330a443c3874e9d5b3ab457953978df220129cac28d07a538de54c8e3714693d7e1798f5ea7271ebc4dd45458a0215129c8ca9d15422a9c4db8aa4a71f291c1968a60a71b1ebc55b4e799cf22ba29c5c0f506bd4e2631a9262a6eb2b3c535937514a147de41891f6a6f74dec5835387902e2c1a9c2cd1109f713ec26c8092a70736743d153818c6a49829bfc5c510120c9468351e99b3e48b421c91e8a6fb2af45788aab149e28cc1c98a14a6f72a5c534843923194de63c08d6aa6ef0a447588752a6eb099c50b53739e521b8c2b48074a5374a6c52d5097865a425a905c00f08dd3ca637482cb0dc506760ce81591e52482c047419d812a025c0ce537184420d8a9b7cb010ed62bca9b6c9591342279459f536b92aa26744f08b3ea6d3293c534832d149e29a450a936786fa32a2179c2f307a54d96405880105de0ca29b1c76114914d8618e8276a6bf035c093535d80c2236c26845d18a5614a42b585d0a4230dbc7159210a6b72b7c5718aa10dde2b829acca6f1fd228726facdf50c614d5e1bc838114314bbe9778a4a98cb0de4632535594c2298c3ac8a64a6a7190c5a186bb10dd13b62b984eca55f4abc958527b8672213a815c29926a640ac3e1801302b20f4c93d9018a6a71f1414b902aa6a3070450b534f8f2a35029a6c07100de1e9a9a5c06f04422d8a9a4d01920360d7c11080ed00e906963c581a4a68f1bac0a786e4a68b3dfc14e5343886a0c14238534190ba3164024820104ad4cfe0839078a67b06f434944698d2e20cc23487e4a6770c143ef419d8a960672273c4e725d14ce6418882d08561eb46de5337a56e0d3a99ac32d18ed4cce1d19014a6631c9c80a532f8f2a376a996c18f1a69)) (q (ReplayFast.packedGroup 6 0xea465284d5219a115c0c044d5a64a01341d48ca509aa149c25d818108ae05cc643897e89ab0ea402686f916b209dc22b83210303013412d83a9194a11840e581ab0266023c070807509c215d44d24139821e01341d48ca5007a120c2428277176a023496581ab0c22183c099883f030208a411b813925c2096e27e84d90a4d08de03a86bb1a810606037821d01ee42b437d8526821f01341d48ca5007a0c9c8948bb5047202340e5810f030201bc16582bd0592096c24f92cb107220f430786588303013401e8327075244a45da8239021e072c03a822902724b8427e84d90a4e08dc6fa849f0356060409942378fe6269209cc3a901c235ca087c07100e6172411484e10f464e5c293403d87520134087856b0e423294890901500ea00f41939129176a04e404681cb0266038c11b84fd25c104e62e48b410f8e15cc402403d8e4204e4071803c827316842b5901500ea0ea4026872122421354671813909fa470226ac4e109aa470209cc5a107520134390912119c6470409c804d0e42183c3088ce3222e353a2d0c56b202a01d41d4804d0e4244842b685a101c600ec27e84d50a4d4056390901493ef15043a645bb959a304c56d456b821e0ea407681d11b2908de1d4804d278601d41d4804d064e17244fb852709aa00fa09cc2370ad6043c5b281cb009a0ea409c80f10e4241c46528015187108de087804d075204e40718b65039615ac11b84fd008115ae2b5804d0e4213fc29585bb00ea405610d8321176908de10882370025363e2ba86528ad70ea4076844583a22c62137c26f00e9076e6e48c8e8253175c2ea8ac0822b15b403a410f82520ea40268721194a043c22284ff03b6038c08a410f8e420ea402691210252043c0d581cb011e2c6427e80ed0a5614a42b590f1258a01d2652c23b063609da5a0c4ff0b76149a493d1cd09c2338a094c7210251247e32e806a825304a401e45a18752307228ec099012a0c6c13b80a70929076e1d4804d163214ac29481d10ad604ae878911f00e900f61d4835f009a04ac13b848b16321844099907f06360c9c1b08211080646cc80a892703b611140878ca50079076e27f91170dfa1eb42cf90af123d04ae1d4836104220d7c20191b3183a013412c812b1632184411d86f70df6448c6c78d7308c2023424e85bb107e149c2b9851c825701341d491b306c209640eb81cb06be123c095841703b6307480a8415080604c411d86f70df6249c0468b411b4240842dd85a10a4e196c25d91e11062110ca06412b809a04ac11d86fb011a16ec2954f8f803204526c7c3a9009a00f49708d95091609da493c3a9009a1c848908d8f124e13f489191b29b1f0ea4390901515e601346b98c1d2366363c11d91070b7613fc29585270c1e3bc625d914c9b1f2c1c5828721225209dc58082ff06361dac38087df220e1eb48684d73821e072c6ca4ca589fa448a491c3970666248a4d2c7190dc501ae6438cd10d2212ec03548bd8bae2b723e7c64b1d6d0b561af901b01e60b2c03a42ad83c20b541568233117a0c3a34ec95f0bdd1a2675886eb04420864853862d8ace01d227dd14519090196032917683cb08b437e40658c5a07940328aff09f6260c5718b0115ea29944d289e90cb620b44188db30f721eec43c8cc711c64e6c34e86890d6e13da344c95d134a457c564869d0c0a389c35c8f8e89f750bc032c62d03ca196c03289832855019632d942b285a18b40f2865b00ca35cc53540658cb63bc4344841900ca196c6bb8c851a7a2a945168389156e196c27d92eb06d220c2032c6890cb63bc45568abf0e3201945674689a56e196c7788d77190a102455b8a49154a0dfc19684fb8cb61c646528ac70f9e175430184ef0dfa08b40d4836d0d1210ac6c783cf02b613ea95bc65b1de2462c5288aad065a2afc5748afb136225a435e84630cb61c646528e33159e1f3c30184ef0dfa08b41b6842b262e2a0c20481a9079a0f3c5c28d8f0d12056c6dd9384a21738cc3348acea0eb03640b683509de314147788c85274d3bc66538ae88317062c0c4836e8c5b196c7a7865b286e18dc3164b559f9e0d42316c1e50c7a18b45768af50d622c04532865b10621a768af8ac90c0a0da4409462d8cb618b4231865b23fa1a746428ab715c2298c5758ac725d640cc2ea8c8d020e04249028ef114920e945aa8c1c9de3175479d89591db241d43b78b3d26da225c77850759342256483a8b1726da3b541038b2a8d3b26c45358afb15e62afc7198acf22e2320c647924703f2041c34e8a511d0a33de5418b0b866a37fa34eced912bd18b63808cf68af3112c96341e58cb650d432d81e5247a2c1a0f2c62d0cb61a740f2910a85b715e439e41e5961618f438782db0d021a0c32d8d77157e25a44d88a6b09ea2bec54c8a83159e441c1c2833518ee0b4435c86b706da0dbc119810703c90b6e35e865b108a30a416d4b0b8cb62c2c88552b1874e4cc2838c71b27713e0638d9014961718f435e865b05b630a4422868d0d021a0c6bb865b157e25a44d889f514d613d457d8a99150638cc5679107070a0cd46468c7705a23f441b7810702123e0216dc90d161635dc53584f515322a0c52882db06d91a7631685970d3a21127c0c6b90d6e4fd44278895198e07143d88d1720e2508a316c65b286a196c316942a99ef2bcc6428aea8c5b) (ReplayFast.packedGroup 6 0x23847a590da807700747858015002600449cd80a900763c641e5872b12060ed4417472ba73602a4395891d079620bc416842b108243bc5a18dc88de70d4c1a7816f056e1bca395c3cb003a3c2c008801500264e6c054803b1e3220bc41683b51206102439592c113064e147b1472b803a3c2c6dc8011002a004c01d8f190d623eac456875719662c421e5c011002a004c9cd80a900760074020808d0f5a1bf437f872b123a1ebc588871d0e2e246c48883cb099630ec4bd472b8f5a00746dc8011002a004c9cd80a900763c647fc897f065a2104085890312ce2d0c3958df90bba21b4409539b8022004c00a8cb712fe00ac5dc89010c6e3d8a9cbccb7105d4b869e685ea9fcf1e043a74eed8f123bb2799c5dd0ce63f9a00ec01d220d35ce6b98b589b1b004c0088f19268a057c037840d1b19007600e80a9002a004c0088cb71e6542962ee86710c3e180c25585389e674e5c48e8f3318864b847b1801d0152004c00a8011188e3c644bf845f005642949c48900a72f4e6c648939716214e6e00e80a9002a004c0088cb69e67004c008801512e600749708f63002a004c00880a9087225fc0158f32a72f004c00a80110082023438f9331993e1bf2970c01d1eab4e140548015002600445fe8972803b00540098011003a4cc44818d3d12223d547b1910700764b8462153319eaa3d8c88393311ff1007678c801d1eaa3d8c883882d270b199c4bf401da20e004c00a8011008202343d6801d123a1ebc588871f0df900767fc87ad220e3d547b18db9002600540088041011a1bf438d897f003a2442998cc0f12fd4c8e39c89bf0d253d567aa897ea63b1734394852a9eab3d5488351c3864e1ca46a84f559b72004c00a8011008202347aa89010c6e310c8e1871b1ff21bf43d69333105e2c8478c842b12064e047de51c3802600540088041011a24448e1895718ea24724abc71f12ad3d5633885dd00260054008804111f6234c018808d176e00ac4168069032a1eb417286fd162e3fe438d8f5512214b1e81685ea931719c45fe46db802600540088041011a1bf49d786db131542d638c86fc92cf01bc14890b08e573d8c008801500260104046897f0dfa00761bf85790dfe199c19680110026005447d88d3006220b46db872b0a0a1c74390801d1e161ed41028b1706a6356c7818ed5102639a47d586d50bbe1db4267472b97fe02a433380110026005448d872b0e3e329c00e472b8d7a005400980111e161cac10292c716ce259c1eb8b3990722ce2436c0150022004c1bf897f0f5a010404686fd0af242d4481832d1b6e23ec01892c10e2e1c6c38c801d1e16246c3da87af162e021c48e887d11ce42644368d011ec521b648e880d1a0e37e4015867100d210e46468e27020e02a4436861f108222dc29c8c431b623d4406e50998f1a426285ac32d1b6e1eb400880150026010404686fd11f6234c0188d47088638ac2c585fd1b8e041c58b8087102622ac0f58ed504664b0438b89ee9f7b25fc7de867910593ef64bf8579123a0cb498b837f0022004c00a88fb11a600c47de837106da041c2248b1703361ae440985fd10593ef64bf8579123a0cb498b837f0022004c00a88fb11a600c485a86b91a862c5c0cd8107254e38ac2158903268a04fc7de897b105a19c433389010c663d8a85ad3171026177485a8b170892388c2fe8834a62f177c70b50b591ce204c63185e103d2066a482c97f17c61eb43338ff91b660044009801511f6234c0188041011a1bf485a897b20e6245c6468103071634bc40885df0bc20dc42c48b17033608bc48292e10e364b02970ccc325c22c42963c91b258e25fa970c011002a004c020808d12fe2f8c3d686fd0e3a246c4b992c797c62ee417286670022004c00a88fb11a600c46d992c70eee205a963ce471a5a3c0295bc7c127314a163af8eeea4d703542f6505b88321e4c65947798ae20d8c8d485f90ca5168606480f10bda2afa2b5c3a3250900162eb881b102e17ac15b816f0abe316442c80611102236c4858779000a036c1a2856b0b42204a002c005016a416a3bcc5d70bd6157c26584bd0ef215ac06d80b50166204c39a931c8ad717ac2af8eaf0ad62cd28fac00501664c7465891e18b0614e28e6c66714d5471e14083bea3830f749355181951a297c50592fb14ed45de54b8a69160e45445fe5123a38e2a6258ecab3163a17aa88bcac30baa2aca813ca55204e29a2702c3d3079a069c7024d539aa604a455744f589ea35ec8fa4d9f9b3e29a2880cdc7239e0dca6bccd79160d43ae5698adb0ec22b52868c9af158143362f790af9556132c57850ad94ba10e45454d538252354a15cca071586325c544427f84fe0ae283fcd7b1b8d41c604c8328a0d7205c40d855902d24352810ca9914a229ac8208b069a6734cc8fa882ea02b1db48354d738f2234726a0c22100e934363c98cea976b0cb45b54b599052104468e45a19f461adc3bc456b9e560cc4737877889ab018c87542c990f2238c2ea8c8f0c06343400284f683034c949914139809a0ea465281810c1e184409c41818a564b2c27e9100827304e402683a9194a00f40c084d5011a072c2b58321176a0b2424f456b807a060402683a9194a135404684570536069c0d7810f0df61bdc88b85270eaa18c425d8dc92301135613b8275064208a20c0d325009a)))) (q (q (q (ReplayFast.packedGroup 6 0x8e40fb4b9b88ae0f323ffc45700211eae038806f082e03b489587aa8f4b326c5cd87a50ffe2c925cdc41910724af45e247a590421e92134c269093d1e961d18b9b043e1e9264dc4190746208464d8c1d06ba039c10f8b25178a1e9264dc41907460d7c4bd90fc982329941c58a10969f1c0456b497b8aea024a316c7af15f9024638f832704e1023e04780908a37040c0344259912a071a049c3a31b5e43c488640918126024400841db932227544a48acd159e29cc56490e5158101ae40b90cf159900fe6dc81db14d61c7c3e08b05204a20044018a9905fe0e140358b071b8609643e0871f03b6200c191807500d62c1c5358b05204a2a641c2831d05fe200401f8ae90e9a163c78d8011029a2d3c21581ab034211b423883ef0382294450b83a701da3652035c7c10e3e076c4018323100200fc3a685631e3601ac03a41db8a361e0c3e0874d107200fc38f8b0503b62ab478d880521ea0bfc191862d00e2326c5288c1102f2403422f809712f5326e0388eb72352060c132835e92f725ec5a18af307763bda608ca99150613d4949497b9686194456e8c4f157d18b628d87830f821c7c01f874d03b63c6c40283230c59076e01f8acf14d62c1428d883915320e143c187c10e9e1c7c03581db142e01344bd832312ce0af454184f527aa0cd4608497b959e1e0c3a68075213615942b18add1b92149c2ee8c9a83b71e0c3a6856700ea259c97d8a8280d72b3c535806f00d6285c0818d1f1686076c55f406b80de01345678ae91a3e2d0c55f8add1b9201aa3ffc0711d6e4aea28dc03f160e210c65f851a8d534b948a6451b807e146c11683270f821c7c402825f14d62c143a68acf0b1e3c740878a170716040c1b9837112f610ac19a8add24c22a0a28dc3270f821c7c402825f12ae16442e7874f0a36145489482731dee0e8c490425f8f821e1440282598ac61d3201fcdf90d4a2c146fc8837007e2c1c38f87c11a0900fe41e88370ffe1fd4354831d06461f0465b8075007e3704008403f86461f0465b909b15ba01d4535871f012e00fc4ab84ef0e9a2b3c2b285410bba140c78c8607009a3e1201fc3230f8232dc84d8add00ea08e412f825904c21d342a08f0b007d3c662778acf0a06177429686111f0a181a785c22d14d62a641c28acf1e320d8406480eb1fb62afa65bc32314d62a641c28b070f8201c47858f63029a1d3465b822d04be096480d8a511f0e10ac8064cb7996e255a7b1c2ff1b872a646e18a6a9e170bfc5358a99070a2c1c7858dc39b862a0a785c31d002209ac22f80710f8236f43a690a10a8e255c01f8151201937e66fc83230f821c7c7aa8f0b12ae32dc6dc874c9eab1e142e588009e1737e419383230e3e097c12c8d1d160a0bfc5358a99070a2c1c6e18a831e161d5c3c29277221d3c665358a51204241e406480f9020604cc50b4f0b960e1f043a688010ac6406c705cc4714a137e63e0871f100636e63ab8783270d363684a8a169aab025414d8d3fa1c2115c24d4cb7a13a4282659c1d70c222d92621c7c90f8e00425d9c67115b52c4641d8b9309310e4e5038a25153a2abc1c98ac492ff2ad43808ab892fb0aec195497b959e333c574497394e60cd452d491d9a8e17f4715491b8c22013498e423f83e208fa48bc1ff000624fc1a7816f1c1524460cd8ee1120b128c2f749038e6a187a01bc035006e41e44be4901905a0b9441848fb87522eca469ca6b0d56296a436c7890e571b8c36dc57118110c1e3eb847282bb19345b640a98132117a046c40f08ba01bc03986528083103c87190228077103c4148b830d761e7c0bc91a904321172018c6611c6100765518759154900566aa8ab48023441c0098015002200ec62180a908c632dc623883102ba3d5478c8f6312fe19c4480801d123a117c9c4401d9b7200ec6218011011a004c00a80a9196e20c49cb87ad12fe19ec02086fd0dfe0074785839b12560c1c47d88d3006232447258b1118b21c5c38e891112361ac462e40a98e5602a436d8ff91f7a36e236dc0a9123a1cac01d8c43003a3c2c00980150022010404687ad0f5e1bf458886ff0e2e48d448845798ece205a1e5cf47167902a62bc882f08560f2c0548015002600444bf8be30d563d8c9c089008af300747858db90e560e5401d8c4300260054008804111f6234c018808d0f5a1bf437f8ff912fe15e41968db712061b6c6c38f61040a36c41a98b3d18b2219c7818b1710fe3e8c2c48e691a5e037236dc01d0e560cfc3d68013002a00441e58db91ff2240c418842b1a7e263c196897f01524b044368c77102625ec2ee86db12021bac3c59260920736e400e8f0b072a0cb46db897f0af20054009801111f6234c018882b0b164a9c58b81070bfa204c76a886c8e570f2c0548013002a004478c8903105e20c43d6897f0cce00ac7b18901120a24742018d070e563f744c949058076310c481882f0f5a004c00a80110082023437e8c9116221c5c63a89109207004c0088f1908563fe422480a90796100c6dc803b1886241459183cd12fe3d8c4818d8d02aa18cc827490380223c64148872b1bf2057c03480710206376c48b472b8522341a1e5c01500260044481815d088625ca0aec0150022004c4818db90076310c00e8f0b11f6234c018882f177e20c432d897f0ce219ec480815d1ff21cb41c483351b6e) (ReplayFast.packedGroup 6 0x1da43b0936aa91f20f42e2948ea933199ca4c548f9eb2341aa46d48f291a44baa4cd145292f1d845704c498cf63122a4acac70ec22b12a49cab70ec22ad2a48caa50ec22a8aa47ca33291b367c1c493aaa6c74d8c523548b941e1d845065489907a43c424c849703aa521e1928074a90b1c742e18800a90719846a3548198b2405410386d8a8ff132c383880d0daa3144102820703fe397c42e8c590aba17cc28980d7008d51f600781c6a8f70dfc1968da4a8f31c7c1939025100a20f478d54778cee10f4418547583ae20f447d547394fe0e145368a7f06fe0e2c8dc8a39007a27fa7cdcc7d0bd63abc7cd54718b6a1f9aa37c7111a0507c60f88222a8db07e478e44d589aa50a2a35ca5314e6473c034546983fe51347954b5581b22d52a33c58b05b22382381c7030ede080c75a54658bae188c30f91f50292020c29c5463864e1734394880b28c31e0c3c9879b1861517e3c98e8b221f087468e441796c6105c887545d8e0e353292ed25d190d516e495857918b200b4725882ea8b31dbc1f582071eda2caa693c43d1a4d515e3db9455887620baa29c66d001e1a4aa28c16f0be500160028fdaa89f0ccc0688352a89b20344088e68a78f22ac1194fe99daa1b4c36881ff1fd14b6e530870114c9471e7588db89bbb1d043a187b30f62377221fc335109e066c663843f238d3bee1c08efa977b3a745de495b8e02256a177c32d25b5056e17793c681d71f046c0408f81d6023a0a8c151011d055e0ab808e81c3038404740e581ca023a071c0e3011d03de0ad808e8187030c04740af815e023a00cc01901ed058600c816082bf00640af41118032044200bc01702bd512e50a8a3302462aaaa24c5d71ea150c62eb855b0bd54ebe33993a18212323a9b4d36915794e7e0648fdaa59f4e7c5835275a75e28da7afcae7152e070450a4b95843207da4d6c49f286212623a3c817149d007e9678789003e32fc5408b0714d245446a346dd81f22d920a9c153011d069698180e706bd004e0d280128b37351c8c8453b959a3cd455e4295a70220c20d2c2952741007e3c68d07197e007c3c48781034a3ac43c68aff15ce2c0c29d90c9157914ee4d68b07149e259432d81630a7629a41bf9033065a1a4c348818b0b5614841f582b31e3a26fa29dc65b14d227c44d68b0712ca058c196837f0a76278c81986930d22062c2d589be8a770e4421c832d013a40cc7c38bdb08de3f140f081b91d4d06967588155034a061472d41a59d6205545ca878d0f1214ec047806303063d7a00fceb102aa1e340d287490c621e340d287471d6205543c5901905e606a4008801f0b3634f48d4823f0dba1bf20d2c1a524e9007e00f878b0152498a29dc5490c6205e40ad80750a76023aa23c5d5176d510e30789aaa74b13649d2543da87a292c20c835d183a510c53e9445866a2992a21c0c9102201042f68ab88083060c68f863d01d60af40205441902217b2a1fc661196150f61968a64a8771a348a7543988321e944145437889236dc419543586a617bc5b883ac9bd33cd464386930d222dc40e1857b1bd22252a18c2ed21f504664808118a85f25eca0f542d9c1a2b22a15d0dd285319445b6542381f201a29fac08101061ef29eac0f11f414ed662186fca75f28ec21c8a50a74f297c8e6d1cd14b532ae24f8497034232aa921ca9d158a2b0c56392431591385654c8ae9146a385455650059a3e1e7c802539b86064ed474650df95be2b843ac8ae299ff14cc86f49f999fe27e29cbcb4714791a8e3518f92a713289c2eb8a22a70b2b3c2ee8adca70347b455f4393872629029b3ca8b086629d29a7c02b1481031e063808e9dd73bac523531d89de0792960ca83065e294245ec8bd157d1a6e34d8ad282eb103c7fa83d3018605d402048eb8b060a1445a88eb010e19dc92852bd83ae20f424f52778e464d3a8f2c2c71a39475e402848d100144be51687611455449626e86ea964f15d40318b269f27347420d8f92884f3cb42138778a21f0e9c8eb510d908a30a20dbc693036e1a427a4d1dd12ce16641dd4d8f9b1e20a2210c4211e9143f6520866714a13c4e0768f1296c3006c5b0468986522012005c03b0f122e0c00581850d11039e073808ea1eb1e7c98450e3986e4d92866c515225d35066a0835ca13b126424f82ed0655413e2b385711dd906b62cd81ad002140861dd85990e9d037e09281270162037a3e1c7c30f8a0042497c92f06a624fc1ab833307da3e627ffc6b504650f2e823892b07953fe60158ac88153025c0544fe98336130c59e47558e9e16643a945698e9e1d542b4854c9fbb180c303865d135d3ef6186870504a13e167f48a98834f0f4c1e681a708bd3d8e26591249e93116c414488f95d22a6458085b3111d2c9e1e78b2702f201d2074c0e9011d3c7619693669e3319b47a44f0b8bae3f6c2f58f5101aa03347ff4e5b85320f4a6fcd07301e243c46e1c4df0bf51f3652f8d4714ed0bf627e84d70a4508f6008823d052a1f3417e4db98dca1b8c11084e500e936a650b87af141d35a635288289a0b0b2c1124bd9a3ca2c025a7cb4f15a51eae5cc83d712f600f43d287ab1d622f6265bcfef12a92f663ab8d691a0a2f649d98af1215e36a465b4d058eae35a49d980c917b22aac5788eb503f2396a5ccc7a50f563ac45cc82cb25d132de8668abc9937)) (q (ReplayFast.packedGroup 6 0x62621e8d44829f10f490541158cba206c15b85dd0c0a34ac34985ad1026188c0c480bb18b20ee4888407f907a0c9c2e69002806f20549d588151af200dc8e4892b006e47a4a598bbf00fe01dc03c949c80ff00dc8f491c9102a367c1c2903d296600dc8e4807f181a2cf444b88151b3e47a44178385022a020417182d920c211c40e281032929045601b91c923d22efca59949d1a4e525203fc037239220546cf8d7917fe525201bc07f292e20540a78d790f5a00dc6cf81872966205408a90eb164220b441794b50cd610ac2248545293a36c49b1407f902a053c6bc803700fe367c4d9883d0f5a061ca598757102a2c84416882f296a1124144880b064a206c8558d07292643ac7ed867502de5272144c1cf107a1fc42e58d3e829f00dc0c3807f102a367c4d987d10eae053ca4b883d204a2004401912f291a17344ce85cb064a52443b0870700ea26844f28d792936436c2158443296a43845a9414f902a35e440a814f21d61a3401b84af10360a241eb869b88ae05641e744af806e025c03f88151b3e26cc3ab948d07160c9ca458805021e528a0a7c8151b3e04563308d2d0e7252c201bc07f296626cc3ab8815188600bc08a90eb1af2053ca5a84af002215dca4a8037293e4d8ca4884030b86521486988052952120c5c244af9366310c3ab807f005e525c40a8d79022a43ac18f88050b463d6a0a7c757136601fc017814e822b1d5c4d9807f005e0454a5a814f829e5252144c8151b3e52d419a8443292e3efc94c414f902a35e4a4b8c0f1b3d04563ab89b300fe00bc621811508aa0044a4a814f2922170ca559484822b1d5c4d9807f005e04549b19495006f20546cf837f1af2525ca59949917c62e8c6948d2d120200dc701886515d61ddc78041158eae26cc03f802f1886100c59183cd02aa525408a8099029e524486985c329422e120a7c815293e35e208ac011063e0a2408a880480ff20544d987571e2201fc6bc814f095e310c008948f29325252257c4af15d61ddc4ac89e5029e20546cf86ff13661c7438f912f291a524403f8d7929361a6ca5987d1030e47ac22194b50a8a4d8c91483f7293a3a0c3358bc71a12525c3199492895f053c40a8d9f0dfe26cc38e871f225e523403f8d7929361a6ca598761095e061c5e1949d0cf252525e1c8151af236c49b18545296a110c19a83e91cf515160ac8b22895f053c40a89b31e2201fc6bc8757188652e4008414f902a367c37f89b30e3a1c7c897948d1e2201fc6bc949b0eae053c34d94b3105a20c46a3844b296a12bc3b487610f724dac0b18db126c6100c59183cd02b2124c2a280f71c0e01d431a8d2d292d12be40a8d9f1af21bfc4d9871f225e523438e8f111062112c416949b0fa226844f284af002215dc62044af80fe20546bc8d9f13661c7c6a394b50d3605645918bc3245101fe40a8d7918423c446e38011030e205487589b30e3e44bca46871d2922367ca5987d1120220b46a394b5095e527403d807f178e16246ec87b92916256457587771a12219ca4991ff26c60cb448b8e591ca112be02a881b02d2189431184af0b0a1cc429c89a11db930867888dc70022061c40a90eb0d361bfc4d9871f225e523438e94911b3e52cc6bc86610cea525c41e81cf293652746d8936310360f5c0b6816f09320e94610948aa9373efc2248335105e52d43dd949aa96352cc6d994b09b8f15dc40a90eb1b3e52cc6bc8dc7120220c4225949d103605a431185dd2929371e40a90eb0ce2525234dc815085635e441894b70ec21a6c4d988151e22371c6bc8457002252dc621842b10621d843ab94b9a91e4512a5bc6ff13661c7c8978815291a1c747888dc71af2115c6218011085620c4a5b882f1b3e1f444f2949b23d552de40a8d9f13661d5c33b8db321d6523ca4b549b95d652447df82311d3e0b64408832d04aa07e43679363008a100ca4583a523fe0d944c494929b8f10ac4d9871f225e2054a468f111b3e1f44a5a949b13422794a5b8dc70462436c6bc54b7830e1182a4dc8151b3e52d4a598d79066a10ac23081871cf62efc7df83e929353c4640a89b30e3e52346cf94b30fa20b44788842b08aa35e45df94b5066a3694a4e805507d239ec8f55299977e20c4a5989b30fa219b4a4e80551e8a4a648f54f11902a35e47889494a96b29ec94cc76114f147ae4d090da9e2320544d9871f291a0c7c168871d292244bc6cf94b30eae527c69491eb0b963c44a4e8679136620f418f8d47105a37643dc948b14f6075c94c4f119366527c41e81631b6201d49b184152912126c1d281b32916040c78854b38eea1d9c57554b192025272a57cc43014e1bf2a56c0dd116d52ae2418804a95326cc193875722d2525c3308d2d12021a4c007949ca94f224c670499d8eae26cc01785cb107a4094401832500ea26743249492933b2bac3b38163292a26cc2e69491102a523402985cb039e061c41e85d5133a522c7d493631af22984722832d1f7e52727d4c3a521e203b47d48498805f20f4621802f294d2676a4a88151af2175457587670ed227844aa899d24d63164a238c49293a392c41784491b3d529e6218011063e200a737c3371cdd52961088090a94715b42e754a1864e2012a4fd499292e34b47238739293d525ea4b8adea93f24044188815293a112c6cf549da9362bac3bb936ca937) (ReplayFast.packedGroup 6 0x2afc45e8e571026189c25e833b1c1d0d0e6148add0976395c5e18abe84ff003419f817115062a644228b0516022ba41ea8add06862bcc0058afb17862afc45e842f0ca6058c66f8af304fe1d5c4d2427f95e625a44d890f70e321c3c18686e903f2322c68185610f6614841ed827e885f2bcc3ce84e113490d0e1ea800d108a0d0c55f84d50d7a45c457d8b0516022b742828ae908a62b3c6e48cd1279a2dc427b88dd099d0d0e0b88a83068610ba2b0c663261d10be1ea8add0bae17b4282881315ba2ba44b48acf1b923344781842e89871ad480443d5801a05c45418845221a428c31e8af315f62afc8b883d5288238cc6ff44538b561ec44ad43d58bd237fc1a1c33514d500360b88a83153221145828a5123b24824960800d157e316c0fc834318662bcc1ea863d15322ba41ec83511b922b742828969159e17746688f03102610be423861e87ab2ab44228ae902e229448ec8b0524124b040068abf160218f46e48ca686872bec0b88ae9108a29448ec8b0524124b040068abf15062a64580834315e61ac4409863d27090d0e57d89f512d226c431e8add0e361ba437284bb09c61d5c35d8aad02c61c342d993190fba0c1418587b1086233fc2b08ee28503228c105400d95062a641ec8b051602316c1a880d106862bcc5418a9907b20d44068871b10da2bec006828103c20f52140c9691362130c229400d860a003421787b305020b9a261c19b1dc2385a229c241114e08cc1ead07f14d50d0e54c8a83160a3a7462d8b0113ea25a44d8870128b207fc4af8227a56a41ea0b8c84502e22bec957942b117a2afc5748b05044e2c0457987010bda114c06483d515ba2a644fa89b1068602d406880cd01663ecc5288a170c46103c1af83a70cc6197c5358d371f9a1efa229d42b157e058c06c8b6d081e29421eaca9906ee48241ce840f06be285c0768d8e86874abca1588bd15e61c0455f8ae90bd62b741d989f512d226c46e785ed01920d0c1eb88291b1e05e472d83d528b251a48c443d587ae0ecc40a89f512d229442008ff517620abc682842b08e2461c9a84343917a2afc2f680c90bd627d44b489b1068629442078ff51052363c0fc875702f22cac5d886b5085640ec7cc4343a8b24cdc14ec81106623e642f5422782e22bec42283b315322c1458089f512d226c42cb878918662e0c436800b15ba2afc45e83d708261bfc52892090aa6159c2b885eb1d5e17b43a68eed1e5a03643d6872703f2089c1a7830b066246220b8cae9108a0ecc54c8b05160227d44b489b102e22bcc2cb900500762b7455f88bd14a23abc2f680d90bd60a741a283eb1c9a204c35c918910a6155ca53429da00a2afc5748597117a2a6401d92090bd612ec52885ed01b23abc56e89f512d226c41a186ff0e1a2ab45c789a5046e1d5c031829c8687401455f8ae90b2e22f454c803b241217ac25d8a510bda03647578add076627d44b489b10686104c031855307aa462435c8ef287ab0c2c3af8141134a2ab21a1c597200a2b7454c8ae913ea25a44d888291b1e1d5c3cf829d82f21cb41e782f307a610ac14e827b08da11bc0ef8305061606e467f8ddc82e31cb454c8b010d7a05c4528840f084220a42ba807505964304160901b02ea408c1e983770c7a10ac36680f507aa0e9c71b41718d621d6438089f512d226c41c886cd165605c41a143d5988239fa1a1c6b1076627d44b489b110260d0c2f285db1cfe2b721a1c3910d9a1ac43808813094e1d6459581ff040e3eac42a8009116a22fc46d834313760fb412381bf099e11cc1828f2086873b3c2ab919c82e307fc10386b10eb20ecc1968333068e0d0c0b889bb1d9e130c2ab87b310aa50743a141718d621d641d981bf08de11cc0b8842b060a04fc0c883d508a609ec4688ddd0e7e161404349bb8d6221ac43388b5109e12944dd919d8e861ecc142518990b2219c449884f094a33827b2c2050e1e0e547b28ba3055e3e8c9a04f6590d6219c46488611eca0ffa897c16d02de049a888d19d150543ae00d8598a137087486447c58f8a1d3c145909a86b30d640738eb10dc940862e384e10a59241e4838aaea00705441e74f6da6261e244c786e320421d4a1ddd3130f1224dc37183bb09c2136404c80ad0b31143e078850e9e231bac26e808e9dbb073c69f45998e9e1d4c2cc854c9637315c55b4101820203f458d4e7b813246226cccd990c0d38d656b87af15a9381e52f8ae91cf22c82447c88f155937663e0874e9b8f131436a4d9f81ce031a6a2c6bd007e364a620cd45188229426a2c7d108c618dc5a1884521860324684cc7d159d31063ac86b113ea26c41f68b2b1d5e257a610c3f51c6a3db24d6c419135a0d72606c43b1ce52eb6a3b88e11c962612287c36104422eb41af44f18cce2a6208dc4f10952387c08d850e8ce719bc3398cc69787347c20f8d1f04420d8c68f82210ca21aec2fc86ea97471dbc59545a58cbe16943484b85948229445a9d275005525e651b8a3b26ae28645208a3713f6040c52889b30f5a28ec93a89bd126225e44ef90d906e6203c4088339045a0b8c5db8d290c0e2c5c47084ef03361bf42518e1f0dfe28f438e87191496291c18686d11faa40524d9d275105d268610e827293032bfc4c08af8933b0bec8d847f1839e00422a2cdb310c912be2ee8673020218121dcc3a727a9))) (q (q (ReplayFast.packedGroup 6 0x28423884391381158e3e087830e9e1d34401880113460ba42b1832917262ce26a2c2bf1a39342602b805900ee01e403d80551a124dac37f82410146029437689ed138227541c48d45139a1c744f48ba70fce4f44768876b0d9e07e44f8830706c6032469b85f313a10c1e05083d708320c1c4e44d458712015c02c807700f201ec02a936b0482027c05293d11da2144c0fc84cb13a234dc1b1806323521d343a78567057e01d269bc0a1019203c449d89b49a131bfc38b871913da27344e0838913d2028c04f80a51da2144c0fc84bb1a761baa67fc82f105a066467f8d09162e276435589d49a132654355899099ff19e433a8ac08f8b3d3418746c39a8a1c0458042698fbe345ca0941c39d4a341a0c6ccbf04d230bc0c686330c7e432431d8a83007e1f04085874f0f8a3a9493e90f1015a023c1b1418d831a2bcc5828c2f1a8a09a45418969136227d455f8817103644443ba877707ae0fa462c81c30d8613144268e330985337e8008692838717ac2f985d90386399a645c1cf0d4e1f0c8b44c45874a4af2617c18d04db09b4579426984d21d5c40a938684d330bc937901d04d2115c2a49106985f2054617817110360f5c34d87c30e9a15246b58010985f30bc6834c41852e11541e64c2f880a40e2614c54b23ba341a00fc01f19dd305e40d881707e61dd44354b75864201d24ddc6b310251e5e3cb90aa91bb1f047f348bd826604dc3088052908f4af403185088b1b16a42c6481d95721dac55a479d8e4a4092362c76b0fcd07b638f902482970cbc4098fc700f201dc02a86c5112222cc0a581ed23e51b16197881300ae0f9445086c51a160dfc4e046c58d8a3b12253c4a71d8d1de641d8dfc8d3f0c7c41e81d7257a127403191088cbf2afc58389f512d226c40b887d1000917a6039806f0cad0d0e254861f1e6a155c4238dec833b2cf42ac855f19c217c20c6c18d033a003438b85e9068629441508b068bd32d0c3bc8f28833b063454c8637033a382c5834561990e2b3a28fd0c90c7e50620c6c18d06861de428f4343833a2c1c0b887172696432446e419d9a0e18dc1108b07197e4d1a0c6ca6b14a20cb41a18c270e2e0634319941b157e17a451a418d868629446138717031a285c0ce8abf01ae2c1c60b85f2833b0d0c38b8a6b219218fc5b1821d03390d0e0c68a1714a20d0c2b0863d02e11586528818d142e15841a1c633157e035c1a145e9960e22f44b489b113ea341c41e82a3064a1e5c401880b005e1f041448afb15060f94757881d16ea3a742f487670b390f564998010831b2944535879d160a28d408b832d08c622f44b489b113ea197c580870f07aa2ba40b891d90c7a2d0c32187790d76106c96c8abf054626949a39039155a07e457d8ca70b660d4c70c869901b2062c4df818d0f623a5a1eacd070c6e2c1c8888c57080a2bec00f83d5268d197e3ce8717033a341c3198639107a075c79483250f2e2d8c96e880b005e06ac2e6869f00a630bc00c8134833b309c5838717117a47644dd819d197e3a2a0ced1d914a20cb40fc834f07ae067432f49bba19218fc7948797080a2d8c26e93c1057a25d607b83d28f3b1c6c4ba863d219218fc319879c92eb1c6c9a98b0711bb2afc0558ace917b22f440fca51103e2c12468ca35072a2c1245ec37711a223741108b431a0e05c438b92c3117a018c98048dda57e0d92468c18311a208845a180751a0e15d42b8865502e123461bb92bf06b922f6961901900c643c485d9346911f29ac1c48a34903f0cfc8c5479d843a2d8c0b847798c7a3bc232fcb071b622c1c55f881b0cbe1cc61a294408cbf2afc5838afb102e1da44b489f51d5e26c471985e98bd6204c2af8974833b31149bc801108ae06a40ce429d872a3abc38482051ec2205ca26829d1f65165e2d5865f0d2115862b08abf01ae29440b88e330bd612ec28f45619a122afa217c1ff0da90d0e71985ec838707e44fa89b101920d941d183a5146a441450b417182e2070a17ac3f7103d09b66618b0083872bcc9c381c30686070c57993870e321d5c217426988aa0bd42a19260831b21640c68efc83872c145748aad160216cc386800d107e4e1c58382690976144c57987730ee21d5c23189f512d24a846538699031a05b442c889b0386011408f8a350be62afc6e4909b268d09a658387730ee21d5c5748b05155a16cc3868af3160e118c4fa8969194e1a640d9818d10360f5c0b6886710b2236444d81c304da2afc38689f512d226c437186eb03f209a451a8045104e14442c3939a84db2bcc4b485e709a61b8c3758045146a09a6136826887ab085c81c427f8bd62afa006c00d270e09fc0068b01160e1dac5798757155a0f5438c842f9de21b8a1eacb070ed62bcc1a1c75719dd09fe0068a99160a2c0413f8af306861d5c1ea8a51085e4d1c37592a107ae1de2217cb070eb62ba438685b3153227d44d881f9043e28d41cd830d1f0a09441718ca70d3206342c587be87ab2c1c1f792a0868700349c3427f801a05c65808cc3160d00364228b0516022ba40b8800d04fe2ab41a186bd07aa2afc97291711cae428c56e43d595d22c1413f8aad160221140b8800d06861c3426a8afb0eb2320c70a81f9111e36321a1ca8315322bcc0058c2915f60d0c56e8af30b660cfc4fa8969136243dc714875d0ebe3dd439787311786) (ReplayFast.packedGroup 6 0x27849998983137a052c4f846a7938209ac4e289f508861a9c42489c88d4f09ac4e281c313721c844e089f5088627545908c0f0f5a27748e189e91922279442089f10d8a27846649333137909ae0e189b90d4e10ac42489c908aa115c00889f504d6273439084ff266109ae2158849139227d422a84570022070c4dc89d50056276413589e919ae12da135c0a3014a1c343f38c910eae09ac4f24cd78e3e310c41e937e974f03e495346a786c216b405180a113ea27545d389e908e200ac64889c913b2279493085430d4e327c3a64ba793aa0d845d390d3038626e439085ad014602843658471136a043c4e44ba7896e27340e189b90146027c052884913922fc44f88ba7136a51d44f486c50e1a1f9c4f085130eae322e25d8cd2974f1b2c4ea48498b5a499a3f0c15100e90d861b089f48d9727042d6809f01422122353c07100f601e403b805900aa015c758878f0f0a4dac4f886c513d10d8605080a506c2277434b87e113a90d864e08439139216b40e189b900f601e403b805900aa015c5f889f10d4e0f5c2018819137a1d5c196834f03f20d849b5876b0d961b3c4f4807f16891a9e4e0843913922fc44f883cf079a04fc353883d13d22c9c0bc8ba68d4f0f3c09f83cd138210e44e48bf113e2070c4dc8b2702f2205c5d389e9064e126c64586a7006e1c944054ba78d8a315c4f089e5052242ac683807513a227642b88cb10dc620ac37f8ba697e320ec5938b58979b380c3f0c66713e91b1638086c48f5730dc98345ad8b5a12da183c1c3137200f44e6807b00f201dc02c805500ae34f48ff936b060e27422d6c1c3137227041bf838b070a26f44da89c90b5a0c9c41e9475188a10ac87885cb13ea1c162ba8cd7105d16b64fa81c3137200f44e689e90e1a01ec03c807700b2015402b85ad0f5e279442087ab13e2507c362936a8b5b070c4dc803d139a1c345d34563907a0c9c417842b17e2522424b81cf07ae1f0c40c8037090f1c945e943078e0e4a52127d095043642aa115c0d71845070e0e189ed045607e402b805900ee01e403d805526d61c242d68ed0838727b42d681c3139a1c4c11581f91da1070e11581f90146027c0e1830724ee27b44fa89c113aa0e24127822d216a1eb4621882f16421aac21589c524d22762183c9ed13d21c644e08389060d070e02b807b00b201e402a807703864db405180a5090e27a44f6870f0e0a1f92243c9d509de1c6411586f513ea121c79a89d1222a47f2243c6710cce27644ee85cd1a0e0b0ca07422b80ae01ec02c807900aa01dc0e1936d045626f44f6848713e233644f0805700f6016403c805500ee070c9b689ed090e27c42b189e91d161d5c243881713e1158e05180a50e1e2f32243c22b137a27b41ca805700f6016403c805500ee070c9b680a3014a121c37f856313d23de438c8b4509761bac3ab87e10e0b1ebc4fa4487890e27a42b1c39500ae01ec02c807900aa01dc75e936b040a1c247684487872a1c3c1838f78845727b402b805900ee01e403d80551a124dac0e1856313e208ac9b6885b07ae0d7406483770e0a121a684c56313e208ac064805700f6016403c805500ee070c9b6809f0142342480b8377060e27a45b1812701da26d2684c0a3014a1bfc38b89e9179b1d6c3f34705813e02841bb83a51bb9158e2b1822b0192027c0508127136a1c141ae83a5090f27244e0848724cd1c161eb8419262a27222b1c37707360d7420c89c886c31bac37284bb0dfe1c645a2422b86c226d41cf822b13e23f841b189c907ae4c52115c1c300ae01ec02c807900aa01dc9b6836307ae20646d18757045600da1b0c36113920e6c7c49314890f10e44fa4361874a0d82115ce8b13d1070e051809f1a12070c4f8822b0ac61c144f689f5138227541c48ed103f234ec12a822d0dfa13bc04f80a50a2236b44e689d909fa121c69b8ded13a2363479a866713b9121e8cd848706c635942a1825f07ae2f3440c4ded813e028406480e31bbb049c4da4d8d83ee0a3c6834d3b814602943d687c10fca27a2362c0a3014a1b12382c9ed0ac63424115809f01421c3c384871313d227844e6878124ee4c246ed89d5136a0e7c42489c0860f028c052870f060e07e469d86e48ac727244f68d8d13e908ae4de870513d2015c02c807700f201ec02a822b26d608142b1422b8e0a27a41158d090146029437289ed0eae1c3c3f3470584561c1474889e08e0b26f412086bd13da1c241ca93d0845726f412081f9131e377411582cb0e093776120898f137a34246ee8ded1dee27a26f6c9bd03f2158a6eec1f90dc21c166ec89e90ac727b41ca83078e1e3b420e1cd0903862784989878910da07e437184bb060e272441c89ed13d21c3c2b189bd072a3b422b1d06513b22f0c72b89d0860f070c4f08d090f121b8c25d8463060e2f0c4e88c8713a90eee989906521ea1e2437189370776347c8d04307848234240e189e110da1e249898f6d131e1d3c3e0922a838727b42b189e90e0a1af412080a3014a070c2d687e7174e4f443ab8307105116b61c489c08387070c4e4883b096f16b44ee41c38ac627a438286bd1a120904051809f014a118c1cd931507ae1f9c5d393d11da209543ab87ad105207e4116874d0dfa159c1ae84b721420d8c42283b10386038a2b1cd09048227b42b1883913ea27246c6c39b0146)) (q (ReplayFast.packedGroup 6 0x23cc2da925b1369063602a80350c360e9419a818d1c563efc22189eb139a2c820c6c18d160d0dae30881d700ca18dc4ca812f074a0254817804303ae184431a8c1f0c661a3401e850506d61a066178b0686d7015401a83a521e22714168861b06d61a0419a8e2b13d6110c5908da5139b03e45df8c6b026e21a4043891d01da224c45a881300ea07ac151873b13830efc1e28169031d1a0602a803505a22a045398a1d14e229f4694944724ba1c3c43c88f30b6a1a044178c910f5a29ec4e0916d0929270617f82e917bd1a06215882b1cda12521b5cd4706d620c2032c995074a196c340868300221a7c4e0806510822c1c6a38a81080631024e0c3a50d021a0c008869f0c22075c81780430cb618cc4ca812f007a27046a3882d10621eb41b583d721e2100c40c8d971aee1c646b2436b8856271424a8a73143a29c453e82ff191e1c3c1b582549393288c3878ab8938b11541e682e9092927061d286810d06004434f818d831a469234fc5cd0d3d26f602a8bcf24ba26e67e790d4936b3c7c59e4995932a29a440d83d7074a41cc4dc499588320e944ca8a5d183a41cc0648fdb14b1265601e8419136a309c532412f825e0e944ca9073071226e652c835f01924a6c2f649b5874a30741ae80ed03f2419453084931906298c5928b331686085407149b1819230724d6c9e71fb5265609783890832264664a8a688d1741cc20a90aa888318440eb883d088212648be81af0d152636110835c8d97075c01e83a510763e4c4d6412f807a1a9c1d286cb132204bc5198c1d06ba032410a8b43007a2632097c991025e1a9c4ca499980d20d9c0154995807a28ac5118a1b022e26546618817145e00dc8158e0127d628724cac055006a288c4968a27198600124c8c6cb074a0d7c07180c9007a04bc51586cb0d4e0e941ae81f9092634144c68b33145a320c5178c271466523440b498d94464e242f6412f8d960e941ae835f043208840718ddb09b21c6427e8c370a4604bc29346cb807a106464a8a328d4f183c6fc41a383461aba01cc1d1092900d635389990d9600d401c89910c0e177431989948d4f1a9c4c84927a60e0c9468f477d8e1a319a365d3f31319105e10f84168d8b4d2c6ed46a7806a00e43048667136116b61a5881a8a23015440b881b0c3e188c15b855902d23ee21dbc33724f5067602a86750cee205c40d82b7162e06741f98db1076d067602a8bbb0bae06721dbc055056e175c2f585ed0abe05bc59e83f9076e19dc33a8b16876f188c1db8830896f01546478107288e20c448083691a610d865668abd160e027c79a430790362a0217cd0fd1489070e14c829102ae05342a08074829702540d340a58f0620e441487c10f061d342b38b9281471ca481240a183963ba45b2409f97662b3203dcb21274e20b203cc48d00ef09dc13c8239218d01669d3939c80af1dac56f402180aa00843be804a806701540108033167d01564f684b700ae016403b807900f6015404f936b01421c044f48707139a070c4dc80a313e227644e48327107a470c03f89f50f5a310c3ab81cf19f5028e02b805900ee01e403d8055013e4dac050870113d2401c02b805900ee01e403d8055013e4dac050870113d220dc0e189b90e0e2734a3189c9029608b44e085ad1a1102860a581c3137208b42d689f5014227a435389c9064e02944e080a308560db41b9832d137a100c4ea8bcd0206277462289b48147070c4dc80a113d2052c11685ad014627d438f823904761a9c4e48327014a27041b0836d105e0cb43d69345137a100c5f582f9060e32e21b0c36101490be641e849b1012073c36240a5829608b44e085ad138a27ac4fa40a3814227a43e081c313721c7c0a5822d138216b44fa89d50d4e27ac5e689c9138a2774193883d1eaa438493f85108143015c02c807700f201ec02a809f26d6028c05287e70eb21dac4f289f113ea1a9c4e48841096d027e17c89e9013e273438681c313721b2c38d902d1689027e0e189b90d96507c4de85ad013e028467789d113c227040e189b90d96507c4de832d029608b42d689d5179a27741b880f91a6d1b2e17c89e9029608b44e085ad038626e449389bd065a335c38689cd06e203e44ea8bcd0d9627744da8d37996627644e44cd78eae0be44f480a3014a1f9a493c75719ae272417c89e9038626e405180a50fce249c38689b5007a2732493c2f913d216b40e189b90146027c05080a50fce1c344e681270192249a66bc14b045a27042d68cd71a13344c4e24cd7838626e410f85ad013e028438d8ce3277215cc4da908923590be64fa82f90d4e272217cc9f5096e335c4e881c313721c9441e83270c8e27c40a5822d138216b417c87570f46075440c83d72502126c4de842b226933ee67d881885f320f40e189b9064e052c11689c10b5a4094284880b05f20a244f589c499af12dc0e189b90e4a052c11689c10b5a027c05089d913920c9c41e8bd313ea27ac4e28d3d21c226f493f89e1a6be26d24ecc14b045a27042d68d1324ce2714215836090932e4c41446c58b8a0042353c9c10b5a028c050843908e109ae02683a903ae32cc81781ab21560c846fa414b84d62714353814b1399144636589b4829727d44e089d5181e2774221802b0142028c2d68471139220c40e189b9013e029448e8e2b020e180428886ff0e0e) (ReplayFast.packedGroup 6 0x2f7e01a93f8979b01547834b13806a2c4a5dec0351bed2da602a8b688ef701543bd4bb380aa4d025c5c03500aa3b8a426c03510990fe602a83f8871f00d41c74517806a145a5aec03518f52d1602a803517d100b601a805500592d0e02a803518d92cfe02a803521b52cf601a80551c1d2cd601a8fa2966700d402a8e4a962f015401a90e493eb015486a49f180aa00d479149ed806a0154728440180aa10024f4c0352165279e01a8e5893a701544e949e580aa3d2a4f0c0351fe5251e01a8055128d257e01a805512bd141e01a850693bb015474149d9806a3b824ebc0351cbd275601a8ed493a3015401a8bbc939b00d402a8ea6937f015401a8ec2937b00d402a8f248b3b00d402a859c935301544d449b9806a015478049b5806a26fa4cac03500aa3b7a290c0350a4125f601a8e7692eb00d402a8de090ab00d442a4009806a0022429c03510a5066e01a819a920f015401a8e38909f00d442748e1806a2cd243cc03500aa2c5a435c03500aa331a434c055006a2382433c03500aa21e2432c03500aa21a2043c03500aa021a42cc05510b11cee02a886a80c3015403046f980aa219a365c05516791a7e02a8c588d3700d44eb468180aa00d4432465f806a015461f4603806e205a278ca8d09e22a222ddc52f0c3d16863d18db88b3f311c542458b88062e6a268d3a91c9e28aa254c40f1f06363a195cc7314fd076679a8e1a833b01bc0ec40b980aa00d419a8b211a8e110c7158fbf1b4a162c6f08087017a02e445a88131a6a0f14154873a831b038c1af412f85d225f204fc8171e8e0d6a032c09f00ca432420a907280cb01944ca812f007a0e9408b8505033a0cac0c643619022199c5dc83690c090636231836109520cd40c684d08a4705ac6f444d1a5ea12a601a80551b4a3efc2548ac315ce2544a23925d1036205c92d912c8953015401a8fbf1b4a1ce44708cc7162e235444484a912922894566881709a2176c770810d16b913462f58fb7094e157c26844a980aa00d47df8da50e72238446a8c7712d617545d78c870cce12a47e984b709a10d865578ab3157a34a433381ac865704bc4ca8065013e06742828419065637ec4108b4306c2148c5578ab3181e29c2291c055006a106430d83a525ea36947df852308862c847158bbf0f5a21a43a7889304f62702291c055006a456c5398a77176e17ac333887916e2180c1b2c8e309ed0d867428291042a2ccc4ba432b806a027c0328995033a0cac5638ab712b24bac5708c0f0baa04243338a7b1d0a419425b8aea865704bc04f8c2700ca10644ca819d0656015401a861b101a204488b915f1b4a3efc4db80890f5e32447388aaf10f210ac8ad85d911da0f3413d8c6286572654032809f033a309c1d289b10bda4f64183cab9136e2aba0cec1170a0a38cc0ce83a50b4230720cec055159e2afc574896908c605c45838c870fa2206c9c3925b22160adc2af8b3d1bbe23c466f409f80ca265408b809f0d4e06741838add0656197a183c7d1022e118c183832b907242dc6c74307806a354c6e488311202112c1838adb159a2af45738cb1176e3f6c2dd8167137d0c1e02a8035035a2acc5688951000906b601a89011a5a4c8a0cec3d70806106440d92a1159a469c867409f80ca2654282809f082a41cc1d2811708c606b40ce82c317d9027e0328995007a045c2318505013e06b40ce840306561154918419d9b920e9408b84631aa6067420c81ad183a03242d093d90bda3f8c55841ad9aa637240d68ae915ba2afc5678a831bc619a46f441ad806a01546a38831105a24043e68a7d14ea29cc22587b50f5e21e479d88ed2149067641f81711a8e20c42158497031b0f5c2018306813f183c0788dc31bb501960d6883d0d960d942e3855300ca18440eb868d132a04bc01e83a5067e118c28286450ae2027c1d9818d0a4613bc0ce8360888328943878ac886b701545d789b8833b06741ad418d8766118c282835b033a2b3438c818c833b01546a9881b102e06744a28907156243540b48622833b015401a881b137a25245608ac921aa41540b4819d19610d6e02a8969160e2afc56793871372206a0d6c6cb06ca01cc032861103ae2654097803d074a141432281ad213a100c04f41ad874a019436583650b8e167c220869f0aea18440eb85710d5e1c748eb8523035a04dc3e0835b053e13f437c81f701c5167e1d2869f0d960d942e381d70c221abc2ba84030932115c008859f29090d96878907300ca17a46ed41db99862bca0c6c03500aa34a46258baf288e06345138adb15ae2b4c5a7925d24b641543b588e111de31642da8eee831b01a407c939f026d027e0ed8365031a03e409b80c9013e4e040158ab0813f2ebca23809f1fb629d204fc03500aa34a419a8d471f7e19c404f88e11e962b5a1b2c05512d22c1c55f8b011506206c7a38c871dca330c19a83e9094e4d720c6ce2b00d229d2032c61103ae019431a8637183e18cc3468995025e00f42828365031a1a04694836b92e636921b2c1d700ca18441b58505007a04bc4ca868d0c6618d460f90f10c6e1a6c1d2934906ca03244da89c5959a31f455e436586ca04dc24980c507a526d66838011102e1d5c01b8549171630a407b86308d3743c40c3869b031b00d402a818d15022a0c5398939143a29c453e9055288e49743878879162e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b3c0818a5101ae2c148489375202a491c4a98607033221ac5be890509ed03862288865119d01ae1d480e10265007e38c8bd70eae0bac3c48eb103e21c645eb801f05d63ac403187810f161e2427191150dd21d5c41f817902fe01ac132900d09e90bae2718719171e2f5c17590be84cb1264132849a85d7007c2718ce30e3226ac307911517ae1d5c28287930f46018c175851f1b9205e41e78ff3102e13fa28fc7190a3e007a27fca691a8e2c1a175c71917ae1e4c3d1875703e310ac035c63f00d5007e38c89ab0c1e445427186e917ae1d5c282801f0f261e8c3c081f1043207cc17580631f050bae08591d9241a3fca0f8c71917ae007c3c087a30f2626ac307875709c6390c079806302f20d7c1bb8f7d102e29a45668a15020629a45838e2b1501007e00f84e3171e347a00fc7191356183c0278569222a138c5c786e917ae07c410c84ff238e1e2c41f80f300c605fc0bc835f018e0bac00f812f0762355408942eba2320bac24d83b08ad34454271871917ae096c6a7858f0add13fe38c84e3171e42fc5eb41f18e3226ac307804f09c62e3c3748bd703e2390c4c7801b217e007e38c911509c62f5c00f86f50dfa13fc2b446f58f9615bc37a85269fe72a0c51c8a8114f629cc4ff8a7712723fca731c2130e36398a84dc7c1100942560728134a127514c39c8bf8a113514c0d6507f864e097c0495025864e125c5ce90250342310a838c0872239240e30f8531120541ae61287b310f141963588e0c9207205c48181149f1320640798f889eb3205c534497d9a5a1a4440b881b12fa15744fa44a98f463d62046c40f1b1e12a48d4817903e60232822cebd0442347281dd23928293da621b818b08dd09be7b48122814f17142e5883d250e43c45ce81a103aa029c13750398eae1e0c3c98ad51f722b4a016c02d0d3e1b2c4178cd7112e5042816c7732116206274ac39f1d2940ae6648b17148540765048a750716215c221833504c631aa80bc3251a7d40561968e22861f017c2d28e870eda16c43f386910d320b6433181c1061e400604388be9fe720645f18db107ea1eec3dc87af0af22d727f4d10f26253f9e298861e8d5b0ea43564fe1a37634727e6c32724fd1fd624a87f509313ee6265945c9f6720f43928327270640927d1c43914b13536058836e900f1d3c74d88068e17132c3858d4c9f3719c45db8f230c463e665dd81489f0b036c7bcc853110117c601380230be137c629c8ce093e73cd44f98df09edb28f406b8a0298e312ec6384f658166059c0a44f63931e0f427a5cbbb10f12e365c68ce309c243c24c3c30b130d3d266ef81489e7710e452f4f2987d226a20bdc17b03b927e64fc8a2082af055c1e74f25899a321a791d477120221e278fcf1f03893c865e3886924c93c7e432889a9e33032c4ea42f18b6a018447941f585e207d225ac4b50dc53c4e3ca93009e1716bca374f07916221e2780c0d101b2377277ec855278d3bee549838514c93bce6fe863d1a3e0a44877817508fe010460e44459e924b32077c0ef08890a4e8a5914f0e020a4a2ccc78926261b8c27284dd0c7a166415e8d1e9de3203c19883330daa002491d4eef8ca22f12771c64f1a3e18f420990d727293b863278d1f0c7a0a3c8754e21872a3882222c3a908890ee602683a71e260ee276fc4ff0b8614aa76ec00911b509de13a82c304ed3b565588f63153d3b466618ada9d9f45a42e285cb1dba0042686c073064a0a4487591828f9f1ed443c41cd8f9e2db209ac1cd1dd204d2493cd0d124d0966092886902d60962493c793107225bc38b8647124d39565be886a835f06bc72a4ec78eb22a3a762c0f11a3e2094761c3a7223d3a9e77480c69d4b2b145448a2520d22b1a741ca3717fe290273fc0f1230d39de57286610c7a2b62736c8e710f1397e07890929cb34d9498390710b9d38de2728e3693430b1c4d04e5180de4f12727c87f0df12cde4348b369c9728d40188a1c9c732b7c64b8a0c9c6f1e543734e2984020fd45b34e1b95ee29241bf8a629c2f1d8c3794e1585221242316c62d15ed383e822834e9c170cac4094e03902e3d146e8c7690ece1a7a1bdcdd114620dec5334dfb84323a126fcc949000a2aba6fbc28f00e937b6427886a9bc346045614ddf90a6224a620c6230c3e351c6204ddd91c21a7a25bc8690d3d0ede081838706e500d601a83b684d300d425b4055806a01541344c1780aa305a6e1c0551f710a7601a80550539363602a8dde844f015401a82269a7700d402a91889a6f015401a8f649a6300d402a947e8ce700d402a8672820300d402a81009a130154a404c6b806a01546354bad806a01545d64d0580aa00d47cd4545806a01542a2443f806a015421f4cfb80aa00d49cd4cef80aa00d47f44cd780aa00d4a334bf9806a01545fc4005806a01540024cc7806a0154a1a4c7b806a0154a2d48eb806a01544754911806a2442639c055238131b602a9014922f015448b41b7806a06da1e5c0550795319e01a80551e310eb602a8035075924be02a8035125d318e01a80551e151efe02a80350f7d0b2601a80550591316601a80551f311a7602a80350d39310602a906a8de7015437943c380aa00d41e14c3f80aa440a61bc03500aa5002617c03527c923f601a805511f930a602a80351df5309e02a8035266d2fa602a8035277d) (q (ReplayFast.packedGroup 6 0x3942d18ad915ba063c56d842b02ea290c346894d0fa240ac53a882f192220c45df84771c6a1edc52e85c10b1e16f41968da5254e2a7c4cf836d10d631ac300870d0d7a17f4409850d03d6129c43a40e581ca063c56e817705622b5a072cad915ba063c56d842b02ea290c346894d08fe121441e8ad7205629d4438882f192220c45df8e350f6e29741968da5254e0db4435887918d603e41168b87135e041c2fe881303d6275443a82330942090445e8db101920bac1a98ab103f24a9407242b195b22b6c215817514861a344178831177e1edc32d8a5d065a36949538c6b135e075c24086af0c1a17a20bbc18f15b605dc85d418f831e0ac47f08ad685632b74215903110761a8a0c7cadd08562b640ba8a4305622974196847714ea0bb41eb8b930b962b5c1a88d351b4a253c5df92a702ce3d2c0c742ed85da2b5c61d8ab102ea290c56c85cd153e40e47b587170e3e2b4c7bb8a2688ef11543ff42ed95b2168c17687af12b6260c56942ed9076147a158c83b0b8a16f456b8b930d4505de56e82b113062b7456c817708ee2b5c2d182ed05fe10ac0ba8a43129a2b6c52e87e90e1a2a7c2e0801108ae24123f4c32d10e236c43f39055177e36943b884b688ef0bb40ba847714850ac60bb85a305da05d452182b108ef17143fe87f700223dac22b890515b50ac656982ff15b22b5c5a787e70fca1d5c3b58e3515b61d3c15d8d1c82ef11dc241817715ae0ac45698ed123ca20a2351cc910a3f057456a42b18562145e4c18ada856305dc56b82ed085605d4521894d15ba0ac4190851708ae40ac53a451794ba00442bb8481865a2b644a6905521562ac44388db1254e369428f42b1905e269c71a417782ee456456e429da00e2b6a0bbc327144e0c94240847d09062b640ba8a43129a1abc35190ab15b62ac440b8db10eae0a747f9880082eb2b7452e8ccd15ae20f40bb87ad105e2c842158a750806158c0ba85170fd23cf4621417582ea0ac440b4563864e0e8c24b45178dfe100c6668ad702ea205456c8a270e261c2454f8ad300ca17345eb804f24ee1b9412d86570432400a158c1770f5a2c8453a840302ea333456b882f085620f428b8a2718860ac40e78a09074a126228bc3a30ac50ac60ba846b199a2b5c0bb87ad105e1124416865b1642428441e833f08c61a341588a9f0b9a310c0e786af0c16206c5608ab124ba0d6a158c0451dae118c5a28fa90562145a0bbcccd15ae20f40ba846b0d1a2d3476a8c451412355486485cd153e01440538a27008a205c3ab8ecf02ee06cc8688124a19305d46668ad7217732fc8b44ff38e2e2b4a76ac3d721e220642e5875722d12d360ba846b199a2b5c41e868d05fe0c941938a271fe62a7c5a68ac11f5228243458ed515a61c5c99788009f532b6408b8827020635540fc8123080648625a6cccd15ae0c9c7f98053063e0c940ba846b107a1a342e285cb002243c403a81cf1f5235540a68b4ca1671dd43654ff3999a2b5c2e6883d1fe6407638e88009fe732fc0ba4ccd95ba2974850868d02ea2b7452e901d1fe610ac6668ab120aa253463585d524b60bac851c773102d333656e8175171a40747f9842b14ea297434691ff14123334850cd29158133362358bbf20aa2534635886b1692040c4078811006a181c70f84a3153e007c6668ad2a03b29740ba8add08d625342218335177e36947214ff382ea29d47868ea30522205c0ba8add15823f2c52e90551a5221a44a687730ee21a7c92d90ab15613c3662b8ad49e13412c5a24b8d8fa22b645a78ad90e1e1c345138a9f16f30e8c5c6417595b6210441d8ad513062b4c784864716f23474160817514ea29746a98b0a9e132b6c4c1883b10822de41658c309aab29d456c901d066a3efa5c7d12f103511ae2358b8f15b229741c2838b07122a2c5048a2703ae3c2456b928121e2172c6aa4f099e12330c5694f0995b229741c28a8b171e0e245138e678e364cca721c94f10d227926aacadd144e0c9c235883d171e0ddc2b1871f1011158e3d6856298e3312443445b98d9616e2235cad908d6289c1c48a5c88d72e3c56c8e43156211ac569821f14ba0e14545881b102e0f5c3ab912b18e21baa235cb8f15b211ac3838a9f14ba2b641c2838b151600f4504446b95a2390c5588b8f129a35547ca88170ed61dd440d837707ae0fcc2358e6700c2132c4798cde9aab2a2c7218ab115b22e3c1bb881b07ae399c2658a9f007a3552733c5eb0be6032497f8e669c872e3c56c8a5d07162824078881b07ae461a6aacd5514110ee630783b89aab0e2c52e4b8f971e290a68bc349103133e6306804d0e4203bc322827700e92e3e56c89ab86fe2972482ccc914e923e619392bc84470cfc623822315160c9c41e81771a7e142400848cf886e21e237ad013046515be0b783f88ad30f6419783b315b20e442318add26ce33747188bbf08de11b40078cd705b221ec43288f90ad219f41a889d1194206fc0e08f088ad315a456c839114ea0cbc1ec835108c62b749b3867b08da11bc650816b13c202cc786456994ea38c456e451f90d2219434f888b24ba205c757855f19f2043227fcc251a2d0dbe42c8dc3118e205c1ff410982120dbc228c199191d0bae5db925d096d09961968fbf102630846d8836f18a6281c92e860713ba323a0f8c01f0a0a2afc7198a6b142e) (ReplayFast.packedGroup 6 0x3bcc0948a7481c3118c0468ad5088a2b5c52e8ab115ba00b45688ac11aa6372463e8d29191a329c2918692816302c40cd408d81c22e3456b8ad9005a1cb40f7808d14ea297420b8a0921a20e2c7158adc83df2b6c0708b8d15ae1bfc5608417090207bc00f80ab156107be56d872d0c05038639680e103de180c56d41ef805a2b045688a5d03de00b4560872d15a202341b040e194ba00b45608ad101c20d8653a8c0f15b903860708adb005a2b043968ad1011a07be56b89b715b903860168ac115a22534235857901c234f453a8335262e07bc737942f1aa507be7a2851f0d3e0cd4589858e81c3038454f81ef003e354a0f7cad901c22a7c0328a09005a2b046e48c8c81c3289c016846b15822b4429e81ef0ad203841b08adc81c300b45688ac10cd211ac2bc8463129a4c5c2c78a750b4e28247ee90d1191a2d242798e231b9603822d3c403074a47fc1af8c991561163e3348f450a3e30da2b4c579158225344088d530bbe1784589819b0ad247fc53a8f450a3e1a7a2b4c02d08d62b045688a0921a22d240228e230b4e3c3c43c41ef866e08bc35c81ef06e2204c14190d11aa647fc53a453d83f2205c3ab875b1d162b5a28fc7692505145e5998b2089031bfc56c8a9f00a21c4c3838a2715a60e8c1938cae882f1bfc56c8065153e1c4c3838a27082e2b4a046c83918760232222c419167105d63288ee28253303c560411f872203fe12380d9288103960da80ff024100b62228a4302522b6c016851715a500b601681751e4a2b02016c56915b205d456080e5151600b43e8851f169e2b4c222812915b61204346894d1fa234746438c7d0546131436586f9112e21fc29e8a27061a11c482f80cd023e251c12b453d82ea2b0463e80c902522b6c2228a431a3a192c0728a8b0a7a086c8d68a5d135e420453a456995b205d456080e5151604a456d844514860e6c1ce8a27141214f668e8c7d083e0324761451f888a290c0948adb0a2f2b742408175158200b46488ad5092f347464384bb1d1d111652e80e515162b641c88175090200b45608fd102522b6c3468c651286099c1968f87020e3f1424b8fd3088a4acc44a88970a2e2b747eb8c91185221a456a8a27060a1edc7f486ff0fc9111656c80e5151600b42b48a7502522b6c24b817515820e44240832d1f8a319408389431fa211c49a1830d144e2b747eb8c9110f22b5428b8789088a347228bc7d115b225345698b4f0eda33ba24bc17515b20394545802d15820e44240832d1f8a099c4a18fd10d1a25343658897038a11c45c58fd715b904a6016848108d6039454581751582411c56e8d2728ae04a2228c19508a1120656e80e521590b5e2f580d90d9e24ba016c02d14b90a7695485ee805b2b5c14e8a4305ae03945458add08722b641c281750d1a2534495882f17fa2efc40d83f1158234a492e8129005a0b8c7f8429d81ca2a2c56b856914ea0a740728c47151505d656e8a5d156205d424081750fa2039454584391562125c5d48a75105e1eb471a85170f1a42aa28bcab10e9e0a4485544979d962ac20bac0e515162b5c24b817515b5125e5588ad7215603945458ab1092e206c1eb83ef1486145c30193990522381228bc06f0f4608845fb8cb4892f03945458ba914e9121e9cc90aa89032b4c6618eca82532b044a6812912560baa16bd31b15b5088e0e2846e82eb401c53a85692636290a072cadd04462b5c07287ad02ea290c4a682d715b6205c3b987711b621b2c41780e50f5a29742248cfe85af20ec16b8d1d083620a216bc757102e2b6c1118ad715b203943d681751486118c24081d5164a1aec56a8ad3169e22b46428c9113b61f7c825819905ae40043e244818eae205c56d883b04462b5c3268d1d164a509456a842b1921088e111946115b632fc111c48115b6088c54f807f0b9a20f40ba8a43199229d424b848721560c94202881710161c8c6868036892f088c54f80e50f5a307c32d882d15b9121e5588a091aa6314a240c223153e173441e8d1d064a1c74405422382ea290c56c89ab01ca1f0456a822309022b6c569817514862b64383894d0c8e347455882a3099651a46378b42890303943e086028447088c28b436f864e121a111c22315aa03943d68175148625342358add0ff2205c40d876707ee1b2c52e8cff05db0cb47df42238d7a20f43e880e502ea290c231894d0e5a39943e18adb039e332453a845710360f5c1fb83f506de126c6ba85530fda0c9411186e4829b1734391880081cb147c07282ed15ae125c29e8fb309022b6c41e817514861c5c01788011006172c1928075199229d40a68f631d1514f62408adb0c0605d4521848115b603946648a75092e147c14bc3cd1aea0a5c3a6451f890232fc56d41c383861d3224bc3d70902206c56d448181ca0bb456b9031107a3f842408bc50fee3672240c83d1ed61ff492a42ed81ca0bb456d8bf1092e2b541768adb02ea290c2408a27130622b4569448195ba147c34684808a3f0bb456d80e50c9605da24bc2ed10822b6a240c3770752355452e42ed95ba3c340728175129a40ac53a8dbd102e1d5c3a6874f10360f5c14bc3cf03870a5c14881c3002214f484f87e08563415443c418f864234720bbc83b17262c4424b81d516e9039656c8175148626ac0ba8a43031e2b6c072817715ae171423b890482ef))) (q (q (ReplayFast.packedGroup 6 0x30ae5828acb18562a545728bff14cd29d63af875d0d3d242e5db8a748eff0184485877e98570cac6158ed115de299c1968a4d1d0a100c1d28dfb269206340388f311dea3b8c0f94f3194ce0cb45268ed115de30ac1d284030eae37ec0c6934909b61b8c58187171b953c466428afc98571d5c7688aef0656299c1968a4d1e622f0c5818dcb1856284c7a58ae4985718ec31f8075044230ac1468f1123593d2e5f08aca9e8719844be4f319e62299a79ec9b715953cc655d8f2994263c96565914b1f2d128625088e09da31d5c35e93ab1c963b4453f8f15107235ba78ad0f3160a3c365728f0797722b2a780c82f0f763c02782c64100e907ce1e982f303e53c060c48efb977e21e277ac09503e62e6a771c15f0c813b7e3dc866b10593b56599882e9da3452c7ab4ecf905219045c94ca1907207b259ecd4714cd197e0df81b9096d050e6f1814327910a0e219832f077e328432f82830bc62cf2765c82525e93b1e5498ec715213a367468ac89d2b4fc45178713154d3a36563875b1599392e57b8afd0eb22bba71acac70eb22b126f4c0151571372e57b875b15f93726026891f1481370632493d29b7b0fc43654d3b8bae4172687c10703352ef635c86b718fa321c6838cb101662ef267dd09128ea0dea586c3771f5a4242481c5dd12050e065868a67070228c2663c57d1fa650c45a24bb38fbe15743f24a098baa331a4f9c80d14111f1632e89f28e230c2438843158f8a0c52000c33100011a1638f8d0e8233199c08c41c3a10a070a32bc06f26ed186e30d86568ca7186c32941618c36058200bc61b002d057e30d815e8aa3186c2a8454d8c36153207bc61b0d0900b607b802c82a7054c016462b8c5600b231dc63b005918fe31f802c8c87190c016462f8c5e00b20aac155005905660ac802c8c7b18f4016453f8a7e00b2320c64100591a0e341802c8c7318e401646378c6e00b231ac635005918ce319802c8a931524016454b8a9600b22a1c543005928264078a089703008c69d47118e2233ea382c56d0e090f0e19783c2922f2e045d940018002245a613cc2706a10bb61bf82ec9a1f0e8c81244898892343a135c60f04d501e6244807899df3fbc67741398e4204e229bc53715f93676394907e9b270f9c7944847907a211a6c7c39128b135d6a258b029ab74f6c57e4d55a47e2c0a6a9d147160535369db8b029a57489c5334d0d8e4a4f9a683c5d71fcd0e0e3898e9481cb0e0c0724cff80463c02675c7131d192e6e5cd814a82032ddc08043ad804a0eb2666c83b1f2506063938180821f1c840874c59804e316261fc025187d32be03993a2977b009c5de40ef8c1e03ba633c71d1dbd0de61bc904097e31c649d24bef9076518a5ebc727264904ae1d1812a84b71c6412d4bd19e0a25825c6cefb15f911062208aca96eb1e3498446c38d862c125a7d2db14cd25fe4bf8aba969b501c56542cf859e2c0a5a1d2d715ed2cc68e88aa89623463c5774adda38a2aea56dd1b914fd2b669048b0495af444c5724ad5a0162c0a569cd9316092b465f78960896712cc8664ac189b22f42318c63100592ac6683802c953f2014400831f10852a2e03a80e7233646cc1124a5d84e60ea40284a4395ca2c0c55d8b051596452c5d48a7f148600b440d8a5d00e2150c0754a75831224044344a5d88c6495c651926294871754582872d0fa206244f649979502265c5784a27a49e2912504c6b30d6a30da4d7d0ed14ce509c54a41c383861d3a48ac86712290ab62f585ed01aa3162121c243055926ae3358c66803b007455349a79faa11c45df94771e3d267e1178dec8a8b15145f141f383e64ffa4a6cf07050924be0298fa0920b287c9f08a90910b2a245f08a0090e750ac4128d1f05220f423a8c5750ace1d4216ad01905a907ee0fd819a8b4b370403a447397160de4239934307d612da218c5350a6237720a3c025040e07fc102887309ea2e7c541803f153229ac1ec8ca115f610c40a38e4d087e169459e48739c96287a3ffd00f034d1ff61c88fc28fef1ecc99d47ed840a3eac710834f02de31b23f4c10910f11f863658f308d8f1e043a78ceb0e9a3c6c89346afa0de205a1b9c37310f61a8c06d816f1de91a8e05a8d4c86e722144348f4305c60dca240c5ed2882176c4ba402d805a2b7485684808cd32efc19a80b9000625d2240c481106117a63078f148b7b1c3c12b45b1901a1b1a2d3cc590bd5163e9e684ce8ad30f341488d1e88d70ccc42744178cda4fd4416408d840a3a7a016c569011a290c20b8adb005a11ac5688db115ba2534a29881710361ce415b86cb10f20bb452e4569882e2b6c0168ad1102e15746e486908a7b1a04416441795822b740168ad114ba14f460d84168a7b02345218ad909022b74560802d15a2253456b853d0bce15a45698b4f06fe0cb4a1b8d29194e25ac34985b10b5621e44348d5b0b1e148463682071a71163e695816b06a115a6240802d15a2007c6538a9e8a7b12040468a4315ba2b040168ad11a52118c5588f971db2329c6f4441795ba00b42408d4714ea30ec20b412f8932125441c812e8a472cc44e04481805a372220bc839081221cc6c74361936a1a620f7cf1b100904a6480909281c3100c1b1835f07460892046c08d15b60cfc231802d15a2253456e8dc912f902360468ad5005a2b4452e8add01c2) (ReplayFast.packedGroup 6 0xdec9d38b4d1612060427780590c12183c36e418194ce42441bd8721185a028402683770302183c81780970ba10606533909101420dec52f881f169a1c84026837715ba4a6c0c08d250a4e03e425d89891b29411e2a4874c985b299c848837b185a2c242e387931eb31d5c7ac45c7a08a1ca419385c7100930b6584837b14ce424482283770e5201341938c2d20cd41163e3810e985b013439493bb0b8f170c08745c19992294a294ccc3162102860508a6706f62c241bb8c2d0b8e013430881d7027a1c8413b927881430dec584837719f20dec0268b090c22299c61685c106ee075c11d8011027a032439082390a52028425d84d715ba4a6c2f74c2da1220dec5848377185a184402681d7027a006467cc61103ae013411c84fd014240ba616c611009a075c09e872104ee14b468e8cf9030615c430d8ab080331844026852b0a4a060c2fc8727003230b23ccc839064e3fdc3cc8bc517261ab2820d09106f6501456e8d011662013479a84ef03021c8475d85268303168c4b5881e80d7013426c806b030139562ee86ab120231248088c251ca90e5619f83951ce930ae6158afca0731c9ca21502b88ee0f3a812cfdb0c6d4026804884ca02f1a944014dcb839e310a39accc914fd0dbe41e836e85071c5c017416982be030a0a2c735050605140b48dc113062c0c6e587570c6a18e48708075064a1c5c41e8509101611dc92a500ba3424dca79ec0111e6305641e74ee3875e1262725ca4d107a299c1bd837d0e4a0c9c509850908ee51d239bc6b70e6d37060b482830c6e4eaa39ac73521e62bdc582814505063fc458190071e611cd60b482830eae18dc9d58b031b9618d431c873500e934fe38b93b48e6b0884745416995ee1cd40b48fc315f905a60a281691606401c14142bb85760c640d34735828a05a458182830eae145e204883b105105a657b8a671b8205141d98abb0bae00dc6e58b050a2e25846e8888d0e2e05a41418757005e061c56586710c46187c0a487350a31336e224886897a7173466d451782c6372c1418169107a00dc0a287570e2e00bc0e78517202e01d228bcdcb006e1d5c2b8865482d32c1457b8961152a05a428b892b1ba1145e3dd8bac885b1c9441e8327039e2f4c69f41699dc62c120a2cb05028a2c0c9d58e4b085a0cac53f8a6705062bdc3ab8717005e061c4b08f3d08860f141df81690a2e37427d0c5d515953d2e1be8a12828b10b41418e4b107a0cac53f8a6715ee1d5c7a58aef1d9e05142218b04828b1d943b189611f420f141df8169028a1a7c28b8b049f433cf45824f4b8506260c2164f3d8e662c82725c42d05063e8472547378d7233fa216cf3d149a29fc2168cc9160510b614186371b822aec2eb8a7f1e7a29346f98a7f152a3cf452683d914ce10b41958af70e6e0efa79ec2831e7a4eac98d8e4a9e7b1d5c79e8e8b14ce29fc54a842d15ee3d2c57e4f3d8506088479e8dcb1a3a2c0a7a5cc9116093cf654a8a7f050641145d48b029b830a0c7a58f3d1b82400e38b934b215537061418dc10c8e3fc45814ff38976195279ecf3d05053f0e58290f3192137067a582831b823e866e58983160537063ab8f4b1b8219527b5cf6b160537062fa8dc09f07215c53f4dc19e960a0c6e087571f06139426e883d0e2e00bc0e78649215617e46868db9064a4f04029849f026a0eba11fc23f0df93e0e1418f4b09ca191c58190e121e23dae6d78a7e9e973d2c1414dc1850637047a5c647275537061418dc11e7b372c3238b029da338345654e9386be0d8c10f83b085070a0c5824c2b9e7a2b9236dc6e50dc6263c36d8571104a3e0c329428385062bdc6158abb1596452c2ea8db590261cbc416472b8e2e1caa59dcf3115ed297626c823700d7074403547c9864e2974048431d8e361f2411d831d0dfa201425986e28abb20a43208412890741e478e810c85073b445778757050615745818dcb090629fc581896f1676024c6d7ccc914992cee38b896f14fe2b2c0858db9269636bc6ed83771426215c53344838aba2c0c6e582831da22bbc57287570905253638b8d0d1a22400a241caf712c22b2c53384551a7a15145264455803e25bc38b877f21c23a2c4a6845708aa310c11f93b521f2348c2418800929b1c5c7458db50efe3eec1e781511b71249e13d8ea290df0b744a6477f89ba1b8a2aec2831da22bbc2ae9005107218f457e8ae50cc2007c6538aa88abb0a0c57b8ed115de249c57e8a7f1ce2299a211c71b10dd0a0e2118a131ed62c0c7688aef15ee1d5c00f8283200a211475e896f0e2e104c37184dd1a3e0b0c15e81a71dea0f346918099295d0a0e5e18a4d003e2a5457289610eae29fc1ec8d1f0c9e18f432882a30cc20a0c3ae8afd0e2e343437180530bf217d41d58fa088473dac5818ed115de3f0c54a8ae5084643cc59d45538aa63d2c74944239ed62c0c57b8ed115de108c54a8ae5038225842ae877e88472a5457287d1108a40142118a7e9ed73b443ab8dcb15de3dac7f8cfe714993dae40a8843003e507c745896f0e2e3daa3bfc3eb07da1dfa7f3cc47152915762ae8767160618f433086949fc31c5c9634fdd8e7641f27e1cbc314993ece3218f049f5b337453f4fa9881e3e4e1af835d1eef03d40f94f6b844239627b1cae51eaf2ffc5654f4b84f6104c1e64f3199222bf2771d0f3105d)) (q (ReplayFast.packedGroup 6 0x1dc1a0837f1c3642443ab8b09280a1df452281d7053e34748b2447986820dec84880bf1612043c5a6834116120dec8488bd7009a01dc1bf8a511c3650144db8a450c2240844c187a6889f01dc1a0837f06950df611690b4869720bc5284341817e01dc1bd8b0906ee29341be83410f261e8c5818a130696074419387571b1510767e38a7e86830d041b0ccbf16050d2e23b873486831e241a0842b1676207a1a0cb0900ee29341be8a130d76074420e837710421262138c321059a49fa05fc3410eae02fc3c480a0817f02fc1a08afd103e386c642827106821a348a543498b661c343468a4f107e1f9c17f9082868301dc1bf875706821e243a3434184e202fca02807706fe207c9568e1a84e32c2403b827106fe29144c1831b997e293a168c70d10323d1c3ef9055055e2da214fc81f0f5e0dec584837706420b3464e42718eae2c2457289830141077e20e86ac817f01dc1bd8b0906ee0c9c39287a30f2a02fc0ef8a4d15ca0df44238a1283bf0dec584832700ee0ddc848837f108e291205fc81f06f62c241938077017e42441bf8b0903a2207c03b8377032329045dc8c0f085628e48708494817f0ddc526837d14260744783842b088612548708a7e8143205c581407794d60dec03b80bf14ca1c9458483270142077c346819104e21eb44028e4103220dec03b80bf14ca1c94584832704e21eb440285910b7e025c533909106ee1bf45a686551d16343425d825d03a2321c81785f514b10a5e008872518860c7454f896f0b9d09c60ef8be3169906460c88f5883bf299c0c88a6906f601dc05f8a6516120c9c51b909106ee297c95e836f21c217020c8c37b00ee02fc532872516120c9c0508a672122118c1bb8dd70f261e64284819114be40c495e41918d1a390205fc0bf103e20c40c893a683672f6c2d98ca71b6220bc33687b706c1064653580bf00ee28dc0c88a69192220bc4188e1b0f5a33245298b4d0ce242645584191961202fc03b8e650ba102fe03b8b09017e260c0ef40bf81422cc4533870d146e24d41bd82411612118c53480bf14be16cc6648db110e2329c0cc823d089e233440b87710d9502fe5338a6908564244584837b06ee075c05f8991258a207c642882d1c361eb45588d3b2156296205fca6b14d228dc4388cc903320dec1208b0908c602fc7a68315089a232c45c40bf905629a451b8cc90332299c584842b01422cc438687d108c61f7c3f2875722f616a45fc82d114d228dc6648a53192a02fc00887cb052d02fe4698f3080ef02845988a67146e4244584837716221c1c03b81b3280a207c13881d7053e10ac24c849510760bfc534876b1ec202fc41587de817f29a43b58a670e0e24d43f385af131224041a5834906820fdc4e986d30d3e06440ca880d017e2cd214fca6721222c24138807706f60a7c0c7c83b031e49fa14fc81f1062207c14f867b16990a7e53381b3280a207c51b80a116622c445348f61126a0dec1208b0908c620bc3db8bbf10d222e443c876b0e0e0c543f385af05ea1b2a138ca670366501440f80a116622c441bd82411612297c130881f274e20c2130c5b30e0e118c653823d8cda19ac41587e524023d348008314836706cc53542298cc242220d9ca6721220ddc03b8b0906f60c9c95e8a5f045206cc0e586990b4608f460c8a69102e180c3ab87c3182908f65848a67212207441bd83270856121411e8bc5193e45fa11eca69198a20ba114ca6721220ddc03b8b0906f60c9c95e8a5f092a10ac0becbb9169901de1bd807702fa1c7c532417d82fa077e0508b3114be4e9c653417d961240c458883d7131101de5888a6721220dec584837700ee077c0eb81cb03a2123c23c848b14be08f462181ed1b422f140be41df80ee2c44533909106f62c240ef8a5f045208f447d842b06f62c2419383d7014209849838b930eae2064534426186f62c241938da10f5a20bc40f423d81422cc4533804307ae1c1c58494050b6626242898b930996193c52c422994ce0f5c1149405104a2622114cb09091a0f5c51b883914d2332442d8a531c36097c87041df96220284533837b16120ddc0ef831b047609c4863801b047a08a4586423d81320bec28186fc84532c241bd831b012a02641eb883b08f629a411e885b1c35077e1eb8a6716222c240ef883b107a29a46ab940483bf299c1bd8b0903be33ec193842b103e018c64f880283bf299ca0283d7162226245338b11161201dc1bd841b03be08a45a68c2d161a098414f4c2d903e10ac1aac02b0c6d0a7e584881f14ce50140508b3116221c1c1bd837704e20bfc4208e1b26aa089e3d787de83bf2c242048a53103e24340508b3114ce1c1c51b940507ae24d41bd81df04720d540fc820703ee09ec14f83bf0ef247b4265822680ef0f5c5888a6706f62c241bb8ca500ee0bfc1938321280a262420e8409121a30b40ef823904ea07e4490905f14be0d560508b3114ce1c1c51b89351612320c70d8779048a0d5456e80d901a23ad44708c6ca0bf299ca0280a116621c1c2d98c8320be386a616cb0916220f5c53394051312102420e80a116621c1c14d8c2d14be16cc3f3935520bf1f9482ec7ad216130b65848b1107ae299ca0290311313355c53446dd883a08da0c0c9d70bdd0286533909101424e9c0c081b30d26297a2e8cc911c35060653390910142) (ReplayFast.packedGroup 6 0xac400c8a4d16062bf44b083d1902e1dc43b98db10d950d260ac81b082af24cc842874d0a92152c2a18477002243840ab429795fa2aa45f38ae484e31edc3e7410fa0aa36cc3e7882c813f2c0c6d88ae515fa045c231809f0cda19ac82a89b4813f2b9457e811708c6024682a8db3105a1ed44da401980ee0dfc00c8b31013e291417c8091194e5012048c09f003201dc1bf8349147209c408783d706f602fc09b8b0906ee0c9c1e88477195a310c008829704763f24490809087a30dec38f8b09064e01dc1bf809f05f2291408783d7017e0ddc3e388050b460f446ae849487a301dc1bf809f1482291460d8a5086c31f2c823409f86ee2c241bd8137021e0f5c47c809f15ba075c03b837f06c24b14855436194a210ac1b0409f961201dc1bf834904e2293c0878463280a027c5a6427585462ac2062c17d0e99006603b837f069228e41bd810f07ae04dc5848377009a1c841fe8a4503ae1844659819116320fec062849907a2248413a8cf90d4a00621fec07706fe43f45848a5104e2293c498846312f90fee0268611259640ba0c8c1d70c2206421a4c3fb280a0d2456e810f00ee0dfc1388a4f07d20f9c52889311e8e4154365836716990fee584846300ee04dc1bf837b14a209c4527834915ba043c1eb8377064e4af45228375823229021a4c07706fe29442218349148a0d86520802b0c650d2603b837f06c22942138c10f07ae0dec03b837f14a204dc5848463031e2914138940506920d866078b4c8693294452288150692231c82a8db3011221921a4c3fb00b60ff2138c37b00ee0dfc5848137017e043c1eb837706c109ae3a6939902fb150c03a410f82fa121423d837506f601dc1bf80bf026e2c240878b3104e20d24a02410f94a2291402680ef0c1e29046078a39021e1eb4773874f0e9a0a4465e80750aca14b203cd02f0356191403a826b00f24b120bec37b00ee0dfc58480bf08f61eb42429053280a0dd47738779149e05f46ab8b10890b0dec38f817d162211ec1ba807706fe0dec58494051dce1c8459883490ef2355c5274349948a0be4653417d86f61c6c1ba847b00ee0dfc498837b14a202fc09b8b0906ee05f4a028ee70f6e166400f8423149e1b8c59890ab09ca291403a816303a20d243b887731b6626e20bec0bf06f611ec3d6807706fe2c241938803107205f2087cc67021d11ee23d8b0900ee0dfc52880bf164228e428b817c88f70dd403b837f14a2291440d8a4f08f3339431e444f82b21f0c0e140a3a08a028a20dcc851c350dd603b837f1036293c138813706f62c241bb844f03ae20ec1ba841b0642127a227c07706fe29045288a4505f241021bac07706fe206c68e8a4e86cf511c694887884e30dec03b837f017e04dc584837704e205f41b0c327257a291452888390e2a3b3ca418a3884e301dc1bf8a51161209c4522881b149e2e4c2048a39088620c43308640869720b418dcc890d2109c603b837f161240c40bec81b149d02fe138837b00ee0dfc5848137017e05f418d43418da21b6435a82b3187d0b46224844b137109e657289610a8a2b2a138c37b026e02fc584817d06c1077e279860882fb0c9c5e2883903bd05de026872920ce0b2c13c413780ee42447a58a4c817f04dc40f807715962bf482a8fcb1a522c2409b881f08c60dec1208077017e2c44526817d15960b449d9832d15fa1d5c1bb8869117209c40bb86d30fce081c18a4177822e09044358b8710f22b2c4b084631c7627547ff8b250f1e041c0b189b5068205dc215837486832b948a5869684e32c2409b817d15522bf41bd85b304e22b92168cafd0eae2c0c69490551a2e2bf47e593b30eae0b4436c42f58b5e1f9a168cb0315521d5c2648f6110d2258417a869e853f01dc526832d1da105f61bd80bf16120ddc14f82d1108205f2168c2710f410a7e40f813715fa293405f807715ca0d841688e1b1c76493c7168fa1053d0b461688b0906f601dc05f8b11026e207c1b08a4d164a03bc56e864315ca141419689610eae175c3308acb1d5e41ec1a1881285a304dc1b082d106f602fc5658077149a0cb45888b09102638ec3608b2501de321c56e42d1959617542ee829f8c7a2aea09bc0bf162201dc1bf9405026e330c527417d809a075c308902f2596018c96292e8826f01dc1bf837b280a2c2409b8e1b02fa09c4522417d80ee0dfc9568a50826f04dc1bd807706fe2c2459280ef15ba210452286430e42372209bcb0906f6090403b837f017e29445888137148a5014598826102f904de09b837b161209c641d82711a3904de3ab8136817f1d5c1a080bf0f1204da0c8c04d16322d9473180c109fa2b0209bc07706fe1d1a05fc29f06f601dc1a0837f14a2424405f8b0906ee3b9c3d18191026e33ec23d8a3908860be4418413783a2043c39282d1295e140c7c7813685a306ac09bc183026d06461bb8b0906f601dc05f834121220dfc14f8ee70322043c3c9832705a24af430942d18c2e293a0c8c7a303a21e541938a510f2e0644522429f80ee0d041bf893106f6294484880bf0eae0904584846306ee0a7c3c0878b1d621e24a02816303a2293c1688b31009a1c9c520834b08560d9c22180691472438428e8f3c853f113c1bd829f16621c9c23c429f868201dc1bf8a5106ee2c24848842b088628e414f847b8f46074420387f4853f)))) (q (q (q (ReplayFast.packedGroup 6 0x7be52a8885151901065768a7d15ea29943c78ac88037010473f801b01e22f0c1b1849309aa191c4108dd9108901065e18d1f008207ba07bc9ff17c229ca020c0f70037006c02080f10c1e191c73f8c691786124c0fc863d0bf612ec0b085ad0ae10586215902309e9010668f863d003601043238bc321824b8c2a385ad218621142a891ef22c21c7435885ad051a058441585dd0696188c40983bd14ed15c657d8af315a64502146c6ab105a19845614017851a4e545cd80168aa30ae40b0454795d22a6450b8779192d0ae62ee85ad0ce23e9a0b0cac30ef20ae2020c6470c7a1634323863d0ba217dc327801b02ea01040478cb50e520582274c5c10b5e2a2220fc37b001907763bc869082c30bf41b685c30aa1044640886268037347c00d84d505462f0c32786510c7a191c20f8845022203c40b084f50b5a2ba44b48aad15322bcc5678a6b15061de42ee9311066a391c6f189f31c1905868778291195e2e6c054815f0a9a15c2088c01b0222347c3c88bc30c8e18642fd87fb23ba24dc1b14111803603de68f87911dc2023c323863d01ee347c32884d5108a13a40ee8bc30b32044422c8161036113a63e18d812162151c145801080372f0c68f863d0c8e006c07884e909ea16b457d8af314d62b3c541878f8bba2c2a274ccaf1b0a04fc21585ad15d22f9456741ef86c608543c7401b9786193c68f81ef0bf213a400d878f86c6086c4cd41ef8c8e18f42e8861900a217ec0f7858c8ef319743308ace8b1b13d42d6858d15d21bde535827397c22b3a0f7ceef1a3e191c0ba82bb0082023c65a871f04e61bec37b81ef0971174600685d11d563394546473594ee39e466e470b9c623aac416464b8c961b065488a8919e62a4a325c64b158e2b24356d04914e5192e338802b1c62454c6798a7c8c0b006c7be815f012a36ec5cd45d18b5e1706338923c8b5f2b1c52d9043159116b65cf802b15851646582864715ca299c2c88a948b331e0c77084d5104a347c9398cb50082266a2c8d0630c7916365058b9f142d15c63e190ca8adb13c44188a988acb2a641cd8a348a8b2a4c6418a8e883f26bc1c080f11a3e107c761452989ea20c4293d14b09e20e149d3438187022c3c54a41df8cf2077a28bcd79163e2c1a284cb05146a263c6738f7487232c143d8895b0fba3dd4579875719a628d2067cb01155a2bec1d985dd0722135c06787b10a6619bc2c644d783322f721c8c43514d5033e2ee8b05072225a4435887910d241c45c3832d1cde39340cd810706e21814303823312ee135c1f680cf06a1135e53a8f0b13b912460dd8b8a891f108c68f4461886a233a20dd0dd10510ff668e879b0c9620dc38b8c08878f106483943c1a5220f04539437b973e18f21b6c4d71a9d09e68a78c91158d090e121836c841f051457b8aa915de1c2c55d41ad81e6507c38d8ce309ca137403a808f0472268209cc5430ea504de0e18b22817f100c1b08077926611dc79e401986f62c2409c80bf026e171c03b87ad003206b48a5882d103d01de00c81ad103e04e405f807706f62c241078e1b149a328413c8b02841f06b400c8b0902720294581914b15ca207c5658a4d12c202fc09b807706f6083c3928b111b0e34b47b082d117710a7ea3c874c835b0064584813906ee0dec09b88f9035a40c45818a4d0c6a438439a41ad80322c241bd8137017e04e40d6829f160620e405283271c761c943ce86550f321424822945f230906b65848077003204dc08b8463103e0ff453f841b035a04e400c80bf026e0dec584837711f251d472583c708ee1d5471d41ad959619c45728db30359106e00c829e87fb00646d743218a961d32107c327100a02945818327149a3c6c10780710b7e1cd419384771b021f0c3f78df4841f3c6c98387ef0e99063e41c917d08c2528c88440798c1e03bc390804d03ae01e46594139803204e45818afd026e0dec1fe818f207214a20c7c019159604e45818a4d15ba17542d685ec82730064584837b026e063c5728139103e18f43308afd00ee2b2c2ee802b0836351c2158a7f197621ca09cc81f1612123c00c837b026e0ff40c7837709222c241bd848f0c8601d41908b93026e02fc1fe818f00322bf41bb914b0836083c09c45078eaa107224fc02d07a504e60268721194a0d842c98011027232b2248cae50ca607440c18d9501f2333c565448f9612207c1bd813707fa063c32786410ada15c400c8ae50cc22b7409b837b009a1c842938f3f159512366078a7e87fb006409b837b1612027c1fe8ae5031f40c40c7448b9ce229fa1fec81f00322bf404f8aa9017e0dec67a86430c8201d41fe8e1b0c5a273c2118aee87fb006458480bf00ee2aa467a86410c8601d41b0841d14fe0ff4590441d8522477423b862f09210ff603b8019155233d4320864300ea1a343d6896714fe452c6a3409f803201dc52680bf06f62c2440f809f07fa1eb4316848b16222c0c57e876b159626640ab841c89171c6c3a686e32342108c8554485a0aa20b4283882e87fb027c00c8b0315fa14a400c881f149a04dc584837b06ee0ff400c8b0315fa315c70d43fd9606332453f83fb07fa20b2109c21308f708e495243fd8ce22b2a1fdc1d7056211dc558840525890ac62a4865715610a5e042867c813f207c00c8afd00ee293409b8b0915ca027c14b866d0cd6) (ReplayFast.packedGroup 6 0x142c3f08508919f0e146894877870a0cd46db81090f7d208e3008aad00362bcc55f8e33168d18060678601150a208c47e88cf09e9120e35e872d097612f4796887703f2000c0f5848291fb1e2400d88fd105d02c62ea8e27191e320426180b090472a3c00d8823150d26ce2ea82688c03033c30088fb09e926864348c6d17bd266648a90a48c03033c00d8601105e1e2447e46018c0220ba4c8cbdf17161dbc4c4c2f10fc925de3468c6a92cf175c48a8c73185e11bc0b585ec92b731b444249158bae373a442c5b517161f9a300c6010036221448a49379a060822465c8cb070a0daa465cd2714b50dae497836a910b22141aa8ac4910b232c442492f8cf64e82442c7b70d1a22141aa8a9c910b132c64384cb110924865e785d51fa2320463686a313aa3142062cb25018924561aa8aae8c03033c00d88cf14fa18043c48cdd11fb1eb43a7874d23423cb415e8d1c8c03006c067872d119e29f42c68ab9177e33744188b8d14ca38ac30081970921233e06788cf11f710ac8778d1c919f033c41787ad12ce3472465d4770c6d18065768aa71b6e20445a3458f821236dc248c9150f79033e346801b019e163c57d8aa515ea29ec55b915315ee2efc5489457105e1c3441889591686298c71583351b4a21e430088cb0cd2131c63984908c033f443008e89185d232ea2b88859cae31aa42dc9d51025163e4428aad160a033c42d801b157e1c3454c8e33159e163c9fd8e97160a2a0c54c896909ea29ac1c283351cde04247e888c7a62e30da2c7cacf003638cc55f868d184a1ecc5678b0515062a644b484f5261629ac08b8385066a39bc7e88d130212420498b8c290b1d2216067885b10df1ebc6994847908e0d9a42dc01b22be2b24549858d160220c433d8679105e1eec43c884794fa25745c68a65066a484473793171a1d208e62786368f9f34743268016802b005455a8a3f0d6217d659582070b5307fc2e1439195722bd457686b10f9d033e067811f95fa3f0c57b40cf8bea006c3f78a5112d22a6456c8afb1c662afc5568acf023e0e44067944914d613ce19693af1cde39347e28c3687232bec5808aad0e1a208c5678aad09e616a428684bb0721208e5678aad16022afc7198afb12d21a34535870d023e0cb40848e6f262e208c74b93fb186d208e3d9906b11fa066c0838c8e8f4f1aec41187a6904b1aac31b45f58bea006c3f787e1157d1fbe27486368fc334748128221279d00769d986d318fe00723e7c7cf1026007463f834719011f3e9d986d3040e07fc3e785c3154a314455b45c3990a32443d7904b0332170a3e7cd5b15711946972916e8beb006c31b913f09d24b922c8c4d500563a9220fcab7157233cc5574175a52e03d47be4063951e2bac5798aed2086298200dc591083e191c54c801b151a05d431e401b8c8e018c802801b108911ae198846a86233f14188441f8c8e018c20f8ebd03f217d400d863d18b617e65418a7702eb19846b0401b80c61c5c3c9877f1d7a25bc00f801b0826347c0ba842305860af47dd8b9b1a4602a4a5745f580c6107c3c9865500c6007c323801b1a3e19442fa85f9084625e41d5892e883f191c031800d108a30cc80287cf0866107c39a47cf94ee29ec53e87998f5e11e22cac5950a99163e0838efc8af7493c53341dd8d62493a0a3cac9158a25247548ac72272204c6418e4d0b1e17940ff8edc80c707740318af300364b0456c8a5115062a643238b0518b6003457481470c79018e00d864703ba018c282863d0f3216b414682a505ca15ec5368a89065e111c66885dd184a204c4358b7d1e5d15ee4158e3114e6155666885dd0fea39521b6c54b06d9077600d86470f9e2bcc00687d115d22a6452880630c7a1de45678b0519a217744b4850514d60cb43fe8c1303ba06fc2bd87e10aaa187a2a8c55110611f3e31e86470b5a1f3c3f7481f85ca20ac2ee8dad0ff7135c5db886b16fa40443fac4ab0c3d1f3e32385ad051a0b9441580630a0a106c2ee84d7176e021c48987cf0e5a50ac7a988448f9f1f3c917441b88362a223e7c5dd0f9e39523f7c28d10564caa3e7c5350c3d1e9e0aa83ce8f432b7c3838aa088230bb459f40638036191c03184110c7a1e845288a9915b24b045418af315d20f640a38d0a8f4318f4208864709ea16b2152c2a5151918967138f2b020110460318d1f256e10422f1c5ad0aa310ac2b444119a3e0a8c31e864700361044528896915f62bcc5748acf0d621de42ee8e0d06620ccc5f2861f0d26059421844118c7a347c20882a30c8e006c2f38b09051a16b4415842b0aa2045c1e7813f0c46189440885e50bba178c2c28b9114822a245618a9d158a3c8c723800103351e765fe8a668c3b0cb4535441b97fa296a031c647001a2114031863d1a3e19443259429057e417414640638c8e2114006841b0c7a347c03185ad058231321e0c671151229cc75483d9086637cc30e83c08f3329043388e5c8f2329045288a4919e6292a3c7cee7136517de6488af68ba349d49a745c390de2d7a2e0c51b159516666538a6e8037439c00d42a595d210cc53b41438b5a11b44b48af314d62a0c5678ae9066a3da41df85dd0ef2050c40982a513e50ef61de86288b1b2c042198a7c892311b4248846e8ae3281c0158a16892306d42484547a1d22ab456784f30cde36aa26acff91601)) (q (ReplayFast.packedGroup 6 0x324421587a685b74e343d787b50f6e3b9c5638a63245a4cd4196892f10d62e1c1238267211a30a425540c388e241b4237408385b62c1454c83bd060a0b6c582801b15e62c043808acf157e38cc061808309fe1dbc3b68a83153225a427a8a6b1fa20cd44f98c768187030c16d8af3060a13dc00d8b01159e2afc06785050d1a2a0c5828701153225a427a8a6b1fa20cd4084858d93221db45ef44f780362b3c55f8e330e5a309427b4581a0121a7a27bca83160a2a6443b8a6a860b0b6c54c8b05060a0ef61c28a6a860b0b6c535801b01860b6c54c8b0115e60c145678e3307662c1400d8b010e022afc54c8969019e14143468637275e24541de89910cde13fc4a98f3518da041c2c0888d0867052431043bd80362afc0b18b2518fa208c06c8a50860b2b3c55f8e33184a29ac582896907661cb440a8637275e24543df8305086a0b8c6db846d1faa3e1c407840105662e8a1aac30526863f5495942db877a2b2c16d8a9514fe10cc1aa43bd85b634cc16d80cf00360ef455a8ac50baa2bb43db87b514f2458454785050d1a349c718827110d2219c44a88e309ee1f645308385066a31dc79786071fa2277c959847089ef021c4558a8f12aa13dc53083851fa230ba27bc5d5151e50846638d0314c20cd44678813095707ac11943bd85b6033c282801b0b1a2a1c5498a8914da17543da87b71892219c471863715122a1c2ea8671005636b479784f725a612ac1de430b84e2227c33c87b710d220ac7e88c6d0d420c2a2c6c2db003616345648aaf282e29cc21987b70f6a2524465827112ce25da2c6cd2701861cb400d86370ce200ac718858d14e21ed413888e713310c2e43488ef18da22142668cc70db21b4435a830a8ab72ecc4c442db85b60e36565863721e600aa1b2c38d040a3cac11a8fbc85b70b6c5478a89104a006c5438a930baa24f41d987b50f6e18dc338802b189226cc5fc42db85b6030c47d882e85b70b6c06180cf0a0a1ed43db855b0ebe1ec456285d50c6e19c479a947710ce1fd41b247b18e021edc3da872d0c6e175ca3b8271010e239c4558999129229045848f2b0f622894102944f13aa371c0cd47b1848208cc8468a5a8ebf006c55786370d8319c42becbfd14b1156e0618d731042208a16dc0c300362b248af882515923094693872d0c6e124421d84d48187030c067868d00360b6c2ad8afb15e638cc9608dfe8ab71b042ad886f0c0a2b222adc7cf0a0a15f43af8a911d8e156a3afc75f156e2b1c5248a7b22a62c241ec88310ce2274466e475f8afa14143af457d95ea457c52593df14f90b6e06180cf0a0a1a3400d833f0afa2c144b48a9915f62afc5808af31c662a0c3ac87010d62320c6ff833b22e231bc262884d113a23bc18585b50f620b6a185c7e71a060c2c104475f8eb2156a2bec0c30afa1b0654a862d1f5915f6061875f0d820b5c00d8de91d8e2f3ca2394571a4e21a4482857d15d524163ac8c6d22a62d0c7e8475f8186006c360875f10df1c043e7ca8f1d5a337453c475f867e21bc4ac8a91156e2bac5638a7b22a617544189447098619ec4a788791686227c7e88c2f00be13347e989370db115f68b08c908ab71ebc41686cd0fba15f42ad85b511de4e4c32588e524a11b060618af515da1ac453e8ac900362ae4a228c768beb1acc67f40159d92452400a8a9515ee2bbc8348a30802b374c00a85f515222bac5248a2d249a363c7d5820512da131440786b519fe0d4a2fac7af25da1f7c482830b22e61516a3485c2825b1ac459540c3819e1a3400d80c3023e0b5c0968afb16021d6457942d79c6a2b22096c0c300361a34067811f25de2c246f48ec70a0a04b416b814515d63ab43af875d165e511ca2b936b10f221a47e7824701b2227c4778357066216d47ba820a85af2ebc2ea87590ede1db416b944728ae349c9b6412d975e175457a8aed0eca3cac682411f876604b408f44519e56276c2e1412d825a25a454c8afb157e2c045798e33159e294456c86b10e0245bc59584ff040e07fc3fb8dff098a0ccc2358c5910d611447e8412d825a2b1c5648ac51d52290438085f4825b18140968a8715222a3c51d85d51bfe15143808331040e170a096c6050a0a018c38086c1002a17543ef87dd165e0c147e9812c802b005455b46c1a71a3b9c350c7011b1e349c1388c7d01b20344677460595ea2ae45768a4b0d624cd45324525881e14922c8c6ab159114967fa835d074e05d2096c4ff166d030e20780cf0c0a18dc5ac8d691a3a1a843e780c315ee2c1457e8cf31595030e00d80c315f62afc5808af3159e320c0fc8c991fe9030e360840f0036273c2c8842b0872408c5d88d85092603d4061835d09fa04b429288fd1d76296a4e7c01b04363fd49cf88fc8bef2bf487985f68c0b006c22d8017881e347431b90c1002e1814071817492b723bc4ad48fda71a301c52c4823881e3474284c2910ffd033e06790f30a111806409928916dd15961bb8fc08a13033c58283551595125e38d92fc819f208c3008b01019e006c55f84971c6618dc2f58acf00362afc55684510f121c3454c872d09763cb466981f90aca28d42a3830d04a216f4170850b0f7e1f9224bcacf00362afc54c850925fa2a0c38d8a351c5e125c5284509803638cc55f8aad0bd61e2400d8abf153212ec7968cd303f2159451a830d0b7a) (ReplayFast.packedGroup 6 0x13c4336866b0016016458482f901fe0c1c66e882f241a10ac21d886b10d2154c34f87fd0eca204423584c509e50c1e2788b0905f2199c4a4866d0cd61f443dd882b1666219444583070e0e1c241c78eaf021a31949d340598cce2b1404184f1067601644178439274d0cee041852680b319ac33687bb10ce238c59988b910f620ac19f86671292006c557808309e2002c3e883070e0e1c2427c80c3037e070402c851901b61202183c8ef18de0a9434f858d0cbe16dc23784cb28a10a963b28fc10da5088e0418ae10106088c1528a7715be20bc0418ac30cf619e43dd886b01062b0c358801b1566254463b833d0676502c427422381062b0c33d867900362b7c3588ab3151a25440058307087a2c245228c7708d219ec599882b112a088a21ecbf51f650c1e0418adf060e10f2234c82f087621aca05846a887b020c5468f3b105d0c1e0418ac30cf619e400d86b115662a343dd8b331056021c44a88ab060e2c245228c77044731f47e880d7068a088a183c40f01062b0c00d91170d622acc546800b0fa20c1c4098fd106ee3b2a183c8b9112a2b0c88b86b115662a344a883070e12297c2938c7701860cdc0e2823302064182183c6b1102631bc34f876525ea1594369407d8106452a005c0830016452c0058083001a00563ce8a94801700540418845001a006c03e8307001621b437f87190e36042c20987ad19ca13dc53e935914d9104e3c4874f0e9a263c8d08f2c860f0c1c2098a54812302443494413860e020c006801b150e2a3c49e84f1151217546948268860f0c1c03e855d0826020c006843d14c24514854443d802a020c422800d0e0233942c08b09087a19ac2d58468887b3a1c6018473215220cc7248a5b087a10ec4d044738cda4e9c87e843908e500960138023004a40a4498458f97a224c2183c4130106003403e855d060e29845ff8ac4860f300c041800d0f6e1ed403e83070ede1db43ea858d8cbe1a62183c083001a01f400a8845060e296c7088a530b1a1a8451b458d8b02103c15c43078e023fbc83183850b020c1c5fe4105820a21a2183c30721f9160632186411d6e2db2239cf1708e62e2c347455d8036020c006807d0a632abc5ff8a588827020c006914f28650c2e7978b4a80fb00540418845001a0c2c0058b8310da291438d807d14ee413c209430b81060034571801b15662a3400a8adf061620bc152882f085643bc21e870112a22b0c1468f9d288e16340b18f048617020c571800d15be006c5468a5f26561c041c284390f6e1ed45598951222e2b0c624830b06ce21a44904015802a020c2fb800c8a4b14c436640158106005429245319fd64e4a292c11f001a1cd48f78525136e1ab2292d14f0e1629f21c8ca491c5a2912183c7011b1e515c0c4808928d20b5e43c89cd13b24c82165c54515c100561d98083108a003418383910bae005401d85ed051a1e442d6811f1cf220ac75780d9087a1ce47918f991961005618383910bae020c00683b3108a006c165845b00c63abc2f685ad023e036421e8f9b05ae005222dc40f10510b2e22d857505950e460418845072213de2ae86430d750e4604188450c861904209882905970c1c041800d00361d5c00a80750596104c00d83630a4a03242f68c7d1d4a457a178c6670eca242c34f411f801a3aac8f840639dce0be44164015801a0ecc00a82410f1e00641788bd100c616bc2ea8391023e18146e78ed91b1e1c044db84ff14c634a44f843918baa4d6c9d993910722373c76c8ce90cce2fa2183c083001a006c55b8307156513ce40992890dad0d5e06b90c50d3a0d5a25ac4c7097a1602236c2050bae1ac46ff83310666276c36a815d18b10b4e4ed869e82bb175c990408381060b4c3c187c10e9e20dc6a2815c886b51dc1fecfbf167d0f0648680191a662efc1e08a871512163c52a43c1921a00641e088cb09220b647df846d146e0f6452943c194e22e5c51f438d8e3e201a169c08307fa0b4a1c0cc7915050d5655b86b115690b4e169801b06aa2afc5798acf14d62beca018a5086ab0b4c1aa8d610c6e0f042e84355a00e020a178ca8715222a3c5448a55280628ea169d31b0105033e2eb8b0a81333f4c17840838106033c04c8019135e4ac41c0409981320e3458240998106033c169835501322a64535871915060eec989930d14a102661aa808305a61e240678d330f5a1d343a786370e324c4c6b284b5015a02642a6435585a6020c3c48823019e1c644d2931309c2104c7f4898f0ffd0b6e3608aae85a70b4c54c8a9115262a24679863685a7020c06785050d1a006c16984f505b625a457d8abf160238cc5678a6b15060cd440993171cde3f448408d1325f60424083875f109e066c4708899114e29d41aa903f04650b6e3258d33003613d447e84350f5e1ed43db82db0e3225645638a6314f643d42ea892f066a08dc138881302c62eec4588c2f2102344c4e0805f03d60a1a21acaf51592457c5328a7d066a3efc42342d380361fbc55f8acf14d638cc5808afb12d20ecc06785050c6e4ebc73784f714a20cb499a82471c9a1d7c16984350a6619bc4a98629020e3d2221ac4350c421182169c32d048e39bc9d792a709e63f14083875d0a62341c7e987410cde265416987e28ebf1ecc612906b0c4321ac0cd8b7d020e3cbc30344f780362afc3f08082860b))) (q (q (ReplayFast.packedGroup 6 0x5cc89d457d956e4e046484553959219c455c859100563cd464782e50b1206542484473947e1754520445188e6191c31b8d1d0aba0a8c2288abf159e2bcc5288c7d190e03640688f2b18b11146323863708e6154c5328a61169e15842284553801621042a98aed15d633cc5624553803215f42c785528afb2ae45258af50acb1ac45da401ba75e057448a832d102651a435989f3040e0d3c1a9944f07c2213c00d889111d219bc6f845619082002a2a9c55d21d241542a9455d8bae218a2a9c55d065a51ec409887913aa13cc2a98aae8abb28fc520892f0981154e06885b1289d14c64a78da50886351c5908e2b18d609c408385fd10b507760ee8a5088a3298c94d9355146e1ac46f9845089f33f2c196892f0e0231dc82a94690d6621ac5be884f1e5e041c01444f3820e01a2260ca3f148219c413444738982002c420864700ca18dc00b843100822bec5358e3316162bca020c041086211cc6bb8671158d130600588410c8e18dc00b86a9083e3e946bb85d7168e19c454e40178c9a002c420883b002e116a250c983001511ce3d78e7111a510c6a358a82881f175c2f685eb1d5e103c2608b80881f175c75785ed109e10c44488ce087d70cec7578dde87bb066c1edc10d0783198c0c58692821b221c43c810d20290ae60ae8b7b04450a76409833318b20a72145c5970bd619746688ced16e24b846f541cd9b6e1efa0dfccff0b620d4a04ec3b11f25020e4468ce080fb103c22d8bc5235205e40f940318c9a073200dceaf0bae17ac2628f2b1bbe0cea00ac7390921002e15c8015006201f4005801b01062a6455f8a6b14a2175c2f584bb1e5a3bdc0fc87230e4a027420983d70515020e03e80150e5a002c3e88083003606fc5438a8d077b175c33084688573002c00a803100fa1e0c00d83bd00fa020c00d82b9037e2a1c5468a6d0bae103c7f142b98016005401883b30e2e0eea0dfc00b002a01f439687d10106006c05d94770bae06fc52f866113d906fe03e8083028710e42d6403180fa002c00a8083003620541ee82b902862a5457280311609050e6bd83b307822a6455f8ae915e629ac2eb83850bda17ac26184cd0d4606fc62c83db02850f061e083eb173e2a321f5c3850062297a1e0c72d0fa211cc3308a8d14be0cd41e043dd80321cb43e883dd12d22a6455f8af314d629442eb8fdb0d860cb406c80d1184e17ac4af83eb099a1dec34f8b350da50f7639687d107ba11ce05d932b0bae11a6a2989ec87bb006439687d10cc22a3452f8a45065a0f0621c8434857301f404185f900fa0054041801b081e0f0415c8a99157e2ba42eb8c970bda285c0648ff5230e124c1e98e0502f21d4432942b98782103c03e80830572106a1e0c07d01063d0218ec6611b990a2e3f58b828183237418e80ac80fb030458290f3106201f4060c3c1018106fe0df83dd08dd030600a800b010600fc060828b23b111664ec88788783006c060800b002a1e0c39687d10f821d3c13d828b09ea0f02145c01500161e0c3e0864304d506c64088fed006905ee6d28c6a8183002c00a878301061f041b08f9f06421d3c2a18eb70c8618ac31780c504d60a3c15e828b08b20d8c00880e3018205ec0d844619eae2a5221eccd501b50cee2eb833a860f3f6c5dd8306877b2afc1b4c5d71fc102ee5598a8720c6296200ac01501062bec570922d17722b1a00ac3690176002c00a87930caa12ec947438f94763a0c522436981760da400580150f26195425d856086d302ec00580150f26020c75e865503f212ec1b4838f077a2954544933514750ef65848189077a2ff44168901083628dc3dc8d251756513c5e643bd8312199c33593a705f210e428c832d1e3a25d4417438f86d2002c3c986550976507c04183bd071e13c21decc8708350e3e6018667274e289421c90d91e0227642f5436980161e4c32a84bb0106006c88b85ea8177006c55f8a87010601662988ab2802b02ec02c8015160902ee03e80598036016455f808315e62bec358800b0176175c6278915102617b41b4861d14a10da605a8ae91532175c3e8833f1e82392464b861f071e1a42111c22313b61ac4a3484608177016405d8a5100362afc57d8acf15e61ac499a8a6a8177016405d8161877a2a6205dc00b087a058400d805915e62bec3588a9901762b4c55f8e33159e204c239924681772afc57d8e33159e323c57986b1102602ec55f896914d639bc1b4846888c3275c409833318b217bc1a39140867b10047ee41c18d621d9419e41618036016455f8af315f61ac4535851915320e140418ae912d2002c7198acf102639bc99a866507022944207843d27de2ab438e81c115a611a41b4846102c2181c4888493243107065568acf1c662ba455f8969048211cc50b86150382040c09286070086012c2778c3909422172239c3a71d9511a67e886b1054a169a1c7c5330b6e036c44188f2867717b4183cf6519610bc6627926c80b30bc4547805914aa020c546801b150e24f46d989b308350bc602c923706760c1c02c82f0867b080c36942f180161f4400d922f1c92300c358882d12022ff40c4841b0f724a6c69288131b9e02ec1788bcd18a2070479086968677016400d857c860f020c995805980b219840418dcc85a72764409422398de0b4a02cc2230cce2b1c75486671292006c5578ac50106) (ReplayFast.packedGroup 6 0x32342ff85df0bc20c7214aca0b14ee215c561429380c6369c2288293052a299457a8a111c2628bc2288ae31b6625741bd844928762b244168d2f191a1ee416bc5ff0bbe17844cf4295852a0a4c00582d714c211e453142d78526114416b84fb15d50b5e14a82930016114416b8479156e2b845078963158d148e2eb8fe288f332443d7842b124e2d7a16bc06308a20a4c1d98ec90bce0aac16b85fd1b4e32144ac8a0f158e481469785df0bc217fc087831d845e066a16bcae121be04b40e081fd0b850aae5148a2d190a1ebc9c986cd0eb20224330877d05550a5614983b300c6369c0058463102a0ebc14a895d15da2bd45178a4b229250f41028e16852b018c149829514c20b2e5318919146d0a5603184511d920a4c9ee83b31b4e002c14a858d0b1e06dc336866b05963ab45758a0d148e28ac41780d727ee112445b82d685973b241658ee725de29248988a191dd6415439e8b2b0e7e07040fe88ea85971514516824b141d0a5603182931b4e11449ee82951d5a11e214ac45127ba0dec76480250c7a112c2248661072243a46728c85021e0cb44348da9145a388478c87ec85271144149829505960c7422c42cb80c60a541658a6114b228dc4fe8a1b01ae510471042cb8526114403182950596199c17c9145155e28941258a06852b0a4c228831d0c790a4e0318147052a11641498aed14ca28bc55c8a4b0496284222cc00b08121604321864100ea0a4487783d308fe4e2a149c451028e018c6d38ec9232e0b2c22c82930a46281c50682698baa36cc13445239f2e2894520824b158911666d38a6114b228dc4fe8a1b01ae081499e8e21127e248c814880f17463162149d033232e2ad451f8a23140a490419689231b4a0224149810e85972b7c52f8ab3141629141258a28852b018c22881470e5a0ecc99c883108560b2c32f829515710b2e0058b2321de03d407042959b4e43a44808831232e197c3158ab514b228fc5118a052482043c225832d12460a4e43489d50fd9051e00584090aa103de52f8a0b19962b0a031c4510526018c6bb914f00c60a4c22881471aee17e433382ca80c703dc149806308a2051c18e864c837b27ac71583350886148a07bc451028e06f4031800b08320e8c149864d052a141497a80f68527002c03183a308a2051c7d48c1d01ea2c8c21585ad0a0d018e22881470b1e166c0318d770bf2199c336866b05261164165c5f7158e39c49d342938afa2ae2031c59b028e114400c858f00160ecc0b982cb0cc6199c336866b08b2018c56391450526151222cc01915da299457a8a4b14221ac419680d710260bb449f84588a8b1d644ed85448cc7163c00c81b715da299457a8a4b14220cb4a1b80d713c6098c654933d105a0acc3dc89be836f163c00c8c8514c6283c524832d286e278c654933d056606da165cadf15c62b8486f8a450e02276c165459b828e114400c858f037a14141208663121a1a3c2988e130bee253c03d8fdf011221ac5c38b7d0b360be48a282930cce4e9c4158aaf220251a4119459b8b36296451b89fd14b64a6c5d58b7120211a3e486850501ed18ae55985d70c55198e396814708a2002c1d981730a0e197e2eb862b0cc2514c1de833b105a2eec138462b80322b7c52f8a0b148a2d5c1968fb5195116a66bb8667248506f62288147037a4d6c70993911a02490a0dec451028e06f42d4862b0c9b17dc03d87ad018b002c1d184190c8645d4062464b94f229c46288a6e8c5716a43968451028e17bc3158b9f0cc24e0431483bc8c572acc2eb8b1c8c531f346a38621994e295a2f7ca7914e2313c53745a9801606f41d18451028e307407a8b2308561e942d680be837b11440a393b30482002c00c858f0b52141c4868e130bde17dc03d894f0a620224a2987d510d225ac34c8ac5140e06f463645f7a41a46422f7c90d003217bc2cd9145241a412c4a789eb1b4a21ac8098c5e8bdf17bc52c453195be2b8c52f853114ed17be5308a3713fa295c06b8ffc8a0f002c3218641164a01d414885068b5316a4559817327022e7a2d4c5a91cc228445058cf5140516a65228a4b19ea28f20a3c1470c79026e6a391cf013629ca0a3c5f7028e16a42828451121a03da2f1cd770cc217e207bc28d0b5a20ac3e680f714c2296c2ee89bb1ca9051e00585ef0b52178c31e84510a0a179c14685ad00c639e4415881f028e0cb452d45a98b5217dc310462593aa1b42310c4510bc6187431e828d0b5a151c172882b0f9a03dc5308a3713fa295c52d85dd0c4a333a07bcd4701ed1876532914f2279178e228800b0812178c31e45f7801610641d191751a3d16a622885f70c3a181422893b3076618f468f8391054616a45708cf5154916a63d78ce515be437c2d48c828c3b11442c793b315da299457a8a4b14222a9c571947b13b60bb431e87390cc221e499e8e470d9517de22885f70c0b35dc2fc85fd8cc218f22fcce0714ed17de00585ef8ad6347a2dbd1bd1ce916362c68ab48b57002c41d943888a3002c4c18450887f002c20c908e870721ac757884e83230ea40c842e185c20e0a1bfc37f0ce2110c1968e6f262e05746838835275e13cc61b87b907c210fa255c9ef095627aa2d3c4cb190234240688b34817327ac77e8e2b01f602e22c8c5d719ed0d460058463102a0344a27835105660ffa2c6cab7147e)) (q (ReplayFast.packedGroup 6 0x10ac22480d71e3a22dc3d3887903f2276475941b7990a06dc55b42d388a203ec16940c5833a114407d8063072203146d3919714be2b845058a2915660cb4131905501ae43a472688b70705067607d806308a2042c00e800b0f1206747d986410bee098620e85490cad019e0fc80671e59067600e80fb00c60674105c661105a1eb44848412833b11445058a451cc22aca07dc01d178603ec228863d025f0a3473c87af1b52298c5f08ac681f7018c00e845101f60dec215863d0f120ebc005828d0f5a1d3c3a6898f1e5a44942728b930a9a347c0978097033903ee52f8a0b1586040c034863c80c7007421f8241003a1af4228806304c20b4c07d86610cce19b433593a721fa2b1c5038aaf04f211243d780d7212e3c74434886705662274476820b0be61ae40f192510e890b4e5058a4515863154559426180c60074247879f217d018e228801d00c603f43c484231f661e24330828d0aba1eb4126c5bb0e9903f63c4848e81f7002c6bb81b702e503163308ce5036e4e32031c451148a114452f8a0b003a1e2438d848f262651b455940478926038c11280730ea6194c2a5401d88a2007430e804714c2007453c845101f5011e00e806308a2002c07e8065008e03142d4935a818b011c00e84510c09011e005806301fa0194380801d022e098418382b9011203145298a5914ae253c7ef84cb0b6621a4289885d008e093475040c584c2007407e800b00c6019415c8089060e1c0408b82ab071236cc82a886910ba011c1698c0f16421eb40628a24860f0984005806301fa0194380801d05720224183893514a6296452b894f1fbe132c2d9886920f617cc34c816b18d90c1e00580650112045c1558db320aa0c1c43c830b0886303c18ec66916410c2e49c8a7114de3a845a381fd13b10c1e38080891b66415443c886910d62eec42e8b87037a011c169ca71165a29ba15cc3c700150986005806301fa019400e845114be29dc5508207071228a41308ab316421eb462780c484c3002c7628dfc840f297c53b833512a2098207ec451003a00644868701004a098407e82b914a628dc52c8e9d129e3f7c0449469139a0f841038d0a857303f42288063022e007400c890d0e02009440a82b9021637bc8d78a1d14722d9ca26944f1b9e4c84165c8130b4e34da15cc451003a00644868701004a098407e82ab04821c04012808920aa3694434887910d6230c5dd8b87037a28e41a88a70855719845cf8d47052a4e0207ec70100321144012801d121a018c130800b08c6045c1bd863d003202243808025121a198448080fd14a6296c7ef85dd1b5a21ac4098de316fa3cbc4da8be681fb1984087844301fa29ca130c7cd158619c4298401d80c6002c00e8aed04c22bd435882ab00ca3a148ff8aa703f231fc55c42ab803a2bb41308af50d622994525832d05562ae463b8ac88557292c57a863d15da0cb4358942c84c3007457680630016098403283a51de63a145538ab9183a07e426580c91ff631fa130c01d0a0e1cb4228812994962994564828d0bba34a45db82ed09210076094801d08a207667569145105900760948063022e1144005801d03b201941d28e8523fe30740fc80c919062a9455b826118fd07661d9800b00324f740ec858d05560c1c16542ab80321c041c882950572298a0ecc701003200941d985e7055618f400c839121d222b41698a62803b04a4031800b075207640328e8523fe30740fc81730192320c552801d04c3203464041d98e0204a400583b308a20064130863d02e607645318545146d076622883b303b2002c130863d02e60c1e3808025011241546d9886910ce21e446188ed06a21494524426183b209043308ce5173e3214130881f158d07663808ae11cf2437c52289db16be04b40f185c2825304a4530850708a22b7c1d981d9052a2ad20ecc45106162b7a094c06303b204a423c8018825307641d9806308a20c1c23c831d0a0e002c231866102522e7a23cc00b216e3a1459284931d461d5423b431d88a2018c0ec8307063a141a1a8c32d28d22764990881306a2275218ec701004a0ecc08b90e9052a0c2c51182d3147d0c2e3308146860f1c041d981170016118c40a8a5f12a228a41838a45065a081416987b5178e1f743b686f2860f28a400580651de63a145508ab303f23a82169d0550e02002c2318815065a51ec1028e2110d22d9c0b788c307fe0abc636805f04ae1f9c740850b122d0766228850700160ecc23190e903b2297c3308b9f12022fe40ca8ccf14b5076628383b30016076414a829302e50a5633083068527002c204863d0cc215420ecc00b00c611440ec80651de6141c5508c4f02e507662289055148a0cb4a3d8ac31f9621e4283895101fb13cc4ea8e0c80c70a4c228861d052611440318a6114f203ee8a28d4680c711440318ec9052603ec49a8a5314be27f44a78fdf011221a4435887916fa03f452c93a703b2296c94d933d01624044636830a81fb114407d8a5f00c60a4c52980891fbe253c43c886913fa24d476493a714b618f499e85dd199e31b426180fd02022dc431240fb80c6369c2288293063a465c14a85f700f627ac71583350886303c7ef866904e2360c07d8a2513aa08bc16943079b660c1c087431d80c6369c228829320aa0a541bd80891b66110c43c8939143a27fc9068a731a5e) (ReplayFast.packedGroup 6 0x322c2f5406780361e2400e8a6b14a211440058a1700ce2afc31e80fd23b20ebc2048d1f0c9e0a4432b875508ee1534439912519720b0c24a401b803a2c04579870114a211444b48a6b0032006c57d80dd025a2afc1118ed9159d04b65798afb15d2045c4b4863d08a61d6409681ff065a39346ff85dd0bca0f7206ec01d14a22bcc00d8afb16021c043ac812d03fe22b400c8a6b12d2285c06e8abf0dde425c1119321225e27646af40dd803a285c5288af300362bec580870108a21d6409681ff22de276c4568a6b065a2ba44b485e70c7a1c04726830f1bfe17944f388e10df223547d785b3099d006e00e8b0115e61c04528845114d60cb400c8969102a059408b80dd157e006c51a810b040a38844b6834f289e513406c82ca8037114400e8af302ca037455f801b022e1cb4580870114a229ac196801915d225a400584630752141c5418e9d02762ab40268acf1c66442c6e78721194a082c0e687570ede31b41b08d8d0302004468c80c9039621a46ca80f91c45073627f81cd0fbd082e12082ff1152419c1518b6883032e8449f86cf030104ee3808d311026373c2d340dd8c7a006e08b801d160229442288a6b065a00644b48815003628d408582051c420d3c0b780dd157e313c48a944f1a6d0376228801d14a229ac196801b146a388400c8205069e05bc08b8ae912d2179c56787790bba3c0c4098f2b01ba1acc7bc401b8e5a0074580870114a229ac00c896902762afc2eb801b159d04ee00583a9003a11445748b01159e1de466780f902d2183c0268d91027505a63bc8e2482cb018c228801d15d2285c5808af30e022944535832d003225a42838a8318c2031455f909701ae32a41f0893f0b62059436884c5099a2b3c719910b186d059606b8fb0818b18f4031c01d142e11445358ae917c22b3c00ec01d00c60314228816502d206dc6bb914f02d206dc6bb820b0cce0aaa0dbc00b074a06da105c16900160e942fc81b78c824d220b4c00b074a10642f18dfb1d0a4d240f98c1d1dea01c40b4416580c6002c0628065074a106408b801d08a2118c3968bc302ca26347d94165825e1984a2991db12021a4c6588165077a165c4da412f935a2aca062c063022e11440058463025e2b8c5258a651b660bb40628505229e1ce434886931e4201744da40c5825e06dc55c8a6508a22b8c5258db3018a0bb47d9873910d20a8c553914f14962994196895d1c8e1a4c34f80d902da14da097c12f036e114414d810b04160314031800b08c63ecc15180190b1e0b4c64289b7155e0be42209453011226dc6488c85022e0c147578293274e022482a810d0a42036499088b713b10c164db8a2485a700642c78a6314922adc1698667158d0b4e19686910d2650dc0c590750a410a4e7938699212626d41969074825f0a6c10580c5003a114452f8ae11cf204bc648829308563ecc169871927823eec37242d388a22b5c51493f7148a0cb40db8ab315423a5c88b8ac327b239bc98b8cfe8557296c5638e7114e50a6e062801d052b3ecc3cf842285270c1427b420b803a03141308789036e018c228820b021646bc14989a5097646d2149c26108261bb497e42618f12002c7d9864104c1082e005820b046f2f5c7d9420b8a0e125a0dbc0c50c7904be52289cb14ed031622880c5025e2b8c55c81b715ea175c3308a4b12ba29946a3832d28a639bc72683ea836f11440978ae3018a2ae439683bc825f06dc0628451046e042c0978661190a298c14a8ab6825f04bc0dbc0c5046e007410581b684f31e2438c8909134a4c4c3e584e109b2263c2a68752836f006400e8789018a114411b810b14be29145148a77065a122487486db1b4a21ac433886511261c6419684511566175c409801d036e2a8211bc237018a018c00e82930cc209e40268727083e247c6ea4293825e08de00e87890016018c1d480c505260aac5eb8727009a344437186dd046e297426c81d11dd214742ae80110eaa3f8c14d42ab8526198400e8789018a20b43d6874d2342334a149c01d0f1203142288ab305261c9c37184bb24bd0a4e2288a4514be0cb40628ab3003200745508b6b21d241546d2887910d6219c5dd8497036f22242eb83b3067617ac3388482818b06dc5258a65065a2994228801d15c6031457a866112ba20b441887bb0f72112c726886b159213cc2ee8e6f109d06de0db812f003a007c3308e3d19c906de0db801d08a2002c3c4828d0b5a1eb4415842b0e9e263c79684e509c62e4c2b487cd021616620dbc1b70cc2007407e801f04f338f441641b7803a03f4097c4511cf20a3207dc3971cf9018e07d806308a2384a033c0d700ce3c7207dc06308a22b8c31e8a1114ca2f8456440c581fa2f0c149921480c7007422880fb018a018c09781b7033a35dc3338d770bee4e9c2218278833b002c20c803b1f5211fc0ce41b78016106457085f9192210ac0cec3cf01ea36147d940638016031420c8451003a018c06acfb30442109a031c01d001603143c480fb00c619845cf882d194e10ac3d6813707760aac38c8a5680c700743c4845101f6018c6d3919714be282c5148ab30bae17ac2f684bb019a035479681f9134a2a84a24882719aa12f4184822f1bb9031622880fb00c6369c8cb801d0016042c0ce80c505a606dc336866b0cce4e9c13c90fd14e63d9c5038a25155e))))) (q (q (q (ReplayFast.packedGroup 6 0x2b9457b80ef0f322bf2031c18101462b94033800b160a03f4052806315f903f6051806701fa042c53f40fd81462bdc582818101fa002c41c8793027506060518abb15ca019c533800b160a06040528acb229645ac28385d5031506060518a4d00ce060457b8a31031f2bbc4568afc8303028c0b4ce3b01b22aec52685d70af5028e00d81690036002c61d80a281bb037457940a38036028c06c40d19c020814a2640a3831e157400c877901462bcc567896914d6294455f832d190e309c63e80d116e2132c7e78f0307661a6a051c18f0036002c05183b308122ce40c0418f8032019c56f895114522b0c52f8a4515661c24102832d1cd251a435993af15d2034433883b307d5060600d87d103020ef455b41818032163c033800b08c620540bf8a3f156a288c52c8355065a490470b8faa82ff198441687b912022e7c2eb8fdb212632c430f94531cde02cc29a8dec82d3002c41c87930e5504ee6b7800a81a31574033813b15e62b3c4b48ae914a2234455f8a3515a64b0432e8205190e31f426580d1068639a209dc0672426028e033800b08c6042c53981a114e101ae4568af680cf002c0338983001601ac03387930e4a3fdc41c832702762f54424406780d6019c051931b02d1028e033806b014605a6567806b00ce0604096c03f0bba2bcc53581dd15f5019e035817f200e01ac0bf800b17de04b498d801900ce05a4486818f12922b1452d8ac714e63aa45208a9d140e1c1c4098c611c56098c0e68c3b0ab9073605e800b1876360c63794690bb20f0a0c7c1810ce21774033806b02fe04b44868813031e1ac4994418fa406298a0bfc06700d6002c23180a30302063c1d98c3b0aba05cc0bf81a114b63aa49278a4082ff002c0358c3b03021574033817e834319c4015945312020cec8498bbb06cd063e0c0818f1586296ca418a72831f01ac051818101ba243403385dd0ce237fc6be417f95be2b843588a5f00d6289c051c00b064e20e420c83a3173a158c0bf871503422f14051818e80cf019c035418181b201aa051c00b064e20e43948bd501462e4c65540d9801620e406c4169801601ac0528e3b03022b2c55d85d500d6002c05288391c1601f40b4418180d603be61d800a80d7006c58280ef0036002c0358af7130603f600d8c2a80d7006c07e8abb01de1af45658afd00162054732878915ca452c38d8cd31a22299c6928f9701f2284c0358aa9263e33d428340fd81de006c07e8af7094230aa0b4ca67027a29320b2cd4714fd03be00d8b05003605940778c2b15ed03be0c087210036299c0b2800b160a05a40e683a9009a193c30780ef164a01d42c982770df614aa0e6cacb1426040c31e8069159505a60b2801b160a299c8a58ae515962aec2ea81690317006c0058d4714fe10247f14181803605948a58f4f0036299c0b28b0500362b9457e8aa9159633d40b4c5070919059600d8a670b5629342b08e3b0c8e04f6565832d18ee2aea09dc00b10721e4c3d5412d8016075c1d48ccc81bb2b7c530948314f10366767879b1f65031623b849a80cf002c41c87c10f0607b2031d16b04c233d413c8aa8803b182c296401b81b20074031845100ce2afc062800b0036037403280531c66184c09686bb1f660884759412d874a0744076813c81bb031406c801d00ce28d4535838900c611445808abf00362ba44b48a17159e38cc8858f9724d6199406e8aad0e3243d47d940dd8e1e16cc0228ceb0e2212ec3f38b510b79036600e806308a22c040628ae9157e175c35e828b159d0316228801d00c62afc5798a6b00ce28d41c48b010e02006c574800b01b2019450b80c515f645bc6418c6f0382131457981fd157e25a45678e33221649ac61b8339128d031600e800b003603640328a170a0a03142288063157e2bcc5358067146a0e245808ae912d2141c5418acf1c66442c19a8f9702062d246e7926b0cca00a4711886b13ba2df41018f2f174503660628451003a018c55f8af314d6019c51a838916021c0457489690016118c9728aad0ca21c0c2d9850719d62a0c19a907b0be61a643b6818b02d63632062c451003a018c55f8af300362ba40058c4f155a0194096406380c618f2033c01b00ce002c1d1841922ea3eca033c01b00160e8c00e8063157e26c47ed4063803a1144574812d0572006e00d801d08a2002c06280dd23b2102403187190276269437284d91f66263c10b849e80c7114400e801b00ce018c06280dd23b22c0457d8a3514d60064528863d157e002c3878117065a2ba44b48463155a16cc70c92850276329c34c818b02ca12ec26386eb1b1a07e406c8ba082cb14342f9858701b226d209dc82109ed037600d8295018b018c08b801d00ce2bec5288a6b0032006c35e845115d22c0406e832d15d225a455f85d71fb603447268e6f1026066c3e2859707b5018e00e801914d6006c528845115d22c0450b8063018a28d40f88aad0b660114675863d157e425c78e84c7225e167462940c5803a294450b8a6b0036031455f8f1d03f2285c5288abf01ae1c6c37484bb241d04b637b8a1680cf006c00e845100161e2403391d904c204b455f85d70bd612ec7968eed131e159c3aa865308ee25c2096c01d16021144033801b23b2098457480dd803e05a2033c06700361e2400e800b01fa2afc06e823704c203f424b40dd8bae) (q (ReplayFast.packedGroup 6 0x12b408082c883171acc6e781be830300240b28811065a0cc419981771ec236c462c85ea82ef002c53441658016293c5228a5102ca05a62338a4082cb002c527837514a1051e19383a902ed04fe1fb8e98818b05cc1ca40a380c21a7c46d88e1099e10ba033c15511ae113a00dd4691ec236c492c869f13ae0a72004c067159600245548aef1f3a2aea004c0a300ce2934577801b0016299c5658abb160625847f3800b065a1c743e0872d107a307c0678f550cb63abc30d816318ee1ad4359800910a623b444985d51992373ca328c7c8147019c5658a4d1c762aec2ea857a80cf019c55f8a3f156a006c01d8aaf001628fc55e8019199229c406c81170146031454d40d980162af40b980d1988e2a1a062c00b0e0e2af451f8f61128a288c9208d871b623a7c000869f1626391463840a380161f0455e871d0b9a311c543883d197e2002033c0a3003203140338af3158a298492e9335125e511c92d8c2105da4daa033c0d9018a028c00c80670f82006c2c78f611b6203445678e3314d6373c1969335027b04244f940d19b623d8407e883d01a23f3430b81ec81a336c47b084d101a251a46e7808d0276289454e82050d0e091467f413b98920baa046c2ed011a286a06cc0c50146019c00d81170fa2036403580cf020b311c54740d9822e00643e8858f00d6033c7b08db101fa2b3c54c8a6b1b0e250c06c40fda4a603be2ea925d288e31243658c4710f20bb452a40c580162b348e980c5215e321a062c00b00ce028c00c8b0714d21f0400d81170a0a1c7430885cd018a013448d852d09fa30f46a584ea818b002c1968af112ca2b5451991431026513c59a89d510ba0124129823106cd028e5238067003611cc05140a586822062051c0190016293c5288a4118921f444988117000a4e5c51b8a510f821cb43e880cf0c7249d446b826b105e2cfc4868db680d7163c00240678c06002c0338acd2796002c99a8a6880cf002c3018a4e8077002c55e8037156a0d547d58a2327c63f1c1f78a7102e62a1a00dc01900362bbc5268abb14262c145658a6720ae2a5401d87c116e628c48e193ed1755011e20380c4807738ec09e401b801600ec3e080a300362afc5028abd155e29640818cc914e201a4033401b8016028c00c801b12aa2bc40358af28037028c01d801b142e00fc51a824b14d5006e00580a300761f0400c80a50b1e36c47b080ef01ae006c023832d1e3a472c2d88c76808f36c452a929b008d03be50389fd24ba24bc06cc9f32669006e41e87c11fb6033c00d8cbf03d9033e41e87c10e3a268c55840a580162b345348a1523a6040c05292cf254d02960058a1501ae0cb40058e21190228cc8e18aaa814700ec00c8931148e294451f89fb148211cc51b892f0982215c51c807d8f82019e9cc8ab0807700ec301806680d728345628a610baa040c1324067801629a49e591d3249d00ee0058a4f1262291c7758a49147e27ec5208473007628dc01b810324ba49ac231881918ee181c19a8339066e0fe462882a911fe1d0a031c6f9048a213a023c3ef06ad00ee0058b09232e293c51d8a471492294451f8a411f2a349ca238c7a806305647bf8ab08037002c9be84d11b6216dc8cb80d113f23d846e78393040a1a7c6248bb71d3e21a200bc00b160e2bcc51a8cd915f5002e005803b130600ec323801b001600ec41d8047006218dc71d8017019e2aea00dc03b008e4c6c00d4047801600ec41d806700c6011c51880a31499011e005804700c7002c01d884100c6006c5778a4d00362bf4033806b1461018e005803b108205a406c806700c6029403e8a34814b2bcc031c06700c602945158a2d1432159451140a580c6006401d807d148e2bac9c78ab5014a401c53c40d588ee00440e78498814b255401d80a515462dac35c86b70886395c0ae8e6b098e2f2c4f58e2b0df21a7c1188105109d01f601d90070032243403e8ab7149229ec10285d70e1251a46f989151cd617d41a9407d921a01f205bc2050d62070436a8d0b06a613241f18e4f016d0296005883b0b9a1c7468e94611dfd01f62ae8dfe80c7019c50d8a6114c61c2451b846d14b100ee005803b1876006c5828e7700c600ec005807d1876006c5828ef3167a29fa03ec03b0c7a01f457b8ae5160a198478880ef007501f601d800b008f30ec00d403b8016018c20c8047007603540528b0515ca299c33080fd02c900ee0528b0514ce2bdc01d8a7f00fa03647388afc80fb029401d8b050bc6011c005905b00c500ee052804715762b94031803b160a01f409f943f036e067203ec00b08322ec40f9847f17d9011e052914b014a362403e806300ce002c07e858108b220847d98643074a3a1410a8047183903f603180a5001610645828abb0a462b9203ec0a51c762bdc0a28aef14ce018c582807d15fa122c0338ec90016106436981f91d0a0d741b180f5176211fc210817508b501f60528abb00c6036403e80cf8bae382a052c00b0036018c82d800b00c6006c03e844501b21f4423180a515e629ac55f859115f5029605280dd019e19845cf8d471afa4e0449c817e819f2acc57080cf14ed01f60058445107201f2052ca5f14c6298452c86610bae33946e794530f722ccc47782f0814730ec0c78e1c80c7018c0518ae500ce002c58280fd014a18f4330814722d503f60518b0500c6) (ReplayFast.packedGroup 6 0x2f84566401d80160c9c38f883d20a6202c3d68c4305122c84540400182da0004579801d0016205c57841058bba062c26b802a816b2b1433885dd08d22b7a00ec00b15e20024082800b15e200dc3968955003a2b7c33085110bba2b1200ec00b15e200dc396875715da010c55180ff15890006005816d001200745838ad3102e002c58382a100162c1c51a923515f62c043e087570e9a14bc6c38f6112d236c4365885f0e7622fc34f82050bce118c75f8001155a01240218923159e2ba459a81148003361c7b08db110b2224c37c8cc9040a0914022846b000238844f38ce0803b007440b80b4811b51dc04640b5801600740b680090bce259456a8a332286353436c880d101e1ac435a86b31c423dbc0b78111016a2a5c3fe86f911b207cc69c40b5801628cc23180b5016504460058557016f3b3430f40b58016002415190ab15ce1984534947b13d902ce005816f12ca1cec34f88b5119223841ff80b3076a0f1441782df050d00760b680090bce007405a80b70e12311c50f40b7804a311c3bb87751b621be446c873b117e22ac50f80b705da080a05ac00b003a05b44b28ad51466450c54b89970766044405a800b152e4b3c81e411180ba157c2ac86d52052203435a86b319c2189c44880b3109d02d6005947712ca07541f68f9119260d3c36a80b502ce05ac4088331022211bc31184a5087619d46f641d5801651dc4b2877b0d3e02365999455175900763ab816d0012179c23181d5004a00743b087770eea36c404686cb0406286ca3d887904161ce4514420b945e010c51080ff1449080e3bb8db10eea1cec45f83130df2236445586cb0ec2081405b825128f608bc43c89e70cea27b200ec00b004a118c8a18a69065a51ec00e810b15ce1bcc33087630abe27b440686d4803b002c5348ba116ce05bc15b8a3315fe118c3ab8043003a2aac3b181f381fe2b320eac00b0eae2b54764870909a21afc3ba892d0086289408a8a28816f081474f831304a208d400380010d6a209c26786d4808720f438e85cd1dfe42aa00ec00b15fe179c3bd873b0df21ac445f86d51d7e12ec021801d15560914022846b0de602dc409401d8e3a173400e416d8016293c5238cc314a205b40ea9275001628ec5258a37148e24c41018a4e83bb162424841d5801607720b6ca4b170a05b40058746833b097c4048075008f17140ea804682db002c0ce832708c61c7c51b8a51148e24c45278757006e1dd484d87c10b46414c52286611036351c34a816d13e906760058a47149e330c0058a47146e29444988a4f149606740f98a3b24ea080e7ca882f177e24ac40b87ad00121d5c01b87610eea1a7c42587bd1f7e24340fec63f04d507ce005819d14a2077652788170016292c51b8a47149e1d5c01b87610f82055c51c890d039b110c6d283fc833b29442e8800b149e205c0058463148e29444988a4f006e1d843ba881b033a042c52289f50cc234b20ceca4b0f821d5c41e801b147a03fc52040df808a037a0c5c0ff16661aaa06fc6cb0df2225c43f947d01bd03fe2ee802b0d56312472282e50921006e2e6901c8013002c00d8aef16060024062ccc315f9027e7ed80d70009006e00d8ab500122ae40058cc31579006e00d8af3018a002c57880091b622bb44388955158a175409d905514c1006e00580ff0012027c07f80c5001600249d9801b215e474c2f540ff80160314004801901fe2bc45768af314c236c40058af112aa21c47a390550d960d9c56241478baa511c04c8f27027503fe06280090a0a03fc00d8f61169e1c040c59335159103fe0058c0315fe2c1c56684f914d103160058a47149e00246618a4a8077415440c892f288e04ec43482af11de51c2004c009157600ec52640a3828e171a01dcaef14ce002c1968b0325f22b2a004c00b01fe28fc55e8cc914e200240628b088013002c07f8a3f157a2ad40048ab301462a6c3e8803b0e5a2afc068800b157a28fc7b08db1128a361c365890f199229c438381731446490474f8181882e26e207fc0190016002405187d101fe25545788adf148e2a8c6238db10c06206c40b872d07ea370c57984c720de514c39c85f301ae26d41768a6081ff00240518181033a03fc00d87070b3d03fe0058965155642bc54b870701fe51a46988c811b9e180440786b30ffa33fa0cec009014606043e881cd1992006c3d0870718ea2ab45378603102e0ef40ce401b9ec2062c012801a8317203c0c541cd8016002453481bf80162b9c5838db312ca45444d98acc8303002c5278931148a294451e881709962d1ca2987770eea206c40885f30e7205bc36588791f7e28da0b2ccc914e1028e00c80a2820331245fc40a38016040455e8ab5147e14143e88abf01a2002c55e8a3f1b62361c4a28f610d9622ec37c8b8710c21a7c6648a7108c605cc51192410e123a7c75f8313009209444918b350daa028c00384a7065a08d2080c00b00121f440b2810112aa2bc46d8881b0c06205c1fa872d1b8649745624101801206040b28101102e3d8401b81bf031631dc92941bf980636c47b0880f003603f43614181801205940c0810119923d840df818b901a1ad40c541bf98ee204c53985d7036f205c0d0c603033b1d5c0c7c7c102ad04060c0800917220594282800b15ce2c1c8a891d3159a022c29d89011e56204c13494471892))) (q (q (ReplayFast.packedGroup 6 0x2c55e418f80162bfa0b6c00b15cd04a60058b06817b002c55540b98016196205bc00b0f5102d60058af08167002c51940a380162a02021c00b1ed5008e3bb90b2802f198410140098c161c742e6804321560b3416388091886073c0d140018016000400481db160d0026000816d0012005c0518023017202cc56f80b5158a2f8c3e98816816b2b7c66488711b6229e404480b7154616cc82c80b481731f4466181d8816b205c3ab8771016902de1b6914510624ce4215802d192a0f3a05ad36b030e092a059c0011986028e00b80010092008c0058ae7159a45445dc882d08561eb496791a7164e055a04dc00b159901260058af10fa22be489989812726321464882dd0b0649440cc8e6c8047002431980178002005c0248cc315be198465380231589012600b800100162b9c33093ad00162b9c2828acd004719842aa4017802e00046618001002e3d1c0b688711b622b142ee8671120204a200bc00b0172002c000801715562bc4874816d159a002c23189650ce200ac7138eb90bba19c4355802b1e56135c480806904e2343c5fc40178002012466180790002012466180170046020e5068a610a362b12024c00b0172002c00b8023142a29a428d8acc802f00040b68c35002e330c51588711b6243a4282868d102e25543b8869f0d9623c42da8f2710d251ec53040178016000461a90e90a0a05b44b28af11466450c00b9457061a51dc435825710d221e44308b870092248c4ea87ed10220cb41b2401780162bc40008c3502da28cc45691430fa2272c00485e7002e35347408f6f101a203c35a86b31c4205bc85582a307fe02cc46185570105005e00589650a0a1db4379880f10223bc436a84a5016d0006005816d0012000404d8b0716022bcc4b480a3155a1c1c6648f611b622a0c00b871f007e2bec6b6851714d61ac42bc9037097e2a6419688130d3e07e40ff87c911c208b405e9078802f002c5838af31ec21c1c4b48b01146a005c1028d87048a1be4235834f07de063c54c40a38016026c5798b01160e1414051803f18ea2bea051c00b013602d44b48af316022c1c000816d0012179c51a8ad323b208147b08db11b0e1be446c8d390342085a04dc0010136028c00e91b68147026c0b680a300160852125c36107a9028e04d800102da0024051801d049502be057880084973324125860303fb082c3e081fc84a7311c546424ba41a358211bc00b22ed028e0b6809b00162a5c56680a31a4e29a496786b1082108d6005937a8447002c54b8a8122ba0cbc1ec8cdd1c624a4c0a782d919ae22e418840a380162a5c0518acc842f210c0c04215a3be2bfa0f9c81703031d5c01b87c10e9e1d340ad871d1e364a74403415b8e9e268c40182e9065104063e0874f0e3a173400d880502b63a6a051ca69259e0cb45fe91e7254d026e00081010146002c576801d15e20d3404d40a3820200040b6801d0302028c571895d229e34b47b08d8710620b4453240a3803a332404dc817064e1c7c3ab80370342097c1b0909b14ee29cc906890d14a6173c5f18bb90146026a0c0c00b0002040400e8aff001605b4534832d064e1c7c5738009159a45446a38a811a520bb441687ad03e604b40518aab1c4e063c3838180831f063c105c63f11ad0606005896527962be436988131dbe07fc2f08dec825b002c5668a69142a355498e8d2e8203002400081010c66042c53c800b15e206dc576412998922edc9b54101801605b405a81011d922bfc4ae8a2f15c6081491a8f611b0e36c474f8128820302d4085800102da040440b8f610eae00dc3b087750f82055c53b920d174a34b448081298e76244c0c04101801602d4085800102da450c5669151105a240441881011a9a20343588c49176e1242080c00b0f5a2a044b284630eae055c57c87630f721bcc408832d020102d600480010c650076319800880030074579800100f32b1433892368003000400e8aed15e601e40058adf0cc22bc44aa8ac5120602d203ccac5001620f4578811514c219c440c83d71f9a332c506401d80020074580812d159d008e00483a900f10076005801d000205b409491df0e3e008c42188170c061d5c3e088010b460092057cf1b0e99009614685ad10563d6c99540239992002401287070b3e205c3b080af004624f41bc8934804b3324004802518ea02bc0cec59f01fe494a057c71f1ec236c42e6860b05fa02bc58f818b151102be01b87750e7621644898893015e19c492940af905a24046b0841b26724fd43de85dd015e16142194129803a05b4000819d041631d4094420b864e1c7c0ce828d0b5a20ac1018c7503162b0a101c81703e71d5c1a5419d999231d40ce81d583162b220cec71f064e20f40c58ac714e61f049cc819c8317177433886ab176e31244808490822b1c7c3ab80370f82414a00ec01d0223002c05ccacd00164b3c015401d80162bfc000801d0e0e2aac088800b23861eb43558acc803b002c0008a6902da0bb41968115001200745738acd173e19842ee8cd103161fea00ec00b05da51ec1968aff12ca090400e90ab05461e1c9e58af90da6204c72681ff0bba279c05c88b310d60a1429987428317419407f4115800204540058a9728ee2b340b3c5dd0ce240d44f6411580162bfc3ab8a69003a2b9c33083270e3e0c6c672411180162b9c53480a3142a) (ReplayFast.packedGroup 6 0x8760ac8683012e007408585cd0c6a18e455887a30c620874027810104b6153a10ec7170646087484d88df0dcd08ee11d936083f7042c38b863302ca1a0c0ac81fb0c62088e31c900a83f7056434180970e2e17343088bf10c721e8c31a8ab103f6426c2a7863082cb1c5c6218165002218e455887a30632200c352880482cb1c5c2e2816483f70b1415d41659ca22ac2085c10b028b115c018410b907a1c5c62186390f46200440185cb290d021641e836f21c23f32040c0c1002e02040ed91bf1472007407e8a491482076c4988633147e11cc28f925d288e496c62482eb135239ca040c0170fa20204042824503fe026c051826904460f647188cdd1a4e0cbc949846f0602335c4f08b3f112a042c0ec93171a1635240fd410b8d1a045c31981c5048e068a042c017237e0206040809b0216020400e809b01fa028c31981a3010a02f416f8217028a02cc6f98e6b18fa321c2638736828b028c00e80fd042e026c122883d0d7a09047e6817704f20f5c177832f262e39bc68583bf10aa0a9c1404085810a042e0ec817704f2099a042c5cd107a307c34186391562310c25440818c66007407e8cc902ca300c6d88a7b22b629cc2bc87f90d3e04ec0408085069e294a07ec71711ba1e0499380ad1d150306888812880730c945584017802e080c7f88017003a00e4074800a8073005c01c8ae5160a007438b832700161e041a54039802e29341018fe7002e080c01c801d018203a40a240c18406007406081448073005c52682031fce007400b837502160db453f40178072005c0b68253148900e600b808b0072005c07e816983fe418c0bb40fd80721f44a2983af102e311c0b38a408073005c0458017007208da06cc119151102863e0815a8073007401c80e9002e163c1c79157188e0d540508a548073005c01c808b862e04a201cc375002e08dc01c8169147500e68df8db101b2163c2e980fc802f005c574808b00710e5e176947b16662614434412d9ba2205a045c95102da29143e8808b013e2aca045c951148a00743e8801f1542297c19682ed28f62b0c07f85dd176e13cc98b8e6f1bd900e600b8ae912a205b4522801d00722acc6d8812d01d2022a096c16d156636c44a880c101172b8452f87f91586445c176813a8073005c00e837502160db453b401788c61f4400b82450252022c330803903460ef40bf83b304f220c201cc0170252022c330801d0e2e25bc5cf882d08561eb401c810b0146438404d8cd109de1bf40fa83cc807310ac4b78717064e343413c90e1025a0ea401c408b802e076c094824508c600741cb81a30786042c074821701360a4c16f808b288e2ee44808c4910d62fe41968e6f020e4c5c42743c3834604a412280c1042e05dc176832d01360b7c045931706ce0ed67378d0e872f005c00e837502160db40514375803a25bc31f8d0c802f007400b80e9072e0dd455f8a5115f638cc2f6881b102e1d9c1a282b70e6e204a1bac46306ea118c1dd858f28a60ed21ddcab702322b1a1dac379239a14f21cbc017003a0e5c40b875708a90ebe3308229105a2404a2987391df2124429e897c86db0db422a4397803a005c074810b23b23b6c49c839681d323744c78e90802f03a400b8abf14a200fc40d88171b620fd43988afb0ece29ac4b48e33159e442c0abce6f118d005e00e832708c61c5c00b80c102ae05cc2c78119158e296c1bc8a4082af118c0ab837586ea28fa0abcba5072d03063e0878102ae030474840e9864e007438b896f1a1a0ebc5288a6b19922a0c87088170eae1dfc68880e9129a05442158ba7018d0ebe00e8717002e18fa1cbccc914a60de453d4145828a205a1a5c661069505960b281a2872b196c1c8439389b612e21c8c0670c621524815438d94e2028c08c8a7286ab36c42bc835486f336c41bc4383840a1b1c3d6882d105e1984215863b00ce40321bdc63f00e90de63fc857901421a7a150c2a102510db631f87a286cb18fc1abc63b00e90d563fc869e86a72ddc494424d9fe2080a0f6d3990b4900760008aef04060d4c0008b05049a00041aa801c808f1f0441e83270e3e07b4404804711ad0d563e8872d03162b2a00ec01d021d0d4e63a8af680170514005410f821e000478a40af8f8224cc3a680af1e360e32126c203018b031457741a18ed6002a087c001149a2bbc0d0914b160a2b941018afd1ec225846c38db10d96043c53341a18002452c1a98a7f04062b2c40b82030eae05140d087c10bba09321a9ca4d1992080a1a8cd2910d10d3e5998d4310d102866d98681105a20bc3358cda8017002c0504343801614ea19dc00b1d190cce0058a9e8663002c5214171801605c2194c00b13890c6e00589808623002ca46430f80164892185c00b1ae90c1e0059368860b002c7af42f780164b3a178c00b270d0ba600590ae85bf002c8e942d98016409a169c00b27950b460058c4a859f002c6aa42cb80165032164c00b09cd0b1e0058d528573002c9d842ab80160b3a151c00b26990a7600590b88537002c2124295801610a2149c00b22a10a2e00591328513002c17b42858016455213cc00b234d09de005918c84d3002c8ae426180162b52045c00b0115095e0058f8a848b002c4b2421780162be210ac00b107d081600588428407002c58141ff80162a5a0edc00b149d07660058a148347)) (q (ReplayFast.packedGroup 6 0x4154694886711da01a47a38cf3214901a600581411496000400e8191146e294451e8a4120aa3f2c6948865112621ac5c3870d126209042318633037a11cc51f8a391ea2496c04f8ee700d10506000801d0322002c0a08b0112d22ab45358acf0e1a0cb46d88cc910e22a0c0ab85dd1e8e151c70686cb00c21a7c476888d1e6621e46db8e231152041c8b181491e6e189a0abc191155a2b3c4b48633013e38cc0b98afb1ea204240ab4141828205742c78184844f42ac3c68422830b04847a38a5b0bba21c46d888d318921b2c138415d8282000400e81910482118c00586331992163c0c2817310e20f446d8809f1e8e05743868a5704a62a720aec8bb062a0674a3d905502b906768bd822714c50616537870d04550506005895d159229940a080c18182062a0a0c00b0002332453e8a6505da2b244ae801d013e2bd43fc86331572457c093d25b027504866d888711802067206bc773061220641598826801f003c83b4069a0aa33f403440d190e2163c00e868d08c60904068870d14ae280c54d8f6d065a034c1e88f47112e0084a3e812681a309046648463045605cc1e88db101a251ec82a818481a336c444b947d11ee33244fe80d7024205040688197177e19f2115ca5328f641546d8818483bb4784a32419da0aa51ec0e741959e1e20c20a5c0d704de08aa0a0c89728fa20b44188121032a09c2044cdb71fb1007600c8001003a05dc005818f02da076c0b8809b052634a4044905510d62df40358ca7017901ae04d8505003e068c1a18f2f2669007600c800b02e2118c000801d1262291452582f9148234b44808119147e007c51e870d17ce003c0e9877310320abc0a0401d801605c4231801d232e01ac5718a5f14162b0c438832d20aa51ec7e580d3033901ae0059197000205c4035801f029608f49d386208297002c8cb8a651422453c564832d1f7e51ec1bc8d2f03ba20b2035c00b02e2052c709401d801605c42318117003a30040358ae314be2b0c438905528f606ce6d88fcb033901ae0058c01000201ac00f8e95046a08f40d9406b80d6052e11e810d94b6046452c401d822e002c0b8846304820074600810d15c6297c5508ac310e24154a3d870d1f9636c40438879117e1b2c18a877105e9043600581711802045c00e824108c6043411e8a570e1a052a086c00b02e2118c08b806a803b002c000817108c6007c00e8173180204345718a5f15860f44129d05506cd043600580011802118c0b8801f003a05cc035811907a2022452d94531d5e043211ed05528f6088a0d9ca5f1436295c2d98ca703663c9c0cc8222846b002c5718a65145e36c41968e291b663efc4dc86af0e7226d2111c8711b62074e044819c839f43a40cecf47096d061643883d11e8e057613880688297297c52b85b3194e08f40d941059c4e094408383ac81fb0a4455840e990f20c0c2ad40d1926a0f440cc88cd11ee0a5c226409f87520fea045c78d1561021633d8447106102061fa8819056a383a035c00b229e4222034c6cb16d212143f2400b8032002a00eccc9071a29da00bc65d1205002e005808b0016027c1d9810501021f44088801700d206146238b52802f045c3e8806b01a228fa005c10500162944973800b0252294404081050aba29ac1968abf027e25a404f83b3003a005c04280e915f62dac35c814b0ed2103a005c463013e0ecc08280810fa2002c034c55d030a163c3388bb703163124015890100d236b43fa8bf9076a21e2005c09f0102041400b801d010a03a407e800a829739bca04840e81fb157400e86bd01fa09140ed809b034605dc0598217065a19c40a580bd16d61adc35c815d1a0e4ebc2798e4514121cdc0cd88791b6e08c422488a904fa0b9a0a5c671065a14145de8c7681fb045c3e8858f00d628fc55b8a59018336c41cb812c813f041404087d10296045c07e84f50182027c0b2414b829624342ae81850ce2062c6da881704ed03f600e801701fa020408280c1022e24342ae87d1033a080c4b08a4d14fe2b2c5338af707ca110c3388906833b157404f824503b6028c04d81a302ee0dfc10b409f80d6027c51f41858aba29045038c53155d0596015809a829704a40b28a50820b007438b8081002e1f444b7801f030a074c14083ab033a04140b18b6300ea0a540e782bd029504164bc81050541073e621801f12de1c5c3d18b6300ea1dfc9e082c31ca2348c2e294af1f75067600f8053039d04162c785d1046a167c0ce812d011a041454441d3830a007400f8081002e0a0402983ab03a6073e162896f0e2e310c0e741d389ea4dd44bc82bb0ce2026c6648a72839f183481781d30f462d8c03a82c3202e39420c2c01d12de005c41e8253039e0614111842d08ae43847714223803a005c0408253030a09dc11187ad05de444211fc01f0e2e1dfc7458503047d0c065298cc9146d0bbe46986ab2609061641e896f058a3f340c28d0c858b183400f871700a61e5c855877f2782425215dc83126e9094e00e8253002d09de094827904ed0a0600e801712de192468642539886088e41e871721561e5c9eb421d8abe0fc46e141fb820a04b204fccc91272027c53841659506285c4e18abe8103005c00e8081149a2c140b2810b03f62b2c54a8a1320ae299a0b2c0430103007438b8017010207ec0b2868302b2087431886330445) (ReplayFast.packedGroup 6 0xc43868a85003e2a1c6d8893d15322a2443880ee8063002c00e8a931612295402f801d001633245368a93127a010c54383d110e236c454c8a8913d217546248a8d027609c47a6882f22c61f7c2158a910eae00c41254043803a2c240058a930086295402fc1211531010e00e800b152624f454c8a5520aa51ec11186331519008682a945714a9007600c800b003a2c1457e820300d22b2c3388021157633cc57b806b10590086034801d160a2b2c355805f003a2c14021802100161eb4316806da13242aa035c7ad1a7501a600e8acb00162c140348af715fa29345338c850cf619e44b080e9040501a602f8021008618d4870808b056201da02fc01d0406002c062405d83422bba02ac4051651010e00e804280430074572820300422aec0058b0515fa2934231914b14ce3c946d8809080430074005810f22962b9400f8aa9194e2bf200ec019004204a4005818f03b6007434684630002015405989cb01363f2c0bb947b20aa21e402e81a305be017c04d93351f9651ec82a886b16fa02f479788af00d1017e387832d16aa2314035805f28423f4c26383ff0fce144c1248b6680d71c3c5aa82450d960c241008c870de601b42de40698e1e026c1968b551f9651ec82a886b16fa21e44628869048a1414035806900be508466383ff0fba1f9c5b3882b048501a648b83090d9501760058021031e04a402a80b301363f2c0ed817728f6415443c88e710fa21ac00082450bce007c05e80690ce2146c67984f31c4e4294427805d2959015600080210252002c0c781db048a00741208177065a026c02a81a318ee24bca23905510f2021c47388ab0956028c065821701a2064404f80bd28924292068c307059e079c11940cb865a4c5c35c819b04664cfa02ac02101360074005818f025201a46798227042d008600c80208067111c49240218016007434684630002008402a803314a22c0450b8969146a032c55f83d11b62225c0a581f11559032e0058033160229445678055142e21c40108a350e1e25a4000801d0d1a118c00f8aad1e8e18cc2a38db1095e1b2c44b8879038e0c0c611882701960d1c1d6811b1c1900ce02a80210002002c00e868d006624c45258a4113f6286438780c101a228f2060c0d7008a2e3c06040338066008402a800b1396118c069804b9592284426a85dd0ce212bc28d8bb7009503a682a83d110f103067e580451e8e0304365827110f220bc7a682e0818319ec0ca405588c60154060893114a229042ee8671188228da060c055001603045808969159e17746648f4710e236c4030885911da224c0748abf1fb6206c62b8c8719c20d1425385390cde5192074c0c112d2002c5808021146a21c402a870f1e8e36c442c88930d96332456785dd0002007c2a38a6b065a204c79988791c4622a4118810704a205241d684b10c4d030602a80c101a7048449a818481830154005895d159203045324055803a002c02a8931149629445208a3720aa01a42398a3f24b609d409d40d1803e11cc51f925d24b6051c3b9803b146d015600e81d70042002c3468033160225a45678a350e1e33245418a6b065a36c40688aad0c6638cc55f80551ea20f44084887911ee388c45482310cfe0412068c00b1602008451a870f1b620cb44388cc915062b3c4b48001003a1a34282801f157e0f44084805510f236dc0744055959e38cc0058b01004228d4387801d0aee254c27f847701f21d5c8c9824b0d060d22019c0210016272c068803310e2300402a947b20aa36c403480d3001646648d7915b027501a6319801c80ab002c74a8c0110e2272c00e8a5b14ae294c50d8633253629647a88c4907a236c409d82710d3e3d344178055033a10ac3ab824b156205640398e148067034400e802100021a34282801f10e23004019947b20aa01a4069c1b300164154a3d801d08820f44138848510f21f742bb875706762ac4039841c80d3002c03491988067296c50d8a590e1e00ca068c01d00162994319832d00162b244ae915f157204fc99a892f18423efc1754069801648544e58a1d10e21c3c49c80010a0a007c8d780339b62051a010c00b08c601a401089311496294452089fb1f9600cc0158671162e12bc28d804b92022fe2019c00b149629044fd8fcb12620004120801d0d1a118c51b90551a52040c043886b115600cc51e8e1f006a0dc411981eb18ee18cc51f40338016292c82a8fcb1a5221a444a885d0206141400f804b147e049492d947c804301a4000800b003a00845808a1712d22b3c43881f114d64dd4556832d0206034c80a80330c6612bc7a38547096d00ce5678e33157e3d4426b8953006603ea010c069001600842c7818501032b24508851b14c90086000871b0482007423180810042163c0a0815720aa18cc068817307a20d9a0abc4630482000438d8081003a00840a08a5b13fa18cc62a8172828321c4664858f121a0c0453789ff14e6473c7df8da504ce1c347e580d320f2021c43c822d117e1b2c6cd83151765008600e80010102090434684630a0a007c2c78871028205cc1e88f471b62225c010947d26be27f41298a06828333241808a71239e456c132408180021c6c00e800b12ba2b245088a65065a040ca3d826705da034c0409079045a366c416867910f21b2c92e8633157101a60058141149629445208a371f96)))) (q (q (q (ReplayFast.packedGroup 6 0x43c41b180c903224b5402092d114b10646972920e82a7000400583a30e3e0c9c12f90f101f2235c3c3815300a244a4890813116b6152c5454153a576000207cc7c1053d039e3e08099041602de000863b0e9e0c84249919b01e637dc047409980021f044bd829e80830cd40e6400b816e01049108099003e0104005855d102e1d5c4d284bb0321002e00080990e322dd400f80b7008213d40d08c05038e32fc00080990e32269437284e109b2086403a80e702a6058c063800b01f221420e3c2d91a55002e04c801f016e2a0c0058a7c8343000404c8cbf283d026605b80412591002e0208a6d14e229cc8ad8ec1001502260ea8b00808332fc05b81b3011201048cb8099031a175c30185eb097626920c6cabf034229c204cc001008202240d9846301321c644d286e509c21364110821900ea039c0a980c71afe044c04b88df0c61026605b91971f4a063434681e503ee2b3c57d8abf14d61ac41c04041811206cc05b801f03b601041364089836602dc231872d011202648cb80e90d1a15740de81c7134a12ec13f81f1962e51aa0e3c0b7232e079458b826c833f365c40b40e982e2027c53b8b1715c5026604481b3016e007c136808128d603a458b83531c55022600081b3016e022438c8b79134a1b945ba84e109b2086403a90f102a6039c06381130356067c04a863921f6085424d40898366076c05b91970a0a07c476481c70d1a07940fb8acf15e62c047198abf142e29ac3b58dcf1dca13fc9358099066a1b2c04487e883ef01ac04281f704033f2c72141f79422215c53241c7816e071a0f8c0b70366076c231818d00020e8c9518ab083cf086c54541e5816e14145418a7d14e2365c5298a7314f2456c92e925b0e0200ea0c6d197059606340ae41db816e007c31981c782e2187440b8d970ed60d320dec5531601015e0b88817013e015a0d9c0650001068658b8ab8832b365c3b58b1715e502de65f80b6829f18e446b414d8caa12ec0ca411d833a2ac205bc11d029a02dc080871d029e180c0ced34b0001053e08e814d016e04040a786030caa12ec55881958aba06462f591f8816f32fc0c8404d8002173430892b1074e01349e1852d0ae602da0c8c001029a507c0ca83c8826b00042e6871d0c220e9c026891b2242319c27e819101c604d20cac14d023a173438e87d10e5a00fc84d83231562062c95c414f823a05340a78195003e180a0cac64911ae04020a7c001023a173438e860b05fa007c0a68185029e1eb4855821b0646201416090c11936023a0a7c0371a66053a0c8cc43114a00420c2c0010b9a1c7430582fd030a023c85592e32182426a0c2c001047208440fb828f2155053e8b38a82829b04740a78cbf00021c749a5883d0012053432a87ad09762ac42ae82ef04fd053e08e814f0c0500be38e8c43005e354412b831f064a01d400885731681060600091c31b964a020a7c83d0f8232fc00d411d80021c7408e84f50302301440b92f30eae055ca0f8655269649dc0c884bb00ea4534903921b02c635845df83df1ba24e9c0a7834e82af205c3ab92f309ea08141e487c102ae200c01f82ff1ac236fc2784181823a13d400f92f3030200dc828856c8303000408e92f3003e13d40ab83b9007e37848cb8bb902f5055e97982050302055c54c41819ac213c40abc18120a10476000871d08c60474032919702ae05740c68b79032204340ca818501562afa0cac335159e2b1c03d82631666380a086c10d14d5064638e87c111ba3a443c08ef703ea02b485a8515066506360bd818515e629ac55f8e3327d5061642b810d821a297a08ec0010e3a007c032919702ae05740bd811d0206215c57986031e8a3f9411687c1007e1b0c37e92f71b0e13bc117860716262034946869e823b000400f8065232e1c740ab817b02ba118c3e8850514d6297c53093a71eba01ec6c38f4512022d7436587b91792162445388bb1afa18241898d9d023a286c3848de482f72b3c5618ac514b625cc7ae8fdf1b0e3d142218fbf0d963bea0aeca17141627f46078a0682af2a0c4ff920d14a629cc4168c8d1a5e1eb427781e50bfd052e00c881b102e0adc2eb8a6d125617b442c8061110223b48fa80da82933a3c8554147800203c42f4414192ba001455c413f927229f45388f470085049e0009303102e206c3ab83d70efe063202bc05715c5048600087252771046e2eb8e6f0a3e318a087cb7b000904261278000820f2fdc000410594be24d404f40918002139426e86df012103ee2d0800081df0f9c34f8dc31b263b52074c935162e2992069c0731d62150c85340d188860c72065c00121e23502062c001269601d204fc0191e850246047919a811729cc536915b14e224ac69382ea80ef0cd448e881280d7007452d406995862acc88b8126803b110c19a8d471f7e2efc00e405f94b24e0419a817a8087006440d856f1fb500766d28b4480330cfc000c001003a0932000c0190001002ea2b813a8003002c0008a4b14a2007451d945703b624c45208d271f9621e493a83ca8003000402181a3003a2c24005809b031e07fc0bb832d266a250c12380691f9610e44ef8bff211a30a402f4069800204a202fc9431f96515c8468ed310d5010e0008129013605dc00e81ff08722ff401586330525000662380008063515c0e740018016007458480011526) (ReplayFast.packedGroup 6 0x5da035c003025209e40b28633025200ce1498830801704a40bb82931a8d000e001881b22460004019807b001601ac05b881700061d5ca0f921d0ee24884396881b056e175c2f88b1701d2052a035c8170016000c910807b0016000c396813f0d1a49140bd8d330ee630143db808b175201ac543925b019504fe000872d00661d5ca0f800b0006003427a817b1a66071c8fd8db3177209c44a483cb1511002e40b803300f6002c00187570299002e40b80010066002c38b819d00061d5ca0f813b9562046e10290e31cb101ee03d881681230004a0f8ce31cbe0a8c2b9805100ea06b41668e9280f70244001921f00f503be000871b043e3e248e3407b8002024403d800300661d5ca0f84f5248a05ec0e38831105e1dcc82a86770fae206c0778b1707be24f2077c003127229b47ea81ce81d3000c58b8a6d143a515c1868f7101a751dc0e74091902e0004019896f0e2e067400580030eae507c85582051cb101ee048807b00064882068c0c114590246001803309ea491404880958c7e3ac2048c0010066000c005941f0c760d840ca84dd105e140c3d6874f03ea1bf436f8cb5057e0a7203dc14f0065000e65f800280df23d433f405f9bb60002009ce670001000e048807b08c6002c00180b70bae206c40b85f1056e04fc009872d0eb645ec03781408027000400c800b0066507c7a2881710360adc2eb85f102f61dc44f28b1711ca1be451a8aad10fe17ac7ed8eb3097a12d48fa81f901a2213a001c81700f6004c34680910006464c8ca917b1aee2c8419a801d1a5201dc33c8db7179e1cbc7218490800701ec048872d02f61dc43b9881b012a0fa4602800100320244005807b0066507c0bd86bd13ca1be443f805f146a2ab455f8a6b1c660cd42f585ed10263acc25e887503f2000c068c1eb0879017e04880130d1a253c02f806b0197175409d405f929e4e0452c805f1fae0d4204ac09108c60252037caa715ea046c55c4013997e205c03d817100661af4009919700de17e46bb8191232a206c7ef8f450cd6390c077406f80f60244009919708c603a40b8872d02f6206c3b887730bee002c4a783e90c5226ac3658ab314be0d9c00e401388c601ec04880e902e200cc08b80130bf246548bd8c0f1fbe0342009c001074a507c10a881b07ae004c03781d12139004e0008361074a507c065807301a6150c84e81cb002503a605b8b7b01d1037e5538a2f14222b248cf8a648123024440b408181022c02048c001003200cc04881f1001601eca17919703ca1a342f38463029206448c99195162e2a9c57a8a2f14221da47a280de829300040f8814909ca42ac80f93708293052400041f180020e94306850e83cb18cc04841918ee21d9c57a4091812201ec2318191022e076e0b880e9045225420c8c07b08c6465c074409180f600cc40b81710eae02442fc8d770cce0cea048c0010c7643c40c8819501222fec37880f31bee2e520cac0011d1e0dea0c8c0010c7e36e20c6ca9b0e26288a0b3ca350e262ab204ac01914e20d6c539407b902e00cc03d8717012a1f4423187570dc612ec0c68283030e15742f58abf02ce2aba0c6ce57027901ee03d8816815b10ac8fb407b812a002c01980ad0e2e118c3ab86e3097605740c6881b07d2301490d810d229a01ec6e884431c560cd4399888d1381063649c8a7114f615e43b4811282bb1c5c08e41138032206c2b785f2812f000438b9332812b00cc65f8001029e25bc8788717033a01d40798bfb285e376c21890ab00021c5c3bf819d12de01d4079815d02f2031c0898097012a08fc3d682ef11a609cc574414f92de1c5c0ce837a815b1c5c0ce87c111ba3a4477b8131015a39ec37e40ff8126000206ec0371032345406e83df150a2a3c7dc8a8681bb29e4358864a8067180c06e8033259102de4a2818c8067037492280dd001602dc3e8872d01fe00cc40b816723a903fe53780ff14e500562d6828d029e0b941d7818900290376005819501ba02dc3968191033d065606e80b70e5a05ec136800100164ecc0ea819510320f5c83981f083ab2e2465b4191980a06f458b86a882f72c040ed8a7c81bb1f4405b872d001603742ae86a90316048c54e8b471589048e54d8abf01fe2aba06ec001001602643e88463016e1cb406e868d0d1605ec5418aad146a2b3c5358a170bba0cd46468103095e011433781231c4609620bdc18b28d6010452d40dd816e1cb4005814f01ba0ebc40b87791a5a361c4b48a83159e29ac3bb8ccb0d260cd41e08d8c829f2b0c55080ff15d104f655f83af156502de0a792c9197e118c0a7800b27661cb405b8c0502f61a340c881d503ca2c045798abf25ca2b3c5358ee51e8e1dac7a286d1066a04f20f2c06b010a08040edc04114c907560058c05150629f45378a711b2e294c5398a790c9628741b58f4724b61c0c4f941918002053c23180b702f61a3400586350c72205c168812b1b2e03240c88c7d00d505ee6028171059604340bd8c0f040d02de0a78157016e1eb47b98cc317b1055e00081538c76024a0a7c15302ae07340a7800102a6055c0e687c10e9e0c8424991a915620a6c147835d06c6038c1d841cd840a07ca0abc15300161c7c0ab814f03431f0438f874d0e9e2dfc4ab81310646268c352909a82a732fc000800b01ce054c3e087d10e5a1d343a785430926)) (q (ReplayFast.packedGroup 6 0xd7c06491ff003a068c0328fdb0021007600083a50006100c00e835f01924ff49a48dfb01c647fc032801100f6075c7ed8abf083e0004038800308060d74758900f13ee43ec3d68c9c80f7000403280110006100c8ff83a508c6045c0b88229025d004600083a5000600749a4863500020e940018403003a0d7c6fd80e3269214fc9fe807309b612e410a909d2496072c280801080cb000400e83a500064d24201835f1bf6038c26d87950ca900f617485ea803b000400191ff007a00740d180b501660e942018065017a0ba48438ea080ef000400188170c061d5c05f405783aa257200ec001003a000c8ff8463022e180c168807700a700040018cbf017d00f6000800323fe05cc01e805705d200741458e5700a501de00183b3102e050466187710ee6255402140578002007401e800323fe05cc231811700ae05042eb80030766330c2f589551546131c851804280af000c02b8001074a100c8ba8ab080af000400e800323fe05cc231860300a62dec02b40538002100c5cc80be807300042eb800308063f8c01f401d8002000c8ff83a5080601dc0428129016a06cc029807b188a026c00e803880f701ec0d140858002000c3e891ff074a100c08b81b3010a075c41e8c45093210ac60280390d5200140158aae810b1f44231860300d602145bd8944810b00140bd8abe80ef000400191ff074a100c08b803d11f205cc045800302e61f44301810f00d70004001840300ce2c8c354842b072a20c2001c00300d62c3c001806b135e000400183771f02021c001806b0292058427a8077171a045c120809722f220c4042876b0a4e206434682d9070a029204bcb8d169e1c049f44085800601ac0a4816109ea01dc5c6917910621dac40c82d903aa412c1c29473010a2a22043c001000601ac0b0824f029501ae035808700ee000c56d888f03a202c406e8ee51e8a3d1c4a78c050d96039c1c4809681cf286c1b38a2481bb492451140b194ca0e24517409794b63f2c042c0851c85024e3e58549132501ae04380031b4e021c00181d100060ddc04380770162014c04b817115b601ac7ef80931e8a253c77281d315a2250204bc00103ae3302049d43b1c11021e03b8003010e004c04b40878002024c043868d0482118c08b803d0026029405a81a3014f02f416f8b46814b006403b80032766067c0538acf15e638cc55f8aad25ca2c0492d876b1ea20292053c019180a4ecc0538ee5129e2c5c1688f471e8a1cec36588c10742110c6a3836718d62a74562819309961dac1a08d34814f4ecc5538aed1572132c9458f5d1e8a16e204bc1c72356330c60840938002024c32280878026000403b817108c6000c0f38097014e016c0438152814f118c04b81e700ee045c0ed8156812f01dc0f38171059604346a3914f19864512043c2290716041203bc00100060ddc03b8b0f1f0200040018077010e2c3c4d78149021201341bb80dd03421d5c46b881901da43fa026c0010e3e4aac09a88d70099021e00180770a52058203bc00306ee025c6d38077010e1c5c0ce80a70f8e3c4c00081d7291201d44ce80ed1179029e38b883d014e172c3ca8800814f000438b86c4810f000400180971b4e019403b868b03ae20f444781d1022e0ddc091808680ef000404b80031b4e019444781d115b6118c035807700d6223c0e8810d07124b7a03bc00306ee01dc38b812680ef118c001807701ce0c440e440978002000c1bb871f064e04c441e81eb038e025c02880a71012202c2ba8090812f025c08a8d59030107ae000883d064e1c7c47c92f121e104c604b813103ce180c40b875701f1026604b80990c05079e0948279006507260008d5920e504c6000809700060ddc03281c703ca18540e487c1026107260018603038d04c600083270e3e097c8788131039213f437e825d06b90726193871f04be065404b800121e2079c1ae413180020c9c38f825f21e2025c894823b2786319c098801100ea07245ce81eb09fa1d3c27587f30a5907ae29587f31bb107a66cf800083cb000404b8d9d0c050746059838902ed073e3e385bf1009071e0bb838b03b1065600082392949064626d8654803b508c00e41238fa217bc6028f45000a2abc54d81fb024505ee002815b813e2aca0a6c0b3073e07620a5c529000505260ff838502ed04fe0ff839b016504ce50f8467145103a63a6874f02b6150c2a48de7224d02c63538000810f00e404392bc8147000431a8ab121e20c946224091800243c4943928122fa0bec3f84087893a43c4215870480ef08a404f839f125901ae514838914bd016e52f838b141501063918d66803b000434581d703464e7c099400b8002507c4bd80908007000c05181290016063c13c816502ee04a404d8fcb129e021464889eb1c5621940438893116a0cd44e081e9050e0aa402d932c8017000c094813f0006002c38b819d0252028c0bb8d4715620a4a005c003025200741348165000604a405a87d10146002c16f80408017000c05186330015007600180b50fa204a4051806b034603a400e85d7008305dc19a8dff0081007605a87d1025202c43468177003a010435880768163068c05e816d016a04a4122809b05262ee40589447137903a6001806b0252028c074813f84f20592074c1a3016e033c169809b18ee0cd40bb40b78346022e05a807b837e) (ReplayFast.packedGroup 6 0x1a34008801d022e000c0848b0f09d201e40c386ab0f5a01b20c3ca89144a296ca2b830d0872269a01bc0230ee2004400183b315122a1c0dc881a80470084008801d15262b24532898b1601008640b8037013a18cc00e80110046301458780030d1a045c3ab87710ee6008454c8a35232624ac18686350496216409a818702b2226c1e781c5138d0086008809d0c6600dc0e98773180a07dc92d8021019507de3ab8037003a004404e868d00062a2419d8a5b0872515c125818718d5074e3b98771180a2a1c5578abf28ae3f2c693892b096d00de0e986bd013a18cc00e8011004630145878b0115262ae453290bd1592205c92e903d125634a45df8c7b1b85008e40b803703ae02743198011003a20749b780230ed61dcc4aa8a8f158a24aca2b80ca8047000c00e803703ae07e40c3936f013a18cc40e868d0022045c549895d14ca42f45c68ac922be2bb4495877700460bac44b81c5181620ba018d4770061036e06d881a83a7000c008801d013a205c3ab828915620a4408087fe813b027440b4161806e075a04ec1fb003a0044006816103ee206c15b8c0520aa01a4a2981d3013a0fcc54341fb803a00440068a9315c6119c564409d802201342338739013a296a0b0c817002200740b0800d0b5a0a3401287d524450586078800302c218ec31f814101ba01d20b0c01d000603c40b0815903f2205a0b0c16106c907e63ab824b0511036e08b85ed02de018437c88ed10fe47d406d41f78022007452a893514be2994a298ec128ae07ae49581d2813b045c1c28439105e07ac240401980320cf2000c09d000102fe05f8000826f04dc00041ad835a00020f9ce93000107c65f9800083d700641b940e181c200020f3c6850001076e00c897c83af3e0400041d58d1600020e8c0191881072e4cd800083932fec00041b980320d6a0d2c1a5000106ce2c5800083632dd400041a186b20002047c08f0001038e0718000833f2d84000419392f600020bdd41f000105c62b58000825704ac000416985aa00020b0ccaf0001057e9e1800082af00641fc4153a4e600020a5cd850001051e8d48000828747fc0004141a35a000209fccb5000104ee00c89f4827300642004135a0320002099d01b000104c67bd8000825f34f4000412799c60002091cbed000104865f5800081e703cc00040f181e2000208ecb230001046e00c820c822b0064104410f86c60002082c35f0001036e00c80da8203102c00040ed881a0002074c4030001039e20a800081bb088400040d98432000205dc21b000102be10f8000814b084400040658746000201bc3a7000100ce1d28000803b004401b81290222036401b8011003a0444094401d8006007409080110066029438b819d023500de00e87d1022e01944b48037015e001405d8abe81b3057400e40b1833a02c2032c01d00221f4408b80af006e019405dd003000100de000801d0e2e4d2c01b8121002202c665f811a815f000401b8003003a04840088717269604ec052c0010f021e8c206815501da2fec7be407b9f462a1a01bc01d0fa2045c0a38037014a01ea054c0010f0235ac5ba8688814b00dc00e8011028e1f4408b8065980a00140434037806e0074391811c806f00740088003028e1f4408b803300f600740a38003002200cc3e88117021e02ea019c001040a4ac4019878100ca019c02080e901c63a9c3e1403380021c8c93b934b203201d40aa80ed17f6117200ec0370066004405a801d02520bdc00c8011027e02cc0ff817721b2068c122811701363f441948c870d4613147c24033802200dc0948033022218ca019c033006f00743e88117000600dc05784d1015202944b492e5157e35b4002807c814b02a401b87d1022e000c052881b102e180c1eb87570f82070c1e7842b005637e2057c037003a004405740a9802202c401b8001000642ac32486450c06102c14883cd034e2e6c1e980a91b8a057c2a640b1800200dc001860300ce18d45589019253d02be40b86030eae0402052c003014a206a053ca230e122ad2052c60307ae021603380fd07a500de01b80848117050c52f40378022081400e871d102e1d5c050803680b304cc512404d81b22a3200ec001003a016405a808b049e068c2eb804d168e02f2026c04d011701640b68129003a00440b44059800200743e8811700b2093c03d87d1022e043c000824f0022021e16d8a8680b30164042c011040a000c40b86030eae02ba02cc001003a00443e881170772016403dc969000a2afa02cc7d1022e043c02c401d8002007405a8033049e068c02680a6806704a400882f70065007600e80030c0600049398ab0803b004400e807b010a4b945798aad0e0e00fc14240858c0601c6001807100cb0004033806480e3000c0338c9507a60bcc1e7842b1782117c417863103561eb4038407b80020e9c0018f8d0c76406200ec001000600443e881170a0a0ee400e896915e629ac55f8a9915d20584178892b1f2a206c301877500461be41eb8067110e23c40d883cf19be3edc21581b90baa176c71f401d8e52004410286030002000c03380650006019c00e83d305e60f3c5e0845f0c6206ac3a580718a961d240f4826a80cb0a6472d90190f0a04e202cc00100220ee402c8a86803b000400190190b92000c03387850a8620046b88630802300041d280030806))) (q (q (ReplayFast.packedGroup 6 0x1c940838e370f4603cc0a04083800608141c186c714be1eb460340498022465c00183b3007b175c40d8005102e395c93580278abe04ea00cc09f0ded00562eb926a8013005405a8003076604a401381ff007a085c6068009031e0b1c187828b06364e4c64293fb0091002600a80b50012068c01e821718de09143e880190166070404180850d3d020e04180150252009c01e821716660bdc41740858022005400481a303b2009c0ff839d01360bdc7e84083802a009c0ff81291a4e026a00cc0150252009c0ff8009034600440ec803d042e303405a8c6f05a60e7412280030766090417b8bbf10620a9400c886911721a7c0dd80c2803309140da819724e2006201ec0150012068c00881d9004e07fc09480b5048a020c0c79457010a1a3404e94770bae43a448a8869007a1414935895a813b005401380850127000c09482f7105e1eb455881010522264c31783d2810b0054094801103b2009c0ff8083031e0e740b6830505ee20bc23887db0d31020e00a8083000601f439687d10252062c04d40838fa2000c39680150012068c00881d9004e07fc1ce812902da0c141de818900ce020c21583cf026a03b42a180ea810720bc6058b3e804f005409480b500060ecc0418217004e063c163828b06364e4c6428c9105ba0a9c024c1e311d5009e0418049107a005416982170012068c05a802702ee02cc28c81c1002207640d1824505be39bc156408380060054094801103b202140418088807b005400481a30bae00f2044c0bf164e2ac40498476810b005400481a3010a000c074812902da148c16480be810b000c0748015025200440ec804901060212024c015016e002600a8009031e01240948089042e0bdc6484089802a04a4004818f016a00440ec804903fe0914001817705ee026c4ef8103066e0ce4417802b1a52203c408860704e202740cd84a30da1012600a81290092004404181d880ab015485540498c66005400481290006063c0b68049017e026c60d8b268013002400a801103b2020c0944009802a002431982368013005400881d90112026c010814d016605dc08184630252085c69480a50d1a20f400480bd061602e602281df024a0d3c0b5889528f9029600a809b025200440ec8d29048a05b41498edf191a240416b8d2e8113004400a81d9025200dc041c17700af146c04d403783fa000a013c00301d2004438f81e700ca0c9c12b81752496035409587c71b410056301801501061cb406d8817004e014c00880150762000c3ab81f91266056440d83d7034e06a414881050c62060c0be40278c0600dc00880150106015c396808901a602040368027103224ac1f88031157d022640b800300ee00dc00a80830eae07e4499815910360f5c0d381a9079e0a4431881ab1562150c2a581e9017101de052847a806f020c001846302e600dc03b40838c0602b43968817002a00449b780890ed6020a056c003102e02763ab80bf0c7618fc09a850900e901b60088a991402295428d8a8880d7298c5708bff158d005630187d10e5a0054036809d00061f049cc806b1562073204ec0150e5a01ac01f8071004e021a038c071007d005600187c1273201ac0088015076202b400883b100061d3484281cb044a023c2a0813280c71f0424340258006004438e80a1076202b200ac06b003a1cb43e88011048200fc4d78079002a06140c591971512296c54e8f950872305c49584351146203c19b833918ba04540314015802226bc0f78015004a16b4a3b85051b0e10ec790401d8006007404e406b8c0603843e880030e5a1f049cc806b156201b60138abf03162aba035c01100da013c39680e108c6000c063861500ce01ac071c11d18ce11da036c72d01c2000c0b9802700d9038607086028043000c07480110e3e03fc1938193039e079c23b883d00420f3a070c0030f8232fc9cc8137210a11dc07080f303d9036e40b80d3804e2072063c027128a056c55f40ad8f0a05a204ec63b00ce04d41e98493027d018600880f7158619c457440278bae000c1d98037103617ac1f983f1004e3f6c40b855f00c22164476889319c212940ee4007800e37c201bc037102d01b6001801101d2019c1c8811d0cb602b201bc5d700060ecc40d85eb056e009c2af8042804705c407040219972048200ec00302a60d92008c01d0042063c00882ab0e1e00da008c0230042004401bc16101650046008802103fe00740c7830d0292045c04d82f702522efc0364023804200440a4801d031e07fc08b802301660c3401b82b91a0615fc04d806d82ee07fc09482f728ae349c5ff8fd51e3e11c201bc021004602cc008801d029202d40c7876d0ede0bdc008802103fe00740c7830d048a000c1d9911b1faa04e2011c011004205dc0ff80230136262c09440238482004400e8021029202d40bb818f03fe045c001812905ee515c5fe8049105e2efc3d6802301360a4c6938bff021221ac43281a311422e1c44d8fd10dea0714232898708e1008e3ab81f9064242140e18ee901c6031a010c817013a000c0118037159e01b40698bcf00422b3c2ee87730ee21d6c06d8abe81a703c4855807301ba0502036c01d26de00de0118773004201b401b8187179e19c441687b71256034a0c3c0230ed61d5c010809d0d1a004408b8ac514b605ec919818680db008c3b58021013a) (ReplayFast.packedGroup 6 0x2ac411b4019802205dc0ec812900ae004e0d1801103b2002c04d82931f2d003e0038129002207641228009003e02f40bb81c7001e07fc00c82f7031e41545df80b710d6026c08189df1c3e00d2007c0070022071c0bb8009003e02f409481d9048a000c09780b3008a00340c79055001e004c10b830f190a4fdc74b8ed710d21a7c0158103013500ae05e81d901660114092816b0615004e001801103b2026c28d8095017d0036001812f01d2007c008871712de067403a80f308aa043c37085fb0c921862005c10b0005001e0048011000e0ddc0eb8da6800f001c006800b002646940089197006200ea009c00b0026003400380110012465c35e87d1008624ac0158abf102e395c3ab8ff2805700ac0698ab680870124543400b8026003400380110012465c35e801f0032002c23a892b0062285c51a8b01155a0c341cc8f471d82011412a81e10df2228408d4031925600448cb803115ea00ae046812c802700340038011232e118c009802b0077010c62b803a8087012455c403b8022000c1d98af5141e2adc7a380548057004c231800d0fa2012400bc0db157d004e004800d000e00448cb801315f6468c57d802b002e2b3a009c009003e000c0098463001a001c00891970766027c015804b18ae0044507806f158d00ae38b819d0085003600380110012465c006803b142e2bec5678a9900d238cc495802b1602464c6d187f709fe0f5c06180a5129500ae01d8069157e00ac0044069801a00ec0038afb001200648d1403b801a00240038011232e00ec03480e5247a1a3403585af1a4e19e403d8c0d0022465c039407b95ea2adc531922d20aa0f2c1b34069801200448cb87d10e2e01a4346806b010630340428d2700f624aca2380c280f700445028a5900f6360c4ef8c0720c22044050c7ad045a3662042c011140e296c05b843918d5020e0088a0f158e298c9168103016e20bc83082e3167d01ae0089197150e29545488a011512511c92d892f069e374444a881928fa0f5c052893a80d300448cb804d00d630340348ac3265619ec33c80739256030a034cc0d002200248cb800303123b7c2bc887900d2325400040698e2e02bc0bd8b630eae058c6de881880770064319923d023e453c9d3904300d5006600880030e2e02144b7819d076204d403a80f3020900360048003000e00448cb83b308c6004c0068a1715f62b3c51a8a6b0206006455f925b005213bc01d8b011b463d1c0ab8f3901ae40b43d6837d155900ee55f802b959e1c5c0554019801200340038afb029e468a006c0030012004c23180070022465c1d9800d003200ac346806916363d1c039925b0076368c3d78cfd02ad00ee92d85d51e8e00448cb8a0f14c628b482a80c101961dcc01d407386762b1c52d8c85192241540cc8f0880d300448cb8af51592299455c8d29288e496c1a7812c8057001c00891971c26043482a802b1cf233f4034402b98ae0eea00cc00902ba002438b819d001a000c00980e908c6001c0089197021a00645618ae1141628a455991171a52040ca23925d24b6181c1a78dd10d3e13bc44a881928fa422c49d822d01921bf469f81c91a4206ca00cc0090e2e00441dd80190232199c5f18bb9140a360c6468d2f1b3608b42ff40198af20044004919700060ecc55788170eae1da432a84bb02250036004801308c6001c0089197003e053c006868d003244dc0158c5700df28b40608aa48057001c0089217102d00660088af5159229945178aa701be28440818d29017100360089391001a00645618a0b018228a200cc011003226dc0688a0e80330cec5638e53144900368a781db15c5001e0088009232e1af400183b30e5a00ac50b8acf001a177400c8a99125601bc55f881b102e3f6c72b83f10eae508406684bb0d3e370c5c089a5111a23942a3800680df2b3c0088a170006028453583b117c201cc021d0ab00c1006600680090056004450b8003232e0ecc231801901aa01840408f4700862afc02ac81b102e005409d4043959e004450b800314d6040c2ee9247002628d400f8055155a10ac70f83b7169208c401a8672801b00240158acf0022285c8cb800300a6010c06e8a99001a2c047198a6b248e3b0405b868d12563d1c081869f12a601ba015c0090e5a000c01580e1010603ac0de88dd0e2e07c43e081f51dee02a425986fc81d7000c1d98f4700622a1c544881b0372205a018c011232e24ac0184083801200ac0708011232e000c050806d076224ac0398083010200c67608030810742ac04140e18022000c02180dd01c20ec40398ab101cb00448cb8e13009a515c7608069031207aa026c04d150d0386057817b028e3ac206ec003002202841d8807306ae03b407981f2814303bc3ab817a80871c5c0f8878100fa0814050402b8012000c00891970766118c06a805301023d1c015804301b700445578a050a362962015c0530012000c2318011232e027c03080d5010243a47a380130d7a179c00f8055085615c4417883100561edc33b8a25153a219c02288db09a61f5440b40d58026237438b87810f8207d477b80bf0e9a1bf46b28b150b29010e40d8817056e010a069c81b102e087472b40c7826a0f3c1e681552099030e434812c816f00440da843701ca11bc1eb80a5819207ca04ec81b07ae4e7c0f9407380e603740994085815e)) (q (ReplayFast.packedGroup 6 0x118c5658a67002219c42ee81d080230004004800d017e02243c5914b1946031a007c0fd034d0036000800700ba000a004c001160a29fc5338b2100022b2c00387b5000e000c0028d291c85001e003800115f9001e000800300122aec003871701562b2a003c001001a2a545338007001e2c12006c003102e000423180091576001c3ab8dc10f82003441e801b27da395a006c001000600145828a6700122aec00385d715ca19840e840078002000c008800d152a43cc00387c100fa29fc009827b277a1d3a009c00300022a5453f83df06560efa008c003000200240068a950662180a006c001160a00240068acb0022284c0098051002a28c400b807d041d005e0008a67070e3e0a00ac71f00ca057c5584013800200440048abb1596175400680cf1c76004c027802f028a382a009c00d019e060403f80e718610046051800d8002002455d8a671e5200040048abb15ca2c140198acb18fa032400680e902090036000848d14cd002e4c58a668013002438b819d215600040058ae5152a2c145339063029e0022005c00100121c5c4b78b0514ce06740a7805f0b82284a004c001160a002c5098009159619c42ee8c8d14cd00263198001160a2b9453384610002299c572800b14262b2c5f08003036e00040068001001229fc0058a1300222a5453392fb1595004638f8327032620f4829880b0b960242004c001001200365188a7f160a002c5098a67070e215c5654009800600045728a7f0016284c00680091529003600181e50131002e000800b152a2c14006863314ce003e4c58aca801b000478a800b8002299c0a18a7f160a110c0ea8f0c801333c453340078c06000a002c00112c1000e10180018006004400386ff000200140c782ab0e1e1c3405980bd026202bc093801d0ae6008c0a04005800204a400282f702ca00240008005000e05dc17b812903fe00440ec86ff0c66026c16f8103105e02848304009800a000411b4005800a001c37f8009033a0004001812f01661c4c05e927700ea0354074818302f207247be40058012001c37f819d0002000c09780b30e2602f493b807501d200440278005048a007c0d183b30252118c06a821702fe05b42e6825b034a20f47458bd301b211f40a8900c801300140008003025203a423187d1048a001c1d98261016a008438381a3017a06040b6817f07790016000800502ee00340094005800603a4000800704c202d40bb80210052068c0c081be8003000400480070882009400280070dfe02aa002c001001e00244e480068003002c00a80190022009404e8015000e00240b380111b4e0064012800b0fa2005c002868d232e003c001800100d60f5c041892b103230343b480cb0109005e00480250016005400386ff0161002e00a8019002200246d387d1004a000c1d98463232e005c01e800a8033003c004818d000d005e001802501aa03a4231800f000e1bfc00a819f033a00ac22e8155005a1e8c0c880c4802b005400c802524ee000c09a800f001200440004015800e1bfc012819d24ee01d40b18463004e003c2ae80030766301400b80150bd500ae00880091b4e1f440078025102e1d5c1b4813c804f001c37f8025033a49dc03a800f0022002402780030016055430a80e280330094004800301aa0062007c0250012001c37f80110006007c74a896f001e04d4082800d076100963018009000e2b4c61a8ec90022009405380272076001402c804d0e12451471c40278012001c01280a700223b245698c3508c6369c002803500a5009600480071d9213445698c350022000c01b8da700c600d42318205004900260158008804704d426c8023054605d2011c003015e05ec09385730282075c00386ff0426068200ec003015e05ec09385730282004400f805103590026301801d000e00244bf8023012e009c01888171cae1b2403c40318006007407286351562205c09a80c7052202ec3ab91e3034d009e3618af28047000c1d9846300a63f6c5bd881b102e395c0b780268013007400393b3002202b401180810e020022011c00300ee03fc01184df1ac6023a00ec01d005732fc0bd401d8c0600e4018801d007e1cb43e88011031626bc0368087140e346c002802a8073180c0388031803a000c0b980310052180c0038003008e00e43d0402980ca00a4008806500060144894819501d2019c07c8391023a0f4c46b84ed0e9235fc0d784b903d100c6001801d02e603a423181810062180c3e88011000600fc01a852300b500d61d78060806306dc0014029800603a400881231eee041200ec01d005200c43014029803a180c0108011007e06142d6802903de10e468d89fc806300843e880070e5a00fc0c580790e0e2a72015c01103de022c57440298042004401f81850b5a3cec0f7401d804200743014019800e1bfc008800303621e0493b8041026a01d41d881a4802b206c0138816801f03cc07d40058022465c00380030e5a01f40028e571036205c00a855f0d920adc6e1400980f22bca003c007025200640c7800905ee324410b82370222024a004c011000e07640bb812900ae000c0748019000e063c00881d9001e068c0bb80090252026c0818f9700520a4c2778089042e3244215811d01ea05540e4814b00ea00b429f83928033001c0078009025200640888009000e003c00c8717033a) (ReplayFast.packedGroup 2 0x10006315c0034001800a000457b400580022c140028a951596002c0008b05000a0024006800f0f163ac409a80c702aa0bcc1e98bc10e9218c2007c0010012299c5828005152a24cc0088635026a003a008c0011ec5001600280030002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2473042 : (runProg 6 (evenMask 217) (s2473042,get4 s2473042 0) p2473042).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1503 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1504 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1557 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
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
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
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
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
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
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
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
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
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
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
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
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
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
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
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
  intro h44 h51 h58 h61 h64 h110 h115 h123 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u124 := (R u123 (R u121 (R u115 Z3027 115) 121) 123)
  have u127 := (R u123 (R u121 (R u115 Z3036 115) 121) 123)
  have u107 := (R u123 (R u121 (R u115 Z3039 115) 121) 123)
  have u91 := (R u123 (R u121 (R u115 Z3040 115) 121) 123)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2473042 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z2906,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z856,Z4019,Z856,Z856⟩,Z1506,Z2188⟩,⟨⟨(R u7 Z295 7),Z3417,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1019,Z4088,Z1019,Z1019⟩,Z1621,Z2410⟩,⟨⟨Z481,Z3769,Z481,Z481⟩,⟨Z1168,(R Z4164 u127 127),Z1168,Z1168⟩,(R u115 Z1784 115),Z2658⟩,⟨⟨(R u70 Z676 70),Z3951,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1380,(R u7 Z1971 7),Z2780⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u110 Z3198 110),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z889,Z4036,Z889,Z889⟩,Z1526,(R (R Z2298 u46 46) u173 173)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3491,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1056 u69 69),Z4105,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1640,(R u110 Z2473 110)⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3898,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,Z1200,Z1839,(R u115 Z2683 115)⟩,⟨⟨(R u71 Z720 71),Z3969,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1396,Z2005,Z2800⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z3312 u124 124) u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z951,(R Z4053 u107 107),Z951,Z951⟩,Z1546,(R u110 Z2363 110)⟩,⟨⟨(R u65 Z396 65),Z3586,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1093 70),(R Z4123 u107 107),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1698,Z2544⟩,⟨⟨Z581,Z3915,Z581,Z581⟩,Z1270,Z1884,(R (R Z2724 u61 61) u181 181)⟩,⟨⟨Z758,(R Z3985 u91 91),Z758,Z758⟩,(R (R Z1451 u61 61) u157 157),Z2042,(R u115 Z2833 115)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3353,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z983,(R Z4070 u91 91),Z983,Z983⟩,(R (R Z1586 u91 91) u127 127),Z2385⟩,⟨⟨Z448,Z3645,Z448,Z448⟩,⟨(R u7 Z1127 7),Z4142,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1731,Z2586⟩,⟨⟨(R Z631 u69 69),(R Z3933 u124 124),(R Z631 u69 69),(R Z631 u69 69)⟩,(R (R Z1319 u89 89) u122 122),(R (R Z1926 u46 46) u166 166),Z2758⟩,⟨⟨(R u1 Z795 1),Z4001,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1486,(R u57 Z2080 57),(R Z2882 u184 184)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2910,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z866,Z4023,Z866,Z866⟩,Z1511,(R (R (R Z2195 u44 44) u59 59) u171 171)⟩,⟨⟨(R u71 Z301 71),Z3425,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1032,(R Z4092 u107 107),Z1032,Z1032⟩,Z1626,(R (R Z2433 u107 107) u127 127)⟩,⟨⟨Z493,Z3816,Z493,Z493⟩,Z1176,Z1803,Z2662⟩,⟨⟨(R u7 Z691 7),Z3955,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1384,(R u7 Z1977 7),Z2784⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z3206 u122 122) u125 125),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z896,Z4040,Z896,Z896⟩,Z1533,(R (R Z2302 u61 61) u173 173)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3501,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1065 6),(R Z4110 u124 124),(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u1 Z1650 1),(R u110 Z2477 110)⟩,⟨⟨Z557,Z3903,Z557,Z557⟩,Z1210,Z1849,Z2692⟩,⟨⟨(R u71 Z727 71),(R Z3973 u124 124),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1418,Z2017,Z2804⟩⟩,⟨⟨⟨Z163,Z3318,Z163,Z163⟩,⟨Z963,Z4058,Z963,Z963⟩,Z1552,(R u110 Z2368 110)⟩,⟨⟨Z421,Z3603,Z421,Z421⟩,⟨(R u70 Z1100 70),(R Z4128 u107 107),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1705,Z2553⟩,⟨⟨(R Z601 u5 5),(R Z3919 u107 107),(R Z601 u5 5),(R Z601 u5 5)⟩,Z1280,Z1892,Z2736⟩,⟨⟨Z768,Z3989,Z768,Z768⟩,Z1457,Z2049,(R u115 Z2839 115)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3376,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z990,(R Z4075 u91 91),Z990,Z990⟩,Z1595,Z2389⟩,⟨⟨Z454,Z3665,Z454,Z454⟩,⟨(R u71 Z1139 71),(R Z4146 u127 127),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1742,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u6 Z641 6),(R Z3937 u127 127),(R u6 Z641 6),(R u6 Z641 6)⟩,Z1334,(R u70 Z1941 70),Z2762⟩,⟨⟨(R u1 Z804 1),Z4007,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1491,Z2126,Z2889⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u57 Z2928 57),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z873,Z4028,Z873,Z873⟩,Z1516,Z2267⟩,⟨⟨(R u71 Z309 71),Z3445,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1039,Z4097,Z1039,Z1039⟩,Z1631,(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176)⟩,⟨⟨(R (R Z524 u91 91) u107 107),Z3823,(R (R Z524 u91 91) u107 107),(R (R Z524 u91 91) u107 107)⟩,Z1186,(R (R Z1824 u44 44) u164 164),Z2666⟩,⟨⟨(R u7 Z700 7),(R Z3959 u107 107),(R u7 Z700 7),(R u7 Z700 7)⟩,Z1388,(R u71 Z1991 71),Z2788⟩⟩,⟨⟨⟨Z88,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),Z88,Z88⟩,⟨Z903,(R Z4045 u124 124),Z903,Z903⟩,Z1537,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u1 Z370 1),Z3519,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1073 6),Z4114,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u1 Z1659 1),(R u57 Z2493 57)⟩,⟨⟨Z569,Z3907,Z569,Z569⟩,(R u57 Z1225 57),Z1860,Z2703⟩,⟨⟨Z735,(R Z3977 u127 127),Z735,Z735⟩,(R (R Z1426 u91 91) u124 124),Z2025,Z2809⟩⟩,⟨⟨⟨Z189,Z3322,Z189,Z189⟩,⟨(R Z973 u148 148),(R Z4062 u127 127),(R Z973 u148 148),(R Z973 u148 148)⟩,Z1558,(R u110 Z2374 110)⟩,⟨⟨Z431,Z3611,Z431,Z431⟩,⟨Z1110,Z4132,Z1110,Z1110⟩,Z1716,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z612,Z3923,Z612,Z612⟩,(R (R Z1292 u58 58) u154 154),(R Z1902 u69 69),(R Z2750 u125 125)⟩,⟨⟨Z777,Z3993,Z777,Z777⟩,(R Z1478 u125 125),Z2061,Z2859⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3384,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z999,Z4079,Z999,Z999⟩,(R (R Z1612 u64 64) u160 160),Z2394⟩,⟨⟨Z463,Z3690,Z463,Z463⟩,⟨(R u71 Z1148 71),Z4151,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1748,(R u123 (R u115 Z2629 115) 123)⟩,⟨⟨(R (R Z656 u46 46) u142 142),Z3942,(R (R Z656 u46 46) u142 142),(R (R Z656 u46 46) u142 142)⟩,(R (R Z1346 u59 59) u155 155),(R u110 (R u70 Z1949 70) 110),Z2767⟩,⟨⟨(R u65 Z821 65),Z4011,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1496,(R (R (R Z2142 u46 46) u58 58) u170 170),Z2895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z880,Z4032,Z880,Z880⟩,Z1520,(R (R Z2274 u107 107) u124 124)⟩,⟨⟨(R u71 Z313 71),Z3471,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1048,(R Z4101 u127 127),Z1048,Z1048⟩,Z1636,(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176)⟩,⟨⟨Z528,Z3866,Z528,Z528⟩,Z1193,Z1830,(R u115 Z2676 115)⟩,⟨⟨(R u7 Z706 7),Z3963,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1392,(R u71 Z2000 71),Z2793⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3305,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u115 Z928 115),Z4049,(R u115 Z928 115),(R u115 Z928 115)⟩,Z1541,(R u110 Z2359 110)⟩,⟨⟨(R u1 Z379 1),Z3545,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1079 u150 150),Z4119,(R Z1079 u150 150),(R Z1079 u150 150)⟩,(R (R Z1687 u105 105) u113 113),(R u57 Z2506 57)⟩,⟨⟨Z577,Z3911,Z577,Z577⟩,(R u57 Z1232 57),(R Z1875 u5 5),Z2712⟩,⟨⟨Z749,Z3981,Z749,Z749⟩,Z1434,Z2035,Z2820⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3327,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z978,(R Z4066 u91 91),Z978,Z978⟩,(R (R Z1582 u91 91) u127 127),(R u110 Z2381 110)⟩,⟨⟨Z440,Z3635,Z440,Z440⟩,⟨(R u7 Z1120 7),(R Z4137 u124 124),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1722,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z622,Z3929,Z622,Z622⟩,Z1309,(R u6 Z1915 6),Z2754⟩,⟨⟨Z787,Z3997,Z787,Z787⟩,Z1482,(R u57 Z2072 57),Z2866⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3390,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1003,Z4083,Z1003,Z1003⟩,Z1616,Z2399⟩,⟨⟨Z474,Z3754,Z474,Z474⟩,⟨(R u71 Z1155 71),Z4160,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1771 u51 51),(R u115 Z2639 115)⟩,⟨⟨(R u110 (R u70 Z668 70) 110),Z3947,(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,Z1376,(R u7 Z1962 7),Z2776⟩,⟨⟨Z845,Z4015,Z845,Z845⟩,Z1502,(R u110 Z2161 110),Z2902⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2907,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z858,Z4020,Z858,Z858⟩,Z1508,(R (R (R Z2191 u44 44) u59 59) u171 171)⟩,⟨⟨(R u7 Z296 7),Z3420,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1022,(R Z4089 u127 127),Z1022,Z1022⟩,Z1622,Z2412⟩,⟨⟨Z484,Z3773,Z484,Z484⟩,⟨Z1170,(R Z4165 u124 124),Z1170,Z1170⟩,(R Z1794 u107 107),Z2659⟩,⟨⟨(R u110 (R u70 Z677 70) 110),Z3952,(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,Z1381,(R u7 Z1973 7),Z2781⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3199,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z892,Z4037,Z892,Z892⟩,Z1528,(R (R (R Z2299 u46 46) u61 61) u173 173)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3495,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1057,Z4106,Z1057,Z1057⟩,(R u1 Z1644 1),(R u110 Z2474 110)⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3900,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,Z1202,Z1846,Z2685⟩,⟨⟨(R u71 Z721 71),Z3970,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1412,Z2011,Z2801⟩⟩,⟨⟨⟨Z141,(R (R Z3313 u124 124) u127 127),Z141,Z141⟩,⟨Z952,Z4054,Z952,Z952⟩,Z1547,(R u110 Z2365 110)⟩,⟨⟨(R u65 Z399 65),Z3598,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1095 70),(R Z4124 u107 107),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1699,Z2547⟩,⟨⟨Z590,Z3916,Z590,Z590⟩,Z1274,Z1886,(R (R Z2725 u61 61) u181 181)⟩,⟨⟨Z760,(R Z3986 u91 91),Z760,Z760⟩,(R (R Z1453 u61 61) u157 157),Z2043,Z2835⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3372,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z984,(R Z4072 u91 91),Z984,Z984⟩,Z1587,Z2386⟩,⟨⟨Z450,Z3651,Z450,Z450⟩,⟨(R u7 Z1129 7),Z4143,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1733,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z633,(R Z3934 u124 124),Z633,Z633⟩,(R (R Z1320 u89 89) u122 122),(R u70 Z1935 70),Z2759⟩,⟨⟨(R u1 Z798 1),Z4002,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1487,(R u57 Z2081 57),(R (R Z2883 u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2911,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z868,Z4024,Z868,Z868⟩,Z1512,Z2260⟩,⟨⟨(R u71 Z302 71),Z3427,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1034,Z4093,Z1034,Z1034⟩,Z1627,(R (R Z2434 u107 107) u127 127)⟩,⟨⟨Z495,Z3817,Z495,Z495⟩,Z1178,Z1812,Z2663⟩,⟨⟨(R u7 Z694 7),Z3956,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1385,(R u7 Z1978 7),Z2785⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3231,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z897,Z4041,Z897,Z897⟩,Z1534,(R u110 Z2304 110)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3505,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1067 6),Z4111,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u1 Z1653 1),Z2480⟩,⟨⟨Z560,Z3904,Z560,Z560⟩,Z1212,Z1850,(R Z2699 u124 124)⟩,⟨⟨(R u71 Z729 71),(R Z3974 u124 124),(R u71 Z729 71),(R u71 Z729 71)⟩,(R (R Z1423 u91 91) u124 124),Z2019,Z2805⟩⟩,⟨⟨⟨Z164,Z3319,Z164,Z164⟩,⟨Z964,Z4059,Z964,Z964⟩,Z1553,(R u110 Z2369 110)⟩,⟨⟨Z424,Z3606,Z424,Z424⟩,⟨(R u70 Z1102 70),(R (R Z4129 u107 107) u124 124),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1707,Z2554⟩,⟨⟨(R Z602 u5 5),(R Z3920 u107 107),(R Z602 u5 5),(R Z602 u5 5)⟩,Z1281,Z1895,Z2742⟩,⟨⟨Z771,Z3990,Z771,Z771⟩,Z1468,Z2051,(R u115 Z2844 115)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3378,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z991,(R (R Z4076 u91 91) u127 127),Z991,Z991⟩,Z1599,Z2390⟩,⟨⟨Z457,Z3668,Z457,Z457⟩,⟨(R u71 Z1142 71),Z4148,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1744,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u6 Z644 6),(R Z3938 u127 127),(R u6 Z644 6),(R u6 Z644 6)⟩,Z1339,(R u70 Z1944 70),Z2764⟩,⟨⟨(R u1 Z808 1),Z4008,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1492,(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),Z2890⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z875,(R Z4029 u124 124),Z875,Z875⟩,Z1517,(R (R Z2270 u107 107) u124 124)⟩,⟨⟨(R u71 Z310 71),Z3446,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1041,Z4098,Z1041,Z1041⟩,Z1633,(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176)⟩,⟨⟨(R (R Z525 u91 91) u107 107),Z3824,(R (R Z525 u91 91) u107 107),(R (R Z525 u91 91) u107 107)⟩,Z1187,(R (R Z1825 u44 44) u164 164),Z2667⟩,⟨⟨(R u7 Z701 7),(R Z3960 u107 107),(R u7 Z701 7),(R u7 Z701 7)⟩,Z1389,(R u71 Z1994 71),Z2790⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z921 u51 51),Z4046,(R Z921 u51 51),(R Z921 u51 51)⟩,Z1538,(R u110 Z2356 110)⟩,⟨⟨(R u1 Z373 1),Z3521,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1074 6),Z4115,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u65 Z1670 65),(R u57 Z2496 57)⟩,⟨⟨Z574,Z3908,Z574,Z574⟩,(R u57 Z1226 57),Z1866,Z2704⟩,⟨⟨Z739,(R Z3978 u127 127),Z739,Z739⟩,Z1428,Z2028,Z2810⟩⟩,⟨⟨⟨Z190,Z3323,Z190,Z190⟩,⟨(R Z975 u148 148),(R Z4063 u91 91),(R Z975 u148 148),(R Z975 u148 148)⟩,Z1560,(R u110 Z2377 110)⟩,⟨⟨Z433,Z3613,Z433,Z433⟩,⟨(R u7 Z1113 7),Z4133,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1718,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z613,Z3924,Z613,Z613⟩,(R (R Z1293 u58 58) u154 154),Z1905,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z778,Z3994,Z778,Z778⟩,(R (R Z1479 u89 89) u125 125),Z2063,Z2860⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3385,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1000,(R Z4080 u107 107),Z1000,Z1000⟩,(R (R Z1613 u64 64) u160 160),Z2395⟩,⟨⟨Z466,Z3696,Z466,Z466⟩,⟨(R u71 Z1150 71),(R Z4152 u127 127),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1751,(R u115 Z2630 115)⟩,⟨⟨(R u70 Z661 70),Z3944,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1347 u59 59) u155 155),(R u70 Z1950 70),Z2768⟩,⟨⟨(R u65 Z824 65),Z4012,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1497,(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),Z2899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64) u190 190),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z882,(R Z4033 u91 91),Z882,Z882⟩,Z1522,Z2276⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3472,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1051 u69 69),Z4102,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1637,(R u110 Z2462 110)⟩,⟨⟨Z529,Z3868,Z529,Z529⟩,Z1194,Z1832,(R u115 Z2677 115)⟩,⟨⟨(R Z709 u143 143),Z3964,(R Z709 u143 143),(R Z709 u143 143)⟩,Z1393,(R u71 Z2002 71),Z2794⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3306,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u115 Z931 115),Z4050,(R u115 Z931 115),(R u115 Z931 115)⟩,Z1543,(R u110 Z2360 110)⟩,⟨⟨(R u1 Z382 1),Z3546,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1086 70),(R Z4120 u124 124),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1693,(R Z2511 u51 51)⟩,⟨⟨Z578,Z3912,Z578,Z578⟩,(R u57 Z1234 57),Z1879,Z2713⟩,⟨⟨Z751,Z3982,Z751,Z751⟩,Z1439,Z2038,Z2821⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3328,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z979,(R (R Z4067 u91 91) u107 107),Z979,Z979⟩,(R (R Z1583 u91 91) u127 127),Z2382⟩,⟨⟨Z442,Z3641,Z442,Z442⟩,⟨(R u7 Z1122 7),Z4138,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1725,Z2579⟩,⟨⟨Z625,Z3930,Z625,Z625⟩,Z1312,(R u6 Z1918 6),Z2755⟩,⟨⟨Z789,Z3998,Z789,Z789⟩,Z1483,(R u57 Z2074 57),Z2869⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3412,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1004,Z4085,Z1004,Z1004⟩,Z1617,Z2401⟩,⟨⟨Z477,Z3756,Z477,Z477⟩,⟨(R u71 Z1156 71),(R Z4161 u127 127),(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1773,(R u123 (R u115 Z2640 115) 123)⟩,⟨⟨(R u70 Z670 70),Z3948,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1377,(R u7 Z1965 7),Z2777⟩,⟨⟨Z847,Z4016,Z847,Z847⟩,Z1503,(R (R Z2167 u105 105) u122 122),Z2903⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2908,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z860,Z4021,Z860,Z860⟩,Z1509,(R (R (R Z2193 u44 44) u59 59) u171 171)⟩,⟨⟨(R u7 Z297 7),Z3422,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z1025 u5 5),Z4090,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1623,(R (R Z2429 u107 107) u127 127)⟩,⟨⟨Z486,Z3774,Z486,Z486⟩,⟨Z1172,(R (R Z4166 u124 124) u127 127),Z1172,Z1172⟩,Z1799,Z2660⟩,⟨⟨(R u110 (R u70 Z679 70) 110),Z3953,(R u110 (R u70 Z679 70) 110),(R u110 (R u70 Z679 70) 110)⟩,Z1382,(R u7 Z1974 7),Z2782⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u110 Z3200 110),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z894,(R Z4038 u107 107),Z894,Z894⟩,Z1531,(R (R (R Z2300 u46 46) u61 61) u173 173)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3498,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1060 6),Z4108,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u1 Z1647 1),(R u110 Z2475 110)⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3901,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,Z1204,Z1847,Z2686⟩,⟨⟨(R u71 Z723 71),Z3971,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1413,Z2013,Z2802⟩⟩,⟨⟨⟨Z161,(R (R Z3315 u124 124) u127 127),Z161,Z161⟩,⟨Z957,Z4055,Z957,Z957⟩,Z1549,(R u110 Z2366 110)⟩,⟨⟨(R u65 Z405 65),Z3599,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1097 70),(R Z4125 u107 107),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1701,Z2548⟩,⟨⟨Z596,Z3917,Z596,Z596⟩,Z1275,Z1889,(R (R Z2726 u61 61) u181 181)⟩,⟨⟨Z761,Z3987,Z761,Z761⟩,(R (R Z1454 u61 61) u157 157),Z2045,Z2836⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3373,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z988,(R Z4073 u91 91),Z988,Z988⟩,Z1589,Z2387⟩,⟨⟨Z451,Z3661,Z451,Z451⟩,⟨(R u7 Z1130 7),(R Z4144 u124 124),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1736,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u6 Z635 6),Z3935,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1321 u122 122),(R u70 Z1938 70),Z2760⟩,⟨⟨(R u1 Z800 1),Z4005,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1488,(R u57 Z2083 57),(R (R Z2884 u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u57 Z2926 57),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z870,Z4025,Z870,Z870⟩,Z1513,Z2262⟩,⟨⟨(R u71 Z303 71),Z3441,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1035,Z4094,Z1035,Z1035⟩,Z1628,Z2435⟩,⟨⟨Z496,Z3818,Z496,Z496⟩,Z1181,(R (R Z1820 u44 44) u164 164),Z2664⟩,⟨⟨(R u7 Z695 7),Z3957,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1386,(R Z1979 u167 167),Z2786⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z898,Z4043,Z898,Z898⟩,Z1535,(R u110 Z2306 110)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3506,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1069 6),(R Z4112 u127 127),(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u1 Z1656 1),Z2481⟩,⟨⟨Z567,Z3905,Z567,Z567⟩,(R u57 Z1220 57),Z1851,Z2700⟩,⟨⟨(R u71 Z730 71),Z3975,(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R Z1424 u91 91) u124 124),Z2022,Z2806⟩⟩,⟨⟨⟨Z187,Z3320,Z187,Z187⟩,⟨Z965,(R Z4060 u124 124),Z965,Z965⟩,Z1555,(R u110 Z2371 110)⟩,⟨⟨Z425,Z3608,Z425,Z425⟩,⟨(R u70 Z1103 70),(R Z4130 u107 107),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1710,Z2557⟩,⟨⟨Z609,Z3921,Z609,Z609⟩,Z1286,(R Z1900 u69 69),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z772,Z3991,Z772,Z772⟩,(R (R Z1476 u89 89) u125 125),Z2054,(R u115 Z2845 115)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3380,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z992,Z4077,Z992,Z992⟩,(R (R Z1609 u64 64) u160 160),Z2392⟩,⟨⟨Z459,Z3670,Z459,Z459⟩,⟨(R u71 Z1144 71),Z4149,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1745,(R u123 (R u115 Z2625 115) 123)⟩,⟨⟨(R u6 Z647 6),Z3940,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1344 u59 59) u155 155),(R u110 (R u70 Z1946 70) 110),Z2765⟩,⟨⟨(R u1 Z811 1),(R Z4009 u124 124),(R u1 Z811 1),(R u1 Z811 1)⟩,Z1493,(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170),Z2892⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3158,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z876,Z4030,Z876,Z876⟩,Z1518,(R (R Z2272 u107 107) u124 124)⟩,⟨⟨(R u71 Z311 71),Z3469,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1043,(R Z4099 u124 124),Z1043,Z1043⟩,Z1634,(R (R (R Z2459 u46 46) u64 64) u176 176)⟩,⟨⟨(R (R Z526 u91 91) u107 107),Z3825,(R (R Z526 u91 91) u107 107),(R (R Z526 u91 91) u107 107)⟩,Z1189,Z1826,(R Z2670 u51 51)⟩,⟨⟨(R u7 Z703 7),Z3961,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1390,(R u71 Z1997 71),Z2791⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z3237 u59 59) u61 61) u191 191),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z924 u51 51),(R Z4047 u127 127),(R Z924 u51 51),(R Z924 u51 51)⟩,Z1539,(R u110 Z2357 110)⟩,⟨⟨(R u1 Z376 1),Z3524,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1076 6),Z4116,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u65 Z1673 65),(R u57 Z2497 57)⟩,⟨⟨Z575,(R Z3909 u91 91),Z575,Z575⟩,(R u57 Z1229 57),Z1869,Z2706⟩,⟨⟨Z745,Z3979,Z745,Z745⟩,Z1430,Z2033,Z2814⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3325,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z976 u148 148),(R Z4064 u91 91),(R Z976 u148 148),(R Z976 u148 148)⟩,Z1562,(R u110 Z2379 110)⟩,⟨⟨Z434,Z3632,Z434,Z434⟩,⟨(R u7 Z1116 7),Z4135,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1720,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z616,Z3925,Z616,Z616⟩,(R (R Z1294 u58 58) u154 154),(R u6 Z1909 6),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z781,(R Z3995 u107 107),Z781,Z781⟩,(R (R Z1480 u89 89) u125 125),(R u57 Z2067 57),Z2862⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3386,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1001,Z4081,Z1001,Z1001⟩,Z1614,Z2396⟩,⟨⟨Z469,Z3750,Z469,Z469⟩,⟨(R u71 Z1152 71),Z4158,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1757,(R u123 (R u115 Z2637 115) 123)⟩,⟨⟨(R u70 Z664 70),Z3945,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1348 u59 59) u155 155),(R u110 (R u70 Z1951 70) 110),Z2770⟩,⟨⟨(R u65 Z830 65),(R Z4013 u127 127),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1499,(R u110 Z2154 110),Z2900⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R (R Z3183 u46 46) u58 58) u61 61) u190 190),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z884,Z4034,Z884,Z884⟩,Z1523,Z2289⟩,⟨⟨Z315,Z3488,Z315,Z315⟩,⟨(R Z1053 u69 69),(R Z4103 u107 107),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1638,(R u110 Z2464 110)⟩,⟨⟨Z532,Z3896,Z532,Z532⟩,Z1196,Z1836,(R u115 Z2679 115)⟩,⟨⟨(R u71 Z714 71),Z3965,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1394,(R u71 Z2003 71),Z2796⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3310,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u115 Z937 115),Z4051,(R u115 Z937 115),(R u115 Z937 115)⟩,Z1544,(R u110 Z2361 110)⟩,⟨⟨(R u1 Z383 1),Z3547,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1089 70),Z4121,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1695,Z2541⟩,⟨⟨Z579,Z3913,Z579,Z579⟩,(R u57 Z1235 57),Z1881,(R (R Z2721 u61 61) u181 181)⟩,⟨⟨Z752,Z3983,Z752,Z752⟩,Z1440,Z2039,(R Z2829 u51 51)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3351,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z980,(R Z4068 u91 91),Z980,Z980⟩,(R Z1584 u127 127),Z2383⟩,⟨⟨Z443,Z3642,Z443,Z443⟩,⟨(R u7 Z1124 7),(R Z4139 u127 127),(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1727,Z2580⟩,⟨⟨(R Z627 u69 69),Z3931,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1317 u89 89) u122 122),(R u6 Z1921 6),Z2756⟩,⟨⟨Z791,Z3999,Z791,Z791⟩,Z1484,(R u57 Z2076 57),(R (R Z2880 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3413,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z1008,Z4086,Z1008,Z1008⟩,Z1618,Z2404⟩,⟨⟨Z478,Z3757,Z478,Z478⟩,⟨Z1158,(R Z4162 u124 124),Z1158,Z1158⟩,(R u115 Z1775 115),(R u115 (R Z2643 u113 113) 115)⟩,⟨⟨(R u70 Z673 70),(R Z3949 u91 91),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1378,(R u7 Z1967 7),Z2778⟩,⟨⟨Z849,(R Z4017 u91 91),Z849,Z849⟩,Z1504,Z2183,Z2904⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2909,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z863,(R Z4022 u107 107),Z863,Z863⟩,Z1510,(R (R (R Z2194 u44 44) u59 59) u171 171)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3424,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1027 u5 5),Z4091,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1624,(R (R Z2431 u107 107) u127 127)⟩,⟨⟨Z490,Z3793,Z490,Z490⟩,⟨Z1174,(R Z4167 u127 127),Z1174,Z1174⟩,Z1800,Z2661⟩,⟨⟨Z686,Z3954,Z686,Z686⟩,Z1383,(R u7 Z1976 7),Z2783⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u110 Z3204 110),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z895,Z4039,Z895,Z895⟩,Z1532,(R (R (R Z2301 u46 46) u61 61) u173 173)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3500,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1063 6),Z4109,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u1 Z1649 1),(R u110 Z2476 110)⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3902,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,Z1207,Z1848,Z2689⟩,⟨⟨(R u71 Z726 71),Z3972,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1415,Z2016,Z2803⟩⟩,⟨⟨⟨Z162,Z3317,Z162,Z162⟩,⟨Z958,Z4056,Z958,Z958⟩,Z1550,(R u110 Z2367 110)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3602,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u70 Z1099 70),(R Z4127 u107 107),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1704,Z2551⟩,⟨⟨Z599,Z3918,Z599,Z599⟩,Z1277,Z1890,Z2730⟩,⟨⟨Z763,Z3988,Z763,Z763⟩,Z1456,Z2048,(R u115 Z2838 115)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3375,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z989,(R (R Z4074 u91 91) u124 124),Z989,Z989⟩,Z1590,Z2388⟩,⟨⟨Z453,Z3663,Z453,Z453⟩,⟨(R Z1132 u151 151),Z4145,(R Z1132 u151 151),(R Z1132 u151 151)⟩,Z1741,(R Z2590 u113 113)⟩,⟨⟨(R u6 Z638 6),Z3936,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1328,(R u110 (R u70 Z1940 70) 110),Z2761⟩,⟨⟨(R u1 Z802 1),Z4006,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1490,Z2117,(R (R Z2885 u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u57 Z2927 57),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z872,Z4027,Z872,Z872⟩,Z1514,Z2264⟩,⟨⟨(R u71 Z308 71),Z3443,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1037,Z4095,Z1037,Z1037⟩,Z1629,Z2444⟩,⟨⟨Z501,Z3820,Z501,Z501⟩,Z1184,(R (R Z1823 u44 44) u164 164),Z2665⟩,⟨⟨(R u7 Z697 7),Z3958,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1387,(R u71 Z1988 71),Z2787⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z900,Z4044,Z900,Z900⟩,Z1536,(R u110 Z2311 110)⟩,⟨⟨Z368,Z3517,Z368,Z368⟩,⟨(R u6 Z1071 6),(R Z4113 u107 107),(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u1 Z1658 1),Z2486⟩,⟨⟨Z568,Z3906,Z568,Z568⟩,(R u57 Z1223 57),Z1852,Z2701⟩,⟨⟨(R u71 Z732 71),Z3976,(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R Z1425 u91 91) u124 124),Z2023,Z2808⟩⟩,⟨⟨⟨Z188,Z3321,Z188,Z188⟩,⟨(R Z972 u148 148),Z4061,(R Z972 u148 148),(R Z972 u148 148)⟩,Z1557,(R u110 Z2372 110)⟩,⟨⟨Z427,Z3610,Z427,Z427⟩,⟨Z1105,(R (R Z4131 u107 107) u127 127),Z1105,Z1105⟩,Z1715,Z2560⟩,⟨⟨Z610,Z3922,Z610,Z610⟩,(R (R Z1291 u58 58) u154 154),(R Z1901 u69 69),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z775,Z3992,Z775,Z775⟩,(R (R Z1477 u89 89) u125 125),Z2059,(R Z2856 u127 127)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3382,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z998,Z4078,Z998,Z998⟩,(R (R Z1610 u64 64) u160 160),Z2393⟩,⟨⟨Z460,Z3689,Z460,Z460⟩,⟨(R u71 Z1146 71),(R Z4150 u124 124),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1746,(R u123 (R u115 Z2628 115) 123)⟩,⟨⟨(R u6 Z650 6),Z3941,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1345 u59 59) u155 155),(R u70 Z1947 70),Z2766⟩,⟨⟨(R Z814 u145 145),(R Z4010 u124 124),(R Z814 u145 145),(R Z814 u145 145)⟩,Z1494,(R (R (R Z2141 u44 44) u58 58) u170 170),Z2893⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64) u190 190),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z878,(R Z4031 u127 127),Z878,Z878⟩,Z1519,(R (R Z2273 u107 107) u124 124)⟩,⟨⟨(R u71 Z312 71),Z3470,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1045,Z4100,Z1045,Z1045⟩,Z1635,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨Z527,Z3854,Z527,Z527⟩,Z1191,Z1828,(R u115 Z2674 115)⟩,⟨⟨(R u7 Z704 7),Z3962,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1391,(R u71 Z1999 71),Z2792⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3304,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z925,(R Z4048 u91 91),Z925,Z925⟩,Z1540,(R u110 Z2358 110)⟩,⟨⟨(R u1 Z377 1),Z3525,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1077 6),Z4118,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u65 Z1679 65),(R u57 Z2505 57)⟩,⟨⟨Z576,(R Z3910 u91 91),Z576,Z576⟩,(R u57 Z1231 57),(R Z1874 u5 5),Z2707⟩,⟨⟨Z746,Z3980,Z746,Z746⟩,Z1431,Z2034,Z2815⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3326,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z977 u148 148),(R Z4065 u91 91),(R Z977 u148 148),(R Z977 u148 148)⟩,Z1563,(R u110 Z2380 110)⟩,⟨⟨Z437,Z3633,Z437,Z437⟩,⟨(R u7 Z1118 7),Z4136,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1721,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨Z618,Z3926,Z618,Z618⟩,(R (R Z1295 u58 58) u154 154),(R u6 Z1912 6),Z2753⟩,⟨⟨Z784,(R Z3996 u107 107),Z784,Z784⟩,Z1481,(R u57 Z2070 57),Z2863⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3388,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1002,Z4082,Z1002,Z1002⟩,Z1615,Z2398⟩,⟨⟨Z472,Z3752,Z472,Z472⟩,⟨(R u71 Z1153 71),(R Z4159 u124 124),(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1769 u51 51),(R u123 (R u115 Z2638 115) 123)⟩,⟨⟨(R u70 Z667 70),Z3946,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1375,Z1958,Z2771⟩,⟨⟨(R (R Z840 u89 89) u113 113),(R Z4014 u127 127),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1500,(R u110 Z2156 110),Z2901⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190),Z35,Z35⟩,⟨Z886,Z4035,Z886,Z886⟩,Z1525,(R (R (R Z2297 u46 46) u61 61) u173 173)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3489,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1054 u69 69),Z4104,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1639,(R u110 Z2472 110)⟩,⟨⟨Z538,Z3897,Z538,Z538⟩,Z1198,Z1837,(R u115 Z2680 115)⟩,⟨⟨(R u71 Z717 71),Z3966,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1395,(R u71 Z2004 71),Z2797⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z3311 u124 124) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z945 u91 91),Z4052,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1545,(R u110 Z2362 110)⟩,⟨⟨(R Z391 u137 137),Z3550,(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R u70 Z1091 70),(R Z4122 u127 127),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1696,Z2542⟩,⟨⟨Z580,Z3914,Z580,Z580⟩,Z1269,Z1883,(R (R Z2722 u61 61) u181 181)⟩,⟨⟨Z755,Z3984,Z755,Z755⟩,(R (R Z1450 u61 61) u157 157),Z2040,(R Z2832 u51 51)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3352,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z982,(R Z4069 u91 91),Z982,Z982⟩,(R (R Z1585 u91 91) u127 127),Z2384⟩,⟨⟨Z446,Z3644,Z446,Z446⟩,⟨(R u7 Z1126 7),Z4140,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1730,Z2583⟩,⟨⟨(R Z628 u69 69),Z3932,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1318 u89 89) u122 122),(R u6 Z1924 6),Z2757⟩,⟨⟨Z792,Z4000,Z792,Z792⟩,Z1485,(R u57 Z2078 57),(R (R Z2881 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3415,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1013,(R Z4087 u124 124),Z1013,Z1013⟩,Z1620,Z2406⟩,⟨⟨Z480,Z3767,Z480,Z480⟩,⟨Z1163,Z4163,Z1163,Z1163⟩,(R u115 Z1778 115),Z2647⟩,⟨⟨(R u110 (R u70 Z674 70) 110),(R Z3950 u91 91),(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,Z1379,(R u7 Z1968 7),Z2779⟩,⟨⟨Z854,Z4018,Z854,Z854⟩,Z1505,Z2185,Z2905⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2473042 ok2473042)
