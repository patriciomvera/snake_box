import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1834601 : Store4 := (node (node (node (node (node (lf 17314627618) (lf 35738356244535) (lf 1630370142700273706) (lf 116560447045686)) (node (lf 10805813397) (lf 99135754527527676485861384) (lf 7852433461) (lf 10805813397)) (node (lf 15906218155) (lf 48933972369429) (lf 3293455) (lf 15906218155)) (node (lf 35737953558581) (lf 139103322218653) (lf 3391845) (lf 35737953558581))) (node (node (lf 1269909) (lf 140200686117047) (lf 138554573168812) (lf 109964048269376)) (node (lf 12819112095) (lf 5436448837) (lf 1007675) (lf 12819112095)) (node (lf 12819243183) (lf 53332287234073) (lf 3375413) (lf 12819243183)) (node (lf 12953526425) (lf 140202833862875) (lf 3359091) (lf 12953526425))) (node (node (lf 152834129723415) (lf 11806208975238511067168) (lf 17114718415) (lf 119860995244116)) (node (lf 1008894837821505688) (lf 6375989323) (lf 69826438225983) (lf 1008894837821505688)) (node (lf 131953275027628) (lf 104576584825607806998102042) (lf 3408193) (lf 131953275027628)) (node (lf 68723839311931) (lf 12986944727638820388896) (lf 3359103) (lf 68723839311931))) (node (node (lf 1269787) (lf 5704818755) (lf 1085497268139327664) (lf 139653010145376)) (node (lf 3288653861) (lf 62128917192781) (lf 3227907) (lf 3288653861)) (node (lf 103366442524836) (lf 68725987057741) (lf 3473749) (lf 103366442524836)) (node (lf 139100906021045) (lf 1958121) (lf 138548666662936) (lf 139100906021045)))) (node (node (node (lf 147339658756124) (lf 69823350956063) (lf 1024109) (lf 131953610063926)) (node (lf 14832345237) (lf 8560262142083443769540) (lf 1900728) (lf 14832345237)) (node (lf 12684992677) (lf 102762974708232082422267924) (lf 3277077) (lf 12684992677)) (node (lf 35737953558553) (lf 8265136760400524181660) (lf 3539301) (lf 35737953558553))) (node (node (lf 29139004497941) (lf 140200551866551) (lf 8523751535) (lf 123158187999296)) (node (lf 12819095703) (lf 14832738507) (lf 14020088513050675347516) (lf 12819095703)) (node (lf 16040452267) (lf 14564368537) (lf 3506485) (lf 16040452267)) (node (lf 94905178124558541550665754) (lf 140202699612367) (lf 3539315) (lf 94905178124558541550665754))) (node (node (lf 18143619768341) (lf 106115557171377) (lf 13577312605488510992464) (lf 139652204838996)) (node (lf 1351717) (lf 14027448523) (lf 14093884496544365527102) (lf 1351717)) (node (lf 3959873587) (lf 120960977551514) (lf 3522881) (lf 3959873587)) (node (lf 68723570860077) (lf 123709890961617) (lf 3473791) (lf 68723570860077))) (node (node (lf 120409073901723) (lf 5704884293) (lf 1007735) (lf 120409073901723)) (node (lf 10920940896786848186376) (lf 123709085573325) (lf 3482023) (lf 10920940896786848186376)) (node (lf 846777897163456660) (lf 105180088500219139439820828) (lf 3391835) (lf 846777897163456660)) (node (lf 106115557138589) (lf 1630375) (lf 105565196386356) (lf 106115557138589)))) (node (node (node (lf 13691617436) (lf 69823216672799) (lf 8389500973) (lf 109963645616186)) (node (lf 6375612447) (lf 1663051) (lf 8523849851) (lf 6375612447)) (node (lf 3288719403) (lf 120960776315028) (lf 3490073) (lf 3288719403)) (node (lf 3825639449) (lf 69825498701915) (lf 3285391) (lf 3825639449))) (node (node (lf 1243039678521868309) (lf 140200551833759) (lf 69826572574767) (lf 116561655005256)) (node (lf 35736342749209) (lf 15906513101) (lf 14020088509751603462204) (lf 35736342749209)) (node (lf 4362477613) (lf 1008925627771322520) (lf 3522871) (lf 4362477613)) (node (lf 104466222637210) (lf 1144036915530023070) (lf 3219847) (lf 104466222637210))) (node (node (lf 84628054252200188107194376) (lf 869299194305052832) (lf 13577312604388730732592) (lf 2064508)) (node (lf 368677) (lf 13893198023) (lf 17114710238) (lf 368677)) (node (lf 93091568025198314593337380) (lf 53332555817037) (lf 3408201) (lf 93091568025198314593337380)) (node (lf 68723570810925) (lf 1013431976446263456) (lf 100065759117336) (lf 68723570810925))) (node (node (lf 6241361947) (lf 14228750533) (lf 1007667) (lf 6241361947)) (node (lf 3959775267) (lf 132506252353741) (lf 3178765) (lf 3959775267)) (node (lf 105015777091751) (lf 123709890977949) (lf 3375457) (lf 105015777091751)) (node (lf 139100905971885) (lf 925801) (lf 119858847760436) (lf 139100905971885)))) (node (node (node (lf 1695903) (lf 106115691405471) (lf 8389500973) (lf 123157785346106)) (node (lf 6375596055) (lf 120410416455883) (lf 1040507) (lf 6375596055)) (node (lf 7449468967) (lf 1777753) (lf 3277083) (lf 7449468967)) (node (lf 12953526455) (lf 69825364451407) (lf 3457393) (lf 12953526455))) (node (node (lf 14295670933) (lf 9371806279240076607646) (lf 16175194319) (lf 131954818023496)) (node (lf 53330676293657) (lf 8707854109071898132676) (lf 16980345020) (lf 53330676293657)) (node (lf 11216124835161333678124) (lf 52232909905995) (lf 3522875) (lf 11216124835161333678124)) (node (lf 1548349) (lf 53332690018337) (lf 3441021) (lf 1548349))) (node (node (lf 6789122479188201341064) (lf 5033730115) (lf 1085498367919587504) (lf 138553095848026)) (node (lf 1368103) (lf 16040845519) (lf 3162371) (lf 1368103)) (node (lf 93091568025198314593222676) (lf 68725718605901) (lf 3211601) (lf 93091568025198314593222676)) (node (lf 106115557187741) (lf 1603345246266916900) (lf 1245208) (lf 106115557187741))) (node (node (lf 10805813403) (lf 13826064583) (lf 8389566549) (lf 10805813403)) (node (lf 7315267629) (lf 6107603027) (lf 3162383) (lf 7315267629)) (node (lf 104465954168982) (lf 139103053766861) (lf 3490145) (lf 104465954168982)) (node (lf 9298023808194401697948) (lf 16175145161) (lf 139650057355316) (lf 9298023808194401697948))))) (node (node (node (node (lf 4899151881) (lf 69823350956091) (lf 1941613) (lf 1490998)) (node (lf 12684894365) (lf 119311039013063) (lf 8523800631) (lf 12684894365)) (node (lf 11879686309) (lf 48933972254741) (lf 3326223) (lf 11879686309)) (node (lf 3825655861) (lf 139103053717709) (lf 3424613) (lf 3825655861))) (node (node (lf 1269911) (lf 140200686117039) (lf 131957301805228) (lf 116561118134336)) (node (lf 14966595743) (lf 7315628109) (lf 8255135803) (lf 14966595743)) (node (lf 16040468655) (lf 1549291054346862616) (lf 3391797) (lf 16040468655)) (node (lf 864792845495992472) (lf 123710025195679) (lf 3391859) (lf 864792845495992472))) (node (node (lf 152835740385303) (lf 11806208974138999439392) (lf 17114718383) (lf 123159530176596)) (node (lf 1008911880453079196) (lf 7449731147) (lf 14093884496544902529118) (lf 1008911880453079196)) (node (lf 3691421747) (lf 122060556427466) (lf 3440961) (lf 3691421747)) (node (lf 33539064504365) (lf 123710025179345) (lf 3383707) (lf 33539064504365))) (node (node (lf 1270046982769180699) (lf 46734412161093) (lf 974965) (lf 138554572243056)) (node (lf 3825606693) (lf 62128917192777) (lf 3326211) (lf 3825606693)) (node (lf 103366442524820) (lf 68725987057693) (lf 3490133) (lf 103366442524820)) (node (lf 139100906021037) (lf 1908903) (lf 139648178307096) (lf 139100906021037)))) (node (node (node (lf 1417373) (lf 69823216705591) (lf 893005) (lf 138550679928886)) (node (lf 14832607389) (lf 8560226109437932765320) (lf 1769656) (lf 14832607389)) (node (lf 15906218149) (lf 119311307415701) (lf 3227927) (lf 15906218149)) (node (lf 3825655833) (lf 9298167940976811344028) (lf 3359083) (lf 3825655833))) (node (node (lf 46731190542357) (lf 140200551866543) (lf 7584211023) (lf 131954281152576)) (node (lf 14966579351) (lf 15906480331) (lf 14020088513050675216444) (lf 14966579351)) (node (lf 12819226791) (lf 15101272265) (lf 3522869) (lf 12819226791)) (node (lf 94905178115550791936065562) (lf 140202699612319) (lf 3252619) (lf 94905178115550791936065562))) (node (node (lf 48929945346069) (lf 106115557171361) (lf 13577312605488510992432) (lf 1785946)) (node (lf 3557072931) (lf 14027448519) (lf 14093884494345342271550) (lf 3557072931)) (node (lf 3691405347) (lf 122060489179290) (lf 3547567) (lf 3691405347)) (node (lf 68723839311925) (lf 1013431976714764496) (lf 3506559) (lf 68723839311925))) (node (node (lf 14698373275) (lf 117111747322053) (lf 974931) (lf 14698373275)) (node (lf 1400875) (lf 123709085573321) (lf 3514795) (lf 1400875)) (node (lf 65425170178103) (lf 123709890978005) (lf 3277149) (lf 65425170178103)) (node (lf 139101174472885) (lf 130857454583974) (lf 109963242962996) (lf 139101174472885)))) (node (node (node (lf 647199) (lf 96114251527134608588390430) (lf 8389533805) (lf 116560715481146)) (node (lf 2080595991) (lf 6107537483) (lf 1024123) (lf 2080595991)) (node (lf 3288719399) (lf 118761551593620) (lf 3162395) (lf 3288719399)) (node (lf 4362543129) (lf 53332690034719) (lf 3375473) (lf 4362543129))) (node (node (lf 1243039680132513813) (lf 7084410014100092207262) (lf 8523735119) (lf 1638472)) (node (lf 53330676293663) (lf 14832738501) (lf 139104127525053) (lf 53330676293663)) (node (lf 7583703085) (lf 1794139) (lf 3359035) (lf 7583703085)) (node (lf 855787295844155546) (lf 1843297) (lf 3375485) (lf 855787295844155546))) (node (node (lf 119309428007063) (lf 869299194036617376) (lf 132507192107217) (lf 2080894)) (node (lf 434213) (lf 14966972619) (lf 17114710206) (lf 434213)) (node (lf 93091568025198314593337364) (lf 68725987057755) (lf 3424585) (lf 93091568025198314593337364)) (node (lf 68723570810909) (lf 1013430876934635680) (lf 105563317338136) (lf 68723570810909))) (node (node (lf 2214830101) (lf 116561924391109) (lf 679987) (lf 2214830101)) (node (lf 11678351531) (lf 1008921229322191048) (lf 3195149) (lf 11678351531)) (node (lf 105015777091735) (lf 121510733455565) (lf 3408225) (lf 105015777091735)) (node (lf 139100905971869) (lf 860233) (lf 123157382692916) (lf 139100905971869)))) (node (node (node (lf 1695919) (lf 140200686117051) (lf 139104396091597) (lf 131953878499386)) (node (lf 6375858207) (lf 13826097355) (lf 8523833435) (lf 6375858207)) (node (lf 7449600047) (lf 53332287332425) (lf 3277089) (lf 7449600047)) (node (lf 12416639129) (lf 69825364451359) (lf 3482023) (lf 12416639129))) (node (node (lf 117110136316053) (lf 1581121) (lf 16175194287) (lf 138551887888456)) (node (lf 10625612834976808796184) (lf 1695823) (lf 2089087) (lf 10625612834976808796184)) (node (lf 132504104607919) (lf 52232909840411) (lf 3309887) (lf 132504104607919)) (node (lf 35738222026805) (lf 12986944728738600517712) (lf 3473789) (lf 35738222026805))) (node (node (lf 7969822186296669536392) (lf 1613893) (lf 8892402629997261095088) (lf 139652607492186)) (node (lf 3691307043) (lf 1712209) (lf 3187075) (lf 3691307043)) (node (lf 103916265447589) (lf 68725718605853) (lf 3375445) (lf 103916265447589)) (node (lf 139101174472891) (lf 1603340847951675428) (lf 119856968712216) (lf 139101174472891))) (node (node (lf 10537361557) (lf 1646665) (lf 8389566517) (lf 10537361557)) (node (lf 4094009381) (lf 5704933443) (lf 3211535) (lf 4094009381)) (node (lf 101167352037526) (lf 139103053766813) (lf 3514795) (lf 101167352037526)) (node (lf 9298010295745849426076) (lf 1908937) (lf 102266795671606) (lf 9298010295745849426076))))) (node (node (node (node (lf 1245321) (lf 35738356211743) (lf 925805) (lf 119858981978166)) (node (lf 14832378013) (lf 128107132035269) (lf 15638143161) (lf 14832378013)) (node (lf 12685025453) (lf 102762974726248130400632900) (lf 3178773) (lf 12685025453)) (node (lf 31339772813337) (lf 139103053717661) (lf 3457381) (lf 31339772813337))) (node (node (lf 10335994004) (lf 140200686117023) (lf 138554371571884) (lf 1572928)) (node (lf 12819095707) (lf 14027432139) (lf 2072701) (lf 12819095707)) (node (lf 11745452199) (lf 15101272277) (lf 3424565) (lf 11745452199)) (node (lf 1531963) (lf 140202833862863) (lf 3424627) (lf 1531963))) (node (node (lf 100066162573463) (lf 106115691389105) (lf 1144046262788145326) (lf 131955623329876)) (node (lf 1008911880453062808) (lf 6375989319) (lf 14093884496544902529086) (lf 1008911880453062808)) (node (lf 3959857203) (lf 122060556427418) (lf 3473729) (lf 3959857203)) (node (lf 33539064504349) (lf 123710025179297) (lf 3408255) (lf 33539064504349))) (node (node (lf 1270064574955225115) (lf 5167980613) (lf 958547) (lf 139654083887216)) (node (lf 7046897713) (lf 12396644407632502292552) (lf 3350935) (lf 7046897713)) (node (lf 101167217803412) (lf 68725718556749) (lf 3178841) (lf 101167217803412)) (node (lf 139100906021021) (lf 16040927399) (lf 100067638165556) (lf 139100906021021)))) (node (node (node (lf 1679517) (lf 69823216705583) (lf 892973) (lf 139650191573046)) (node (lf 2214846491) (lf 8560262138234951729288) (lf 15571026104) (lf 2214846491)) (node (lf 15906349229) (lf 121510330671253) (lf 3277079) (lf 15906349229)) (node (lf 4362543157) (lf 9298167940976408625308) (lf 3391851) (lf 4362543157))) (node (node (lf 46732801155093) (lf 140200551866527) (lf 7584210991) (lf 138551351017536)) (node (lf 14966841503) (lf 14027432133) (lf 14020088513050138345532) (lf 14966841503)) (node (lf 16040583343) (lf 15101272217) (lf 3408183) (lf 16040583343)) (node (lf 103916399583387) (lf 1008928926708908190) (lf 3449251) (lf 103916399583387))) (node (node (lf 84628054252200188107210772) (lf 869299194305118384) (lf 13577312605488510795824) (lf 1835104)) (node (lf 303139) (lf 14966989007) (lf 115457101795695841518534718) (lf 303139)) (node (lf 1482805) (lf 1810525) (lf 3227975) (lf 1482805)) (node (lf 68723839311917) (lf 1013431976714764448) (lf 3539327) (lf 68723839311917))) (node (node (lf 1286173) (lf 13691846853) (lf 974899) (lf 1286173)) (node (lf 3959791659) (lf 132505178595529) (lf 3547567) (lf 3959791659)) (node (lf 93696104730989123407855654) (lf 123709890977997) (lf 3318163) (lf 93696104730989123407855654)) (node (lf 139101174472877) (lf 1908841) (lf 116560312827956) (lf 139101174472877)))) (node (node (node (lf 148439304618014) (lf 106115691405495) (lf 68727060930637) (lf 1523770)) (node (lf 4228112411) (lf 6107553867) (lf 8389615707) (lf 4228112411)) (node (lf 7449485359) (lf 120960574849172) (lf 3195163) (lf 7449485359)) (node (lf 106115288719541) (lf 69825498701903) (lf 3408241) (lf 106115288719541))) (node (node (lf 12147957909) (lf 9371810785588751483038) (lf 8523735087) (lf 119860189937736)) (node (lf 35736342732825) (lf 15906480325) (lf 16980476124) (lf 35736342732825)) (node (lf 62126769446957) (lf 52233044189259) (lf 3391803) (lf 62126769446957)) (node (lf 103366643761306) (lf 53332690051161) (lf 3391869) (lf 103366643761306))) (node (node (lf 101715631349909) (lf 869298094524989600) (lf 132507192107185) (lf 123159932829786)) (node (lf 1409189) (lf 16040714443) (lf 17114579134) (lf 1409189)) (node (lf 93091568007182266614972436) (lf 53332555816989) (lf 3490121) (lf 93091568007182266614972436)) (node (lf 106115557187765) (lf 7315431461) (lf 109961363914776) (lf 106115557187765))) (node (node (lf 6241394717) (lf 179225630400578) (lf 13651140118578578735154) (lf 6241394717)) (node (lf 7315234859) (lf 1080978823360118984) (lf 3244301) (lf 7315234859)) (node (lf 101717107859607) (lf 139103053766869) (lf 3440993) (lf 101717107859607)) (node (lf 7084401006900703232156) (lf 7584161865) (lf 131953475846196) (lf 7084401006900703232156)))) (node (node (node (lf 13825851550) (lf 106115691372719) (lf 139104396091565) (lf 138550948364346)) (node (lf 10805829787) (lf 1679437) (lf 8523833403) (lf 10805829787)) (node (lf 11879702699) (lf 53332287332377) (lf 3424553) (lf 11879702699)) (node (lf 12953526453) (lf 12913153249393756454942) (lf 3506545) (lf 12953526453))) (node (node (lf 117110136348821) (lf 11806208975238779568176) (lf 140203907735759) (lf 139651399532616)) (node (lf 123708011454617) (lf 6376005711) (lf 69826975227999) (lf 123708011454617)) (node (lf 132504104607917) (lf 104576584825608357357961290) (lf 3350935) (lf 132504104607917)) (node (lf 35738222026797) (lf 12986944728738600517664) (lf 3506557) (lf 35738222026797))) (node (node (lf 7969822190145161576584) (lf 46734143692867) (lf 1085498367919390896) (lf 131956428636256)) (node (lf 12282355879) (lf 62128917192783) (lf 3195139) (lf 12282355879)) (node (lf 103916265447573) (lf 68725987057749) (lf 3391829) (lf 103916265447573)) (node (lf 103916399665325) (lf 1603345245998186532) (lf 123155503644696) (lf 103916399665325))) (node (node (lf 12684861595) (lf 48933703852101) (lf 958549) (lf 12684861595)) (node (lf 11611234469) (lf 6107586627) (lf 3244303) (lf 11611234469)) (node (lf 855785096552431766) (lf 139103322218709) (lf 3539297) (lf 855785096552431766)) (node (lf 9298023808193998979228) (lf 16175145161) (lf 105565330604086) (lf 9298023808193998979228))))) (node (node (node (node (lf 1638537) (lf 69823350956087) (lf 8389533805) (lf 123157516910646)) (node (lf 12684861589) (lf 128107668906181) (lf 1900760) (lf 12684861589)) (node (lf 15906250925) (lf 102762974726248130400632852) (lf 3227925) (lf 15906250925)) (node (lf 4362543159) (lf 9298167940976811344076) (lf 3506533) (lf 4362543159))) (node (node (lf 1220629) (lf 105015911309487) (lf 1957999) (lf 119859653066816)) (node (lf 14966579355) (lf 13758980293) (lf 14020088513050675347548) (lf 14966579355)) (node (lf 12819226795) (lf 14564368585) (lf 3473717) (lf 12819226795)) (node (lf 94905178124558541550665770) (lf 140202833862815) (lf 3473779) (lf 94905178124558541550665770))) (node (node (lf 1253401) (lf 106115691323553) (lf 1974385) (lf 138552693194836)) (node (lf 2885984291) (lf 7449862223) (lf 14093884496544902398014) (lf 2885984291)) (node (lf 3557187619) (lf 999920078253801626) (lf 3506497) (lf 3557187619)) (node (lf 68723570860085) (lf 123710025113761) (lf 3441023) (lf 68723570860085))) (node (node (lf 14698143899) (lf 5704851525) (lf 958515) (lf 139654889193596)) (node (lf 10920940896786177097736) (lf 12396716465226540220488) (lf 3449251) (lf 10920940896786177097736)) (node (lf 103366241058964) (lf 68725718556701) (lf 3359067) (lf 103366241058964)) (node (lf 106115557138605) (lf 1958087) (lf 102266661453876) (lf 106115557138605)))) (node (node (node (lf 1679533) (lf 69823216705567) (lf 8389501005) (lf 105565599039546)) (node (lf 4228128799) (lf 8560262142083443753096) (lf 15571026104) (lf 4228128799)) (node (lf 8707709976289488486564) (lf 120960776315076) (lf 3424537) (lf 8707709976289488486564)) (node (lf 35737953542169) (lf 1826911) (lf 3457387) (lf 35737953542169))) (node (node (lf 46732801187861) (lf 140200551833775) (lf 69826572574799) (lf 139650862661696)) (node (lf 1318945) (lf 14832771277) (lf 114852565098911132447113276) (lf 1318945)) (node (lf 4362477615) (lf 14564270233) (lf 3424567) (lf 4362477615)) (node (lf 104466222637226) (lf 1144037465621381278) (lf 3187075) (lf 104466222637226))) (node (node (lf 84628054252200188107210760) (lf 869299194305118368) (lf 13577312605488242360368) (lf 1966192)) (node (lf 3557138469) (lf 16040730831) (lf 140203773386943) (lf 3557138469)) (node (lf 93089501971846011145191444) (lf 53332555817045) (lf 3342663) (lf 93089501971846011145191444)) (node (lf 68723839311901) (lf 1013431976714698912) (lf 98966247473176) (lf 68723839311901))) (node (node (lf 1946378261) (lf 14228717765) (lf 1007699) (lf 1946378261)) (node (lf 3959808043) (lf 132506252353743) (lf 3383707) (lf 3959808043)) (node (lf 93696104730989123407855638) (lf 139103322218715) (lf 3342687) (lf 93696104730989123407855638)) (node (lf 139101174472861) (lf 7584161865) (lf 1474612) (lf 139101174472861)))) (node (node (node (lf 1433759) (lf 106115691405487) (lf 68727060930605) (lf 119859250413626)) (node (lf 6375596059) (lf 6107521091) (lf 8389615675) (lf 6375596059)) (node (lf 7449468971) (lf 990910679573102740) (lf 3244315) (lf 7449468971)) (node (lf 12416639157) (lf 69825498701855) (lf 3441009) (lf 12416639157))) (node (node (lf 14295441557) (lf 9371810785588483047582) (lf 17114734831) (lf 123158724870216)) (node (lf 53330676293661) (lf 15906611405) (lf 16980476092) (lf 53330676293661)) (node (lf 7583834161) (lf 52233044189211) (lf 3440955) (lf 7583834161)) (node (lf 104466155389082) (lf 53332690051153) (lf 3416479) (lf 104466155389082))) (node (node (lf 119309428007061) (lf 4765294659) (lf 1085498367919587536) (lf 131956025983066)) (node (lf 1474725) (lf 14966972615) (lf 140203706269886) (lf 1474725)) (node (lf 93091568025196665124454420) (lf 68725718605909) (lf 3178833) (lf 93091568025196665124454420)) (node (lf 106115557187757) (lf 1603345246266916932) (lf 116558433779736) (lf 106115557187757))) (node (node (lf 6241361941) (lf 13893181639) (lf 1024117) (lf 6241361941)) (node (lf 3288703013) (lf 1080987069898670284) (lf 3260685) (lf 3288703013)) (node (lf 104465954168998) (lf 121510733455517) (lf 3473761) (lf 104465954168998)) (node (lf 9298023808194401697964) (lf 1974505) (lf 138550545711156) (lf 9298023808194401697964)))) (node (node (node (lf 1237141) (lf 106115691372703) (lf 138554573168844) (lf 139650460008506)) (node (lf 10805829783) (lf 5167996997) (lf 1007707) (lf 10805829783)) (node (lf 11879702695) (lf 48933972287513) (lf 3211569) (lf 11879702695)) (node (lf 12416622745) (lf 123710025195727) (lf 3539313) (lf 12416622745))) (node (node (lf 954862087519273109) (lf 11806208975238779568160) (lf 140203907735727) (lf 1736788)) (node (lf 864779649745649816) (lf 7449747535) (lf 69826975096895) (lf 864779649745649816)) (node (lf 105564995961004) (lf 104576584825608357357961242) (lf 3375425) (lf 105564995961004)) (node (lf 35738222026781) (lf 12986944728738332016672) (lf 3539325) (lf 35738222026781))) (node (node (lf 7969822190145161560200) (lf 46734412128323) (lf 1085498367650955440) (lf 138553498501216)) (node (lf 12215238823) (lf 62127843418185) (lf 3219847) (lf 12215238823)) (node (lf 101716973625493) (lf 53332555767837) (lf 3424597) (lf 101716973625493)) (node (lf 103916399665309) (lf 1603345246266621988) (lf 131951596797976) (lf 103916399665309))) (node (node (lf 14832345243) (lf 99135754527527676485877768) (lf 958517) (lf 14832345243)) (node (lf 12684992683) (lf 1744981) (lf 3260687) (lf 12684992683)) (node (lf 1515577) (lf 139103322218701) (lf 3375461) (lf 1515577)) (node (lf 1564735) (lf 1630370142700273738) (lf 109963377180726) (lf 1564735))))))
set_option maxRecDepth 524288 in
private def p1834601 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x42a7478b87f61222356c2030b461ab426347898a2a19aa2d1c1bb0b451e1e329864d0722192a3c2c14902d91e0e10081c104790b8617082dd01f51e0605580448eff080c10585fc8efb1dec38786088ef7120c10584c68ef30b8c001827e8eef125c248861e8eeb064c0c385d08ee316b42f247218626022418745c3892e1c822dbc1c7092e104c2d686cd095116b606986968b5700e42d4c16502c6042406a45a7864e16961fd848c8b4705142d0c18d01a605422c8c201030e08f22b6c0b90326090a29ec4930ee1000629e8000802b15b400a44f58b2213d2271c59109c513862d584e08a1716ac28545078b56141a280c5ad0a0115a62db85a28acf16dc2b445358b6e14d227fc5c309fd152e2e185668a73152c29c44758b5211d2280c5a508e913fe2d0847489ef169c23a40158a02005227ac4ff0029002627a800889c713dc004400189c60002270c4e100011b4e24c86d289d70fcc275473988261ce21eec47d07b91dce23b86708d1b124c346476b89061daa0e9c47b03a51dc623b87028e3f11ec38f470188fa1c0234bc47b0d2d19ce24e86728b6312443374503833a140a2cdc2a70535163e05c818f047d163600781fc8a4b170426244fb88b20b3c23044f38b36163a208c5ad0a49103e2db858c83a312440e98433002a13ec2d884f303a2104420780088edf029c0d844f989f200523b6c10101e5074e1b181d30955074625484a703a607441b080088233046c08c816c8ed708441cb84c68ed3101c254476786a619023b2c4590562117a2ccc5990b3615da28fc4910951137626e800089bf002426f851e8ec7076c25b47618b82112a3afc49506a6129a3aec44b095210862da8594883f107c00784208eb7124c348475987e21c4a3abc149041606a23aac673098a080c2fe47538c06120c3294751801a002c2114385868a0d0c086807d0d1200421c1c385070600421c0c37f070200423a7c00d001e07d23a6c0ad04691d2e15882f28e5f07ac39746f985f20c6c37c45a38b4611d23a4c43f0e8f08ac269474586360be438845af828a050c2fd44f98b5e13e23a1c14502a10f76182858507b91d06249873f8812129a39ec491094d114609b84508e7711e42098267094e1b2c182455f8b5a157a39cc47707de129c27383d88b0716b42c1450f8b5a143a2a9c5ad0aa51cde01c81628a63152c298473589321312399c0d302a91cc621b84d08e5f0784119472d8e521512395c1cb08f612aa394c59b0b311c9e10184c48e4b10141ec44fd89fa00522bdc6c5077915e62bd85788e47124c390c407094d152603585488e3f125c0e384aa8d63125c35845c18b82170c2c9471d8dce12aa38dc6e7098515ce2da857280af015c2bc470f89321c3a34dc69b00291c6605c83bc8e2f00b40aa471586360b8c1dd452f8b5a14ba275c47d01a60544352869480af1c1c275859c80a7015c02980248e2704dc225471184ce0c12387c42909851b4e20284290da60f62386c36f09711b7605c86dc8a930a6c1a544ed89da1522273c4e70b051c2e0cb81608e130b8c224470785c61142382c34d04b60c52381c40909511c06205826907ad19ee1fb848889bb16c426e40fb8cf6005207bc0fb01ee090a014c02902a513c627880088dff00b418346fd84ce0f5a26dc6a907ad136626d84d88df700b40a946f987ae161418246f78d4a0f620fcc2a704e107de0fc800b03ed1aae0f786aa8deb0adc008838108491bce319832b0c991bc615982708b170fc42c546ef8876117a33fc1ed083a106c277801103de12e20f6c4b5096e07b4277458b87e618e2277c37b0cfd0ce6277858b0b420ffc19c847485db10f4176845e8ddb088426a468f88761a3a375c49b0dc91ba60cf84888dcf1a8c2d946e589061b8e10384c68dc304dc07442bf857a0afa281c1d502c1139600a84e50a051b7e0e381a88dbb0b8c1df46d38da6130a36dc551050115762ae85b70ae51b660cb848c8daf01ac0db46d583d612e228ec5ad0a391b4e351857e8da31b3425546cf8d521a5235cc41b0d711b3627385248d97139c2af46c9842a05e2363c44109a11b1635185708d8704ac00e46c187ee121a35fc19709151af62918540857f0afc26146bb833a122a291c5b70a4515462a885818b6e160235cc41d002114462bd85108d6f0ff424345138b5e144a163c4c7058e131235ac01500ca13ec28ac5b10a291ace0cb81788d63070425546af870612d22dac5b70b691ab63518520832b06540bc452b89da14aa355c1ed0021158e27585628d530c242c2c5850b361582353c1550ac615ec29446a589d2149a351c5c30b81119e192848682b30664244414f829e119c0ac46a1834e14ce27785328aab13ac2aa469f864e121a34ec19d09111a6e27e854d8b56153234cc19702f51a5e0a281c702a11a5623e826707b91a4e196848a83cf079c008468985521a22348c40508011a3e21c801c8d1b102433783ff0b661a2e2e1858a8cdf11ec3374689855612d2343c22d04560072342c43d09a11a0e035834489d313a42c2468187560ea400e467f86f2004233ec1e503c6004233dc4fb0cf3002426fc4df09e5136626c80008cef000400484d90b5e13c233ac1d5036119ce241820b098919c6209866f839612a2336c2670c6d19ae27d801489cf139c2dc466980760c4a03dc07b0021) (q (ReplayFast.packedGroup 6 0x18fc0a282f90a0102361ae876680ef193400981a500861ddc04680770c950236046852b0b7e1c7c049c3530c95023628984f480ef0d4c1c8871f0dce131a027c5130b71004e32980130c9900c60a281c70e3e12a415182fb006201c403b81a902a6104429b403186d2138c2b54013822e010c07a81a50eee18fc0098183031a06440e840138c7e0ccc0e980130b661a8c35084c68027074c0a281c70e3e12a41a6836105f619fc26385c70b8a172c28784110a6a15e40a981a9004e0c4418c867900120c0c2ac85070026024c0468031080e013a33fc67f03a705140e381d2809f0efc027800305cd074e0e985b90b66104429987b68d430e541cb8145038e19fc2d985330d4606a40d386b5098919fe1ca8397028a071c38f84a906c20bec33c866b086a13142e385c5082214d418181a885f7051417d456f8b7a15e41de40f5822e0694021877701ea18fc1058203032215bc2e88329027115be10181ab0f4514660cc848a81eb03d4289c4110b59074609c81ab86521762032c065035503d62dc871f06c20d340e384a903a6171c29b80f50986083410781d081eb08341078145038e0e3c1ca866b0cf203d43df81aa89eb16e42e3871f06c2074c106820f019e19e4335839503a2130a181c0cf09c6146403241178ca6010c0d287770606045c3264301828a071c0ab82c70b8e171420885b50a6a1ee4067871f03520d9433f851309e1055e0a281c709ea13e428c81570e3e12a41b2836709e20bee06780f50d4214820abc1450b7216cc20885330cfe06a208bc35d0e3e045c18e85b9038e055c0c1818d0add055e208814502a60c04280411786ba1c7c2d986a3098e0e541cb84c5038e051429981a7022e06a42dc84110abe0ccc27a866b0a3201940178157060e031c17d47b1805e055a33fc7b900c9163e0ab830701960bea181c1a500861ddc326830303220d7438f85d90b72160c101820b01a6097c09c832f0c650c0e1ae871f0b7a15e42d986a30b7210442af8203041a082c1078145038e1d0c3dc80cf02a6032c01683030adf0c6409c430382320e54181411989f204643354043808617ba272c4290be90466278811909b9010e021864c873b13942b7839c8087010c32842fb85f61372024c52709d2097a021c7b10092010c24e86528087010c329450d8376163a285c62f0402183212fc3f30d29046617d825f060901060b781190a160102181c2bf0775010e021818d0c4a14340c8817f03da19fc1c780d3060615fc35184c503fe1f041c2467f8986171c2c1819103da034c181c403060502ee1fd81588087010c05d850d8cfe02ca05dc04301a6051405d838f098214343dd85370a861ef425c81b903521efe03083448f7b0dec3de81bb0d721efa286c1a5084e12dc25a81b906f61d0c0fa8523020a1504286804d0f7f08f409b864e8a1b0fdc22c40bb81a614343dd85c701751ef635c804c8f77160c2088743037206ec3de84b88a1b12dc0dc87430a421a8c05dc4a3098d02ce214864e809b10a4315404381660e3c1cb839501a61eec262867303fe083405d81ed0f7e14a428881ed070a12cc2778107049a09443e180af063a00b402684f50a1a010a3dfc1450e8605540dc802d09721efc3e1c1a1033217423ddc5c708221d0c0dc84b7080606ec25c85830f7a05143dd81548f8312cc3dfc24d020e13ba05dc4a3098902ce0a284c30b8e17342c1841109da033c05d820f0166034c3a18155037212e425b84030f7a1eee016830386060f62067c1c3019e1d0a05dc4c30b8e104405d81b901a61d0a05dc3330986171c2e285350f7610443dc81450b0612e425b834d0f7a034c0aa802d01760c0e1f8867f0b161e642ef40bb805a100c2e585790b8e160c1ed830304d202ec1de47bd88060dec35c862b01a60fc41ec47bb88221ee40a2820303761d0c0d480cb00ca145c27082fb0a01163e016858f0d7a054a059c1bb016608fa3dcc145038a00bc0a947b782a601bc0d447b580060a023d9c0d307b51ec602486510f5a18fa35ac1170d690e1625c838509691ea63d481a88f5b0dd425c84b5021a1eb404380110d121ebe01083488f5b0dd41888315064e1eae15a826c8f5314e42e647a78d4a05523d2c2670abe0c12353c02d0d4e1bfa3c7c2e306420eea37fc31d0dfd1b4e12b82748d5b0b8c21484488a0b04dc11e44df826e15b2251c2030c4910360458388881713b42e641398f46180a07dc1a1091d039e09b87068093069402484a28097083c10680fa80930bfc3c3878f0ca6192c2f7864d0d5a034c0a286250272171c2e585830a3a104429785010af20bf407386030416060c0b6816f0e86055406d81c50386138426c80090a0a0d44018804900960ef2073c62501a606643c6848b0912176419383ed0322039c31941398ef61c3c301864f0227066433d40e780061b4c1ec874301ce03a4205840d038a044c26f81388f47122c0cc819b0ba51e86194879f8336122a3c6c3290f191e6e2838008894718543cd84a30c951e6e3cd87958f2a18fa3cdc63f0c9617bc32682f9028a0d3c3cd879d89fe156a3cdc307060a00b413385d90c661e66197879787f6121a3c4c78900c51e5618c864d0636121c1fd86328f270fec3c8c19b09111e3e24e84a30cb5142e28584fc8f1b0684245454f8ef6146e2b485c4817702ec271851a8003) (ReplayFast.packedGroup 6 0x1d02183c479060d1dee24087b88eaf12743bd45a388fe168a147c49d0ead0a3614682cb051d1f260ed84b88f8f0e441a983ba8d5b0fd4356416f892e071c0b747bd83820cda3ddc47b038e12a23d8c72908a11d0e0c180d30f661a943a147a98436134a2bac47704ce0d7435440f781ee0f621eac35d0e7903a61f98003032602e409b82e3077e15d42bb851d0aa61ca407487b507aa1c1a2b9c5730e791e2623b84090a7a0f640dc80c902c11da621485250eb11bae1a983650dce1cf21b2c3910dd5098e23c836504c60c12370c3f50006064c3704735892e07042544733839a08f2393c06b03691c9620483d882a7072c0a946a988261aa41eb46fd865e0c9c01f46f78a7208fa2dbc47d07de16da379c06b06911af61718267089204e41eb46a989d216ec253469780be007c02e468580760c4233fc3f301a61bdc2d14677880a0ffa0efc1dd03be00422dbc4050df90d0615b808b00210bf617e84e0812b11dc2db407186820cf404a80710f110d7e25c84b503ca1ae2163c22509a90456221822309a5023e26282c7011e045433542df85be0d1205bc0b706be0ef20d9c08b00fe06ca2ebc1f1070517360f580850971169604280c08b2303540b344b1839612c2066c0d1019a19da1fec3fd0121084601682108b1f19fc34b456588a60f3a108c47f04ce1aa410840918656121a047c08f0122131a29fc23d095214e62da85408a53125c254425d84ba19da293c1e102cd0c1e17c8357060d113e09b82e3089d1436096823681c30384282c1cb047913de07981b4898310a439a4049805a1204024448f81a61ce212fc3fd091d0846069825e82df11ec2b584a88133120c108816f0132131a251c3910936131c19f81ff00c206c220ac1a10d2504ce1f8813282db081c0b6440b893a1c9a1b3c4910e5505561d286848093034c0248154866f04dc2c8409f81a60fc409b80f50a8608f202dc05f00b6027c06143238aba0ef2181c26701a60f72180c21b09a90b7e1698348818b031405f83c501421352051c0a301850b1601d8162857b07c40f980108543078c0f2838300220ad425a424b836203fc0db420f836206d4093876c841b11dc06980f483930fc421483d702af1d6409cc5810b2904ce23f84f70e4902d60e780b5048503d62c183d881cb0df425a84b9021a039400882b107960f4c12580a3017d039604180870d79038e27b83d68197065c0bb40978cf20b1404d866a80630c9428c402f8a4e004c181864f005e00c41968325073205140e3863f012e16e42088336812f071c0a280e30a420cda018c7bd093a032c01880e30a7e1484282809681c71c7c1ab8156812f00c438f836706ca071c1ab81450b4a0c0424e8097013206a429b852f02de04e2018c49d076600c4065c5b30d4610a42624031893a0724018402f8c9e0c0c0e38145076613042058319065a0c9419580cb0322175c2ea80e50f8e03d41fa85b90b7616cc2af84110e521a8c099850d01c6163c20a802e819705140e383190c7e0394065852b0b7e1f1a065c20d041e1ee434b80cf01961ec43e386cb0231039618c82c5057a1bcc2ec83f500061694294827e81c7071c208855f03221304106820f093a039415f80f5026613e42ab856509460be415082e507ea1d7428680e3038a19e2150c2a105be0c8c18244a3841e08341ce440b84161eec251430386060cb432785b7073306442ec43378b4a1762181c1c7093a193c18184c70b8a16d43b443038c9e102c10587bb0c49012e0828140805f00bc02541c987360e640e3849d028a1c7c0e4833706b20d6c0d486790a7219ac2e687328603071c24e814506020c0c3d4873282af071c24e81450a661a8c0d48733058e025c0ab40e58892039422647c7893a1c7c0e487b186ce0d9402546fb8a7216fa0c7c18f0df51af61be831707a60f3416682ad090e0a1417a452780261ec429381450c9e1f1c19683250c4a18fc2ec81bb031a141435e85a48f8f193c3de87c70a4615043128505840614123dec18d0f791f1e2d186248f8b04340fa45278a4e19423dfc36b0621149e0a2864f0f7e0cb4192832b0b16176431f80d3032200b40aa852709d21c923dfc7bf0b8e160c3e0c3f10e491efe0a28519093a1efc21486728f7f0e3c3df833987e210a42028725067215fa3dfc60506de07b425c83cb05621aaa3dec191030604e23ddc5190c051ede33986028817063420547b18026193c3d1858b0e1e171c2c1872581a61c923d1c32b0f2d1d9e192848a89ef13a427b4733893a083421884c48a53155429441c5828a07143d8440b893a080c282840b098d14160dd85048da70fdc2464417832601da0e9c32103a507260e4841709511ad60c980b904811a86153826c8267083c10684f90aae0d941b3804b0a1a105c09983f505ca113233fc6cd0e3d16960c886fa8ad71b340a9451386ba18fa286c133082e112a283c5730775045e0c7811689eb0cbc2d243698406131a140c28106850bee01387328547029c0124281814e0d220e9c00304fe1b4c14041d1854619e2014c145038a00a208bc1450a1903d6107820d0cd5004e00985ee80ef080c021c1c1017208fa009c65300ee06440c18013028a0694021877701ea195430385dd0f42190c1ab82f90e3e14042dc40f580ee06440c681830026010c0e881a50eee023438f85b90c96))) (q (ReplayFast.packedGroup 6 0xdcc2cd46db801e1f020a0c6db02811c3e32182e30c6117b6142883908fe11f42f6460d841a16e22fdc6250eb2193a159c7ff0566198a1f0c7b90bdd0f4616c8444856718ec32382b30cbd0d1e319831f0bb10c2e417853c85ef1014159c4290d79077e0ef81ae83f7131c38781fa84df10143274141846a0502111c70f08521d820fdc3d10c1105e603483a3068d05060a08817096905061f0822304de1d0c1fd83f70d4209b4006800f05660c2c0fd8815065212140bc824d049e050400b80c082f31d7412d83ed02f218343a98013104a187417b85e70c1e17ec0e58207013d05e6350822302f2008c3ec4839802620942f3860f0852055a185c3fb0d4209b41598815061612142d448378eba1fca40ac7af06211d0e1378815064a1efc1fd8742906b03740bb47438d421eba306c61f0cce19942fc87430c1920ce23d801290630cb435d43e184460f84269474388261d0a417c4e707ad20b60cb85a8901b18cc406863e9057144c328436986d21ac2205c6b10dce102a414c4ab0ef2179c395860e90431de441085e69047129c203861b0d6218aa3bec77d1045209e0138166904b186c01785f48a17142c30f48238e1e186a410c1cb0c1d144e289864c903f186c38f85f4903b104c3dc47cf87461f3a3e6c60f040e17ea2d7c5af0f99206e105860090331a8413682b30685205e1ba86f0902b0dac37842c9859217ca087c1270242043a27bc22709ed204e056801c8feb125c3bc87f50e3d0a1630f8649050a17e2408c3710021200e39185f49003022404581668feb1bec0d34779838e07042f44169811e05a2111c2230db70acc1fd826c84e70fec139459b83be059a272c01d05a61bca22ec45d0c8e12042fb445d88f611e42f643db89ca17e2153c4070c9d0a1e3bc863a850b12040094239803608ca111c223046b01ac3f54223896a09bc4008223046a0fdc1438239050a166c4008287100608e2143c031054e0e3c0ff825b07da1174143830b03320ca43ff88070db6194c26385c70b060f6c06481650fea1fde009875d88ee1d723fac0d30bcd1b6e23186330ca2193c32685d9000610241eb82e30db515462a887b48ebb11fc2fb4235844609bc4008235050a200c2cdc32508bb0c4401087ea850b006c2cd8342844709bc3f580a5054e0e3c1d484cf07420a1400e802103fe0484117822308ba018412d83ed06220c641438329090a16a440387f70fea16bc3ae861d0c5a18ec23f84050cfd1d76204875d0c1e203e0e5809e8fef17d42f585f30bd203a42e7475d88121d72142c285055a0bca153c26f0fd600841a182a70fed203618d864c9017192431e86670cca15d433048098932128430f48078926128430e4805802e200e00d83ae900302b405283448fff10243ff46db86421b6a392c4770e491fde3fb826c8fff101433147fd8926126433347fb88ee11f432347f989da1f8a3fbc28706211b7e0a286de8feb186c331860908121d0e0e387428fe7004c30a426f87f609ba3f8c64d0c7e0c742ec47ef880a038a0fdc00d001e07ea3f6c1f1083a12da26dc47d09b51fae16f859b069114ee182821385f2192a00ac0150a76084a145c12b01bd07e60fc828a8e2311ac23187108edf118c06983d882af0e2c202815681ff029c0db876f01fe03ca3bcc5e10cc61de432f475d838e1ee437d81a88b630d3c37f454d887e134a282c231003908fe1d284d080131534004421f842a06c210ec21f043a00720f4c45f08ae041c09f41e7826e1d720e8c2cb04f1040615b81d104a202140088101035d074615b8107002201fc0d840f9844a134a047c1e903cd01d60e584910a8616e42e38505047e16c439580f9011e01d40e847e9833600123f3c4a1093e185a35bc3270d6d175e25b85d709691f9638384210e691f8e09b86b487f312e425a841b0579076622184d283af07640eb801081b7061c0a580db02d90dde1fc843904ee0faa162c37706e60042041c0830589168623684630b411f8615e84b70216059a1e8c665040e18aa1e6c47b005d0bd61e683d1055e0bd23efc10d021605a23eec5390e690a261fd828b05120cbc00243d588f20f523edc42108911dbe056876e8d331a640cb801f803e16a23ecc3730691196e3ec8667092a196a3ecc49109361962151c0ab05451f5e22184d68fab0d5c39e423d846208bc00e4135839a04d411e47d3844a088c00e457388be116416d84030ae60eea3e8c4910e7a120c38d475b89221cf437386e48ad30fbc35444dd88161b9c39a444b85ae0eba16ec5690b8a1332088c4930e361d02063c35d0e8216ec279875b0e5216e42c1840909261aa41ec84490896098406382dd0222137433547cf873e00721b4c6e706d11f362f381490bc91f2e154829a8f83002c1c642f78826186a164c5e90bca173c2f3818983120804021408d811a190c1ab8654854b0b2415282f686470c7405c83230dfd07f604381fc8d4f034c35347bb811a129a35ec47d0d79027e23f809e8093064402441c9880a0722017c4bb005d0e2e23f87c0870f0e1c006838a8d7b0fbc35e409f831a027a3a1c47f0e851aa623b86a88aeb0fbc2ba402f829a00ba353c4810d4d1df624e877c81eb11fc07a41178902045a3aac49d0ea91c5e240871686d312741b4416d890605b2258c47b09611bfe24086fe8f73125c3dd474188ee) (q (ReplayFast.packedGroup 6 0x21c1bd83f7009a0ebc40282cd05b201ac27280f30db604fc27b834108b5024605f808707ee01341cf80910f9e09e421d80dd07d502fe04383f7009a02fc0948489090e06841d788050662037c1bb4129835a02fe04383f7009a02fc0eb87ce817f013404383f707860e7c0c0801d0dae04743774087817e021c10a8199106a01ac079408782520fec04380bf009a20142728109069a140c15981ed03b61db43934129810e01341d7880505ae0b6405ec0df07d5021e05f804d073e05dc09683fb000e02f4022806b021200740128503010d02fe09480bf07c61a6420c8652817f02fc0d6c06b009a2014093c23701e502fe09483e3009a0e7c05f806b003a049c035801d0d320bac113800d0dae092c0d640bf809a0e7c09483fb00d60074093804d0ea60e3c0dc82eb0ffa1fec3ff80bf03c50bae1b7867d0d121bca094c04d025a112c094409f880a027a094c04d0252006c16c83eb00d603cc22e8236825b01341cf809104f204a609486c3025a0faa094c129003a0fac09286d682530f4409486d685ab005c07941d7887604ec3778765078e075a139c4910e3a130a123c4130e790446059811083f719941f7863c836f0ad413940bf817e12a2079c7ed036d02fe2dc85b30b061a8c0fd86490cca16dc31e404d81e602fc02683f705aa111421c82470f810b5622283f7003610e417781e8809b03cc0268445017e006403587c10d06042410a83710de2140c1758007017a00fc42b404d888a03cc05f8019003601ac3e0834b03fe08dc14882d505a215241f683e30d320f1402683db81a60f6a2a4c3eb08bb05c4244404d8ca21c5c1ed87ff009a1994407862e809b1c5c1ed87ff0ffa013433785b90b061c921c6c5df042218e2175c2eb04ed0aa6059865283c7199c305862d040e1a32006c00d0b1903ce222801b00d61a0c1a582a903c61b6c1c680f301161c9a0f1c44500d60d2c34182a9003619f4393876d03c51066327842910c90ace3ff87fd08ba19c41598419094d1116341806b107a1522096c12d088909de13b82888ec3192431e85f90422178a20cc6330832099c31f471790ca193a386c5970e251a4e0cf8692830314340c082368d1b199c33187690c59146e0a1851a810f021c09341ad8ec20a6c0d643cb81fa06d2123c2ef073e117c09e82470ec20f3a0d6c1ad06910f0e1e18486878b18942f7868d0ca10606090845e82ef146410a8199078a094c0bb811f003905e60a181810ad502fe1b7870d03c61f240f2867d05621a241e783cb02f20cb405f44818902207a0c2c1850e2d049e09381b48247118422b8123027d21ce3fd84090a3d063e30c86430c5217742f981bb031d21c632e85b70c6d1f2e1a587cb068921862fb862d02ae198a3cec4050be9021e043803e844717f411186088ad715ac25546ff8f3a1bfa10dc21b020304043e4480b890e068419847f5889a0072322c6230c8a1da4324410981fa03540848726844704dc11147ed849603ca226c3ab045a1352121c1cb048615042a285b50e5212c41db844c83c712d40f184b686f70d7c1bc837b0cfa1ae425b449d892e1274333454f893a05242a747e1845e15323a5c45f0e9611622b7c56f094d097e0d0832f04bd03de23b80f68ed310143b44763829a1f82074c32101d103fe05680fe820304043b143818fda0e041fc44198b1620ba063c479018d03de20c80f683f712ec0fd476989321da20f3c49703cd1f860a287f48ce31ff440540e5864a0392259c4930ce103fe00b80fe820312cc080467f801e1f822e1c47f0cfd120623b85c2831f12040c74211863e08423eac4790fa905be0a2816e838b12040e244e589ca1a0a36fc4970dbd16c617c85b090bf0dd4187483f85ae09e21a0c10d06810aae155842283eb0dbc41f870d096a043442f886103e91af620286bc90df0cbc243477f88c213ec17946b18efe194a03bc6b10a7201da436c32d10d9058e01a816290db067c246486b8472135a434c1970911219e15b82af08c121962f781570c49218e3ac85e890c301f41a2485f8e1a0dbc35586890685045e1018116907f0dbc38684b5057a0aac41f485d8216058242dc7ed09de0fe20c1c1830322174205ec32d017a068434b4859884e1342071c26701c51b9e1b58325061d0f5637383d490af0114012485584ce18f2081c103020a059a429c7350c492146163801c909f1f6c253484d833e16aa290c5210b451e7e196879e8d9f099c0b18161004e0324367484b8812137240dc81b0c2521263458592908f186c389860e908b0b5414d4239803208e2087c10f0465210e26a8841825a141202ec0a10152017241fc2b7068520f6154834a834f125c0d3483b868a008418a4825894220923bcc149035114a63bc85289057194441586250d621852021c64d0ca21854021862490730dd425c84b5057a0ad415587af06291f7e3ef82c4824f049c0d84825828a13fa10bc7eb0629075e0eb821704a11e2630a81450bdd1cce30c81450be50b9e2ab82e6839f12441ca83970cd619e41b181cf09550db61b682b8826304c439940fd81fa035204ec5810b6a1e2203cc09d00f202fa40bc0d30e49205601c83149023186c339860883cf07040f341a7838e05140d341e383c613ba3ecc34d05220d0a3e0c06b0d06092c0d8834b058a1d8404582a907191d861b688108e87) (ReplayFast.packedGroup 6 0xe541cb852f008102a61fb86e900f20fdc1988486814b194c01b82c680f30fdc434869d090e0cac0548079023e10dc244815f02b603f4064832506320354007810302162114230838107860f241a182c7014a036431f82130c2218741f9826707ba0d5c30b40a5836a06bc052850c823f0fac06f80d5023e042c22c40a984f2074400d826080f30fdc243832506560c64434886d0d3a0e043fd8233017e0b1c17887530ffa04942138439087601e4079812703fe02a401280270c7e192c175855b0d4613143294079804201e40b381dd0682159405383b0824b0fac06f811f025604943b281de85e30fdc21b8749017908ce1fb886907021a74178843709a2134c1f583a7025608ca178c3f70d3a036430a82138c4a070432840d987ee121c19287fb0656036430886130c3a0dc420483f304ce20ba06cc3f7090e0cac19288690ea61a741848653091205fc18580610ff6036410983eb01be006c08f86ef07861f2c16342138ff6109c21c843b0426188c42586468427084c00e83a30f9503661ba88090ea6052423a85010a62171c17880d907d6109c0fb430b86120dd43a9837301b20fac213865310121d4c18585c503ed0c2e2da8535051e0dc2184c7fb0c0217fc305830907e6099c18543758a161ac43e643738ffa0bc429685b50a6a1de41b8c53d0c390c26204860a85e31e1430a42ef88121962175c3070612099c31d42c7842618fa152c26709b507760b3859b03ba0bc409142a18c66099c29d4261887207a211bc5790463176432687190c4907f60e084ac8363092c0fe81b081230df404841f98c0e0e4430241f78eaa1f3426240f581a60fc420980f483c7023432c865f069e191a0e1c0270b51060623e86ce82db192440d864482730eb401b83ae81070adc1c4405f896a0ac41e9403d807a067c194808300bd038625b84b506fe0af203ac1cb08f6081c1b380750b7e104429784ed02a203840b6409f90aa192201bc1e30386027c01b80bf0742060409c84d1084e07d439887fb0ffe121c195858b0c4a079c32741c3813e0e84398864f006e027c05f83a103ea1cc42688427030204e41f687fb0ffe079c3124139806e02fc04f83a10e62134421386130c36101c09c8487065605bc308858107de165442341398c360fb41fd8847027205ba0c0c09f074200dc05f81f50ca1035e11484d4813f027c26a81c30462060401b84d10d8e02fc06b82c68387027c36380d7003906f620287590e5a1f8a034c0690f95019626c84e109e2145c07681c300c906ee336864281af027c06b416f8b6e1842066c2a503f102de0de8678813f0ea41d5801d022a0ea404f843f0a9a0fdc09581210d820fac3a582830ddd027e32783f10c9e00dc05f809f016e033440640b7806e02fc0b7809f071e06ec094864d0c4a17640ec840508fa07fc3f185430a8e160c2bc80b6837719343128633036f10142db8137031304e4383409f8c2a0dc43128189040217bc0dd809e831301742f2416f806e18fa066c1290fe102de38083d907ae02dc13080cc82a70e2c2f940c38972030c25a414190e2190a033c06700390166003805881871d443e24091854212e2033c0670f9500de01b8081864e1e5a02ec5a30d4a0e2a01bc2eb03c6020402e8037103200dc0b7808105d6078c1d483ab003a110c0484081806e1a84379837304d900de17581e3010200dc02ec3f7086e024201bc05d062600dc02e831301020bac0f180c3028200843e540c380ba0c3c1a6885f01021b9c17581e3071e193c3ff858b0185017604086e700ba0bac0f18329090a08dc3d687ff0c9e0244213844302a60d3400e83ab1075024626884d3075608cc095809082a7054c328405d80ba19ec244816f8f5a06da0a9c7410b7616fc39484ed02a618a40b7862082a719340a9816f85c60fbc22441538bfe17540c4861080bb19ec02e883b010219ec02e81530b16078c1ba88070ffe193c31284d509a20294213834b05221c4c424867682a7078c175810f02831104435410f803a035e22184d0818704b431287410c9a16ec2df872909da04dc38385ff0f7a184202ec05d01021d9c2d583a907560e3c17581e301ae00743d681d903ee1ffc20f810f0ca20b1418a80270186183c2fe85d302de17a2061c64f0ffe1d743ba812d02a614a425985e68103020406e8680812320fc1f5405d8ece078c194805d0e42001c05186968103024411b87f480bb1d9c17581e306520504369885f061e0c4c3ff80070eba0d34013808100ba135c213886105de030c31542ef85de18842f48493091d0bbe2c5870d0b060bbc2ca85b50962200a040c0810d2d0bae17583ab075200741b8c22f03b10bbe1c5886285d708dc42184d085ab0f8c0bd4179804603ca061c6090bea124c0e581788103030c040808506210b261f886a882830ca4342803b033e1f7c194819f0cd2050424641538b5e16e42df841109da054c164416f831605ba163c233099e02943e542b38f5605020f1c1e3046f0ea436341e3822a060400e41d788f615aa0dbc41f028106b6171838b027211220c0c3ab058d05de0db8140817f013422680be825b18b431d865f01d21782094c19f09e902fe02680bf0752007406ec4430e8d02fe02680910d8e0072048c22b0fad021e3638686809b01340438069015a0b52043c08707ee02fc0ac8091017e)))) (q (q (ReplayFast.packedGroup 6 0x174410885fe80fb06bc2f7400f8b621762005c00f0d72002c1af83f9097207bc243811d00fa0ff4197807f0c7e17bc30a864d0bb2045c312407f80160fe4244800f0d7212e40f7848700fa0cbc0d1841d0ca61f8409f808a80fb04742438489001e1ae400584b903de0fe41af840300fa01fc196819b010a17e430f862f0b8618f2042c15f010a10dc044407f83460294198876102aa01fc3f0850480fb122400584b907f2003c08e8499097603f435c807d03de0d7c20d84030242066c2d78753020a038c27f85eb0c2214843104105820a0b1a071c4bb0ea603f431f83f301c50486244800b097206e41fc800f023a1ae40f7835f080604840bf8633058e1e240914121823a121c09083308247048c2f784eb0b86184a091c5d30bd208443114121801e1ae400584b900fa0d7c20d81f5073e0a6c1a4411d890e003c35c800b097207bc1fc835f08060c9c2f786150c4a170c319410586920d14169829a820311fc2f7407f8a9a014e10984d48017003c20e800b08aa014c2698489048a048409f4053801e107437a84ef07060b1c00586b900fe0d3433d86c1008205fc080813f024204740d980530f12019a080c2c7033209140d08753020216bc3f380fd0bde18fc32686ff0bb1022626980ad09a1021600e8139087e1342005c00f083a1ae403f848900161e44243808907061bd420d8331010a0a0c1f3845e81d7187c0a285f881171f8421b873105da007405684d2810b02141f581750049021622982710511019e326863f0bde1a9c2ec400b80161224243800f0d72021403f841d070613bc37a834100ce068c0458250809317943e185ff00921802045c3310116117c141828b07d5022e16381ff084e10dc34787870ea608642d787e70ca603f416e4067890e014c244400b801e0d0400586b880b30164198400f896a12dc0458487001e004415e810508c2116427d83c90efe0c9c37e82370d1e10ec1518066801f12240078867055e092409140b7880a0fc4389876908c612642ca840f0cee072414f846d0b261a8c0ad82c10d2214d42da839b066a0cec3a080eb01de06a405b866a81d710141f887130b2e160c3b4846307b2032424c8595081e1a4407581570ca218540f08527004206d20abc1570bdd07e611884d280af015c09340838972020c25b41f383e607e2062c213018908e60ce878a846f12d420684b684270e94109423387ea113a118c2d90271084e1d3801c806700cc02841cf8a361b92070c4d109a61d2440940c581c20cb437684d109aa21041678751018a0f3c1a0837f039d083e23782f90caa195c32c85750c6907e63a884b683bf16641dd412785c6049a0eec3910fa106160a1818483a31f543658306805711e417c831f060e0c14131802b04b9073e42e8422837f0cb436041af8bb218cc108863e80e3052c270829700e105f61be84b88237130c08d84c682cf0b8c1a9884e82bf08e426982d909a905760f084b709720adc0058011041e008433f400b801602242c8415b899611a4264412f8aba1c52095c47708261d7a093c0b906420f02092c22102f9011e32f81e3008d036e3a580db03d1047e3a880828217067400f8194808319ec0cb80408213099c1f9831d05c615442db41038fba1e0a021c73d09ce1eca000c001071e1cc402140db85e6003c09f40438086194a000c3f70d3a01e4000867b033e1d04243831900ef08dc2de40438cf6065c25d80410d6e19ec0cb84bb00821244000807907ee1a74021807701b618a430387410b661a8c3c386e481b70fdc34e80010cf6065c25d8041008601dc0cf807901b6174c2ed81030ba1036e24880db0bfa07e42ff840901720c842b740db8976129406d862705de1e1c3ad40db897612941c8810906ca188419080da821317142da874082071024375407780ee00e40848742808719ec0cb819f02fe01e41fb869d008600043a040438b7e13b42ec84bb06ea129402140b7837e02da06dc6530c4a180c328823109221b143724001800203560cb867a8153065c402874d0127007c3594077902a1a843794001869a01e41fc80010ca2193401b809280031b041fb869d00f20d3403b83f901520354328864d0ea6194c31283290eea180c1b083270632081c0d5863308ee0fcc0018103076e0e5400085430b7204c435a812f039d0006001852f0aa6036c13f87b503a6095c00041038172124426385c70a1e209c02840d580ee0c9c1a680d5001e09b440a40a980ee0c9c03c83f70d3a12240ae810b0f5602a400781030efd042e03b834d0629036632680930ca102a609182ad04d901de03c8041069a00dc1fc81e2808f1784316860b0c8e199c32c80b9063a0e442bd83648083011c02080bf00ee196c03c81e307ee1a743fd82c70f0e189431f85d90ca6180c09486e5101a18cc3d285c6808f010405f80770cb601e40f183f70d3a1e1c06c8625008e1fc43a980b9077a15c435186530dc6180a03bc35f03c212dc35c880100fe0f2a020c07907ee1a74020807710b6185405480fd88fa18fa054c7870ea6194c2a7860280ef0fdc34e8079015204a406c80770bb1036603c864c80ef1fec32885130ca6189430a877500ed01061ba875308ca029430182c70c2a216c328864d0082062c31f835d00ee1892020c6030c7e194430a80a508e611941ae86251056102c1b481870b72) (q (ReplayFast.packedGroup 6 0xec124835302be17c201ec62706a618b2019c0330c5a188424785e880671d7409b8033007718ec0af85f6806709240bd8722800f1ffc1fd800707da0554215842d007a197c31b86290066177401d81e303760b22019c13708ee19540a683ed0326000c073835706b60d6404b853d039a138c33c85090cd602c406585430a8a00cc3d840cb8162064c0f682410c0e07fc1f180ca8067160c28783d704fa00ca04bc003032611dc2dc85bb0b06143c394872507ae025c22840e78006064c09b82c90e82099413385b90b7616fc2c1850f0e5213b43928451016a025e068827d09c619e4284866b016200ca01ec7ff000e055401e86590c7618b403d82e303c2191c2cb859d0b3e00ec28e85530af213b409685e10dc2047c3f183b501a20d541a88097050d00f60a68007007a02341a9836306c20d7401d86270c6a176c17181e1032602e400183210b2e167c2c1850f09da03dc3cd8032807b001c01e86270c4201ec09582e30c4616e42de803b0aa615e42e9878f03a602161c9869a807b04dc01e80850326015c31a812b0b7216ec2df85830e5213b439284510fc615b405a80c901a206e4170870b040a039a042c5db0baa04ac171842103c100f609b8007033e00ec07e81c90b7216ec2c1855f0e521144383870f0c6a021439280c9101a0bac01381648077067c194803d0075040e01c882c81bb101c35640c5893210a433b405f804206c2029c22b00be031421b84430882014c109801d0032048a02fc0c500be1afc301805f018a1aec31280dd018a017c34986bf045601e430a81030c66176432880e501fa18fc18f825c8207031406e805f091605fc03c861508ee1024081864e845703143cb41d988ee104c39a40dd89a61344115821280bf17bc06e8615018a1b04327823f0112017400e81150c49015633e831700aa017a062c26104a2076403c8053045e065c0624261864a037430a81d904a218fc03c80fd06560c6412ec0370c66180c32782670b6e161c2c4856309da14ec1a684b90daa06e419b862483b30764005825184a219420ecc4bb064a029419583190c9e0974319863f0bde00b420281d884bb0cb42ec41838306173c0c585e480570d5c01541d987de0a92029c1d900a5094606e8615064a18fc01b864b065618cc0aa80fd06320d5c20482670a7615842af84e90b7216dc257864f038e01e42f740dd810e0374109402f8eba193c30a86510bde104c01787b90b72160c1f8876e849318840e785ea848b1bdc255423780d60092111c3290d8108660d1867a81c3021c16680e084170b5c168834283fb00dc02080bf106d07ee01b866683eb10dc3d441f18736082426341ef864a1b020f6c205016209020f0c3f508a103ee19480fa83bb0ca424641cf8c1a19ba0d3c7b90df6069a038c47100e101962508064819b11ec066407b88fa01ea05bc429016d063e399818e839303f43dd41b5892e07f20d9c47d0e8906be329864b0bb2074401685ee81cf039c2ff417b88421c1a081c137020505be30182070c49054624e87770c3904361a981dc8213126c0e740cd8da2054204fc46903961cac36685a080f70d3c13383f30df1016e162830f06221fac135807a807700ec02d406788ee1942026c68f07d500163d6810d00ce05ec04f836f001600dc026800507f60424054c3e30d31001604f80050f5a0434033817b06de002c01b804d02de20b436c80a90d32008419883e9019a0d2a0b7c7ad001600dc026817b02dd05b600d80bc821300dc3a9816d01d60422033c17b021a0dbc04f803700161eb4026834d024217b4235846d00cd05ee04f810d06f20dbc27787ad006e01340f686ab020e058c0cc819d01fa05ea0b1c255049a02842d2409f83660434277809f03e2058a04fc10d06de06bc1a6800b0f5a00dc02681550c7e203404f80eb8c66193417b864e813f192433280a50c7a03ac2db809f0b0a1c420d9c10d06de06bc01b87ad009a002c0d0819b033e0dd43a980fd002606cc142409f8cca03f40fd809e8367186430d860f0c2210a426085c10465027e04f87ee835f1eb401b804d01fa04a427a819b02f71d4c3f9416f86ea1d4c32786250ed2194a084c64902121992086c4b5097204341c2800b006e0aac2118281056a0ac40d7800b0f5a00dc0bd804d018612d425c810d05561ebc1a48061105a0e141c7840303721d4c327865302da162c3be82230b8e17142c18535051e05ba084c6610bc6042431e417b80161eb401b804d03da100c25c86d5070a06e43558689056a0ac41a4828100c2008c0bd41a988d6120c03f417b83520e3c0d787530ca605ec30a41a983320b540ac417b82aa05ec0ac81a8835f09dc3d183ae8353162c0d4417b82aa0fb41f181a9033205ea0d4c0fd0c06082c14785370a6a160c2e284cd07b60f620c4c00b0c9d05d601b865282ab055401b84990ca5059e3d680be810f021c26a415f87ea04dc20281890715055624f864a80870fd4133804280eb050c0c6848300e903d63b980f50b71010e2098042827f17a42fa80b70be1048e05082f4824304842e9818d0b9d04860c881930bd1047e331862d0bc2197c093863a823b12540b3408b8186047c04541178c9e1764074864c81cb002c19280e50915041617f807c81c70d3c326408b896e1d3c11b40858c6a0be4318400b87ee002a03fc5e50c02) (ReplayFast.packedGroup 6 0x2fc00086150bde071c0a28873081207f42dc85bb0b6612fc25e863f01a6160c20884f30a6619340d383ff038a0f7c1cb80f1053e096403240ad8ca6000c1c781068127000c049819d0cf602b40398652815b193c20380070126000c01b86bb0d3a192c19383ed08ee193408e86328127000c1c780930f0e135426882250882033a049c0370ca617bc23d8155071e024c30a80730d6e18cc1f9881709d216ec39f834d0d0502763a98199042a1b2441a81788127194c2f7847b0006028400985950ea619340cc85a70cf618cc06e864e80e7193c20984bb0f0e11dc001838f00e6185405f80890bde0e2c2bf84e90d1616ec06287d90e7902260ce85aa80e7193c25d83f1000e000c25281a500e61fdc0ce809d0b8a1edc26081ff012501ce32784bb07e2001c2098003094a1d4c3268199005e0e5c04e80c70b2a18fc35685a70c6500f641985ee80070e3c001803d0e621e1a01ec003007a17bc033c477000100f6039800300ce053401e84890446068a039c49300ce18944348073090e0c9c2f7863308120fcc0e7407380ce21a4249838f01fa00f43c3864b011a035c41485b90abe10443c8818f0bde003c31f403d81fa124c31284a5006e02fc32986151042080c009846d0c7e19342f78513015a0e5c1ca80a1031a022412287630b7215040988073077203bc078855f0231000e01e864f0ca6001c0018615054e019c312847709ba1d4c4348864807b00dc0018615094a0e3c26a86c7047a00f43274003854e019c312810f006e194c05f8487064e18cc244817f0c9e10a432681ab0172000c30188690bde04dc1214003890e06ac21484910906081c26280030b95043e1c780870f0d019e326811707ee193c209864f07da1894252810f0c2a0fec3198067026e1f92087c7870c9e194c059810f10c9045e1fb86250c9a045c30a80370c960d4c1f6838f0c9e0fec31982e310b2101c3ed81b4822f0e3c043410f87f602fc15980390b561214189410789aa134421e87d282030b7c09c4083896e1d4404140ff83321b24011821e81f711dc20981370a7d03e618d830281ef0fd420281ac8037006c00b813881b7101c07c403d8c06189432880d90079032e26880db059a07a2019c10101fa03ec07f83250196019c2eb80330daa041c1c140cb81ee03fc1fb83fb00ce032c07e40ff81f60ca407e40fb891603dc1fb83fb01fa06740cf8067019720e42eb840301fa03942ec864f0c66032c326864b0c4a03a419a805681ef019c08080fd0d3e03da02bc13700ad03e617181df0e1103de07e803901ee19fc1c140f781fa0c543d584b481cf176431286dd0c65038e326864f0e1218ca067c139021d032e033800b0c9e0fd407e80c3810218ca060c62107ea18aa034c63707ea197200cc01901fe01a203ac5ef0c4a194403a8602817b038c31f40b180a2193a056c35d0e3d02862da881d0a46028424483f70c9d02860bf85ac808f011c1fd8868808f1d4c05087a30f0e078c11c86530252044402340a18472194c1fd88690c9e02cc32986510ea6022c05f861503ee17142da81d90c49025e0f9808281230874085408b8cb602fc0a840898c2a05440e381d6810b001c432407b8bde180c03a8624806706740f5824d04aa02842e680c0800f02cc019800680a318cc328873b0c7d001e21380070552014426884d3015a04e400d82d7017901461548007084e1344269822f015a122400e817105ae0faa001c19300060fd405c832105c614442aa857900a21ed409380270e0901560cd81dc8013001c004880b0911002600380fb0c66193c059800702aa01542f185dd006e05640048405010a178202ac633000e015402ec69d0bdd015600381590166193402a86530013162c327842709a20454269838f01f210ac004405581a6193c059815500aa19441a9873880ab01540fd865880ab064421380950c2a1ea4329403d880e1ef429c81b480530c94245837d012205f402a80e4800f193c214864f07da001c329842709a60224268838f00520fec029813900360aec004c053000a18cc325864d0c06101403d863f007a176408b818b0c4a086c30a80090bde1b542eb872f033a0e0c083816280130c84171847f0716161c2c485550a561ed40e980cf001100f6029864d109a1e342f7815f0c4900a62138653000e134c029800507da0884114861500521e4c327819b0f422034052803d00ba18cc31f840500f5017631a8627036e190201ec6290c8606ec202805d09b6070c2f94029800e109c1fd84d304521854110805307da00a408180c3069a00f431c862100ba17aa01ec26f007a18ac2e185f4807b189402e85cf026e015c02e85f28053014c00283310d7e022a003c007016605d2003c0070ca1002601482650011001e1fd8633000e0aa402987ff07f6055401e864f010a177423b878d0342078c32181bb0282083c2c38563060a0c642454085810a0d4c03d873901a618fc3c681ab0d76173a042c0530caa176c2ba878d0c8100f6213864f085610b432587a90c2a021423b803c810b014c18c83210d76025c2f9403d87da00f4042409783220252042c0530c9900f600182e306a61c8c2dc85bd0aa615e413f87b50f1e095c042827480770c9435d40078c9e001c214803380a6194a003c7ff07f60fb40aa864f000e00cc32f862901ea17ca019c033007a))) (q (q (ReplayFast.packedGroup 6 0x4c199801f00850146009801f0b15010e1ab847900860a9c3ea40438b72157c150404185fe02fc30a800f001a1a740bb83ed033a004c00f80530ca611e42528409083e01042c18725019205840dc808f0a3e16cc351804301220a64174836c808719cc40885b70bfd010617f80bf0c2a003c006869d07da007c4188347094a014c045865308f216e42e387030ce606e4301819d021607fc262846b010900ae1ab82f90026007c25282ff001a014c04580410c4218ac015873a8083007c009800d00a6194c2c584a505fe022c1d980410baa18e4209813703261d6422880b5086210bc021826905ca155c2ac84f90cf2082409a404386ae1aa2020c35705f2004c23c826700820c1418f85de8083099c1ab84a505fe0034029808b0ad100ae2e9831f0c41004e00780790019003e007864b05f2004c020400f8056003c00f847905fe02fc1fb867b0c2a05640bf84090a5216e42c184110b5a17ac13383f307ad00ae00680530ca60bfc252802b017e00ba015c01f0b16004c00784a505fe0034029808b0ca6192c015863900ca104c12481d106321462015c64b06ae004c00680530ca611e4015831f0b9e010c327402b8c960d5c17c8013003e129417f800d00a6022c015873b071900ae1ab82f90e7617d2009c00f0f3e0032007c00d001e1054015800d003e0bfc0298653035217bc1e68615017e004a020c01f020900ae020864b003e0bfc00680530ca606a4252808b00a216e423c82f90abe160c17f850100fe050c0a585eb0b9e0fcc34a80d10055014600680410c960d5c25282ff00a6022c23c873e80830bfc00680530ca6129404583b3066602fc33d86150b5e05fc02885b90b660104208852f0d4610cc21a87710eae02641ce405188120f82020c5b90b66104435186730ee1003e0078219001a06fc007c2ff001a014c3298041017e003c3254041801a1294029802f0ca5007e3d1800c80270034029864b06ae194c23c864f002616e412340138822176430180d3030900462f780f50c49003e1ab807a801b0034204801300220bfc01b864b092a19340e485b90abe003a009c01105fe004c34e86bb07f60cc2009c01105fe1fc4000800d006e192c24a864d06ba11e4009400f801e17ba009c0770e7d00463cc800d00220fdc33d81a100350046326864f0f32003401b864b092a0be41ae82ff094a1e54028400d803e0fdc008864d06ba004c006811308d6000431285ef06461e442ec40118026035400f400d803e004c089801f00260354326835d0ca611e431280110c960e441b48615094a0bfc045800d0bdd004600f847905fe02fc02087f2801b0e4417c835d08f212941b381cb0b6609cc351854b098e046c0f8833d067e128c0ff82c300c20034335824b0a2a00440368062808f0fcc07c401f808e193432983fb05fe12941ae801f005e02fc163880d011602c2023c2ff0c9a0d743298013000211e402387910f2a193c03b8246808f0bfc326835d0ca6000400f84a5011611e4024809d005d007e326865306ba11e400f85c50b6a0a9c39e401f85fe1294023801300021934329808b06ba193c4068197003e1acc0ff84c708d60142032c5eb005a1752009c64d0ca6004c325839105f2023425282ff01160d7423c873f0b7216cc2af86a30a960cf4204806509061dac3ab810d098e046c16184fd00e21402032c1b30bfd0126003871b0e7d004e17f8013008202fc30a864d0ca60004032401381360bfc05f8615015a023432684a5011611e400980490bfe15d43044049814a194a009c0bf0b5e1854329867b0026120c02440ad85fe02fc30a864d0ca60d7423c85c50b6a028439e8413015a17942418012815b010432740a580021d5a04dc08d0c6619341ae808d015a192c05285b90abe0c6c388864d0ca60bfc04680ad0c9602fc1ba84a50116026c00184c6815b026c329835d017206cc2af85b9015902e62ff83650c4102b61ae8740814b11e425282ff011612ac05f88210082208a04dc4a505fe022c1ae84790b8a16d439f408d8ca600043a9808d0ea6026c17f84790082097c00987f10c2a02fc20481ae8137193432984a505fe0d7404d804700e9026e32984a505fe0d740208074811b19341ae811080cb193c301875708260f5202bc5d90c660fd402b40298ca20234014806500a6001432586530c2a080c05b406583121942014c65102ba02343d1809b005201942f74029805218fa04dc00b000e055c31c40658ca201940b3864b05f208442ec409383b603fa046c6510f461894039c00500e600ec163869d07da1aec18c81eb033a021631981810c7d01ce03280e500e501f623f864f01a61e9c1c540738c7e0014325806505f201f2032c00b0c9e0cb424581a10d260212025c1f1023619aa013c2bf09f20b9a00dc053086e1cc400d80ca802f012c1274015802e08b407940018002193c2038007012603f40aa8003094a107c0398653006e192c04683870c7e1c8c2dc85bb0b06157c27983ff052200540ce86bb0d3a0c641f6853b060e213c1ec825b004e0b6c06482b902d10056001838f000201cc32983010c2a193c2038155000e00dc04980fd011a1c8c2dd84f3080203b4077864b07fe0cec14982950b6614cc2dc84110c7e029411d85ef104a1b7c04d801502d613e43bd84f08003024c07e8155094a02b425d87870666) (ReplayFast.packedGroup 6 0x6e0ac82210056134c1f2801e8033004c13d800d003201cc003864d01ee17ba00cc0030c2a194404a85ee802718cc00c80130c05006606183fb10de006400186150292003c328800b091205fc31f85d9005a01f200cc05d0019004e05d800d801a004c0204011803a1762006c00d00121adc00d400d8016194400186150026004401e800b0ca2003431f86530906180c1fb800b0ca2004c00c80030c2a015431285ef0bb202842a08416803b0c843194013803a002c00c80030c2a189432780070042213404081030bb2004c301859f04021fe2010c01d0016001c00c864f0c7e008409486bd0c65008600e800b0006001c31280190c9e18542ec80210c0608040de4021815221a200ec0190022000c30a8651001a0084319863f0c4a0004426801d03821764327832101ce15f427684de8043194400680810c7d007600580670ca1006e1fb801a80331934008c01503de1894327801100061854014849700a6194c10181c101f5004631281870326180c3d085d88013002c02140038012000c2018409096e1942004c0030812194420180250d5e19f2001c0030c0600440118653090600843258003004a002400880310032088c10c4019804a006434783f700061adc00e845f0e960b2c0b6401d804a00641fb8003027604f406f801d058a082c026402182aa0024008800b0eba194401084a70b72160c0118653006200940138034804707d40114035801619442f988170d6e0fcc31b402782aa0024008800b0eba194401084a70b7a15e42d986a30b72160c1fb84470006180c1c8810d0ed6046c21380350d820c643e3857305b604f422b8425053a009c1f988170bdd00d600180090022002c03a8021866600c4008800b01b1004600480070022008410d8716804300440028007006200940aa80030ca61d4c3c384c30b921ca4040858b01c50046012808100121d7432880070062162c00880370c9600d431940118062194400080090eba001c0aa80030ca61d4c024834d004200443254021804a006411a83151076008408040358c9e04743264031806200940f7800700a6194c0148325001205540018603006a0fb401d8183007100ee004802503de001c3c68716807317bc23b864b0906050c01c84c30672193a01cc14308ee171c2e28583082216d4253834d07ae096c17d8316806b119c0124031804a0dac11a86e68013009400483250062192c01c87be806300240298653004a00ec0f780030c4a05bc05b864e8013009400481d5033a1cda004c15d0ca2000c012884d02aa180c004865300ce001c04080350062192c00c8039008a08da01ac4830cba18a40348407040e14943894031804a05743288067010221341a98007000200c432784070c9e0d4c02b40318182188431585d30642036a004c64d02ba008c00380370c9619440aa8409000200242ca85fa804b009431f800d0ca2021c014821b0016057405f864b05f2000c04181e500621e64319864d00670d3c02385ee8063028c0d18781007e122424583fb00b1009631f800d0ca2002c01480bf004a076c04140258006180c32984830c7e0034328815d001602fc32582f902aa00942f4862b028604ca012c63f001a194400580030c06194c241800702ba02fc32582f901fa055410384c50b8e00941c88109027d009631f800d0ca2002c0ae80290c9e160c0a9402387ee10dc3a480e103d1005600780288007000c01a8005002a065c0cc802300be009412582c5042d00960358002804700540cb800300460064113801d00d6001432884770812055416f834d0e7e16e42f7863307e60832011c015006a0c9c001805b0fd2006403583fb0496089c0b9801d004a0b7c186828c802b00d42d380350006005419286e70566123200ac003000a19440008155006a00dc3298019020601ac23b801503fe089c10a801d05be0d3439f85b30d46131c312809f0bdd005641a80f28007000c11480530029000e0018651001605740498040802718cc119864e801316d42b383530ebe1194019833c800700c432580350812008c00181990cf6169c00480118c9a162c23b875f0b72193c2c1811d071617aa001c64b0ca6126c0188409004611dc02885b3006a00441fb8055000619342a586a30242189423b85ef06a6034c00940518ebe12a42f981cb0c51004601186530c96126c008864e804700c401a819701aa169c01187a10006176432686250c6603a43274031806a00c40f7864e8063194c01a80310206192c24d8010806b010c31f84a5005202fc01a8229002b134c06b8015046100d601a86528097193c326863f017a18cc09781b28087003c3284035801a1944049815d0052192c17c82ff006a1e4c3c385d90c9a18942f780bd064501060038716806b0034328800b005203aa015c1150d8e214200ac0a70029007e11081250156007a011c215032a008c33a401389361cac36681cb019a163c0a7847308da051c19f833d04e601bc1618012803f07e4376401386ce16cc2a58491098e082408d804b09fa145417e8063067d003e31f800d801e00340cf80350b510036006801f0056192c17f80bf0c2a01440298653002602cc20484790082010c2c183d704ce18e40f38620808711e42dc885280571024007800d00a6194c3ea85b90b7616fc2af872909da010c18c86bb0055010e00680530ca6)) (q (ReplayFast.packedGroup 3 0x340448000800700240068001008607ac0028015012d000600180290002003a001c00b0002004c13d8005000e1e1c32580030095002e0008042800f00040098037058e192c32680330c7d000e00480018bde00040058651081219ec0bf80030c2a013c3dc40018c9e00640bf87670c9a00640bf801304f6162c00682e3000200143c6848b0022060c00d8787003e0efc057800703fe20d400b4007802600343c68653000e056c2e48729003a1c2200bc01704a5007e00380130aee1ca4384879d032206aa00ec3990f39006e00d800c8003004c13d800d00061854328802f0002194c01b864b0f1a0d4c00885070901) (ReplayFast.packedGroup 0 0x6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1834601 : (runProg 6 (evenMask 217) (s1834601,get4 s1834601 0) p1834601).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1329 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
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
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h43 h60 h64 h84 h107 h113 h115 h122 h123 h125 h128
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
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
  have u49 := (R u113 Z2488 113)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3919 u43 43) u107 107)
  have u66 := (R (R Z3920 u43 43) u107 107)
  have u3 := (R (R Z3959 u43 43) u107 107)
  have u67 := (R (R Z3960 u43 43) u107 107)
  have u8 := (R (R Z3995 u43 43) u107 107)
  have u72 := (R (R Z3996 u43 43) u107 107)
  have u20 := (R (R (R Z4038 u43 43) u84 84) u107 107)
  have u124 := (R (R (R Z4129 u43 43) u60 60) u107 107)
  have u114 := (R u121 (R u115 (R u113 Z2516 113) 115) 121)
  have u117 := (R u121 (R u115 (R u113 Z2525 113) 115) 121)
  have u97 := (R u121 (R u115 (R u113 Z2528 113) 115) 121)
  have u81 := (R u121 (R u115 (R u113 Z2529 113) 115) 121)
  have u50 := (R (R (R Z4125 u43 43) u107 107) u114 114)
  have u53 := (R (R (R Z4127 u43 43) u107 107) u117 117)
  have u73 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u81 81) u97 97)
  have u9 := (R u73 Z368 73)
  have good : Claims4 f s1834601 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9),Z1535,(R u53 (R Z2722 u49 49) 53),Z4066⟩,⟨(R u70 Z670 70),Z1825,(R u57 Z2956 57),(R u70 Z670 70)⟩,⟨(R u70 Z1093 70),Z2121,Z3388,(R u70 Z1093 70)⟩,⟨Z1376,Z2371,Z3776,Z1376⟩⟩,⟨⟨(R u73 (R u65 Z399 65) 73),Z1567,(R (R Z2801 u114 114) u117 117),Z4090⟩,⟨(R u71 Z720 71),(R u6 Z1918 6),(R u57 (R u53 Z3123 53) 57),(R u71 Z720 71)⟩,⟨(R u71 Z1144 71),Z2241,Z3563,(R u71 Z1144 71)⟩,⟨(R u124 Z1420 124),Z2411,Z3833,(R u124 Z1420 124)⟩⟩,⟨⟨(R (R (R Z496 u3 3) u9 9) u43 43),(R Z1612 u64 64),(R u115 Z2849 115),Z4114⟩,⟨(R Z787 u72 72),(R u7 Z1973 7),Z3231,(R Z787 u72 72)⟩,⟨(R (R Z1212 u72 72) u84 84),Z2302,Z3615,(R (R Z1212 u72 72) u84 84)⟩,⟨Z1485,(R Z2461 u64 64),Z3880,Z1485⟩⟩,⟨⟨Z580,(R u50 Z1701 50),(R Z2911 u128 128),Z4146⟩,⟨(R u20 Z952 20),Z2025,Z3321,(R u20 Z952 20)⟩,⟨(R (R Z1317 u89 89) u122 122),Z2343,Z3712,(R (R Z1317 u89 89) u122 122)⟩,⟨Z1514,(R u115 (R u113 Z2621 113) 115),Z4030,Z1514⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z1544,(R u53 (R u50 Z2758 50) 53),Z4073⟩,⟨(R u70 Z677 70),Z1846,(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128),(R u70 Z677 70)⟩,⟨(R u70 Z1100 70),Z2141,Z3417,(R u70 Z1100 70)⟩,⟨Z1381,Z2377,Z3783,Z1381⟩⟩,⟨⟨Z433,Z1573,(R u53 Z2808 53),Z4094⟩,⟨(R u71 Z729 71),(R u70 Z1940 70),(R Z3180 u64 64),(R u71 Z729 71)⟩,⟨(R u71 Z1152 71),(R u124 Z2265 124),Z3569,(R u71 Z1152 71)⟩,⟨Z1451,Z2422,Z3841,Z1451⟩⟩,⟨⟨Z528,Z1624,(R Z2880 u64 64),Z4122⟩,⟨Z845,(R u71 Z1988 71),(R Z3235 u64 64),Z845⟩,⟨(R u57 Z1229 57),(R (R Z2327 u105 105) u125 125),Z3619,(R u57 Z1229 57)⟩,⟨Z1490,Z2472,Z3884,Z1490⟩⟩,⟨⟨Z622,(R u50 Z1710 50),(R u57 Z2919 57),Z622⟩,⟨(R u20 Z977 20),Z2039,Z3335,(R u20 Z977 20)⟩,⟨(R Z1321 u122 122),Z2351,Z3735,(R Z1321 u122 122)⟩,⟨Z1519,(R u115 (R u113 Z2636 113) 115),Z4050,Z1519⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1553,(R u53 Z2762 53),Z4078⟩,⟨(R u7 Z695 7),Z1852,(R u57 Z3106 57),(R u7 Z695 7)⟩,⟨(R u7 Z1113 7),(R (R Z2166 u105 105) u122 122),Z3437,(R u7 Z1113 7)⟩,⟨(R u20 Z1389 20),Z2385,Z3823,(R u20 Z1389 20)⟩⟩,⟨⟨(R (R Z443 u2 2) u9 9),Z1579,Z2815,Z4102⟩,⟨Z745,(R u70 Z1947 70),(R Z3184 u64 64),Z745⟩,⟨(R u20 Z1174 20),(R Z2271 u107 107),Z3579,(R u20 Z1174 20)⟩,⟨(R (R Z1477 u89 89) u125 125),(R Z2434 u107 107),Z3868,(R (R Z1477 u89 89) u125 125)⟩⟩,⟨⟨Z553,(R Z1637 u128 128),(R Z2885 u64 64),(R (R Z4130 u43 43) u107 107)⟩,⟨(R u50 (R u20 Z858 20) 50),(R u71 Z1997 71),(R (R (R Z3258 u123 123) u125 125) u128 128),(R u50 (R u20 Z858 20) 50)⟩,⟨Z1291,Z2331,Z3653,Z1291⟩,⟨Z1499,(R Z2486 u128 128),Z4017,Z1499⟩⟩,⟨⟨(R u6 Z642 6),(R (R (R Z1744 u66 66) u97 97) u114 114),(R u57 Z2925 57),(R u6 Z642 6)⟩,⟨(R u53 Z1022 53),Z2051,Z3372,(R u53 Z1022 53)⟩,⟨Z1353,Z2359,Z3758,Z1353⟩,⟨Z1525,(R u50 (R u20 Z2660 20) 50),Z4054,Z1525⟩⟩⟩,⟨⟨⟨(R u71 Z312 71),Z1563,(R u50 Z2771 50),Z4082⟩,⟨(R u7 Z704 7),Z1880,(R u57 (R u53 Z3116 53) 57),(R u7 Z704 7)⟩,⟨(R u7 Z1129 7),Z2223,Z3446,(R u7 Z1129 7)⟩,⟨(R u124 Z1408 124),Z2396,Z3829,(R u124 Z1408 124)⟩⟩,⟨⟨(R u73 Z457 73),Z1586,(R u115 Z2838 115),Z4109⟩,⟨Z758,Z1952,(R (R (R Z3207 u122 122) u125 125) u128 128),Z758⟩,⟨(R Z1187 u8 8),Z2287,Z3596,(R Z1187 u8 8)⟩,⟨Z1481,Z2442,Z3876,Z1481⟩⟩,⟨⟨Z574,(R u1 Z1647 1),(R Z2907 u128 128),Z4138⟩,⟨Z898,(R u71 Z2004 71),Z3317,Z898⟩,⟨Z1295,Z2337,Z3690,Z1295⟩,⟨Z1510,(R u50 (R Z2563 u49 49) 50),(R (R Z4022 u43 43) u107 107),Z1510⟩⟩,⟨⟨(R u70 Z661 70),(R (R (R Z1794 u67 67) u97 97) u107 107),(R u57 Z2952 57),(R u70 Z661 70)⟩,⟨(R u6 Z1073 6),(R u57 Z2070 57),Z3382,(R u6 Z1073 6)⟩,⟨(R (R Z1371 u89 89) u123 123),Z2363,Z3762,(R (R Z1371 u89 89) u123 123)⟩,⟨Z1530,(R u115 Z2679 115),Z4062,Z1530⟩⟩⟩⟩,⟨⟨⟨⟨(R u20 Z161 20),Z1538,Z2753,(R (R Z4067 u43 43) u107 107)⟩,⟨(R u70 Z673 70),Z1830,(R u57 Z3012 57),(R u70 Z673 70)⟩,⟨(R u70 Z1095 70),Z2132,Z3390,(R u70 Z1095 70)⟩,⟨(R u20 Z1377 20),Z2372,Z3778,(R u20 Z1377 20)⟩⟩,⟨⟨(R u73 (R u65 Z405 65) 73),Z1569,(R (R Z2802 u114 114) u117 117),Z4091⟩,⟨(R u71 Z721 71),(R u6 Z1925 6),(R u57 Z3124 57),(R u71 Z721 71)⟩,⟨(R u71 Z1146 71),(R (R Z2248 u43 43) u60 60),Z3564,(R u71 Z1146 71)⟩,⟨(R Z1422 u84 84),Z2412,Z3835,(R Z1422 u84 84)⟩⟩,⟨⟨(R (R (R Z500 u3 3) u9 9) u43 43),(R Z1613 u64 64),(R u115 Z2850 115),Z4115⟩,⟨(R Z789 u72 72),(R u7 Z1974 7),(R Z3232 u64 64),(R Z789 u72 72)⟩,⟨(R u57 Z1220 57),(R (R Z2323 u105 105) u125 125),Z3616,(R u57 Z1220 57)⟩,⟨Z1486,Z2466,Z3881,Z1486⟩⟩,⟨⟨(R (R Z601 u5 5) u9 9),Z1704,(R u57 Z2914 57),Z4163⟩,⟨(R u20 Z962 20),Z2028,Z3327,(R u20 Z962 20)⟩,⟨(R (R Z1318 u89 89) u122 122),Z2345,Z3713,(R (R Z1318 u89 89) u122 122)⟩,⟨Z1516,(R u115 (R u113 Z2624 113) 115),Z4031,Z1516⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z1547,(R u53 (R u50 Z2759 50) 53),Z4075⟩,⟨(R u70 Z679 70),Z1848,(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128),(R u70 Z679 70)⟩,⟨(R u70 Z1102 70),Z2158,Z3425,(R u70 Z1102 70)⟩,⟨(R u20 Z1383 20),Z2378,Z3801,(R u20 Z1383 20)⟩⟩,⟨⟨Z434,Z1575,(R u53 Z2809 53),Z4098⟩,⟨(R u71 Z730 71),(R u70 Z1941 70),(R Z3181 u64 64),(R u71 Z730 71)⟩,⟨(R u71 Z1153 71),(R u124 Z2266 124),Z3570,(R u71 Z1153 71)⟩,⟨Z1453,Z2424,Z3854,Z1453⟩⟩,⟨⟨Z531,Z1625,(R Z2881 u64 64),(R (R Z4123 u43 43) u107 107)⟩,⟨(R u20 Z847 20),(R u71 Z1991 71),(R Z3236 u64 64),(R u20 Z847 20)⟩,⟨(R u57 Z1231 57),(R (R Z2328 u105 105) u125 125),Z3620,(R u57 Z1231 57)⟩,⟨Z1494,(R Z2482 u128 128),Z3885,Z1494⟩⟩,⟨⟨(R u73 Z625 73),Z1730,(R u57 Z2921 57),(R u73 Z625 73)⟩,⟨Z1004,Z2042,Z3337,Z1004⟩,⟨Z1329,Z2356,Z3746,Z1329⟩,⟨Z1520,(R (R u115 Z2645 115) u123 123),Z4051,Z1520⟩⟩⟩,⟨⟨⟨(R u7 Z296 7),Z1559,(R u50 Z2764 50),Z4079⟩,⟨(R u7 Z697 7),(R u53 Z1860 53),(R u57 (R u53 Z3110 53) 57),(R u7 Z697 7)⟩,⟨(R u7 Z1116 7),(R (R Z2167 u105 105) u122 122),Z3441,(R u7 Z1116 7)⟩,⟨(R u20 Z1392 20),Z2386,Z3826,(R u20 Z1392 20)⟩⟩,⟨⟨(R (R Z446 u2 2) u9 9),Z1581,(R u53 Z2820 53),(R (R Z4103 u43 43) u107 107)⟩,⟨Z749,(R u70 Z1949 70),Z3204,Z749⟩,⟨(R u20 Z1176 20),Z2276,Z3589,(R u20 Z1176 20)⟩,⟨(R Z1478 u125 125),Z2435,Z3873,(R Z1478 u125 125)⟩⟩,⟨⟨Z563,(R Z1638 u128 128),Z2888,(R (R Z4131 u43 43) u107 107)⟩,⟨(R u50 (R u20 Z860 20) 50),(R u71 Z1999 71),(R (R (R Z3259 u123 123) u125 125) u128 128),(R u50 (R u20 Z860 20) 50)⟩,⟨Z1292,Z2332,Z3654,Z1292⟩,⟨Z1500,(R Z2487 u128 128),Z4019,Z1500⟩⟩,⟨⟨(R u6 Z644 6),(R (R Z1745 u66 66) u114 114),(R u57 Z2928 57),(R u6 Z644 6)⟩,⟨(R (R (R Z1053 u69 69) u81 81) u117 117),(R Z2059 u72 72),Z3373,(R (R (R Z1053 u69 69) u81 81) u117 117)⟩,⟨Z1354,Z2360,Z3759,Z1354⟩,⟨Z1526,(R u50 (R u20 Z2663 20) 50),Z4055,Z1526⟩⟩⟩,⟨⟨⟨(R u71 Z313 71),Z1564,Z2793,Z4086⟩,⟨(R u7 Z706 7),(R (R (R Z1901 u69 69) u97 97) u117 117),(R u57 Z3117 57),(R u7 Z706 7)⟩,⟨(R u7 Z1130 7),Z2234,Z3472,(R u7 Z1130 7)⟩,⟨(R u124 Z1411 124),Z2398,Z3830,(R u124 Z1411 124)⟩⟩,⟨⟨Z463,Z1587,(R u115 Z2839 115),Z4111⟩,⟨(R Z760 u8 8),Z1958,Z3211,(R Z760 u8 8)⟩,⟨Z1198,Z2291,Z3611,Z1198⟩,⟨Z1482,(R Z2456 u64 64),Z3877,Z1482⟩⟩,⟨⟨Z577,Z1693,Z2908,Z4139⟩,⟨(R u20 Z900 20),Z2011,Z3318,(R u20 Z900 20)⟩,⟨Z1306,Z2339,Z3707,Z1306⟩,⟨Z1511,(R u50 (R Z2564 u49 49) 50),Z4023,Z1511⟩⟩,⟨⟨(R u70 Z664 70),Z1799,(R u57 Z2953 57),(R u70 Z664 70)⟩,⟨(R u6 Z1074 6),(R u57 Z2072 57),Z3384,(R u6 Z1074 6)⟩,⟨(R (R Z1372 u89 89) u123 123),Z2365,Z3763,(R (R Z1372 u89 89) u123 123)⟩,⟨Z1532,(R u124 (R u115 Z2681 115) 124),Z4063,Z1532⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84),Z1540,(R u53 (R u50 Z2754 50) 53),Z4068⟩,⟨(R u70 Z674 70),Z1837,(R u124 Z3098 124),(R u70 Z674 70)⟩,⟨(R u70 Z1097 70),Z2138,Z3412,(R u70 Z1097 70)⟩,⟨Z1378,Z2374,Z3780,Z1378⟩⟩,⟨⟨(R (R (R u73 Z417 73) u89 89) u105 105),Z1570,(R (R Z2804 u114 114) u117 117),(R (R Z4092 u43 43) u107 107)⟩,⟨(R u71 Z726 71),(R u70 Z1935 70),Z3158,(R u71 Z726 71)⟩,⟨(R u71 Z1148 71),(R u124 Z2261 124),Z3566,(R u71 Z1148 71)⟩,⟨Z1428,Z2416,Z3837,Z1428⟩⟩,⟨⟨(R (R Z525 u67 67) u107 107),Z1618,(R Z2856 u117 117),Z4119⟩,⟨(R Z791 u72 72),(R u7 Z1976 7),(R Z3233 u64 64),(R Z791 u72 72)⟩,⟨(R u57 Z1223 57),(R (R Z2325 u105 105) u125 125),Z3617,(R u57 Z1223 57)⟩,⟨Z1487,Z2468,Z3882,Z1487⟩⟩,⟨⟨(R (R Z602 u5 5) u9 9),(R u50 Z1705 50),(R u57 Z2917 57),Z4164⟩,⟨(R u20 Z969 20),(R Z2033 u8 8),Z3328,(R u20 Z969 20)⟩,⟨(R (R Z1319 u89 89) u122 122),Z2346,Z3725,(R (R Z1319 u89 89) u122 122)⟩,⟨Z1517,(R u115 Z2627 115),Z4048,Z1517⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),Z1549,(R u53 (R u50 Z2760 50) 53),Z4076⟩,⟨(R u7 Z688 7),Z1849,(R u124 (R (R Z3102 u122 122) u123 123) 124),(R u7 Z688 7)⟩,⟨(R u70 Z1103 70),Z2161,Z3427,(R u70 Z1103 70)⟩,⟨(R u20 Z1386 20),Z2381,Z3803,(R u20 Z1386 20)⟩⟩,⟨⟨Z437,Z1576,(R u53 Z2810 53),Z4100⟩,⟨(R u71 Z732 71),(R u70 Z1944 70),(R Z3182 u64 64),(R u71 Z732 71)⟩,⟨(R u71 Z1156 71),(R u124 Z2268 124),Z3574,(R u71 Z1156 71)⟩,⟨Z1462,(R Z2430 u107 107),Z3861,Z1462⟩⟩,⟨⟨Z550,(R Z1635 u128 128),(R Z2883 u64 64),(R (R Z4124 u43 43) u107 107)⟩,⟨(R u50 (R u20 Z849 20) 50),(R u71 Z1993 71),Z3237,(R u50 (R u20 Z849 20) 50)⟩,⟨Z1269,Z2329,Z3645,Z1269⟩,⟨Z1496,(R Z2484 u128 128),Z3886,Z1496⟩⟩,⟨⟨Z633,(R (R (R Z1742 u66 66) u97 97) u114 114),(R u57 Z2922 57),Z633⟩,⟨(R u53 Z1013 53),Z2043,Z3339,(R u53 Z1013 53)⟩,⟨Z1344,Z2357,Z3756,Z1344⟩,⟨Z1522,Z2647,Z4052,Z1522⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1561,Z2767,(R (R Z4080 u43 43) u107 107)⟩,⟨(R u7 Z700 7),(R u53 Z1866 53),(R u57 Z3111 57),(R u7 Z700 7)⟩,⟨(R u7 Z1120 7),(R (R Z2168 u105 105) u122 122),Z3443,(R u7 Z1120 7)⟩,⟨Z1402,Z2390,Z3827,Z1402⟩⟩,⟨⟨(R u73 Z450 73),Z1584,(R u53 Z2821 53),Z4104⟩,⟨Z751,(R u70 Z1950 70),(R (R (R Z3205 u122 122) u125 125) u128 128),Z751⟩,⟨Z1178,Z2278,Z3591,Z1178⟩,⟨(R (R Z1479 u89 89) u125 125),Z2436,Z3874,(R (R Z1479 u89 89) u125 125)⟩⟩,⟨⟨Z565,(R Z1639 u128 128),Z2889,Z4132⟩,⟨(R (R (R (R Z894 u66 66) u81 81) u84 84) u114 114),(R u71 Z2000 71),(R (R (R Z3260 u123 123) u125 125) u128 128),(R (R (R (R Z894 u66 66) u81 81) u84 84) u114 114)⟩,⟨Z1293,Z2333,Z3658,Z1293⟩,⟨Z1508,(R u50 Z2560 50),Z4020,Z1508⟩⟩,⟨⟨(R u6 Z648 6),(R (R (R Z1772 u3 3) u43 43) u51 51),(R u57 (R Z2929 u49 49) 57),(R u6 Z648 6)⟩,⟨(R u6 Z1067 6),(R Z2060 u72 72),Z3375,(R u6 Z1067 6)⟩,⟨Z1356,Z2361,Z3760,Z1356⟩,⟨Z1528,(R u20 Z2666 20),Z4059,Z1528⟩⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1565,Z2794,Z4088⟩,⟨(R u71 Z714 71),Z1905,(R u57 Z3118 57),(R u71 Z714 71)⟩,⟨(R u71 Z1139 71),Z2236,Z3510,(R u71 Z1139 71)⟩,⟨(R u124 Z1414 124),(R Z2404 u43 43),Z3831,(R u124 Z1414 124)⟩⟩,⟨⟨Z466,(R Z1609 u64 64),Z2840,Z4112⟩,⟨Z784,(R u7 Z1967 7),Z3228,Z784⟩,⟨Z1204,Z2297,Z3613,Z1204⟩,⟨Z1483,(R Z2458 u64 64),Z3878,Z1483⟩⟩,⟨⟨Z578,Z1695,(R Z2909 u128 128),Z4143⟩,⟨(R u115 Z942 115),Z2019,Z3319,(R u115 Z942 115)⟩,⟨Z1307,Z2341,Z3708,Z1307⟩,⟨Z1512,(R u50 (R Z2565 u49 49) 50),Z4024,Z1512⟩⟩,⟨⟨(R u70 Z667 70),Z1810,(R u57 (R u50 Z2954 50) 57),(R u70 Z667 70)⟩,⟨(R u70 Z1089 70),(R u57 Z2081 57),Z3385,(R u70 Z1089 70)⟩,⟨(R Z1373 u123 123),Z2367,Z3764,(R Z1373 u123 123)⟩,⟨Z1533,(R u124 Z2690 124),Z4064,Z1533⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84),Z1541,(R u53 Z2755 53),Z4069⟩,⟨(R u70 Z676 70),Z1839,(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128),(R u70 Z676 70)⟩,⟨(R u70 Z1099 70),Z2140,Z3415,(R u70 Z1099 70)⟩,⟨(R u20 Z1380 20),Z2376,Z3782,(R u20 Z1380 20)⟩⟩,⟨⟨Z421,Z1571,Z2806,Z4093⟩,⟨(R u71 Z727 71),(R u70 Z1938 70),(R Z3179 u64 64),(R u71 Z727 71)⟩,⟨(R u71 Z1150 71),(R u124 Z2263 124),Z3568,(R u71 Z1150 71)⟩,⟨Z1450,Z2418,Z3839,Z1450⟩⟩,⟨⟨Z527,Z1621,Z2859,Z4121⟩,⟨(R u1 Z798 1),(R u7 Z1978 7),(R Z3234 u64 64),(R u1 Z798 1)⟩,⟨(R u57 Z1225 57),(R Z2326 u125 125),Z3618,(R u57 Z1225 57)⟩,⟨Z1488,Z2470,Z3883,Z1488⟩⟩,⟨⟨(R u73 Z619 73),(R u50 Z1707 50),(R u57 Z2918 57),Z4167⟩,⟨(R u20 Z975 20),(R Z2034 u8 8),Z3333,(R u20 Z975 20)⟩,⟨(R (R Z1320 u89 89) u122 122),Z2348,Z3733,(R (R Z1320 u89 89) u122 122)⟩,⟨Z1518,(R u115 (R u113 Z2632 113) 115),Z4049,Z1518⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),Z1550,(R u53 Z2761 53),Z4077⟩,⟨(R u7 Z694 7),Z1851,(R (R u124 (R Z3104 u122 122) 124) u128 128),(R u7 Z694 7)⟩,⟨Z1105,(R (R Z2164 u105 105) u122 122),Z3434,Z1105⟩,⟨Z1387,Z2382,Z3806,Z1387⟩⟩,⟨⟨Z440,Z1578,Z2814,Z4101⟩,⟨Z739,(R u70 Z1946 70),Z3183,Z739⟩,⟨(R u20 Z1168 20),(R u124 Z2269 124),Z3575,(R u20 Z1168 20)⟩,⟨(R (R Z1476 u89 89) u125 125),(R Z2433 u107 107),Z3866,(R (R Z1476 u89 89) u125 125)⟩⟩,⟨⟨Z552,(R Z1636 u128 128),(R Z2884 u64 64),(R (R Z4128 u43 43) u107 107)⟩,⟨(R u20 Z856 20),(R u71 Z1994 71),Z3257,(R u20 Z856 20)⟩,⟨Z1290,Z2330,Z3651,Z1290⟩,⟨Z1497,(R Z2485 u128 128),Z4016,Z1497⟩⟩,⟨⟨(R u6 Z638 6),(R (R (R Z1743 u66 66) u97 97) u114 114),(R u57 Z2924 57),(R u6 Z638 6)⟩,⟨(R u53 Z1019 53),Z2045,Z3341,(R u53 Z1019 53)⟩,⟨Z1345,Z2358,Z3757,Z1345⟩,⟨Z1523,(R u50 Z2659 50),(R (R Z4053 u43 43) u107 107),Z1523⟩⟩⟩,⟨⟨⟨(R u71 Z311 71),Z1562,Z2768,Z4081⟩,⟨(R u7 Z701 7),(R u53 Z1869 53),(R u57 Z3112 57),(R u7 Z701 7)⟩,⟨(R u7 Z1126 7),(R Z2169 u122 122),Z3445,(R u7 Z1126 7)⟩,⟨(R u124 Z1405 124),Z2392,Z3828,(R u124 Z1405 124)⟩⟩,⟨⟨(R u73 Z451 73),Z1585,(R u115 Z2837 115),Z4105⟩,⟨Z755,(R u70 Z1951 70),(R (R (R Z3206 u122 122) u125 125) u128 128),Z755⟩,⟨(R u20 Z1181 20),Z2280,Z3593,(R u20 Z1181 20)⟩,⟨(R (R Z1480 u89 89) u125 125),Z2437,Z3875,(R (R Z1480 u89 89) u125 125)⟩⟩,⟨⟨Z569,(R u1 Z1644 1),(R Z2906 u128 128),Z4136⟩,⟨(R (R (R (R Z895 u66 66) u81 81) u84 84) u114 114),(R u71 Z2002 71),(R (R Z3263 u123 123) u125 125),(R (R (R (R Z895 u66 66) u81 81) u84 84) u114 114)⟩,⟨Z1294,Z2335,Z3689,Z1294⟩,⟨Z1509,(R u50 (R Z2562 u49 49) 50),Z4021,Z1509⟩⟩,⟨⟨(R u6 Z651 6),(R u115 Z1778 115),(R u57 (R u50 Z2951 50) 57),(R u6 Z651 6)⟩,⟨(R u6 Z1069 6),(R Z2061 u72 72),Z3376,(R u6 Z1069 6)⟩,⟨(R (R Z1370 u89 89) u123 123),Z2362,Z3761,(R (R Z1370 u89 89) u123 123)⟩,⟨Z1529,(R u124 (R u115 Z2678 115) 124),Z4061,Z1529⟩⟩⟩,⟨⟨⟨(R u73 (R u65 Z396 65) 73),Z1566,(R (R Z2800 u114 114) u117 117),Z4089⟩,⟨(R u71 Z717 71),(R u6 Z1912 6),(R u57 (R u53 Z3122 53) 57),(R u71 Z717 71)⟩,⟨(R u71 Z1142 71),Z2238,Z3546,(R u71 Z1142 71)⟩,⟨(R u124 Z1417 124),Z2410,Z3832,(R u124 Z1417 124)⟩⟩,⟨⟨(R Z473 u66 66),(R Z1610 u64 64),Z2841,(R (R Z4113 u43 43) u107 107)⟩,⟨(R Z786 u72 72),(R u7 Z1968 7),Z3230,(R Z786 u72 72)⟩,⟨(R (R Z1210 u72 72) u84 84),Z2299,Z3614,(R (R Z1210 u72 72) u84 84)⟩,⟨Z1484,(R Z2460 u64 64),Z3879,Z1484⟩⟩,⟨⟨Z579,Z1698,(R Z2910 u128 128),Z4145⟩,⟨(R (R (R Z945 u67 67) u81 81) u84 84),Z2023,Z3320,(R (R (R Z945 u67 67) u81 81) u84 84)⟩,⟨Z1309,Z2342,Z3710,Z1309⟩,⟨Z1513,(R u50 (R Z2566 u49 49) 50),Z4028,Z1513⟩⟩,⟨⟨(R u70 Z668 70),Z1824,(R u57 (R u50 Z2955 50) 57),(R u70 Z668 70)⟩,⟨(R u70 Z1091 70),Z2117,Z3386,(R u70 Z1091 70)⟩,⟨Z1375,Z2369,Z3775,Z1375⟩,⟨Z1534,(R u53 (R Z2721 u49 49) 53),Z4065,Z1534⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1834601 ok1834601)
