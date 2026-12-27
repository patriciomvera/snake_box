import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s1823281 : Store4 := (node (node (node (node (node (lf 141841429446674) (lf 12416622761) (lf 59930564976683) (lf 1884262)) (node (lf 1269787) (lf 141300197744825) (lf 1900728) (lf 1269787)) (node (lf 125906229502117) (lf 14966972615) (lf 3309885) (lf 125906229502117)) (node (lf 11745452199) (lf 53332690001999) (lf 131951596797976) (lf 11745452199))) (node (node (lf 13825851550) (lf 68723839311931) (lf 139104127639781) (lf 138552827412566)) (node (lf 10805813397) (lf 111063963566275) (lf 141304224522429) (lf 10805813397)) (node (lf 127005875298467) (lf 120960574849172) (lf 3490145) (lf 127005875298467)) (node (lf 1080969475564880044) (lf 12986944728738600452128) (lf 100067638165556) (lf 1080969475564880044))) (node (node (lf 810733705035423890) (lf 9298023808194401697964) (lf 7584211023) (lf 131956831289446)) (node (lf 14966579355) (lf 127008023109831) (lf 1157563658807279808) (lf 14966579355)) (node (lf 8560118005452542083208) (lf 1558297154291458122) (lf 3441009) (lf 8560118005452542083208)) (node (lf 1396146674501730326) (lf 129757943210180) (lf 123157516910646) (lf 1396146674501730326))) (node (node (lf 118209782210711) (lf 106115691372703) (lf 9445818464107210014896) (lf 118209782210711)) (node (lf 2885984291) (lf 14832771277) (lf 3522847) (lf 2885984291)) (node (lf 11879686309) (lf 121510733455565) (lf 3473791) (lf 11879686309)) (node (lf 31339772715033) (lf 130857387475110) (lf 138550948364346) (lf 31339772715033)))) (node (node (node (lf 13020446866) (lf 12416524441) (lf 1071986469458493610) (lf 117661971955796)) (node (lf 87421711769747) (lf 141300197728417) (lf 1925339) (lf 87421711769747)) (node (lf 1368103) (lf 62128917192781) (lf 3522881) (lf 1368103)) (node (lf 16040452263) (lf 123710025195735) (lf 102265856147496) (lf 16040452263))) (node (node (lf 10403111059) (lf 68723839311901) (lf 132507057823949) (lf 128657491050586)) (node (lf 14832345237) (lf 125908377182403) (lf 25636356158) (lf 14832345237)) (node (lf 1035927981531660455) (lf 1540279456911376406) (lf 3408231) (lf 1035927981531660455)) (node (lf 11363464596172608667668) (lf 141302345474209) (lf 123157382692916) (lf 11363464596172608667668))) (node (node (lf 47830433718291) (lf 1564735) (lf 132507192058063) (lf 138554572243056)) (node (lf 1318945) (lf 58829979623499) (lf 3547567) (lf 1318945)) (node (lf 58827831894059) (lf 14967070923) (lf 3342709) (lf 58827831894059)) (node (lf 105015642742935) (lf 1062977070777794724) (lf 131953610063926) (lf 105015642742935))) (node (node (lf 963870386419851410) (lf 864796144299327646) (lf 9445818463007429755056) (lf 963870386419851410)) (node (lf 11476983971) (lf 15906611405) (lf 3309863) (lf 11476983971)) (node (lf 15906218149) (lf 139103322218709) (lf 98966247473176) (lf 15906218149)) (node (lf 35737953443865) (lf 62129454227497) (lf 119859653066816) (lf 35737953443865)))) (node (node (node (lf 1417373) (lf 1414164371881811994) (lf 62129722712141) (lf 128657088397396)) (node (lf 102815008776339) (lf 9445602264933595545760) (lf 2072701) (lf 102815008776339)) (node (lf 10847144907794660253730) (lf 123159329751244) (lf 3408215) (lf 10847144907794660253730)) (node (lf 62125695688745) (lf 122610245099679) (lf 117659019165736) (lf 62125695688745))) (node (node (lf 117108257235091) (lf 103916399665309) (lf 9298240007368016167116) (lf 128657893703776)) (node (lf 4228112407) (lf 125358554259650) (lf 17249050865) (lf 4228112407)) (node (lf 101716168335525) (lf 14430027926) (lf 3539303) (lf 101716168335525)) (node (lf 103366442524836) (lf 1153045214564843680) (lf 131953475846196) (lf 103366442524836))) (node (node (lf 47832447049751) (lf 35738356211743) (lf 1080995317645164718) (lf 47832447049751)) (node (lf 53328528777241) (lf 981897982156300482) (lf 3293453) (lf 53328528777241)) (node (lf 129204227498147) (lf 68725987057755) (lf 3375485) (lf 129204227498147)) (node (lf 855785096552431766) (lf 1612345848116068390) (lf 116560715481146) (lf 855785096552431766))) (node (node (lf 84122774184073) (lf 1581121) (lf 827477) (lf 84122774184073)) (node (lf 99517145063587) (lf 7449862223) (lf 3359031) (lf 99517145063587)) (node (lf 4228259887) (lf 139103053717709) (lf 1245208) (lf 4228259887)) (node (lf 12416639157) (lf 16175145191) (lf 128655746220096) (lf 12416639157)))) (node (node (node (lf 148439304618014) (lf 1548349) (lf 62129722662989) (lf 125358687682646)) (node (lf 4093911069) (lf 5033746499) (lf 17249050845) (lf 4093911069)) (node (lf 127005338443943) (lf 14765695172) (lf 3391835) (lf 127005338443943)) (node (lf 62126769446953) (lf 1843297) (lf 126455112319016) (lf 62126769446953))) (node (node (lf 99516339658901) (lf 139101174472877) (lf 62129856929895) (lf 128658162139236)) (node (lf 12819112095) (lf 56630687883331) (lf 17248952545) (lf 12819112095)) (node (lf 128104447385737) (lf 53332287348761) (lf 3539307) (lf 128104447385737)) (node (lf 846777897163456660) (lf 130307766132933) (lf 1490998) (lf 846777897163456660))) (node (node (lf 118209782161559) (lf 4228341807) (lf 13577312605488242360368) (lf 118209782161559)) (node (lf 864779649745649816) (lf 7315497035) (lf 3293455) (lf 864779649745649816)) (node (lf 1417261) (lf 68725987057693) (lf 3359103) (lf 1417261)) (node (lf 31339772813353) (lf 130857454854342) (lf 125356808634426) (lf 31339772813353))) (node (node (lf 720660063086346376) (lf 106115691421881) (lf 17248886969) (lf 720660063086346376)) (node (lf 125906229436579) (lf 16040730831) (lf 3506487) (lf 125906229436579)) (node (lf 11879702699) (lf 9298167940976811278492) (lf 123155503644696) (lf 11879702699)) (node (lf 12416639129) (lf 132506789388457) (lf 1753174) (lf 12416639129))))) (node (node (node (node (lf 1335443) (lf 12416622745) (lf 1630363545496281162) (lf 1917034)) (node (lf 50031738724379) (lf 141300197744801) (lf 2072811) (lf 50031738724379)) (node (lf 810742502202319010) (lf 16040714439) (lf 3350935) (lf 810742502202319010)) (node (lf 12819226795) (lf 6510338135) (lf 138548666662936) (lf 12819226795))) (node (node (lf 1812127763) (lf 35738221977645) (lf 130307900350669) (lf 123159932829786)) (node (lf 12684894365) (lf 1613893) (lf 1153060608667254972) (lf 12684894365)) (node (lf 127005875364007) (lf 1761367) (lf 3514795) (lf 127005875364007)) (node (lf 1080969475564880040) (lf 12986944728738332016672) (lf 105565196386356) (lf 1080969475564880040))) (node (node (lf 954848893111279762) (lf 9298023808194401697948) (lf 7584210991) (lf 138553901154406)) (node (lf 12819095703) (lf 117661570228418) (lf 3162371) (lf 12819095703)) (node (lf 8560118009301034107016) (lf 1558297154291458074) (lf 3457393) (lf 8560118009301034107016)) (node (lf 11437260579666835849238) (lf 129757943210148) (lf 125356540198966) (lf 11437260579666835849238))) (node (node (lf 819742003801809042) (lf 105015911309487) (lf 8892402629997261095088) (lf 819742003801809042)) (node (lf 2886000675) (lf 15906513101) (lf 3277089) (lf 2886000675)) (node (lf 12685025453) (lf 139103053766869) (lf 3506559) (lf 12685025453)) (node (lf 35737953542185) (lf 1908841) (lf 1572928) (lf 35737953542185)))) (node (node (node (lf 1245321) (lf 7084382990303170461848) (lf 1941613) (lf 123159530176596)) (node (lf 120407194837147) (lf 141300197695649) (lf 1925307) (lf 120407194837147)) (node (lf 30239724216359) (lf 1513262256791076940) (lf 3547567) (lf 30239724216359)) (node (lf 16040583343) (lf 123710025162959) (lf 105564391079976) (lf 16040583343))) (node (node (lf 84672462880915) (lf 95509714830349899516968988) (lf 132507057823917) (lf 138553095848026)) (node (lf 14832607389) (lf 125908377247941) (lf 210014103650366) (lf 14832607389)) (node (lf 1035927981531652258) (lf 122609976533143) (lf 3424615) (lf 1035927981531652258)) (node (lf 103916265447589) (lf 1153045214564942032) (lf 125356405981236) (lf 103916265447589))) (node (node (lf 47830836387863) (lf 35738356244535) (lf 132507192058031) (lf 47830836387863)) (node (lf 35736342749209) (lf 58829979639883) (lf 3178765) (lf 35736342749209)) (node (lf 58827831861283) (lf 999920078253801626) (lf 3449251) (lf 58827831861283)) (node (lf 104465954168998) (lf 1892455) (lf 138550679928886) (lf 104465954168998))) (node (node (lf 18143619768329) (lf 864796144299262110) (lf 1024101) (lf 18143619768329)) (node (lf 93469629776035) (lf 5436465227) (lf 3522857) (lf 93469629776035)) (node (lf 15906349229) (lf 123709890928797) (lf 100065759117336) (lf 15906349229)) (node (lf 106115288719541) (lf 132506789404901) (lf 123158187999296) (lf 106115288719541)))) (node (node (node (lf 1679517) (lf 1414164371814563866) (lf 62129722712109) (lf 138552693194836)) (node (lf 120407194820755) (lf 9445602264933595480224) (lf 8389369917) (lf 120407194820755)) (node (lf 96218610196643) (lf 131955422773452) (lf 3424599) (lf 96218610196643)) (node (lf 62126769446959) (lf 1008928926708908190) (lf 119858042454056) (lf 62126769446959))) (node (node (lf 99516339626131) (lf 106115557138605) (lf 9298240007368016167084) (lf 131956428636256)) (node (lf 86441664369572614550798358) (lf 125358554316997) (lf 17249050849) (lf 86441664369572614550798358)) (node (lf 128104447402149) (lf 122060220711062) (lf 3391851) (lf 128104447402149)) (node (lf 103366442524820) (lf 1153045214430625952) (lf 138550545711156) (lf 103366442524820))) (node (node (lf 118207768879251) (lf 4362592311) (lf 1974385) (lf 118207768879251)) (node (lf 53330676293661) (lf 1053955576194228418) (lf 3326221) (lf 53330676293661)) (node (lf 129204361715875) (lf 53332555816989) (lf 3391869) (lf 129204361715875)) (node (lf 104465886920854) (lf 13208364209916567142438) (lf 117660227125306) (lf 104465886920854))) (node (node (lf 101715094462613) (lf 11806208975238779568176) (lf 827445) (lf 101715094462613)) (node (lf 125905424130211) (lf 14027448523) (lf 3408183) (lf 125905424130211)) (node (lf 7449485359) (lf 139103053717661) (lf 116558433779736) (lf 7449485359)) (node (lf 106115288719513) (lf 132506789404841) (lf 131954281152576) (lf 106115288719513)))) (node (node (node (lf 1433759) (lf 35738222026805) (lf 62129722662957) (lf 126458199326806)) (node (lf 10805813403) (lf 13356277955) (lf 17249050813) (lf 10805813403)) (node (lf 127005875314855) (lf 14765695124) (lf 3490139) (lf 127005875314855)) (node (lf 11216124826914795126824) (lf 53332555800609) (lf 128654135607336) (lf 11216124826914795126824))) (node (node (lf 117108525703317) (lf 139101174472861) (lf 7584211051) (lf 131956697071716)) (node (lf 14966595743) (lf 56630687948871) (lf 17248952513) (lf 14966595743)) (node (lf 6789194545579406164104) (lf 53332287332377) (lf 3285391) (lf 6789194545579406164104)) (node (lf 1499191) (lf 130307766132901) (lf 116560447045686) (lf 1499191))) (node (node (lf 100615985488019) (lf 4228341791) (lf 13577312604388730732592) (lf 100615985488019)) (node (lf 1008894837821505688) (lf 6241787981) (lf 3375385) (lf 1008894837821505688)) (node (lf 11611234469) (lf 123709890978005) (lf 3383707) (lf 11611234469)) (node (lf 31339772813337) (lf 130857454854310) (lf 126456320278586) (lf 31339772813337))) (node (node (lf 828746454143238280) (lf 141300197744829) (lf 2097384) (lf 828746454143238280)) (node (lf 99517413531813) (lf 13893198023) (lf 3522871) (lf 99517413531813)) (node (lf 11879702695) (lf 1826911) (lf 125354526933016) (lf 11879702695)) (node (lf 106115288703129) (lf 15638241449) (lf 1785946) (lf 106115288703129))))) (node (node (node (node (lf 1597587) (lf 12953526441) (lf 1630363545496281130) (lf 1966192)) (node (lf 50031738740763) (lf 106115557171361) (lf 2072795) (lf 50031738740763)) (node (lf 1026915284316102818) (lf 16040845519) (lf 3375425) (lf 1026915284316102818)) (node (lf 16040452267) (lf 6510338079) (lf 98967321215016) (lf 16040452267))) (node (node (lf 10134659219) (lf 35738221977629) (lf 130307900350637) (lf 125358956118106)) (node (lf 14832378013) (lf 117111747289283) (lf 25636487262) (lf 14832378013)) (node (lf 819750800968704162) (lf 1540282755513507910) (lf 3424613) (lf 819750800968704162)) (node (lf 1080969475564863656) (lf 141302345490653) (lf 1474612) (lf 1080969475564863656))) (node (node (lf 954862087519248530) (lf 9298023808194401632412) (lf 7449960551) (lf 131957099724906)) (node (lf 14966579351) (lf 126457663250626) (lf 3195139) (lf 14966579351)) (node (lf 1400875) (lf 1558297154224209946) (lf 3482023) (lf 1400875)) (node (lf 105015777091751) (lf 127558718357668) (lf 126456051843126) (lf 105015777091751))) (node (node (lf 963857191877664914) (lf 105015911309471) (lf 9445818464107209818288) (lf 963857191877664914)) (node (lf 11208532131) (lf 14832738501) (lf 3178789) (lf 11208532131)) (node (lf 15906250925) (lf 121510733455517) (lf 3539327) (lf 15906250925)) (node (lf 35737953542169) (lf 62129454243941) (lf 116561118134336) (lf 35737953542169)))) (node (node (node (lf 1376393) (lf 1531963) (lf 62129722712165) (lf 125358553464916)) (node (lf 102814874558611) (lf 7121298999747529801888) (lf 1794235) (lf 102814874558611)) (node (lf 56628540153895) (lf 1513271052884099148) (lf 3178833) (lf 56628540153895)) (node (lf 8781505959783715651750) (lf 123710025162911) (lf 1376296) (lf 8781505959783715651750))) (node (node (lf 1220629) (lf 106115557187765) (lf 139104127590605) (lf 125359358771296)) (node (lf 8117414157133615939732) (lf 116561924366530) (lf 210014103650366) (lf 8117414157133615939732)) (node (lf 1384489) (lf 14899929286) (lf 3457383) (lf 1384489)) (node (lf 101716973625493) (lf 1013431976714698912) (lf 126455917625396) (lf 101716973625493))) (node (node (lf 47832447000599) (lf 35738356244511) (lf 131407411994799) (lf 47832447000599)) (node (lf 53330676293663) (lf 58829979607107) (lf 3195149) (lf 53330676293663)) (node (lf 102816082665643) (lf 1810525) (lf 3187075) (lf 102816082665643)) (node (lf 104465954168982) (lf 1612349146718330950) (lf 105565599039546) (lf 104465954168982))) (node (node (lf 48929945346057) (lf 864796144030826654) (lf 1024085) (lf 48929945346057)) (node (lf 1351717) (lf 5436465223) (lf 3309873) (lf 1351717)) (node (lf 8707709976289488486564) (lf 139103322218701) (lf 102264782405656) (lf 8707709976289488486564)) (node (lf 101717107974313) (lf 15638257893) (lf 125357211287616) (lf 101717107974313)))) (node (node (node (lf 1679533) (lf 12819341499) (lf 68726792478821) (lf 119861129461846)) (node (lf 837756402579759250) (lf 9445602263833815416992) (lf 1711436585126035516) (lf 837756402579759250)) (node (lf 100616656707747) (lf 1744981) (lf 3490135) (lf 100616656707747)) (node (lf 62125695672361) (lf 1008928926440472734) (lf 123156577386536) (lf 62125695672361))) (node (node (lf 117108525670547) (lf 106115557138589) (lf 9298240007368015970476) (lf 138553498501216)) (node (lf 10805829787) (lf 1630279) (lf 17249050817) (lf 10805829787)) (node (lf 128104447402121) (lf 53332287348821) (lf 3457387) (lf 128104447402121)) (node (lf 101167217803412) (lf 1876069) (lf 102266795671606) (lf 101167217803412))) (node (node (lf 100615985504407) (lf 4362592287) (lf 13577312605488510992464) (lf 100615985504407)) (node (lf 53330676293657) (lf 1053962173398221003) (lf 3162383) (lf 53330676293657)) (node (lf 1053937981860438178) (lf 68725718605909) (lf 3416479) (lf 1053937981860438178)) (node (lf 1515577) (lf 128108608413863) (lf 119859250413626) (lf 1515577))) (node (node (lf 101715631349911) (lf 11806208975238779568160) (lf 696373) (lf 101715631349911)) (node (lf 99517413499043) (lf 14027448519) (lf 3424567) (lf 99517413499043)) (node (lf 3154468903) (lf 9298167940976811344076) (lf 117657945423896) (lf 3154468903)) (node (lf 12953526455) (lf 15638257833) (lf 138551351017536) (lf 12953526455)))) (node (node (node (lf 1695903) (lf 35738222026797) (lf 68727060930605) (lf 128657222615126)) (node (lf 10537361557) (lf 13624713411) (lf 141304224653533) (lf 10537361557)) (node (lf 100617059360931) (lf 14295793812) (lf 3318163) (lf 100617059360931)) (node (lf 864788446912544936) (lf 12986944728738600517712) (lf 131952670539816) (lf 864788446912544936))) (node (node (lf 117110136316053) (lf 139100905971885) (lf 7584211047) (lf 138553766936676)) (node (lf 10671579287) (lf 118211393151171) (lf 17248821441) (lf 10671579287)) (node (lf 8560118009301034123428) (lf 1794139) (lf 3375473) (lf 8560118009301034123428)) (node (lf 1396149973103861798) (lf 128108474179749) (lf 117659958689846) (lf 1396149973103861798))) (node (node (lf 118208171532435) (lf 106115691405495) (lf 141303419363565) (lf 118208171532435)) (node (lf 1008911880453079196) (lf 13758980293) (lf 3424537) (lf 1008911880453079196)) (node (lf 12684992683) (lf 123709890977997) (lf 3408255) (lf 12684992683)) (node (lf 35737953558569) (lf 127558852591782) (lf 128655343566906) (lf 35737953558569))) (node (node (lf 828750302635278472) (lf 106115691389105) (lf 17181769912) (lf 828750302635278472)) (node (lf 125905692598437) (lf 14966972619) (lf 3391803) (lf 125905692598437)) (node (lf 12819243183) (lf 53332690034775) (lf 126454038577176) (lf 12819243183)) (node (lf 12953526453) (lf 16175145129) (lf 1835104) (lf 12953526453))))) (node (node (node (node (lf 1597603) (lf 12953526425) (lf 1630363545428901930) (lf 2064508)) (node (lf 50031738707987) (lf 141300197728441) (lf 2072763) (lf 50031738707987)) (node (lf 1026919682631049378) (lf 62128917192783) (lf 3440961) (lf 1026919682631049378)) (node (lf 12819226791) (lf 6376087639) (lf 100066832859176) (lf 12819226791))) (node (node (lf 10403094675) (lf 68723839311917) (lf 139104396091621) (lf 126458467762266)) (node (lf 12684861589) (lf 125907840311491) (lf 25636487230) (lf 12684861589)) (node (lf 1035923583082487970) (lf 1540282755513507862) (lf 3359079) (lf 1035923583082487970)) (node (lf 1482805) (lf 141302345490593) (lf 117659824472116) (lf 1482805))) (node (node (lf 1237015) (lf 9298023808193998979228) (lf 132507192090855) (lf 138554169589866)) (node (lf 14966841503) (lf 1663051) (lf 3219847) (lf 14966841503)) (node (lf 58827831877675) (lf 14967087323) (lf 3506545) (lf 58827831877675)) (node (lf 101717107859607) (lf 129757741613220) (lf 128655075131446) (lf 101717107859607))) (node (node (lf 963870386419859607) (lf 864796144299327662) (lf 9445818464106941382832) (lf 963870386419859607)) (node (lf 11476967587) (lf 15906480325) (lf 3211559) (lf 11476967587)) (node (lf 12684992677) (lf 123709890928845) (lf 92369177608216) (lf 12684992677)) (node (lf 31339638497305) (lf 62129454243881) (lf 117660629778496) (lf 31339638497305)))) (node (node (node (lf 147339658756124) (lf 1414164371881812010) (lf 68727060930667) (lf 126458065109076)) (node (lf 120407060603027) (lf 9445602264933595545776) (lf 138554170359994) (lf 120407060603027)) (node (lf 56628540203047) (lf 132506252353741) (lf 3211601) (lf 56628540203047)) (node (lf 1450033) (lf 122610245099727) (lf 116559507521576) (lf 1450033))) (node (node (lf 99516071190675) (lf 103916399665325) (lf 139104127590573) (lf 126458870415456)) (node (lf 2214846487) (lf 125358017388738) (lf 210014103650366) (lf 2214846487)) (node (lf 89464347826474012186542088) (lf 14899929238) (lf 3506535) (lf 89464347826474012186542088)) (node (lf 103915996881045) (lf 1153045214564941984) (lf 128654940913716) (lf 103915996881045))) (node (node (lf 47832446984211) (lf 4362592315) (lf 1080995317913600174) (lf 47832446984211)) (node (lf 35736342732825) (lf 120410416455883) (lf 3260685) (lf 35736342732825)) (node (lf 102815948431523) (lf 53332555817045) (lf 3219847) (lf 102815948431523)) (node (lf 101167352037526) (lf 1612349146718330918) (lf 1523770) (lf 101167352037526))) (node (node (lf 84628054252200188107210772) (lf 860289795624386718) (lf 1024053) (lf 84628054252200188107210772)) (node (lf 10773348927599370608674) (lf 5302214727) (lf 3375413) (lf 10773348927599370608674)) (node (lf 3288719399) (lf 139103322218653) (lf 105563317338136) (lf 3288719399)) (node (lf 101717107974297) (lf 128108608659625) (lf 126456722931776) (lf 101717107974297)))) (node (node (node (lf 13691617436) (lf 855787295844155546) (lf 68727060930661) (lf 123159664394326)) (node (lf 981871590655615122) (lf 1597507) (lf 17249050861) (lf 981871590655615122)) (node (lf 127004935774371) (lf 121510330671253) (lf 3359067) (lf 127004935774371)) (node (lf 62126769446957) (lf 1004422578034032798) (lf 125355600674856) (lf 62126769446957))) (node (node (lf 117110136283283) (lf 139101174472885) (lf 1957999) (lf 126459138850916)) (node (lf 10805829783) (lf 47834057990211) (lf 141304224686305) (lf 10805829783)) (node (lf 128104984289445) (lf 48934106603545) (lf 3506539) (lf 128104984289445)) (node (lf 103366241058964) (lf 13134568226422339960868) (lf 105565330604086) (lf 103366241058964))) (node (node (lf 118208171548823) (lf 4228341815) (lf 13577312605488510992432) (lf 118208171548823)) (node (lf 10625612834976808796184) (lf 5436448843) (lf 3211535) (lf 10625612834976808796184)) (node (lf 1053944579064430763) (lf 53332555767885) (lf 3441021) (lf 1053944579064430763)) (node (lf 35737953558581) (lf 131407143297191) (lf 123157785346106) (lf 35737953558581))) (node (node (lf 101715631349909) (lf 11806208975238511067168) (lf 1675407237814321204) (lf 101715631349909)) (node (lf 125905692565667) (lf 14966989007) (lf 3473719) (lf 125905692565667)) (node (lf 4228243495) (lf 9298167940976811344028) (lf 119856968712216) (lf 4228243495)) (node (lf 12416639145) (lf 16175145189) (lf 1736788) (lf 12416639145)))) (node (node (node (lf 1695919) (lf 35738222026781) (lf 132507057873125) (lf 131955757547606)) (node (lf 14832345243) (lf 13624729795) (lf 141304224653501) (lf 14832345243)) (node (lf 127005338427555) (lf 120960574849172) (lf 3375457) (lf 127005338427555)) (node (lf 1080961229026328744) (lf 12986944728738600517664) (lf 138549740404776) (lf 1080961229026328744))) (node (node (lf 117110136348821) (lf 139100905971869) (lf 62129856897103) (lf 128658296356966)) (node (lf 12819095707) (lf 127008023044291) (lf 141303419248833) (lf 12819095707)) (node (lf 8560081976655523119240) (lf 51133398212635) (lf 3408241) (lf 8560081976655523119240)) (node (lf 1396149973103861782) (lf 130307497435301) (lf 119858981978166) (lf 1396149973103861782))) (node (node (lf 118209782145171) (lf 106115691372719) (lf 9445818464107210014928) (lf 118209782145171)) (node (lf 1008911880453079192) (lf 14027432133) (lf 3473689) (lf 1008911880453079192)) (node (lf 15906218155) (lf 123709890977949) (lf 3441023) (lf 15906218155)) (node (lf 35737953558553) (lf 1071984270166769830) (lf 131953878499386) (lf 35737953558553))) (node (node (lf 828750302635262088) (lf 106115691389089) (lf 2097336) (lf 828750302635262088)) (node (lf 125906229469349) (lf 16040714443) (lf 3506491) (lf 125906229469349)) (node (lf 16040468655) (lf 6510338139) (lf 128653061865496) (lf 16040468655)) (node (lf 101716973658265) (lf 1080992019110461608) (lf 1867876) (lf 101716973658265))))))
set_option maxRecDepth 524288 in
private def p1823281 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x10b434547ab81420eca3d4c36906351e9e24286148ed3093c3b4875b09511da610d87688f4b0fc424047a383d21e4a3d0c1e901aa09da3cfc29d05ba0aba20ec2ad078d06560ca841d08ad1e761f184808f370fb424046f58f32178a28fc0590de91386270851e8f33093c3acc21b0eb1133e12784a881af107c1e0408386a6020a057c39f073a02bc06b8309099d1e5e127872f84361cba3cac2570cb1020e04183428747030401542db87460b6c1cf425b823a072a12cc25b04b2193a3c9c24f0f23088406a82748f1f0aa418c478d8b6210f42d6478b87060c9a3c4c4450c611e1e319843b0c61097e12f80208f0b0b040104783887a17ba3c0c24f0bc51dfe02685668efb10941e3477b87d60f0a3bcc10d0dd91dde22383d88eeb10ec32947738bda0fb42f7477186f6011c197476f80b20cba3b6c3c5078205a4081476b8d960c423b4c19904e51d9e02c81cc8ecb04343674763810a19423b0c5e303ea16e23afc5fd066a17da3aec66f09491d6e26485648eb306640f182728eaf0fb4300475584ae06fa3a9c55d09491d4618182c28e9f0fb41ec42a185520a823a6c25b04b213323a5c3f108f91d260fc847e8e8f120c30145038332140a271c20708fd133e26784e28c471d1c31183870c2d1d1e1bf83830c291d1618e829b06611d0e125822104e51d062c583e90be51cfe184830709991cf601f823503651cee0c2818901d51ce618082fd05411cde06a83a08e2f152c38b455b849e095c2db454b8952156c2a547358ab6172436e85c68e2f173435685b4882f105c32284150c75156e12b84a88aab006c1ca4549818a019229dc53b0b0e077c2b3453b83d207742b54417881e105c31c45238aee01342df451d8a360de418c451b863a02a418c451980be073228ac0030a31039e07385148a3300dc082c1b50366059c082451784960774139451582b6040a281c24b03ba04340de84f104e5003e281800e8033147400c44cf8a76133a285c5550a3113f62aa84fc89c3156c28b40b38a1602ca26cc5230a35134e291851488ef152423b40b389c202ca00cc4d90031003e269800e899f133c007468987f61a220f9c1f30e2d1cce0fe86aa8e230b74388473187f61202397c0d503ca09d2396c559094d1cae23082f908d1151614d83dc8a6b151429a45338aaa14ca26ac4d500310e161c284a889a3003c28e84d0898b0e1c1924001898a00020b8c17102de06f2394c027013a011237cc44509491a961fd847c8a4f1be4293443388561a92218c431002a10ca393c11b03951c961f486de8e47194c253854b849e16da295c12103a509a606180c7065d099e134801b04cd0f4e1e9852b0a96157c253406f80de03542fe472185860bd418184628e3f0dcc1b8801686df0db41b780168e3b0e041d182ed06490a1e143827b03951c6e063826a8e3306d40d880a700851c5e130805503991c562ee82210be11c4e0ee824b037915361fe86da89ab153426a4711853a0b4a387c07d00fe0094034445b8332116a292c54b0a4913762a584dc8e1b12ec34d470b89761a5a27dc50b09f51c2637384a48e0f09240e5470587da0f6a2a1c5450a851c0e07f83ef07891c0612784a68dff01340ef86e104a61b8c0df46fd87d60f0237dc69f073d148629185208ab3156437cc55b0a791bde01e807e8deb07e403e46f388720f32378c0d5073d1bbe08683ce8ddb094c35686eb837a1ba62af84f58a9613d2373c55f0dcb152c29546e38a2a148c27c46e1809a0c9a36fc19908ad1b7621d84a48db7080423e46d982420f8236bc24f0d0114262b282750993132428446d5888a0f32369c38309491b460f881b08d9f11141e7454f849606fa262c54f0989133626680188d9b01340e044cb819a094413b44c3843609d2166c4cb001d090e0a3814b06860d040418087059a0b242614241849e12aa11dc2430022090211cc23b04711b2e17182df07811b26225811f07b51afe16086be8117022c1a546c785ca0ab2362c3dd08960492361c6050b1a0fa42ff44678896119a360c2370365197e225865e8d7f11241ec46bd874e01f235dc2570d411ae60b380168d6f080c23f46b5840611f2359c109039d1ac61e0849d06311abe1c186ad84a612a2289c54b0a251aae11681b08d530a6c16246a783e21202352c429002d13ae26484ea8d4709740e646a1870612a234fc6790a3d1a760c380208d370fc423d469983e211fa34bc1fd08fd1a561c4832e89e313c42ad85048d27031c13642f189520bc42534691846e07ac148468f8556005a346c1f103991a2e21780168d13081423e468781ce05522a9c5550aa51a1625e847a89df19e4277468383fa11f2340c37f095108e611c80168cff12d423f467d896611fa33dc201090104f607f813c8cf3156c2ac4677896a07d423e467583ea11fa339c3ed08f519c6257866f8a26152c2af466d83fa12ec23e466b83e2073a334c4b908f5199e1728016846708cc00b4665878a0f0c173842b002d198e1e283c305ce0ab232ec3030cb9198620684048cbf1124010465d8316008232dc4f70a5b151429646518ca2000232cc04d037d195e08681bc89af0f1c1e083fb0205133626b84c7801e131c266465588720f3a261c001001e130c2a684ca8ca7095c2534651803213142a784d68c9f135c00c464d80b20cc2325c03d0639) (q (ReplayFast.packedGroup 6 0x234c1f0431191b2232c46d826f003e062c0be83110976119246dc8d9097619d246cc2cf119609ac133818711ae236446d8389119a0c6c3358687006e019246dc4c111b52366465826b11ae007c13388d90972236e34c88cc91b30dec1ca83fd07e21aa419880590c0e11ac2ec85ed0b2e18b42bd88b7916e133a465c01d1195235e167801f00361c4446ac34b012a0c6a469c29b0585234632384450c850c4616f8310919f043432a4095804e025213fc47f04fe0eca167c485059d201640283ac848b004c00a8244919b221431e84730b6503c607888cb0042060c34e88c9077a03aa465c0c7017e0d2c244871091931214463c8bd0c0d230641e88b78eb61e8a20bc417116e18f245fc3b70bfd22de323840d0c9122be2cb86370c72170c41e88ad8dce1d9236cc4a9094e22d421e88b6859f22b445742b189921d4213ec0c7017e0d2a04ac09d012903c600e848d003e09bc13582b101e20ef415588c5090a055e303811588de1692078c01d091a007c137826b000e000c1578013002a0b7416f80950696122424283050db2055c13e860707fe221408a80f101d509f613e84bb08fd0ac600382b1077a22fc167841c917f0ac41de848d003e0074003826f117e107400a88c106f612240ab80eb021212141f1860708da1844367860e918b08cc461c1eb0361230600e800700060d2c04a8013055922fe1de801f000e122409082ad01d600540ab48bd88d617fa13ec28104fa119245dc639088a18da45cc10d0d9d22de31783830c3522d630f83830c6522ce32086cf0c8922c60268570915f18f423886128563001c15848ad88d611b430648ab915622b42b983390c1522b619a83370af122ae30b8609067615d2454c46d0c11229e42e83ac914b0d9418d48a380fe1cc400648a185be0b941d9489f80ba0cca44ec64b007a0c6c172871f047e03ec0dc485190a209da44dc3ef07b5226622e83c2912f0c7428d8040912b0afc004489384c60994010425f84c2097a448c44b0041223e2198462911b005c1558318833f05840cf488b85ea0b0a444c86706351f4e07c81b4846b040440683c6846708d411947cf86360c6405387d28e130ecc3e783aa8d9f111438486ce8ea306643d044cd87b61d441ee415382a60082164c2c90999221e1c385fa910b11ac441c46f0b5518ae3fa862a91030e941ba487f86ca0d8400b487d81460aea43dc169036d1b6618083050db121e638f843490ef03fc3e883c505ce203243ac2530be521ce2e0810d0c5d21c612981be85c30ebc1d882e1062521be0b581690371210e0e783dd10860f6a436c32f10d70094031486983120492433c36706d6005a432c4ad10c71b9c1e7486183e206ca14fc2fb053e0b4242fc00500c9212e05e884a90bb028406c485b881e16ba42cc3eb07b5215e22285ae90ab0174004485380421b240044851819a1cfa427c12307b52136180869c873b0cd41be839c909700a404a484983be092c3c8484787ca1812422c057065d210e061865c90830624010483f80c20cba3ebc2710fad20760ef881c86ef076c32c437586ea004c1bb46fd88521bf241ec445094d0fce22583f290470bec41147c980521f2241dc25703791c6600180f90e3120e61fc87d0906f0e0c36e48358006010240dc7191036000c0bb483387ee19b2418c03d03fe06d2417c31b004a0cba416c1150395116600180448883110422c482b800a0102414c34f073d1e2e19a878a8837106c16648278abe144c193472d88761cb4392482586fe1ab2411c29f058920860fc8480832f064c0cb481f87da11f240ec2530cb1206e0da80250e311a1e01e831a82f309740f58011103602740508217051a122c0bc86870361206e0f581b29033103420148178b6a1d942ee4177839e05dc0e6481581521b1c0028042901b06d40d880a71019204e0d88811845e08c400b480f836a06c41e183c5014e0b9c406c16b002d202e1fa867a9013062c137801d089d201e17480ab002d20161a5848d016a026c04a441188220b2420143f387e604641ed47f9806e00fc04b435783ae06f2184c30906ae1fe2401c801037a06fc086804d0af9200632b861a832f065c26647ff85ce0aba3fec3870949058e0b181a08ff708dc13f80a103651fe61c1839c849b0e1c36e40b3810a093405941d380c2074a359c0470d651fde1c383268feb0e1c25447f386fa0c9a0bbc187024d05be0bb816f04e51fc619b86e08fdf12e434d425183ae094402881be8987075c12584c28fdb10ec25347eb816e01a23f4c3f509011f9e23f847b07f6082a13cc1b504f206da04cc277013209ca3f2c25303791f8e25e86968fc3015c06e47df8282050c0bd81a08fbb082423f45178332145a3edc07f00f602dc06e47d9817603723ebc3830e2d108e2128423002d1f5610182bb807a06ca15cc2b90576194211fc23d047e005a3e9c2e7002d1f4607f83c28f9f02ec06c47cd884a108c0d881b5014e005a383c4a702121c1a3e5c1f103951f2605e80628f8f0c6c18e80ab0d1d1f1639e82328f870cc418086a88dfb0aac37e47c1804a01023dfc4bd0ce91ef600e80648f770ecc1d782f705be0c4a3dcc3af07620b8417a83128f6f0c6c18e83670f6b0a6c15747b386b60c6a3d8c4850bf51da60f187688f5f12f433947ad894a1b7421e863e8d170e341c58020885b) (ReplayFast.packedGroup 6 0x1f605c80c300f91b3630788d70d9920f602980088a13142441e486f8a662062383c86f10fd193e05080a30365155e23586128a1f11ac31043a18c021be4301430d8bf20e0c2fe40cd8a1e193c18680cd07410bb617683cc8aa311142ab85510dca19e438383ce846b005411a48f78bbe194c2e445358a6a15823e6c3bb0f9906e601c81b88aab0ee4038435d895212942aa843d08390ace1ae82b291eb040413748df82ce091a46bc58f021a16ea459c46f0b5d22be2ce86410b92043445948758c9211ac31d42938b4a11d42fb428d852611e414648278abe13d4411c5cf0b1a18042dc87130bc501c62428071082e0aa4463481b860a113a40bc3370ae11b362dd86cd0ae5201646b85d8900323d425247bd89521eb436e85548f5b17c435685c680e312340384415882a180a3c9c8cb09491c462e382530be11c3e180830507c118460a780ea8aab21d42e4441d8bde094c2e243d38b8617b412988ae872316ec23685ca80e31214038438f803e1552038c071118d0d26235862c853b130423f4071890a01c204ac5870eb216da038c3fb07da0fdc1de8095055601c418b829d02ad0bf60f082570dd6194a14ec3e30a4a0d6c26086990d6e11fc0ea848905460d1c196832f056a011c46582330b12176c2e685b5021a094c1e9423391961c8c2af84f50eaa16e2038c157012a0aac1de807103fa08cc0d84071812a0fb41fb83bd00e20a7417e848907da0c6c343803f06921e4c1c8838f10d60b14198434987ee0aac2a5868707da0fec1f1841d0691152e189801d05ee235220ec2ab063600fc00b80370d0e0fb41fb83fb077a0f8c402870906f611e430385cf0362152c10c815d119600242b080eb0a860424459835f0d9e103c2cc86df0bdd0d7e2f885c70c7e140c2cd42fd80e20ef41fb83ed012a0a741fd83e310461224388801d05fa0bcc196831b0d0e00fc06c83ad0693130423f81d50547232c1af855f09ea1b943cf88170b72156c32c8570853b1a340f881b5007a00dc244869909820a7447688df00c90a76244834910461c4419687bc812b0ef4038841d0912025415141f388f207e4384409585be004c14e86c707f60fb41fb83bd076a0f8c38781fd036206d404a81f30c221e4e400832e83e700340f98043004e0d2c308c37b0c22173c12b85b8812b07f447b809510351c3e00983e3048a23ec0db81b1005e009c0ea847903e21c241a5837b0dce1c5c2af85650dca13242d988170b7223e42b887930ee61d942c541f383fa1adc144870f11da01f204ac68d03e6011c04a87e306f6181c3af86051152209c3d648fd8c06233c2c6475f8ebe17e247dc1b70362080c0214713821a1c4a46ec75b0e0122fe267878309491b9e45f86e711b923e62ee86470c6217c42cd87a30afd23de3b3881a8f031e042e748f58952236422288f091e70c0416248df8712235438882fb06591cd639a88df0bb90ebe42e83ae805300a4004485b90b616c2478c5db049e17ba476c0c511d923be12985cc91db02f41a548df8dba177a1afc8df0e020d7c2eb47838f0617ca475c61d0dc215fa3cfc5d30b7a179c125879e857323ac2dd410f821e013c15c48eb84961792089c11301d523a600d845091cf03ec0d848e588d6170a471c5cd04a616d2470c0250011237e2f386d30bd51fae00b8035806a002228ac07f0a2a1fac03d48dd8bc2190c32385cb088a194a05ac34b075a02d446a48db8bb2093c2f648d98bba093c2f848d7849617b2038c48d00e1232e465843d087618fa465c641088a1912408c3f7055d0e56061802086bf1b4c2e942b386be005a038c2b300e20aa413cc485082d099e05480ab036d01c615983bd00e20b94408835b062e0d8c46b839504ce09e40ab4395877a055c465839491af0fdc15948118d8e01c20f7c1ef036912fe0158008872b099c167c4c10d310ace03882b306c6231a159c07105ca0aca13fc4b50ce909ee25a84e280e31224038426f902206da038c48d00e103c6373883c80e3121425f82cf00e20ef4078827b05520aac1fb83ed11ae09bc00f80090e220c4c16288d511b20e5425e827e91b30c6c012833091af055c465c1eb0f8a06c213dc4bf00e20ef415181fd036209ec34b46118952157c37288bf0b7211b4308860f0eca163a45fc6470b96190c3b2859e902f176c40b8588853b0b7414e82ac9097176c21e85de9003212c1a54095918a07ac16e81b5012a0d2a3cfc5bd100216422d9c6330c5e18c42e088cf0b29149611981b6897f1214167826b01e205f40c18071077a105c15482ab00120c6c01b8035047605b400b44658b4a1d642c644178c0e0ede23685f686ef103c3014311806600aa167c01d0e2209f2151c1150c2611d42d94071891a121416788cb01e22364188837704de202400f818711ae01c41c488d3097a0f8423f820507fd01c6465837704de007c1ca831b06f605f40c3841704920a8c1f1846507fe1aa4102833108fe21ac038827b0faa04ec2d280ed0952157c29283b708de18f2232c8cd0d0e0c6c4358037112a0cc21bbc37706f60a8c0fa867504f6105c12483e30952157c29288bf01da06c4466437791961e7c46a431191b2232c1248311097e236c137801f0316061c46b837b0712119427187e3110a0dda42bc8570b590dde32385cb0b6618843218583088a0ddc37484ae88cb))) (q (q (ReplayFast.packedGroup 6 0x253c18c871f093a0f2209dc05f0b1219ec485848080e301c42e041358e46238c25340718b4215ac2db87970b69017e4a784b3096a1cac1fd847907ea017c0ff807100b21dbc32687c30602146c1b187d90726147c134813503a101c61f184b500e21c7c18c87c3008e120c48888cb09ee13d4296855f095a0dec19682b5079a10742534071896a01c4198832d008e0dec241891880e300543da807080bf253c02f807189320c6202fc3f5129e11e41fd87c311e604ec02f871f0942239a02fc94f096a11e41fa87c300be01841b8832d09660c6c01f8071047e239c00b407185ce0a94038848700120e4c416801f0e350dc614d86a90012007c416848704d504ee1fa87c307f623cc02f813b065a1ed4009837100820c6a09dc3fb090a0fd43e188f300c2253c23c83e3096612d4395837b0726007c09d8499063504ee02f800b0082004c00882af0342001c24381070276042424188cb122a2194255857c90cb1b3c46c8864895723c431785ad0bb612ac397c75b0e5d253e23d847f0fba0fec1fa8201121707dc27388f30f871f0c19748f38e7a225e00e80c510fb1aa4196473d90d6018c18d800506e20aba395c3fd09d312c423d44e7863a225c012800508370cbc47983308833013419c87f286a7106420d42838a3e0a0c3b342878202005a09cc0e5099903461a980d082670cec2fe407d83f21f543a4803d10621204099813903960a1c03e807e86970fd408d407d80fa2502045c34b0116023c010811f0011117e17d82d2870307f439e42b7807e080c43e807e82ff044400f817f0ed6117a088c72b1215000608884e709d2000400c8381056e0c924a6c10107850fbe1f787d089a7134c19443d987d60f62428c0e90249201604c885082b7056c0aa45c3900a170a4a5c0d50ae1252633280fd002d184e1f682fe8573174415c861290f7159c44e85868e831d042f64807900e21ea3bec1010ef9251e3b58462928b03dc1e141e38bc616e428b858c81a7034c13a40a583c6159a050c0dd0142029418d47078d0e00f410187070406192c03884809087002c48146f38de62122393c2c305fd0ab6331876d02060054156411b823607dc4218726928712cc23d47f18ba617442da87f10ad924ce49985e49283193c06e42b18bc6163415885708e2313d438846c98d92008249fc5f504a6172a182c301060a0f6232ec17f02f60f6a0c2c181030a0f6a29ac2ff0d3a19741ed4403880614d4253493d85860f7241bc2c30311113e2fc85fd0c0a20dc301418987ba0f640c4844e9277094c37549398c0610ec3024937881a180a17fc3dd10820f6217dc2ff05f60f62181c3db06060f72495c92b0b050f9e1f386de86bf190c2fa85cb0b3e0d7c4898935821a1baa499c5e70b6e1fc42b7424786ae091a498c04d0add24be003876c925b0fdc334492b88d615ea494c8cb094d05a61e2816907811cc61048730924f0814398492585d210d2486c05903f224343b34923821a162a3c8c5e10f2217d2490c3fd0cf5247e1fe8588923b07dc398446988d2117c0bf819c8f5b1eb420e84a8867717dc19d85708f5b1be43d6491b84061202477c1bf0eaa23ba481c3fb0402240a48cc4ad0abe13d4488c5b91222178a352c1f70d49245e02f8008922b17bc36785f081e303c436a491383ae07742c2491184a61694388c1d7037d0f2607e83c8895b12b420e84ad0df21c42407c80f0c0122e62f7858b117217c2487c0fd0785091e0b58246921b1a740e746eb8dd6129a485c76b08d1033626380cc895b232c256490984ca016c34643578026004421a42518022040433240d181a20e7a087c1d709ea144c1288357037e043c192450f8a1e1862472c8e50b95241e1fd867a920b11ac2f6490381fe1c54095c143028205ec09549018b161f3c2db48ff8af622742e148cf88e217fa44ec6e10dc619223ebc4bd0d111cb6206872c8f9f0f9c46741ff83fe227219ac8070f9d05e6118817883e707d40f94309866a0c221cec34f0739083610687d68f9f05ac3e7487985d221e2091c1230f09182e138860a86c70d8c18c4815862e2052403c16b100d23a62b284c90bfa178c2d287970ae1191632088cb0c891d9632d8764901f18141f3858c8f23172c389859e8e2b03e4407460b8c1a077c2b446098f2e1d6c35042b9857216ec2f2857303be182c30485e50b7615cc3c886f389e21922373c1f108f919260ef871487630ec41d580a5016e0362306c1d703b615ba2efc3490c69155e2ab860c8b130824240454b8eaa161a119c4850465149e30c84730b4d10c63ad8796816b152c05a4233846618021b0c1d903ce15aa119c607046604521afc43d0c910a8e00e88e88467105c1b0855506320f8c480836107f623ec20b85550bba1224373887f020208d41e381d503fa080c20582a311960cbc1968645008e0ad41af82330de6149c2c4436191fe080420b88fb091210c403885dd063211fc1b0887f0bbe1302480c41703e2231c47bc555046a21fc18c4037806e0022456c1270f9517761ad831886bf0d7c2ee46458c8a16742e488ad11ed1956335868d02120924078865491ff23ec1ff4515807a080c28a48fb8c0e0fdc45e48d7800a018a3e2c7e30b49177e3e288e68b13176c2ef85dd0872177c2c486df0b9918fe31f85f10b8e1c4c2cd4715849619621afc71506bd) (ReplayFast.packedGroup 6 0x14843c583290fe20c2429182b5069e020c1ce839f060e032414888090e9e232c05785c7028e08aa057c6e111d6090c057406780ba121c08885f708da11d430b85d30b7a019c138848509061e9c311861d069e1b7421d855d09fa142c29980830682051c20882cb0455019e24385d304ae044402e86170aea22ac22985f70bce04f413c86d90c4618542b1834f0a42019a09ec4870ba6095c1f6813d0906187209ec1df01aa10ec3f686eb0aca0424264875104ee16440c78201027906e607f83ef085a127c0dc417f8af202b42e084f9009a134a02ec5f9096611fc02e817f0f620e1c1f68907090e07540f882030b72173c0e885e282ff12cc0fe823703620eec0bf84a280bb12cc2418485090e044435a86e70d0611f404081d503860e1c2f485d50c5201742df87ed0dd2153a0e1c48703860dc20fdc3fb0db504463028111119e17da088c41702220a4a0cec65b0cad05fe11b836d06de040429283c7036207ec40a411187ce109c41984b107ee0944187811102fe0672115c4c704b21344280822b0422021421f41478826051c202443f859a13443a684d50a020524115820e861f12dc1b7846909460c3c11f442f885e25321f2c10906050f7625a868887470fd42c4434584220d1426c84fe86070c0c1ee84cd11a624ba176c3e5087e0bb422a437d803a0e8a194c32506520df42914545807602ac18d44f785820c1419644f3803a007c13544ad86ca09e2255c46306361e3c01a444d83e205dc00d80c31159063632780da82a7008408f8153089a06321edc11f0e760f6a250c2bf08cf0cb41c582b986620ae4196446390ce2232230c02108bf0e3419780b70759112e18d880710f111261e183c102021a3a21cc03f06d60c6a203c62d06fe189219fc4b50d050b9e17382e9063109362bd83e90acd084e31683e90b2902be12685630a420e1c2ae850b010614cc27e843b04ae084c057833f080d02be05784130809014e35f832d065e014c02b86c9112910a63d5870881b3193c06c43e7884e20e21ecc0e502490f5e30c85ed11fe17621e4c1fd0cfd0abe157831c8747007c13643918dca23f21bac3270bf10dc60fe85e28387173c2fc85710bee070c2dc4363926e17fa1aac43907cd0d0e3fb83870eb90c46188847e866f08043d2431189020ff426043018f860c7217fc31d05ca0c6a168c05700a6214a15cc32b018a0bfa03fc203056e00f409d807b00fe12d43f042318406147c3b380b9128108363a7886907b9074610681d104620cdc2c787790c1d08c62be87790acd08362c887790c35074637f887b0ef215f20e1c337113906ae18d831d05560de20d0c5550bb904ee15b87070c961a1c091c2e506f1037e0088378815b17ac2e085790c92175a037c5eb0b2a01bc2bc40938aee17a42c9806f83d201ba047c6af0abe13d440e408b913a16ec06a889d0b7e08341a786fa8103156c471405d8a461852021c0430152128a02dc4a7094a016c1c385f880b716fc12985e8805700ac07c83f10cca001c1338663007e0c6a015c3f10d4e00ac02d82bf0056016c14d87030d360fc41e0845d10b2049400d8433078a12c415a808b097219b43d28203035606b406f805d091a181c23682b880bb1d7c1ba80ad01020174454862080b70fc41ec81a100b5022e01583f104a21bf4154851b002d019e2ba86170de2179a02ec5fb070e0c9428885130a16157c1a1805d0d5a16ec1aa85ca80bb17d41aa85e480570fc4483805d00561b9c02d888b0586019c092830280cf1974233405b8d8a0f62015c05d07e20024483802b003a006c033830100b6049449e40678056006c00e84b100ba0fc4004890704a210cc00b83c105ba0b0c3bb83dd024a2424049848e805701741f8890704a219b40198067005610cc1e088d30e42007c0ce406787b60c0c448403387b21124309402b87e2002401980130962017448383d70f3607c4101812500ce007c0c2802b011a023c168848f083e102202ec3f100121afc09d805d05fe008429a88410cba06140e8840b084e10cc20f842908be0fc433480330246042448d866d0f4a075418880470f920cac118848f114a022c1a68391038617d423685e48387094c0e184f30aa60d8c2e8846d0bc10d8e3038221092908c61188216862300ac197808f07250746231846109721daa02ec3f10d7e241c128866d003601740ce81d104fa0c043b5888e82770fc400483db07ba112c3c2805d04fa0c04219813a86030224188427d871a0cba09dc3f102761e920e8c05d07ae049444f80c70d19024e02d80930d1a00ac13e80330ccd06862a6845d0fa104ee3bd86bf01f206b4004813b0042112c32e8946827701741d1832e82631ab412987110abd041e18d831d05ca0abc002829b0e8a018c062832c80e32334020c94f0932010202fc5050cf2141c27a87170ee223ba020c1d100be16244a7848103ee12cc09d800b03aa19ec25a872b06320c6c242810702620a6c16082af00260054020882f06f60e4c00d81a1027e042424384830f7a157c2b284f5099201c43f281bd04ae1732098c331065a031439e41078262041c2a282ae820f004c00a80410006041a0e8c05f129e074415582a906020c6c1b180fd01e61faa1b1c49707850c0638f849d121d04ee02f848103ee16244a7813b03a21f0c24c831b054b225c43541d180be)) (q (ReplayFast.packedGroup 6 0xfb41e388df0627085c124836c85c70c4c171801509ad025623f8075012a0dec1ca409588fe07543a484e307da1cc420884e30c0a1cc41f68749008e11fc04a848703aa104c20ac35d0abe13d40e081bf04a6248c20e441388de172a04ac47f03aa173c040835f0906232c257855f0aca13d42648755012a16821afc08106be11bc208c5ad039a16821cac7b906590c8625588350641062e0c5839487df1b2c1894355881e0d521f3c58d06c30d842b481e10b410e1636f85590ff9079e41e81e684ab09541c242d1871a20fa038c92100e10a26022821684bb07c43d2422d8dd21aea0f5c367063505e615f82c105a1056e20a85fe81d308b40bc81eb04ba1a8c0e580bd042e0604074815b0d5502f614480bd00050a2601480bd012d09161d1807e83df156436f40dd835a04041df8867064101ee1e18449020203e4184405583e20e8c3a4803d03de1f54006807b02ce0adc37b8055002e0a2406e84b30489030e0f881cb0cd6030c42f43df83e204841ef40f58bba219c24780f502a203aa1efc1cb0cd60eee061806486eb0dd424743af8fc60c6421c870903470b7c046416d82a205b4075817b03450e7648b87c287230e3c38d812683e7128c05381f305ef0c4c00e82f7075d0d4e1f481990996026440284d506a6116a1c0c42308910dd634a838906b623b446a4091807610b41e082ab0552024400b42f587861124080803f06360dcc43f848e812325140184089811212fa046c31305ea0e2c196405f8376017a004c08d001102260448008808b0244004403180620022013c027001100160028044812f001404b40038006025a031c00300c50196001806480d3000c03443718b0215bc2b387590ad90dbe25288bf10950b2e210841f05960cce199836d86be0db43c185ef0b46162c2db81d912690db61b6891308de07342d6436d88de1682199c20d08de24fa106c20d0b410ca636f85e2864f00ec03c43258b720c3e458832686130dac25543078a7615bc2c581e10b6d0bf607c80ea8597108c0128381004a108c210841f0872130423d83b90a3501be32085db0c4e16642be85ef0c5e066403742c98b2a0dfc2c942918af20dfc2bb417d852a05f4148411381e6044a0cfc323073222d20bec17d033d01fe01e8203001a0adc325807f0a2a0aac15d86b9036901fe03f86b683df00f40f7407f84061a1c03f83a90ded0ac60fc876f0c9a0b2428c82b085931934160876f018e2432158c895065614aa153c0c70a690946242825102ad0a4e246823284b30cbc2fc425184f223dc2404243807a1f6a118c8d108d622ea115c6f90daa0dec15a832c83cb197c1ef41b9837215ac2d081e50b6d083612985a283cf0cbc3ec807883bf024c3024187830e04a20e8c43d127507361e585a30b0a1e341298934838716bc2d185b10e5a16aa052c1c30ade02942b441c38386079c0f2858a8387168c0f485848373182c30685a2831f0fec2c48842827b0b2c1644093827a024c2588699026504f627483f10c0216e409e818f09d20fc4241848707fa0f8c411858d0eca180a0c7c4b10d2d049e0e681cb0a92000c093413d827a16920bfc315004904f623980930bfd04ce07885fe822302042e986170aea169c2f385bd0e5e1ab2078c4730b4903262f4824f0ba902be12b85ce81270fdc274408b839a1a4405b818c80df093c36b875b0f4100962fb8471004a17fa033c3830b4d010e02681e10dc21b8c3aa4025804a0a4a017c20101fe0fbc0a181650115009620b8487005e010c1f683fb004a003435b84b5096608c4241806e80871a9c19f891b0016121c088845300ce10bc04584850085022e07f87de8087120c4a1804280cf12140128943090e120c10080438bfa020408884530bf60dfc3de82b10ac90096012871903fa07c4049402587da0fec01281f1090607f404540258cfa019c1fd83ed07c600bc2438483012608dc25a86c103620eec02180250222114c46580af0af217042eb859510e60bf2057c2790222114c2dc80af0e6a157c1c88600815f0dec1bf83330baa189c31482b504ae03c2049c48307da0fec045c48700df04442298081104e24a2033c3ed07f605dc02380670d31010e0d7804280cf120c1f6827907f60f8c0178487096a126c0d9802d0266044422988cb00ce0dec19682b500de137c26d852d0cf20f34478892880df01bc1bf809280cf17dc09988010abe158c26e852100de024c02ec34f00730e7c4a585e2805f019c0f8802f0e3200e41f683fb089a05dc0328699004a022a01cc6a700cd00be03381f100ba1c540578039005e10b4004842f07820a9c00b40af83e21b9c045c49b03650176243805d00ce07c43af827f07da0fec13c808b015b126c34c408b8c4606c407c8177008e120c400855f0a260dd2033c067040619fc045805d0222114c24380810db2157c27a80670e62208a045c0670406017424383ed0d6a1c543af81b9041a0ad404584850c45022e38b855f0a260c942fc406780ce0444243805d115602bc056838301021a842af85130fe224cc13c808b0ae102b604084530bd602b42eb817f09ea0ad42af86d90e0210dc3a740af80ce017445584870222114c0fe8237096a12142418623015e1e1c2bc85c10bae095c33886e0815f188c13888ab0222114c2fb846d08ea1cd42af855d0ac6144c27e850b0a66) (ReplayFast.packedGroup 6 0x11bc2d4419f803e006c39340198032181a0cdc59f08de16120c1c5b108e60ab20b9c59708e616120b8c47b0082120425a820a819b1bac2dc4043855608e2016c043019a0f8c012802d01a703ec243848305e900b606985cf004a03341f18943008600b41ee87310082024c24184851272188c47484a481db23a426740d3890e0332047c29b0b4d00b606683e3005a12d423d402d819a0f8c021808f0b4a00b42f140a58b9e093c3cb8370805b024c2418939014a009423d8487092e12642e783c3063603b401687010436060a047c0cd0b4a0f8c4a180d30bc6023c2fe40d387c620842dc408f8b1a0334049860503320f8c129848103aa120c24289390c0617ec25386eb0aca042c26480d3099609cc111813c808704cc06680250126010c02086c2808717fc24385cf07c60cfc4a18093090219ec35382030e82023c021824d0c09023e2c883e90c3d010e0478633033e0ce4021408f87d2084c0478586819b181c06688bc81bb0afc15040cd81ba241c0ab40198e6211bc2b485a3125a16a406a8453025a120448e81d50b42083404785a7003213d44388047065e0dec35685630aca1484264827704ea05c4113822909261cdc16b82eb01990066283855f04ee09d412a84a705e205cc113801909da066a06ec2b7125a00941f1868509020754303846f03da169415582a90d4e080c03d80dd04dd052e0a5802484df00942b8858d0c0a16e42f1819904a60aec0a5c26f007e00dc1c080171272052c30842bb8bc6173c3a1850700be13d432485f8856f0f8c240847b0c0e11bc15b81eb0b490ade2fe80250c0e11bc0f682a90b4a0f8c23d84bb0d4e1204015802503aa0a3c01f831b04ce12b404f80f9097e011c0df855f056e10743408626856f0f8c24081d50d4e06fc2af85b9056e0b24356858a856f04342fd82b30bc506fe27a81bf0b7207044388922837f10740df85c48567209437487e483db0f8c0f68480847f009428d823e83db0f8c01283c50b4a06b418e416583da240a053c165014d0a2e0e384be83db0fe40f68876850f0a1c46240fb804a03d407d4013804a0aac00a80130641052e08486ea82931afc32f884f004103ee2168025007e03ea024c149029601220d4c02501ea0c6207dc0fb077e0c7a05ac35b016a0b4c179801d07560eb4145885c816b0d6c05a40fb807e03ea0c1c4ef035102fe16082bf055e0b0415f8183017e0fb429a40bf90aa02fc25f41838582060a157c037030709a4010869d03060bf214ac12300fd089614a85f881a7089406942ad8c76024c31e42a78b1a077432b41cf839e18da01ec03d00fd0a7e086886309490a6e0478568852b15c404785e2851f0fdc11fc4330891073e23586428397073c1dd81ca836f040412383c680cf019c2d440fb81ea0c7c155823f036d00f601e883101f6222211bc23711850a1600681a500fe12d434c40a18ede147c05d80a0841312ec3a541a3857e068a06bc41f01ae111c244840905ba0a7c3bb40fd87820f0c15580f301fa0c2400b4123841200f415d86870e0e0c742a2812284c30fec43b41db860a0a9a0d3c1a706c2161c0ed8566848f0c5c0c542438b1616dc2f787831269010e2ce85810b92010c30f408990aa022211ec03d031501ce03987c283d707f426041d18f3600ac386820a839b031443582fe836b1c3438584e6812b0cb419880c5012906ce39d84508097007c00d83968093012c0248650817312d40fe8237051e0a5405c87fb01b503961e280e50ed906c62608672831b10c436b4079862e01e401b417d905217da059c04b0165022e045817d04c206320d2c203056e090a0d1c32d06620e3446b417d846e05f40d8418b836a04043e381b2829b07c4353825107fd04fe3b683c50782039422e870481eb1c7c11e871f020206dc38f810106e610b418b83c6814f03f409f405780ae029c25988cc814f00c40a6832d06620e3407a80a710d607aa07ac14d065a0e3402b87bf01ea054e0188319063621741d988a1011905363db847f00ae00c40a6829b102a1ed43ff801311420b7c3848285094623320a6c057063203d61b488cc80af00c402b847b08fe0ebc34c820106ce219c1b483ff014e1ed415f83d5063a00dc0d6861101e9029e1968331071a025643588d7055d01e61ed8460806300c435b8203004a1a1c325803d07520e941b388a30f6a0cb203ac48b02b5015e25988c6806300c4259847f004a12cc3d4836900ee0ecc0d1831880632334002c731000a11ec410809508ce128416083ef00f200c41d28867065e015c053883c80631204250846705820c6c03a803b00620e3423180a7804203dc1ed4079800a12043988821012a128423382c107de053423d89430d0a0034156866301ce03dc07281a50e0a062c22f853502a6123c03a83a7065601e422c8729014e085a03ac32f00ea0eb20c5c66301ee2204363832f108a0f040c58153124905361c4869500ea01cc1d687b305661b1c0b4409592861a14199405988de02a2002c731001a001425984bd08f2025402c814c82bf057c10b414d87da0cca054c5a30b5a168448981cc812f04340e840958d7a0cba002c3ed0e62003423f84e303aa025434a832f04fa0cc41c586a9058a008400382e3000a01dc18e8024800b1d241f68079076602a404b800506d2219c1af814d06da0b2c123831286db)))) (q (q (ReplayFast.packedGroup 6 0x1b42dc8571003201340498483090e24e42e785fd0bf6095c259838708fe12bc0ea855f09ea1e52026c0190ae216e4007815700f21f8c057855f00b6025c2458081009a11ac31540af89ea20742f1404d809a123c2ff80250fc610e4483892d07020c1c1f68887082901e603c85b8803315c42dc806d090a12242468157015e006431a40af8b9e1f8c04b81350abe13d43ca81d5060e12041fd88c8812f24e449687ef046101b62dc806d07060e64007857106721b84289855f012e024c241844e812f0e6403cc0190c0d01b600785f88033003c00c8061844a17f200cc46b02ae02c42fe800f0bf20e0c00c855f0a2605d42b840198da61aec1158938801f003c0ab800f00da0184012817104520094030806d001e05c40a3801907fe139c3e1812f10d60c6c24c87e7090e09c423f85cf090600b4322860103aa1d84301858d00d7095c064400f80da0184012800f00d6120c24380f501f606a418d82f507da01ba035c0610b72051c2c6800f028e01b400c806100d6181403c87e3060e15bc12980af012e15f2057c0250872118c0808015058e03741f6838102960dd203cc0790afa02563cd81eb0ce501e6302802d087a1bbc29685610ca612942e7848d052101ae007806d00320184012806b012a01e4260867308f602bc28d8319063a06b41e382e906f212341a38232815f00942aa83bd0f8604bc435831b04ce06aa03cc00f00320094163843908c60054080808d015e03741f684f700f60e040b48079089502be00c8025001e10e42318015011a0404030806d00d602540f08147005a02bc23c80cd065e1f0c1bd877d078e22bc45c835d1272102c0f740cd808e10541bd83b0815f009421c846300f60e040b4806f08950256012879b08fe062c260803f08c608d4037c2a50f8501ae00781fd0902078400c86070c0a1d5c035810d087a122c05786ea801f003c1e488c6801f0094007847f0032015c0a384c10906121c12c400f918e018400c806d028e00940ea81fd090624e424385cf010204d406681090aba14cc248809500de0afc08381ad006e03ac0a286050c061984007859680df01840368095056a009400c8057028e00b41ff848103aa07f407c8483090a121c0378644828f00940a389070082231a083c1070049046627b811702321a2c0108855065d051e012804102ad01b600c8025006201b4020873102462332036c061004a01fc099802500c201fc036827b02ad01b6012806100fe0064018806d0906121c49c8081094e157c27a882301b719cc1f684990123024418d406d83620cca00cc01901260094030891f00fe055a00cc09300da036c49083fd0032233206dc09301b6231a07cc0e111ca00b40e7810d07a214c427d81bd01f2122c49f846b07a503e63c8846b0b8502560128331012a073419640db80c2024c0368307004a24b41fb81d102ae0a3c11f803f114a1f0c02380db0b0e162c16481bf0abe1ab206dc3070b7217f42fd85e304721802050c56f0af215ac2be82390aed018615b891d001a051c0a980a100c20fdc35381568143009405084e303f20a0a030c153028e0adc0e38157004a07d424082c7036a062c01f806101b60a1c155831905d20f1c07c81af122e0a8415e825f00421f2c0bd828c838f051c0ab814702a60b3a0b6c58308de15a20a9c147004a0adc49680310f7e0b440a9831b06321e3c42e82ab011a0eb41c5802102ae07c401b82af04b5054e15b814702a6009449687bf00620d34433836b074a0d6c1b3832f017a05b4247821f0f820c74154891701ee18440a78121038e072410b82190476181c016846f10b612542a885ac847722cc323421f83e20404409416d804a2474212816d03e206da0b6c425091600943e0823b063a0aa448b80f702d9054e01282d10f7e24b401886730d3211ec23f815309ce068443382a9077a1f0c1ce81c70c2203ac0a8848e828f121c2e78093090624e413f8491056e24741da81df0b1a003e2f1802d004a0c5438085610aca150c26486df0f3211dc30182d90e02157429984fd049e051c200820f043e003a15bc025118e024c241848700820ab613f82598c0a180c2c685ff0bc61e04396422b8916173a0dac32f0cd61a3419880c71099065625c86988323150429e86e50cf208aa0bbc91702ed04be44b87c281df0b943da8094811f11bc04785a281c3167c2358596816320cc2ff406d8976009438581b508f6233415582a9102101ae1bb802d12721bbc29884fb03c2195c08681c101621b942a0819508aa115c16b82eb03221354272850d059a180c17582d7021a00b4377853109f607840e0804d008e11bc1da84eb0a5e14842948533080a0384097806d00d60c2c077837b04b103be1ac839e81c30384077429b8b460e142d3429989ae08f6101823c84d700340d24223844617b2108c5cf11b6093c111417586720c92043c02d0abe157437284fd079e0f34107821105de0a640ba80e3010e1d8a0cec2a304d503260ce87ce80df173c49c806f0a5a158425284a70e0203241bf85ea80df01bc2e78939079a0f3c15a8109065a0cc41bd80c5008e22fc1c9855f09e613d43e5863f01020c1c1e989010e5a152a13bc6f50b1909be1c9887c849b10f41c24239821a0aca06fc01501bd08a61f68132844f1dcc111c4730b45084e01b831a841b0fb446341ed8c6a) (q (ReplayFast.packedGroup 6 0x1c43f187ef00121ef42b284c9012e012c2f14097820601c43f187ef0012008403f848b0f1e0fb41098305012e20da025c0090b7201c41298021020601fc3f18307090e1fbc025821904e621d40cc80e08097002403881030fc61fbc02b804b0d26122c40d80e501821fe418d40e5820600840048217011e0c641f0870f11a503761bd83870bf202fe08180710fde0024010807f065e0cb402b84390f920fb423180bf00f608bc0af4071890e181c245807103fa082449c848d014f17ec2fe808986fe03743a940718bfa018424386070012021c245837f0f7a03742ae405b8ace10642c840219016008410287e88043121c02d810307ea0e8c2458009001600843f780570346046407e82e7006b029c21a402182060fd423d84c100e21bf435f848d07e6147401082a9129200d408b80f31132226a01ac0350111018624685fa80b7121c08183a3001206e41fa848b0b7201843f78939091a016c2af84f501ca03f4005835708c6029c01fc109007d039624388cc80c30e8c00480610b71027e1db8042813b17941a785ea807f1f940e089310bcd0026246806b001203a408a4033813a027c18d4009806600fc00485fb09160d241bf85fb01ba15741d040dd8a1601d61a8804d801e0d02019c48b092200fc004803309821a9430080458c0617ec407804506fe1e4c2b085430b1a178c1aa8604808b18cc2f586310c5e16542078355049a064430b403387ee041a004c03f0922040c03a83ed02360134085825d008a0c0c09080e5055200cc219803500120a2c3d2404582060fb424586fd01ea046c07c814901ba074c019812108560cd402280f082171244061407580ea221207cc3f10902099413181c501f2008203ac03f092207c412e80e9053900fe2fd81030f7e11ac01f834b0fde042c2f680750b2e18ec44181f10f3a015c30c8385091624e2085c3ed020f1a9c08a40e781ce237c10b403f8f7e17ec23788bd123a24b4407803f0b4616b43c685b10b0a122c0cc885b0b5e115c0c8829a807f040c0f8810710ce12ac3e9803f08c5041e00a821e8207121c20b40d781ae1fd207dc19708ad03e616081e481d3122c07440f181e2085a07ac2fb05a903c60c2815481b71204273831d035a0f1206bc66f0989034602b850e818f12242fd40c3898211ea026c1f50f35010e3038093096601340218271004a0da418c831b08520b7c17b406b890e181a021c607090e181c2f180c7008617fc3df894307da009402683690079010e30385cf0bc6031c3f180d10bfe12142fd8093090624e402687d70f5e01ac1c385b904ae12bc2af83e7090a17ec1c387d7009a13d42898325102e1b341b480c300860c62035c5a70c3a187c2de85910c36069c03540d18c0e09fc2f140c78fc603c2061c4b312860da425183b9063102e62f885f30b6e17bc064858a8163110c08586ea815f08b43aa40ad887207c42318177055208d204bc47b09020e941c5838d007a00840c2811f05fa044c105408f83022142045c3ed0525021e01588bc8107124404781ec80fb003c20140798652163203bc84909e21c4a037c2550eb6132a01ec31900de0c6a019c3f700561dec073803d091e00cc032812109ee052444981d2806700ac3bd80e70206059c0b0803304ca0a22019c3f700660524390402f81fe0fec1008141028605ec01781630da204aa032c139078500f61f580d6805b020c27080d08033181c009c5b90ae217e42fe86f30bc5003e00c8013001e09741a5802d07da00f42418487055900f6007820d005b00643538012801f006400986a7007a23ec03b8019002607c4007802d004a01e43838489091a08cc4648603071e0d1c4838555024e0c7c063871b04be181439c803700ca1954300407980f2181421e860080f3003c03b803d004a004c463823d0c4612942fd86010abe1b9400c801303e2003c01683cf02121f2c33580c30396092447088610432085404385ce80ef00f44638013004a08f44838025002610e400c81950f7e00f40f8800f058e0ffc0a6818b08c6005410f8101046a123c368880d0552091c0ae803708121cec15181b305f2067409388a6807b006400981f10cfa004c00c8025007a01f4142403d801e121431184870b9e024c24189390032004c0f8802d007a22fc2af86e50c020f3c084866b0186072c47080ad10c100f604981f1046e12d405c81370115004e00c800f005a00f40ab809309061214243893900ee01e400986230b4a025c2b885f90bfa180c2fd860103ea0ce436786b30685004e04980250f7e12cc1b487a908fe0c640fb83ff00260ee40f9409788e6173c45f8565099217f42f185ff07f6029203cc07702ae121c2e78093090a00f400c800f128619dc31188e9117d01de0ab84870b9e1214241803d003201dc2b885fd0bf61694099818d07da19dc2f140778796173c049893909221efc2598943069619cc113818302e608440e187010eb61e6201ec15700321d24007809309061214243827f0966181449c86230b9e12942b284c900da09dc2d24019801e009400c803d0126120c242893904f601e403b805a80f307fc03f40778abe13d401e801904f6121c03b88230266036c0124077803201b63988132807b00f400c8025052a055a01ec019004a013401e8156809b0094049836909661ea418c847f00ee1eea00cc00f0bf2) (ReplayFast.packedGroup 6 0xce04386068063003c4374029800e0104188402780521e62010c00704d5007e00385fc802f15c400185cf049e1d4200ac00300bd002600680070006173c049860708da00541fb80090bde18bc307848103aa005c2dc805f08de21242d6813b0af9005e353846f0b59002600a83f70126001c2f1801700121a9c0f64009800e178c00b85950006173c00a80930c0e0edc12783f7090207542dc887300121e243754017802a024c30383b707ee12040ea80030b9e001c12780171042080c2dc800908de066c42b8934802f000c2e780150126181c1db824f04420fdc24081d5000e005c2b380d50a12166c23780090b721a9c2c240178126181c1db801507ee000c2e7824f09020754003801702da07c42dc8009021a017c47c84450dd5005e00185cf00ee041c2dc40158126181c23685f70c02024c00b8014803b1b5c2f1401780061e0400680070276000c2e78607002e122400dc46b0bda18b42cb857b080e22da00bc0030b9e001c1a4846b0bda165c2bd88c10c71005604988cc800f027c00b80068023000c2e785b910061d543bf879e800f001c008801b0086124448380d08023010c24880070022241c46340118042001c0218003123a1cc42dc8081037200442fd87f50abe13d423786590ad1004648e85b90e620fec02184910bba0aac005848912721bac084803501f9001e021846f0b4a00542f180110b1a181411e80030b9e010c110824f0332001c35381a10bf61fd42b284c904e607a42b840078006173c0218221049e0ed42dc85170a0e141427a86790c921dd43fa80c7000d0056008801b002a17ec0d0801d0d4e1644013861e802b0cf400185cf0086178c110824f002208f400f80150d4e164430f857507da06640f4861b04e600a621e88dc803f004411e833d0006010c24883070052187c00f848e8053004400185cf0b7210e42318159047a0c1c02185e30442093c01385910ace017c00f827504e624e42cd80cb019e064c207813d0805009e00185cf0b7210e4008823d060e010c2f182210a2e140c282805f0c3619e41f68701070224e200ec1a109021774155835b0f1e1ecc00180310712122405a40158062010c24880030872118c00a808d003a123a010c8850085007e00b80570062006c21c8463002a023400e83810efa16e41f687c3007a033423c8246803b10e4231810105a207c4353879b0f9a036405681b702a203ac1d6811d0d15006e08a8042802f24b4008c8bd0085002604981bb00120754183848100fe0fdc46640098126181c0dd846f001201fc2c285a30b5208e406340098126181c001846f00be06ec2d2803d0012159c050892b095a0a3a004c5e30126181c00185cf109217f2002c47f08f61f74100800507f603bc273400586360c64039803c8007121c303846f00061f1400240038006001438585a4800b00442f140038022178c24385a50e66000c07f80048007122c0018021061a24e400485b90b1a1804407829e8023005c2438010802f01ac2ff8271001216e4129801708de157c2d284f5001216e41298021120e0a9c300401780420024001848b1252129c3d688bb125a0c32003c639047a15fa001c003000e024c463401188d6181a003c4870006181c23685570006015c0018005919217ec24589390c0e02242ef4003890e181c23685f70006001c154878f0a36004411e87310eda0fdc002801b090e005a00dc01505ce0a6200bc731047a181c1bc8251040e00a2008c0030f1e0d34154831d0a3600842458009105612342fd801110da0dec39c83930fc61eb42ae850b0099004600182a90042146c18e882b01b61234243878f000e122c00d826900220cbc13e80c1002d004600d801d091a146c1478487063a122c00487c9016e0314008801786f2037c1738155078e06bc10b401190ce0b8423c82348007008400480170006063c03f841b00c6007406282c50659000e00b80210012000c27387c3025e018a001c017002203dc308814f091a000c01080090e6204a40c3801f0036085c162816b065a0f0c1c983f700090046008848d0bf6121c30380210916118c01340298042002402c4011802e12342fd84870c0e008400480110a361f0c097806300762224010848b004f11bc42b80890b51005e00180210916002401388e110aa0c7418d801700220d941b980ab06d617ec303826f003e055410b824904da249c014847b05021202014c0210012122c1f183f71272129c2af86e5011216ca00bc02711c20bfc00b88f5090e055a013c0210835000e0108003004e00a418040038066123405e800301820cba010c48b00c2121c303848d004224e4053402181260084081804b001a0fb4030803f00121c3403284f703a20ae40bc805303b60e4c05d80c1064e039c33240658206012c1f68021007e0024386869b027e0aa40498607001a0184181819f011e04941ec80650cca11743a782c3003a0df40348071064e026c051821680e3002404185b880c3010c01f8114809704cc01fc1030916121c3038071009600fc030404b8816056c1f6807a807f0cf400485b900e20084081807f0fc60c1c3f7848b01ba1ef42af855d09ea142c026834d009602fc03e83ed0f1e00fc266407d80e21fbc30280090b7201c42458021090e181c3f787e3127203743de85610a86241412986c30dbe01f42cd404b8916))) (q (q (ReplayFast.packedGroup 5 0x1e04304401b8012169200cc0190bc600443028009000e000c2e7824f0db2159426484648033004c1f688210bf2178c00f83830012001c00180ed0b9d004e00481328023024c005c607022a00260128009000e069400681ff0245002600980090402002c00880290035004649080088017002400580130022024c01540118032004c0018009002e20042b085430abe1b9400f89390bc600742fd80210c0215c430285ff0bf2231c1b1884705da0ce400840218012080400583fb0e2a00ba00ec20104c2232200bc0070619004600185cf0706077c2b886030bfe0354016800f103214dc29c85330a4202cc29f82db01f500260098019002e0044004800700060c3401088008023005c30380190026007c00380030b9e24e4260801d002211fc34c81d50b72020437580b900be043442485668023007400380170982004c0018607003200440f880450dce0e44119401d8026180200bc019012624e400f80030b9e178c38085650c0a132400b858c803709e42fd801f000e000c2e7801b06fe0cec1a7809d0ae6093c06a817d0d3e12a200dc01f04f217ec1bf833b00060dbc00d85628023001c18680108033120c00c801d03f6231a00cc013000e130400c800b003a00ae0b288c6803b000c2e78019003e12242fd801d0043181c00f80030b9e1594264858d0ae21e8c2f140118006020418380110dd21c5a00dc5210071006600c84830406001c188401980420092009c0190026024c24189388027006400983ed1236121400d801f0bf60dfc19d84a50ac6148402e85f680370fb406940138032024c30280250032120c00185cf0032004c0208093003e12142fd837f003614f433c82410bc5006e361836300f1004e00985f88033083401980070185004e012801311920062009c019000600dc19180070b9e00ac1f684850c0e130437380128033000c01b8323000e173c018801b0906006200dc031000600dc00385cf03e209741a584830c0e130440f801a8063000c018803780aa0912018c01f006200d619c8570806317ec191803d00620d2c0f8825d07be041401b82970ae217fc3618939003e000c2e785e30c06181406a840d00f2150429f85470a2614cc29087f30e3a01243304031807a17ec00f83830646000c2e785b907ae00d419b8571127200c201ac03d006900c620c889d0a2217c401885f2806b000c00f838306460f5c01a85b90bf6007c1c18323127200fc37088eb00b615bc01d8604807b17ec00f8383005624e401e85b9061e00fe00f83830eb900f6015893907da00f43468047068500f6001824909e6035c15a81888077114c20689390e4a00c429f40358126) (ReplayFast.packedGroup 4 0x1cc40884001801616e400f801b03ae000c2e7821b0496003409683830d7602bc2af855d0aca014402786ed09fa13240b7820f01c61cc401a85130001003600280090006002c2dc8011003e173c040800d0a4e05cc111860507061aec0ee819901621da42b0856500de16ac2a184c907d2145c04c821d0e7e11041a9400d8006173c0058005010216e40088009003e00342d185e70b161aec0ec855f048613d41f683e5107500360028009001616e400880071226003403380a90dda0fb41f2400d802211bc30384850bf6181400185cf0436002400585b91226003c0028081003e0dfc36b82b302621da41a2855f0aba15940118591010a144c27e850b0992083c1a084c302de038c1cd8001821e0002002c0250bc6002c0088007001a0f2c009804109820012009c0030b9e002c2dc800d0796002400889130152005410d81e30c090036300801b0026002c00480070ce60fb427b82b9057e11bc303804102e21ac4048800d062e1c7c1b9849d128a079a005c17f0016180400380110012006430384c10ce6221200cc01900220ac41a58009090a120c49c85a5003e17ec1bf85e30022007c00185cf014a1d6c120400b8bee002c00c80110012000c2e780410b4a178c30280270b19006600485a50032002403680030b9e007c2b885e30bf2)) (q (ReplayFast.packedGroup 2 0x2e00081fd04a100261bd837f011617ea003c00100061c2c00283c9012a231a001c001000612d40ab40038006173c2d280010cea11ec23f85b903aa081412b858d08de181c04987470c0a03243ab8132800b000402187e3022900062f1801b08e617fc0008005002d00060058009000600040068005000e) (ReplayFast.packedGroup 1 0x200142fe80030e1607f41e486050902181c0038601118e10f400484a50aba142c00580750bf5)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1823281 : (runProg 6 (evenMask 217) (s1823281,get4 s1823281 0) p1823281).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z536 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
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
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h36 h58 h59 h60 h63 h64 h100 h108 h122 h123 h125
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3915 u36 36) u100 100)
  have u66 := (R (R Z3916 u36 36) u100 100)
  have u3 := (R (R Z3955 u36 36) u100 100)
  have u67 := (R (R Z3956 u36 36) u100 100)
  have u8 := (R (R Z3991 u36 36) u100 100)
  have u72 := (R (R Z3992 u36 36) u100 100)
  have u124 := (R (R (R Z4110 u36 36) u60 60) u100 100)
  have good : Claims4 f s1823281 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u124 Z1416 124),Z2710,(R (R Z4107 u36 36) u100 100)⟩,⟨Z580,Z1620,(R u124 (R (R (R Z3102 u108 108) u122 122) u123 123) 124),Z580⟩,⟨Z889,(R u71 Z2002 71),Z3603,Z889⟩,⟨(R u71 Z1148 71),Z2387,Z4028,(R u71 Z1148 71)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1485,Z2784,Z4130⟩,⟨(R u70 Z670 70),(R (R Z1687 u105 105) u113 113),Z3200,(R u70 Z670 70)⟩,⟨Z939,(R (R Z2169 u108 108) u122 122),Z3762,Z939⟩,⟨(R Z1213 u72 72),(R Z2459 u64 64),Z4048,(R Z1213 u72 72)⟩⟩,⟨⟨(R Z468 u66 66),Z1529,(R u63 Z2814 63),Z4154⟩,⟨(R u71 Z727 71),Z1789,(R Z3314 u127 127),(R u71 Z727 71)⟩,⟨Z1001,(R (R Z2297 u41 41) u61 61),Z3828,Z1001⟩,⟨(R (R Z1346 u25 25) u59 59),(R (R Z2588 u113 113) u122 122),Z4069,(R (R Z1346 u25 25) u59 59)⟩⟩,⟨⟨Z519,Z1566,Z2907,Z519⟩,⟨(R u1 Z798 1),(R u70 Z1946 70),Z3467,(R u1 Z798 1)⟩,⟨(R u70 Z1095 70),Z2360,Z3884,(R u70 Z1095 70)⟩,⟨Z1383,(R (R Z2646 u113 113) u123 123),Z4088,Z1383⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u124 Z1421 124),(R Z2749 u113 113),Z4113⟩,⟨Z607,Z1629,(R u125 (R u121 Z3148 121) 125),Z607⟩,⟨Z898,Z2025,Z3619,Z898⟩,⟨(R u71 Z1155 71),Z2409,Z4034,(R u71 Z1155 71)⟩⟩,⟨⟨(R u65 Z405 65),Z1497,Z2791,Z4135⟩,⟨(R u70 Z677 70),Z1727,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R u70 Z677 70)⟩,⟨(R Z949 u67 67),(R (R Z2194 u41 41) u59 59),Z3786,(R Z949 u67 67)⟩,⟨(R Z1290 u25 25),Z2477,Z4055,(R Z1290 u25 25)⟩⟩,⟨⟨Z478,Z1534,Z2838,Z4163⟩,⟨Z739,Z1860,Z3339,Z739⟩,⟨Z1019,(R u125 Z2316 125),Z3849,Z1019⟩,⟨Z1365,(R Z2593 u122 122),Z4073,Z1365⟩⟩,⟨⟨(R Z526 u67 67),(R Z1583 u127 127),Z2911,(R Z526 u67 67)⟩,⟨(R u65 Z830 65),(R u70 Z1951 70),Z3505,(R u65 Z830 65)⟩,⟨(R u70 Z1102 70),Z2367,Z4016,(R u70 Z1102 70)⟩,⟨Z1392,Z2660,Z4093,Z1392⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z1451 u25 25) u61 61),Z2756,Z4118⟩,⟨Z618,Z1636,Z3158,Z618⟩,⟨(R Z921 u3 3),(R (R Z2059 u72 72) u100 100),Z3718,(R Z921 u3 3)⟩,⟨Z1170,Z2421,Z4038,Z1170⟩⟩,⟨⟨Z451,Z1513,Z2800,Z4142⟩,⟨(R u7 Z703 7),(R (R Z1743 u66 66) u100 100),(R u124 Z3301 124),(R u7 Z703 7)⟩,⟨Z979,(R (R (R Z2220 u105 105) u108 108) u123 123),Z3792,Z979⟩,⟨(R (R Z1317 u89 89) u122 122),(R Z2486 u108 108),Z4059,(R (R Z1317 u89 89) u122 122)⟩⟩,⟨⟨Z493,Z1540,(R Z2857 u127 127),Z493⟩,⟨Z752,(R Z1900 u69 69),Z3378,Z752⟩,⟨Z1037,Z2332,Z3873,Z1037⟩,⟨(R Z1373 u123 123),(R (R Z2618 u49 49) u59 59),Z4079,(R Z1373 u123 123)⟩⟩,⟨⟨Z555,Z1587,(R u58 (R u57 Z2954 57) 58),Z555⟩,⟨Z873,(R u7 Z1978 7),Z3572,Z873⟩,⟨(R u7 Z1118 7),Z2372,(R (R Z4020 u36 36) u100 100),(R u7 Z1118 7)⟩,⟨(R u124 Z1405 124),(R u124 Z2678 124),Z4097,(R u124 Z1405 124)⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1481,Z2765,Z4125⟩,⟨(R u6 Z647 6),(R u1 Z1653 1),(R u125 Z3187 125),(R u6 Z647 6)⟩,⟨Z931,(R (R (R Z2164 u105 105) u108 108) u122 122),Z3735,Z931⟩,⟨Z1181,Z2435,Z4042,Z1181⟩⟩,⟨⟨Z459,Z1522,Z2807,Z4148⟩,⟨(R u71 Z720 71),Z1760,(R u124 Z3307 124),(R u71 Z720 71)⟩,⟨Z993,Z2230,Z3809,Z993⟩,⟨(R Z1321 u122 122),Z2579,(R (R Z4065 u36 36) u100 100),(R Z1321 u122 122)⟩⟩,⟨⟨Z510,(R u63 Z1549 63),(R Z2884 u64 64),Z510⟩,⟨(R Z786 u72 72),(R u6 Z1915 6),Z3388,(R Z786 u72 72)⟩,⟨Z1057,Z2345,Z3880,Z1057⟩,⟨Z1377,(R (R Z2641 u113 113) u123 123),Z4083,Z1377⟩⟩,⟨⟨(R Z575 u108 108),Z1614,(R u124 Z3096 124),(R Z575 u108 108)⟩,⟨Z880,(R u71 Z1994 71),Z3578,Z880⟩,⟨(R u71 Z1139 71),Z2379,Z4024,(R u71 Z1139 71)⟩,⟨(R u124 Z1411 124),Z2686,(R (R Z4103 u36 36) u100 100),(R u124 Z1411 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u124 Z1417 124),(R (R Z2721 u49 49) u61 61),(R (R Z4108 u36 36) u100 100)⟩,⟨Z590,Z1623,(R u125 (R u121 Z3136 121) 125),Z590⟩,⟨(R Z892 u66 66),(R u71 Z2003 71),Z3613,(R Z892 u66 66)⟩,⟨(R u71 Z1150 71),(R u63 Z2388 63),Z4030,(R u71 Z1150 71)⟩⟩,⟨⟨(R u1 Z379 1),Z1492,Z2785,Z4132⟩,⟨(R u70 Z673 70),Z1693,(R Z3210 u122 122),(R u70 Z673 70)⟩,⟨Z942,Z2170,Z3763,Z942⟩,⟨(R Z1214 u72 72),(R Z2460 u64 64),Z4050,(R Z1214 u72 72)⟩⟩,⟨⟨(R Z469 u66 66),Z1530,(R u63 Z2815 63),Z4156⟩,⟨(R u71 Z729 71),(R (R Z1794 u67 67) u100 100),Z3317,(R u71 Z729 71)⟩,⟨Z1003,(R (R Z2299 u41 41) u61 61),Z3829,Z1003⟩,⟨(R Z1347 u59 59),(R (R Z2589 u113 113) u122 122),Z4070,(R Z1347 u59 59)⟩⟩,⟨⟨(R Z521 u67 67),Z1571,Z2908,(R Z521 u67 67)⟩,⟨(R u1 Z804 1),(R u70 Z1947 70),Z3472,(R u1 Z804 1)⟩,⟨(R u70 Z1097 70),Z2361,Z3885,(R u70 Z1097 70)⟩,⟨Z1386,Z2647,(R (R Z4090 u36 36) u100 100),Z1386⟩⟩⟩,⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),Z1422,Z2753,Z4115⟩,⟨Z610,Z1632,(R u125 (R u121 Z3149 121) 125),Z610⟩,⟨Z903,(R (R Z2033 u8 8) u36 36),Z3620,Z903⟩,⟨(R u71 Z1156 71),Z2413,Z4035,(R u71 Z1156 71)⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z1507,Z2792,Z4138⟩,⟨(R u70 Z679 70),Z1736,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R u70 Z679 70)⟩,⟨(R Z950 u67 67),Z2214,Z3787,(R Z950 u67 67)⟩,⟨Z1306,(R Z2482 u108 108),Z4056,Z1306⟩⟩,⟨⟨Z481,Z1535,Z2839,Z481⟩,⟨Z745,Z1866,Z3372,Z745⟩,⟨Z1022,(R Z2324 u105 105),Z3861,Z1022⟩,⟨(R (R Z1370 u89 89) u123 123),Z2594,Z4075,(R (R Z1370 u89 89) u123 123)⟩⟩,⟨⟨Z532,(R Z1584 u127 127),(R u58 (R u57 Z2951 57) 58),Z532⟩,⟨(R (R Z840 u89 89) u113 113),(R u7 Z1962 7),Z3515,(R (R Z840 u89 89) u113 113)⟩,⟨(R u70 Z1103 70),Z2368,Z4017,(R u70 Z1103 70)⟩,⟨Z1402,Z2674,Z4094,Z1402⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z1454 u25 25) u61 61),Z2757,Z4121⟩,⟨Z619,Z1637,(R u58 Z3177 58),Z619⟩,⟨Z925,(R (R Z2060 u72 72) u100 100),Z3719,Z925⟩,⟨Z1172,(R Z2432 u127 127),Z4039,Z1172⟩⟩,⟨⟨Z453,Z1518,Z2801,Z4143⟩,⟨Z709,(R (R Z1745 u66 66) u100 100),(R u124 Z3302 124),Z709⟩,⟨Z981,(R (R Z2222 u105 105) u123 123),Z3803,Z981⟩,⟨(R (R Z1318 u89 89) u122 122),(R Z2487 u108 108),Z4061,(R (R Z1318 u89 89) u122 122)⟩⟩,⟨⟨Z504,(R u63 Z1541 63),Z2859,Z504⟩,⟨Z755,(R Z1901 u69 69),Z3380,Z755⟩,⟨Z1043,Z2333,Z3874,Z1043⟩,⟨(R (R Z1374 u89 89) u123 123),(R Z2619 u59 59),Z4080,(R (R Z1374 u89 89) u123 123)⟩⟩,⟨⟨Z556,(R Z1609 u64 64),(R u58 (R u57 Z2955 57) 58),Z556⟩,⟨Z875,(R u71 Z1988 71),Z3574,Z875⟩,⟨(R u7 Z1120 7),Z2374,Z4021,(R u7 Z1120 7)⟩,⟨Z1407,Z2680,Z4098,Z1407⟩⟩⟩,⟨⟨⟨(R u71 Z311 71),Z1482,Z2766,Z4126⟩,⟨(R u70 Z661 70),(R u65 Z1670 65),(R u125 Z3188 125),(R u70 Z661 70)⟩,⟨Z933,(R (R (R Z2166 u105 105) u108 108) u122 122),Z3739,Z933⟩,⟨(R Z1186 u8 8),Z2448,Z4043,(R Z1186 u8 8)⟩⟩,⟨⟨Z460,Z1523,(R u63 Z2808 63),Z4149⟩,⟨(R u71 Z721 71),Z1763,(R u124 Z3308 124),(R u71 Z721 71)⟩,⟨Z998,Z2236,Z3823,Z998⟩,⟨Z1322,Z2580,Z4066,Z1322⟩⟩,⟨⟨Z512,(R u63 Z1550 63),(R Z2885 u64 64),Z512⟩,⟨(R Z787 u72 72),(R u6 Z1920 6),Z3432,(R Z787 u72 72)⟩,⟨(R u70 Z1089 70),Z2356,Z3881,(R u70 Z1089 70)⟩,⟨Z1378,(R (R Z2642 u113 113) u123 123),Z4084,Z1378⟩⟩,⟨⟨(R Z577 u108 108),Z1617,(R u124 (R (R (R Z3099 u108 108) u122 122) u123 123) 124),(R Z577 u108 108)⟩,⟨Z882,(R u71 Z1997 71),Z3579,Z882⟩,⟨(R u71 Z1142 71),Z2382,Z4025,(R u71 Z1142 71)⟩,⟨Z1413,(R u124 Z2688 124),(R (R Z4104 u36 36) u100 100),Z1413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u124 Z1419 124),(R (R Z2722 u49 49) u61 61),(R (R Z4109 u36 36) u100 100)⟩,⟨Z596,Z1625,(R u125 (R u121 Z3137 121) 125),Z596⟩,⟨(R Z894 u66 66),(R u71 Z2004 71),Z3614,(R Z894 u66 66)⟩,⟨(R u71 Z1152 71),(R u63 Z2392 63),Z4032,(R u71 Z1152 71)⟩⟩,⟨⟨(R u65 Z396 65),Z1493,Z2786,Z4133⟩,⟨(R u70 Z674 70),Z1724,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R u70 Z674 70)⟩,⟨(R Z945 u67 67),(R (R Z2191 u41 41) u59 59),Z3778,(R Z945 u67 67)⟩,⟨(R Z1215 u72 72),Z2464,(R (R Z4051 u36 36) u100 100),(R Z1215 u72 72)⟩⟩,⟨⟨(R Z472 u66 66),Z1531,(R u63 Z2817 63),Z4158⟩,⟨(R u71 Z730 71),(R (R Z1795 u67 67) u100 100),Z3319,(R u71 Z730 71)⟩,⟨Z1004,(R (R Z2302 u41 41) u61 61),Z3830,Z1004⟩,⟨Z1353,(R (R Z2591 u113 113) u122 122),Z4071,Z1353⟩⟩,⟨⟨(R Z522 u67 67),Z1572,Z2909,(R Z522 u67 67)⟩,⟨(R u65 Z821 65),(R u70 Z1949 70),Z3488,(R u65 Z821 65)⟩,⟨(R u70 Z1099 70),Z2362,Z3886,(R u70 Z1099 70)⟩,⟨Z1387,Z2648,Z4091,Z1387⟩⟩⟩,⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),Z1428,Z2754,Z4116⟩,⟨Z612,Z1634,(R u125 (R u121 Z3150 121) 125),Z612⟩,⟨Z907,(R (R Z2034 u8 8) u36 36),Z3689,Z907⟩,⟨Z1158,Z2415,(R (R Z4036 u36 36) u100 100),Z1158⟩⟩,⟨⟨Z421,Z1508,Z2796,Z4140⟩,⟨Z682,(R (R Z1741 u66 66) u100 100),(R (R u63 (R Z3236 u59 59) 63) u64 64),Z682⟩,⟨Z951,(R (R (R Z2217 u105 105) u108 108) u123 123),Z3789,Z951⟩,⟨Z1309,(R Z2483 u108 108),Z4057,Z1309⟩⟩,⟨⟨Z484,Z1537,Z2845,Z484⟩,⟨Z749,Z1869,Z3373,Z749⟩,⟨Z1032,Z2329,Z3866,Z1032⟩,⟨(R (R Z1371 u89 89) u123 123),(R (R Z2615 u49 49) u59 59),Z4077,(R (R Z1371 u89 89) u123 123)⟩⟩,⟨⟨Z536,(R Z1585 u127 127),(R u58 (R u57 Z2952 57) 58),Z536⟩,⟨Z845,(R u7 Z1965 7),Z3550,Z845⟩,⟨Z1105,Z2369,Z4018,Z1105⟩,⟨Z1403,(R u124 Z2675 124),Z4095,Z1403⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u125 Z1458 125),Z2758,Z4123⟩,⟨(R Z627 u69 69),Z1639,(R (R Z3182 u61 61) u64 64),(R Z627 u69 69)⟩,⟨Z926,Z2117,Z3722,Z926⟩,⟨Z1176,(R Z2433 u127 127),Z4040,Z1176⟩⟩,⟨⟨Z454,Z1519,Z2803,Z4145⟩,⟨(R u71 Z714 71),Z1746,(R u124 Z3303 124),(R u71 Z714 71)⟩,⟨Z987,Z2224,Z3806,Z987⟩,⟨(R (R Z1319 u89 89) u122 122),Z2541,Z4063,(R (R Z1319 u89 89) u122 122)⟩⟩,⟨⟨Z506,(R u63 Z1544 63),(R Z2880 u64 64),Z506⟩,⟨Z758,(R Z1902 u69 69),Z3382,Z758⟩,⟨(R Z1053 u69 69),Z2335,Z3875,(R Z1053 u69 69)⟩,⟨Z1375,Z2630,Z4081,Z1375⟩⟩,⟨⟨Z559,(R Z1610 u64 64),(R u58 (R u57 Z2956 57) 58),Z559⟩,⟨Z876,(R u71 Z1991 71),Z3575,Z876⟩,⟨(R u7 Z1122 7),Z2376,Z4022,(R u7 Z1122 7)⟩,⟨(R u124 Z1408 124),(R u124 Z2682 124),Z4100,(R u124 Z1408 124)⟩⟩⟩,⟨⟨⟨(R u71 Z312 71),Z1483,Z2768,Z4127⟩,⟨(R u70 Z664 70),(R u65 Z1673 65),Z3198,(R u70 Z664 70)⟩,⟨Z935,(R (R (R Z2167 u105 105) u108 108) u122 122),Z3756,Z935⟩,⟨(R Z1210 u72 72),(R Z2456 u64 64),Z4044,(R Z1210 u72 72)⟩⟩,⟨⟨Z463,Z1525,(R u63 Z2811 63),Z4151⟩,⟨(R u71 Z723 71),Z1783,(R u124 Z3309 124),(R u71 Z723 71)⟩,⟨Z999,Z2276,Z3826,Z999⟩,⟨(R (R Z1344 u25 25) u59 59),Z2583,Z4067,(R (R Z1344 u25 25) u59 59)⟩⟩,⟨⟨Z513,Z1561,Z2887,Z513⟩,⟨(R Z789 u72 72),(R u70 Z1938 70),Z3434,(R Z789 u72 72)⟩,⟨(R u70 Z1091 70),Z2357,Z3882,(R u70 Z1091 70)⟩,⟨Z1380,(R (R Z2644 u113 113) u123 123),Z4085,Z1380⟩⟩,⟨⟨(R Z578 u108 108),Z1618,(R u124 (R (R Z3100 u122 122) u123 123) 124),(R Z578 u108 108)⟩,⟨Z884,(R u71 Z1999 71),Z3591,Z884⟩,⟨(R u71 Z1144 71),Z2383,Z4026,(R u71 Z1144 71)⟩,⟨(R u124 Z1414 124),(R u124 Z2691 124),(R (R Z4105 u36 36) u100 100),(R u124 Z1414 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u124 Z1420 124),(R (R Z2726 u49 49) u61 61),(R (R Z4111 u36 36) u100 100)⟩,⟨Z599,Z1626,(R u125 (R u121 Z3138 121) 125),Z599⟩,⟨(R Z896 u66 66),Z2019,Z3616,(R Z896 u66 66)⟩,⟨(R u71 Z1153 71),(R u63 Z2394 63),Z4033,(R u71 Z1153 71)⟩⟩,⟨⟨(R u65 Z399 65),Z1496,Z2790,Z4134⟩,⟨(R u70 Z676 70),Z1725,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R u70 Z676 70)⟩,⟨(R Z947 u67 67),(R (R Z2193 u41 41) u59 59),Z3784,(R Z947 u67 67)⟩,⟨Z1269,Z2471,Z4053,Z1269⟩⟩,⟨⟨Z474,Z1533,Z2833,Z4160⟩,⟨(R u71 Z732 71),Z1852,Z3320,(R u71 Z732 71)⟩,⟨Z1013,(R u125 Z2305 125),Z3831,Z1013⟩,⟨Z1356,(R (R Z2592 u113 113) u122 122),Z4072,Z1356⟩⟩,⟨⟨(R Z525 u67 67),(R Z1582 u127 127),Z2910,(R Z525 u67 67)⟩,⟨(R u65 Z824 65),(R u70 Z1950 70),Z3500,(R u65 Z824 65)⟩,⟨(R u70 Z1100 70),Z2366,Z4015,(R u70 Z1100 70)⟩,⟨Z1389,Z2654,Z4092,Z1389⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R Z1450 u25 25) u61 61),Z2755,Z4117⟩,⟨Z613,Z1635,(R (R u125 Z3155 125) u127 127),Z613⟩,⟨Z916,Z2051,Z3690,Z916⟩,⟨Z1163,Z2419,Z4037,Z1163⟩⟩,⟨⟨Z450,Z1512,Z2797,Z4141⟩,⟨(R u7 Z691 7),(R (R Z1742 u66 66) u100 100),(R u63 (R (R Z3237 u59 59) u61 61) 63),(R u7 Z691 7)⟩,⟨Z975,(R (R (R Z2219 u105 105) u108 108) u123 123),Z3791,Z975⟩,⟨Z1312,(R Z2484 u108 108),Z4058,Z1312⟩⟩,⟨⟨Z490,(R u63 Z1538 63),(R Z2856 u127 127),Z490⟩,⟨Z751,Z1880,Z3376,Z751⟩,⟨Z1035,Z2330,Z3868,Z1035⟩,⟨(R (R Z1372 u89 89) u123 123),(R (R Z2616 u49 49) u59 59),(R (R Z4078 u36 36) u100 100),(R (R Z1372 u89 89) u123 123)⟩⟩,⟨⟨Z550,(R Z1586 u127 127),(R u58 (R u57 Z2953 57) 58),Z550⟩,⟨(R Z870 u2 2),(R u7 Z1971 7),Z3563,(R Z870 u2 2)⟩,⟨(R u7 Z1116 7),Z2371,Z4019,(R u7 Z1116 7)⟩,⟨Z1404,Z2677,Z4096,Z1404⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R Z1475 u89 89),Z2764,Z4124⟩,⟨(R Z628 u69 69),Z1640,(R u125 Z3186 125),(R Z628 u69 69)⟩,⟨Z928,Z2161,Z3733,Z928⟩,⟨Z1178,(R Z2434 u127 127),Z4041,Z1178⟩⟩,⟨⟨Z457,Z1520,Z2806,Z4147⟩,⟨(R u71 Z717 71),Z1757,Z3304,(R u71 Z717 71)⟩,⟨Z990,Z2227,Z3808,Z990⟩,⟨(R (R Z1320 u89 89) u122 122),(R Z2564 u49 49),Z4064,(R (R Z1320 u89 89) u122 122)⟩⟩,⟨⟨Z507,(R u63 Z1547 63),(R Z2881 u64 64),Z507⟩,⟨(R Z760 u8 8),(R u6 Z1909 6),Z3384,(R Z760 u8 8)⟩,⟨(R Z1054 u69 69),Z2340,Z3876,(R Z1054 u69 69)⟩,⟨Z1376,Z2639,Z4082,Z1376⟩⟩,⟨⟨Z565,(R Z1612 u64 64),(R (R u58 Z2972 58) u60 60),Z565⟩,⟨Z878,(R u71 Z1993 71),Z3577,Z878⟩,⟨(R u7 Z1127 7),Z2378,Z4023,(R u7 Z1127 7)⟩,⟨(R u124 Z1410 124),(R u124 Z2684 124),(R (R Z4102 u36 36) u100 100),(R u124 Z1410 124)⟩⟩⟩,⟨⟨⟨(R u71 Z313 71),Z1484,Z2780,Z4128⟩,⟨(R u70 Z668 70),(R u65 Z1679 65),Z3199,(R u70 Z668 70)⟩,⟨Z937,(R (R Z2168 u105 105) u122 122),Z3758,Z937⟩,⟨(R Z1212 u72 72),(R Z2458 u64 64),Z4046,(R Z1212 u72 72)⟩⟩,⟨⟨Z466,Z1526,Z2812,Z4153⟩,⟨(R u71 Z726 71),Z1786,Z3310,(R u71 Z726 71)⟩,⟨Z1000,Z2285,Z3827,Z1000⟩,⟨(R (R Z1345 u25 25) u59 59),Z2586,Z4068,(R (R Z1345 u25 25) u59 59)⟩⟩,⟨⟨Z516,Z1565,Z2906,Z516⟩,⟨(R Z790 u72 72),(R u70 Z1944 70),Z3436,(R Z790 u72 72)⟩,⟨(R u70 Z1093 70),Z2359,Z3883,(R u70 Z1093 70)⟩,⟨Z1381,(R Z2645 u123 123),Z4086,Z1381⟩⟩,⟨⟨(R Z579 u108 108),Z1619,(R u124 (R (R (R Z3101 u108 108) u122 122) u123 123) 124),(R Z579 u108 108)⟩,⟨Z886,(R u71 Z2000 71),Z3595,Z886⟩,⟨(R u71 Z1146 71),(R u63 Z2385 63),Z4027,(R u71 Z1146 71)⟩,⟨Z1415,(R Z2696 u100 100),(R (R Z4106 u36 36) u100 100),Z1415⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1823281 ok1823281)
