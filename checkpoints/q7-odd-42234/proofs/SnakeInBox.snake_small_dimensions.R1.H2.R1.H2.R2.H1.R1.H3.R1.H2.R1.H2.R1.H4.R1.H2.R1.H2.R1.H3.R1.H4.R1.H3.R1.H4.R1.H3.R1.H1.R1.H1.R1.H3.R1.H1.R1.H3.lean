import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2460640 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 1007699) (lf 286739) (lf 286739)) (node (lf 30239321546787) (lf 11274616837) (lf 30239321546787) (lf 30239321546787)) (node (lf 106115691405495) (lf 136355548954736) (lf 106115691405495) (lf 106115691405495)) (lf 1117012018962530504)) (node (node (lf 1433759) (lf 8389533793) (lf 1433759) (lf 1433759)) (node (lf 12684992683) (lf 15704580202) (lf 12684992683) (lf 12684992683)) (lf 125907571876035) (lf 122610245099727)) (node (node (lf 13745439023113) (lf 3375401) (lf 13745439023113) (lf 13745439023113)) (node (lf 846777897163456660) (lf 102265856147496) (lf 846777897163456660) (lf 846777897163456660)) (lf 129207314768067) (lf 57731273498697)) (node (node (lf 2080595991) (lf 3342685) (lf 2080595991) (lf 2080595991)) (node (lf 9150418326558640242840) (lf 131954281152576) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 48933972369477) (lf 110016824881924623630434348))) (node (node (node (lf 303109) (lf 16712016089) (lf 303109) (lf 303109)) (node (lf 22542605918217) (lf 14630469637) (lf 22542605918217) (lf 22542605918217)) (lf 9371810785588751548590) (lf 122610245001371)) (node (node (lf 3422724115) (lf 3350935) (lf 3422724115) (lf 3422724115)) (node (lf 7449600047) (lf 12215001142) (lf 7449600047) (lf 7449600047)) (lf 47834058006599) (lf 6510321753)) (node (node (lf 119309428072601) (lf 3359031) (lf 119309428072601) (lf 119309428072601)) (node (lf 12819292311) (lf 105565196386356) (lf 12819292311) (lf 12819292311)) (lf 14832738507) (lf 62129453998121)) (node (node (lf 8191210140627843104918) (lf 3457383) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 104466155389082) (lf 119860995244116) (lf 104466155389082) (lf 104466155389082)) (lf 118761551593620) (lf 139104127590573))) (node (node (node (lf 40134926082057) (lf 8389501021) (lf 40134926082057) (lf 40134926082057)) (node (lf 1400875) (lf 17046683653) (lf 1400875) (lf 1400875)) (lf 106115557171377) (lf 53332555767885)) (node (node (lf 46732801187861) (lf 3326221) (lf 46732801187861) (lf 46732801187861)) (node (lf 132503030849709) (lf 15302008932) (lf 132503030849709) (lf 132503030849709)) (lf 99135754527527676485877768) (lf 59930430971973)) (node (node (lf 102815008792731) (lf 3178821) (lf 102815008792731) (lf 102815008792731)) (node (lf 66524816023605) (lf 116560447045686) (lf 66524816023605) (lf 66524816023605)) (lf 7449862223) (lf 1117024664621220008)) (node (node (lf 2886000675) (lf 3506547) (lf 2886000675) (lf 2886000675)) (node (lf 106115557187741) (lf 138552827412566) (lf 106115557187741) (lf 106115557187741)) (lf 999917878962077846) (lf 69826438291535))) (node (node (node (lf 1679493) (lf 17114587327) (lf 1679493) (lf 1679493)) (node (lf 837765199746654370) (lf 12886007872) (lf 837765199746654370) (lf 837765199746654370)) (lf 13624713411) (lf 1135028616763703452)) (node (node (lf 47830433718291) (lf 3490073) (lf 47830433718291) (lf 47830433718291)) (node (lf 3691405331) (lf 102264782405656) (lf 3691405331) (lf 3691405331)) (lf 8560262142083443769480) (lf 129757741613220)) (node (node (lf 6241361941) (lf 3375445) (lf 6241361941) (lf 6241361941)) (node (lf 101717107875993) (lf 12483035194) (lf 101717107875993) (lf 101717107875993)) (lf 114912858317001) (lf 130857655943338)) (node (node (lf 95119098552483) (lf 3359103) (lf 95119098552483) (lf 95119098552483)) (node (lf 9298023808193998979228) (lf 17046683744) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 48933972287513) (lf 7584211025)))) (node (node (node (node (lf 1335429) (lf 679987) (lf 1335429) (lf 1335429)) (node (lf 56628540153895) (lf 12214255621) (lf 56628540153895) (lf 56628540153895)) (node (lf 106115691372719) (lf 139654620758136) (lf 106115691372719) (lf 106115691372719)) (lf 1794139)) (node (node (lf 1187857) (lf 8121098305) (lf 1187857) (lf 1187857)) (node (lf 15906250925) (lf 16644104312) (lf 15906250925) (lf 15906250925)) (lf 117111747322053) (lf 140202699612319)) (node (node (lf 84628054252200188107210760) (lf 3162411) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 34638441930791) (lf 117659019165736) (lf 34638441930791) (lf 34638441930791)) (lf 1053962173263995074) (lf 62129454243881)) (node (node (lf 6375596055) (lf 3440993) (lf 6375596055) (lf 6375596055)) (node (lf 94905178124558541550665770) (lf 116561655005256) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 51132995510293) (lf 132507057873069))) (node (node (node (lf 1351813) (lf 136904768684216) (lf 1351813) (lf 1351813)) (node (lf 89464347826477860678565896) (lf 15301640197) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 9371806279240076607646) (lf 120960977551514)) (node (node (lf 10134659219) (lf 3514795) (lf 10134659219) (lf 10134659219)) (node (lf 16040468655) (lf 12886089792) (lf 16040468655) (lf 16040468655)) (lf 56630687948871) (lf 6913040483)) (node (node (lf 7969822186296669536392) (lf 3506487) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 35737953558581) (lf 119858847760436) (lf 35737953558581) (lf 35737953558581)) (lf 15906513101) (lf 132506789388457)) (node (node (lf 87045020344130017658339344) (lf 3391851) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 33539064504349) (lf 128657088397396) (lf 33539064504349) (lf 33539064504349)) (lf 48934106488855) (lf 9298226494919463764140))) (node (node (node (lf 110512261243017) (lf 16980476124) (lf 110512261243017) (lf 110512261243017)) (node (lf 58827831861283) (lf 1187975) (lf 58827831861283) (lf 58827831861283)) (lf 869299194305118368) (lf 68725718556749)) (node (node (lf 117108257235091) (lf 3260687) (lf 117108257235091) (lf 117108257235091)) (node (lf 106114751766697) (lf 15704662122) (lf 106114751766697) (lf 106114751766697)) (lf 128107668906183) (lf 13134568226422340206660)) (node (node (lf 120409073885339) (lf 3162439) (lf 120409073885339) (lf 120409073885339)) (node (lf 35737953443865) (lf 125356540198966) (lf 35737953443865) (lf 35737953443865)) (lf 16040730831) (lf 59930565173291)) (node (node (lf 11476967587) (lf 3408249) (lf 11476967587) (lf 11476967587)) (node (lf 139100906021045) (lf 14630568026) (lf 139100906021045) (lf 139100906021045)) (lf 66526426882133) (lf 132507192090831))) (node (node (node (lf 918828892453732484) (lf 8523849841) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1417261) (lf 14228185172) (lf 1417261) (lf 1417261)) (lf 46734143692867) (lf 53332690034775)) (node (node (lf 47832446984211) (lf 3277083) (lf 47832446984211) (lf 47832446984211)) (node (lf 31339638464533) (lf 117657945423896) (lf 31339638464533) (lf 31339638464533)) (lf 58829979639883) (lf 61029808365639)) (node (node (lf 10537361557) (lf 3490133) (lf 10537361557) (lf 10537361557)) (node (lf 106115288703129) (lf 131953878499386) (lf 106115288703129) (lf 106115288703129)) (lf 941365585509941392) (lf 62129722712141)) (node (node (lf 125905692565667) (lf 3473791) (lf 125905692565667) (lf 125905692565667)) (node (lf 35738356244511) (lf 136354743648356) (lf 35738356244511) (lf 35738356244511)) (lf 66526963769369) (lf 132507192107185)))) (node (node (node (node (lf 1597575) (lf 2039991) (lf 1597575) (lf 1597575)) (node (lf 56628540203047) (lf 12885426181) (lf 56628540203047) (lf 56628540203047)) (lf 140200686117023) (lf 104576584825608357357961290)) (node (node (lf 663569) (lf 3162371) (lf 663569) (lf 663569)) (node (lf 8707709976289488486564) (lf 17046757502) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 7822338331541218279556) (lf 1004422578034032798)) (node (node (lf 119307280507029) (lf 3178801) (lf 119307280507029) (lf 119307280507029)) (node (lf 34638307581975) (lf 11275124776) (lf 34638307581975) (lf 34638307581975)) (lf 7315497035) (lf 66528037642341)) (node (node (lf 12819112095) (lf 3391845) (lf 12819112095) (lf 12819112095)) (node (lf 105016045559979) (lf 125357748158536) (lf 105016045559979) (lf 105016045559979)) (lf 12544200348022960848916) (lf 139104127639757))) (node (node (node (lf 188423) (lf 8389615675) (lf 188423) (lf 188423)) (node (lf 97318121808009) (lf 15704342533) (lf 97318121808009) (lf 97318121808009)) (lf 35738356162593) (lf 53332555817037)) (node (node (lf 1220629) (lf 3211529) (lf 1220629) (lf 1220629)) (node (lf 16040452263) (lf 14228267092) (lf 16040452263) (lf 16040452263)) (lf 118210990497987) (lf 7181492323)) (node (node (lf 32437673631771) (lf 3391803) (lf 32437673631771) (lf 32437673631771)) (node (lf 35737953558569) (lf 128654940913716) (lf 35737953558569) (lf 35737953558569)) (lf 8707854109071898132676) (lf 136905372803273)) (node (node (lf 106113677893785) (lf 3244399) (lf 106113677893785) (lf 106113677893785)) (node (lf 35738221977645) (lf 139652204838996) (lf 35738221977645) (lf 35738221977645)) (lf 52232641372183) (lf 69826572574823))) (node (node (node (lf 237585) (lf 139104060407996) (lf 237585) (lf 237585)) (node (lf 129204361732267) (lf 11275395112) (lf 129204361732267) (lf 129204361732267)) (lf 1597507) (lf 139103053766869)) (node (node (lf 117108525703317) (lf 3178773) (lf 117108525703317) (lf 117108525703317)) (node (lf 7084346957107568115856) (lf 16644186232) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 128107668906181) (lf 13134568226422339960868)) (node (node (lf 120409073868947) (lf 3408201) (lf 120409073868947) (lf 120409073868947)) (node (lf 94300641436780481776779288) (lf 136351656640566) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (lf 14966972615) (lf 109412288167125515646877738)) (node (node (lf 55528088969251) (lf 3506553) (lf 55528088969251) (lf 55528088969251)) (node (lf 106115557138589) (lf 138553095848026) (lf 106115557138589) (lf 106115557138589)) (lf 53332287348761) (lf 140203773485263))) (node (node (node (lf 647199) (lf 8523817057) (lf 647199) (lf 647199)) (node (lf 4094042157) (lf 14630838362) (lf 4094042157) (lf 4094042157)) (lf 46734412161093) (lf 53332690001999)) (node (node (lf 100615582834835) (lf 3277089) (lf 100615582834835) (lf 100615582834835)) (node (lf 11363464594523139899412) (lf 10201382936) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 120410416455883) (lf 13208364209916567371814)) (node (node (lf 12684894365) (lf 3424599) (lf 12684894365) (lf 12684894365)) (node (lf 136901614280857) (lf 109964048269376) (lf 136901614280857) (lf 136901614280857)) (lf 5704933443) (lf 59930565189677)) (node (node (lf 125906229469349) (lf 1105925) (lf 125906229469349) (lf 125906229469349)) (node (lf 69823350956087) (lf 16107044966) (lf 69823350956087) (lf 69823350956087)) (lf 119311441764505) (lf 132506789224625)))) (node (node (node (node (lf 873787397950718084) (lf 139654621479094) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 100617059377319) (lf 14227767301) (lf 100617059377319) (lf 100617059377319)) (lf 140200551866527) (lf 104576584825607806998102042)) (node (node (lf 1712273) (lf 3227907) (lf 1712273) (lf 1712273)) (node (lf 7449485359) (lf 11275477032) (lf 7449485359) (lf 7449485359)) (lf 8412670172896167501956) (lf 53332690051153)) (node (node (lf 101715631349909) (lf 3424565) (lf 101715631349909) (lf 101715631349909)) (node (lf 11437260579666835849238) (lf 138549740404776) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 7315497029) (lf 66527500738601)) (node (node (lf 14966579355) (lf 3539301) (lf 14966579355) (lf 14966579355)) (node (lf 104466222637226) (lf 136352864600136) (lf 104466222637226) (lf 104466222637226)) (lf 119311307415701) (lf 132507057823917))) (node (node (node (lf 1237127) (lf 8255266907) (lf 1237127) (lf 1237127)) (node (lf 8560081976655523119240) (lf 16643981317) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 106115691421873) (lf 68725718605909)) (node (node (lf 46732801122323) (lf 3195149) (lf 46732801122323) (lf 46732801122323)) (node (lf 35737416605737) (lf 14630920282) (lf 35737416605737) (lf 35737416605737)) (lf 1646665) (lf 7181459491)) (node (node (lf 50031738740763) (lf 3277117) (lf 50031738740763) (lf 50031738740763)) (node (lf 66524279136297) (lf 139650057355316) (lf 66524279136297) (lf 66524279136297)) (lf 6375989323) (lf 1117024664621449416)) (node (node (lf 1335331) (lf 3359091) (lf 1335331) (lf 1335331)) (node (lf 68723570810909) (lf 14362132566) (lf 68723570810909) (lf 68723570810909)) (lf 12617996333166656798742) (lf 61030076833871))) (node (node (node (lf 1286289) (lf 8523604031) (lf 1286289) (lf 1286289)) (node (lf 102816082649251) (lf 12214919222) (lf 102816082649251) (lf 102816082649251)) (lf 6644342851) (lf 139103053717709)) (node (node (lf 7822122132367603810436) (lf 3211543) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3557187619) (lf 17046839422) (lf 3557187619) (lf 3557187619)) (lf 8560262142083443769540) (lf 130307497435301)) (node (node (lf 981886983818403986) (lf 3244363) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 136901614297269) (lf 109963645616186) (lf 136901614297269) (lf 136901614297269)) (lf 1712209) (lf 130857723322570)) (node (node (lf 55528894308389) (lf 3375485) (lf 55528894308389) (lf 55528894308389)) (node (lf 139100905971885) (lf 15704342624) (lf 139100905971885) (lf 139100905971885)) (lf 53332287332425) (lf 1144045712696787118))) (node (node (node (lf 1695889) (lf 8523620417) (lf 1695889) (lf 1695889)) (node (lf 7315365933) (lf 15301927012) (lf 7315365933) (lf 7315365933)) (lf 97926090784102505085681668) (lf 69825364451415)) (node (node (lf 7895918115861830975622) (lf 3178789) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 103366442524836) (lf 138548666662936) (lf 103366442524836) (lf 103366442524836)) (lf 129207314784459) (lf 13208364209366475784230)) (node (node (lf 14832607389) (lf 3359067) (lf 14832607389) (lf 14832607389)) (node (lf 136901614182553) (lf 12885688384) (lf 136901614182553) (lf 136901614182553)) (lf 5839151123) (lf 62129722662989)) (node (node (lf 8412526037914533249156) (lf 1089553) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 69823216705583) (lf 131957099724906) (lf 69823216705583) (lf 69823216705583)) (lf 136903762026697) (lf 1085498367919390896))))) (node (node (node (node (node (lf 548883) (lf 1007667) (lf 548883) (lf 548883)) (node (lf 56627600613411) (lf 11275378728) (lf 56627600613411) (lf 56627600613411)) (node (lf 106115691405487) (lf 138554572243056) (lf 106115691405487) (lf 106115691405487)) (lf 977398781112287384)) (node (node (lf 1695903) (lf 8389533761) (lf 1695903) (lf 1695903)) (node (lf 15906218155) (lf 16107044871) (lf 15906218155) (lf 15906218155)) (lf 117111747289283) (lf 140202699612375)) (node (node (lf 84628054144109948558278664) (lf 3408169) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1499191) (lf 105564391079976) (lf 1499191) (lf 1499191)) (lf 981897982156300482) (lf 57731273498665)) (node (node (lf 4228112411) (lf 3318163) (lf 4228112411) (lf 4228112411)) (node (lf 9150449853405433495704) (lf 136352327729216) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 51132995625029) (lf 132507057873125))) (node (node (node (lf 565253) (lf 16712016057) (lf 565253) (lf 565253)) (node (lf 89464347826477860678582308) (lf 14630821978) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 9371810785588751548574) (lf 122060556427466)) (node (node (lf 1812127763) (lf 3416479) (lf 1812127763) (lf 1812127763)) (node (lf 11879702699) (lf 12482723857) (lf 11879702699) (lf 11879702699)) (lf 56630151028807) (lf 6510321745)) (node (node (lf 6789122479188201341064) (lf 3408183) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12282290327) (lf 109963242962996) (lf 12282290327) (lf 12282290327)) (lf 15906480331) (lf 66527500509225)) (node (node (lf 1318945) (lf 3506535) (lf 1318945) (lf 1318945)) (node (lf 1548349) (lf 14227865684) (lf 1548349) (lf 1548349)) (lf 120960574849172) (lf 9298240007368016167116))) (node (node (node (lf 79790579942186610048679940) (lf 8389500989) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 25841543503907) (lf 17046741118) (lf 25841543503907) (lf 25841543503907)) (lf 106115557105825) (lf 68725987057749)) (node (node (lf 83417800140907063963435012) (lf 3162383) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 106114751783081) (lf 835601) (lf 106114751783081) (lf 106114751783081)) (lf 99135754527527676485861384) (lf 59930430971941)) (node (node (lf 120407194837147) (lf 3195205) (lf 120407194837147) (lf 120407194837147)) (node (lf 31339638497305) (lf 117659958689846) (lf 31339638497305) (lf 31339638497305)) (lf 14027448523) (lf 1925227)) (node (node (lf 3422871587) (lf 3539315) (lf 3422871587) (lf 3422871587)) (node (lf 139101174472891) (lf 139652339056726) (lf 139101174472891) (lf 139101174472891)) (lf 1777753) (lf 69826438291503))) (node (node (node (lf 1417373) (lf 140203773386943) (lf 1417373) (lf 1417373)) (node (lf 1053937981860438178) (lf 13422362631) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 13624729795) (lf 1135028616763637916)) (node (node (lf 30238650343447) (lf 3522841) (lf 30238650343447) (lf 30238650343447)) (node (lf 3959840803) (lf 105563317338136) (lf 3959840803) (lf 3959840803)) (lf 8560262142083443753096) (lf 1062977070777794724)) (node (node (lf 6241624093) (lf 3391829) (lf 6241624093) (lf 6241624093)) (node (lf 136901614297257) (lf 125356808634426) (lf 136901614297257) (lf 136901614297257)) (lf 132505178595533) (lf 1941613)) (node (node (lf 99517145063587) (lf 3383707) (lf 99517145063587) (lf 99517145063587)) (node (lf 1564735) (lf 15301656676) (lf 1564735) (lf 1564735)) (lf 66526426865689) (lf 7584161873)))) (node (node (node (node (lf 1597573) (lf 1666398938913718322) (lf 1597573) (lf 1597573)) (node (lf 30239724199971) (lf 12214902838) (lf 30239724199971) (lf 30239724199971)) (node (lf 106115691372703) (lf 139654889193596) (lf 106115691372703) (lf 106115691372703)) (lf 51133398278219)) (node (node (lf 139273) (lf 8120967233) (lf 139273) (lf 139273)) (node (lf 12684992677) (lf 16912449543) (lf 12684992677) (lf 12684992677)) (lf 125907840344261) (lf 140202699579599)) (node (node (lf 84628054252200188107194376) (lf 3195179) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 34638441930775) (lf 119858042454056) (lf 34638441930775) (lf 34638441930775)) (lf 1679437) (lf 66527500755017)) (node (node (lf 6375858207) (lf 3490145) (lf 6375858207) (lf 6375858207)) (node (lf 94905178124558541550665754) (lf 117661166649416) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 12544200349672429731908) (lf 139104127639781))) (node (node (node (lf 1613957) (lf 8523849851) (lf 1613957) (lf 1613957)) (node (lf 97318121824421) (lf 15301910628) (lf 97318121824421) (lf 97318121824421)) (lf 1581121) (lf 122060489179290)) (node (node (lf 10403094675) (lf 3547567) (lf 10403094675) (lf 10403094675)) (node (lf 12819226795) (lf 13422362641) (lf 12819226795) (lf 12819226795)) (lf 98530627489893313900199942) (lf 7181475939)) (node (node (lf 7969822190145161576584) (lf 3522871) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 31339772813353) (lf 12080382004) (lf 31339772813353) (lf 31339772813353)) (lf 14832738501) (lf 136904835899593)) (node (node (lf 87046201075363972919820304) (lf 3441003) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 68723570860085) (lf 131955623329876) (lf 68723570860085) (lf 68723570860085)) (lf 52232641470535) (lf 1957999))) (node (node (node (lf 6198790635083801870468) (lf 16980476092) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 10994520702001000833058) (lf 10200743943) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 869299194305052832) (lf 68725718556701)) (node (node (lf 99516339626131) (lf 3293455) (lf 99516339626131) (lf 99516339626131)) (node (lf 132503030833321) (lf 16107044881) (lf 132503030833321) (lf 132503030833321)) (lf 119311039013061) (lf 13134568226422340206628)) (node (node (lf 102815008776339) (lf 3211591) (lf 102815008776339) (lf 102815008776339)) (node (lf 66524816023593) (lf 12214648886) (lf 66524816023593) (lf 66524816023593)) (lf 13893198023) (lf 59930564976683)) (node (node (lf 93469629776035) (lf 3424633) (lf 93469629776035) (lf 93469629776035)) (node (lf 139100906021037) (lf 128657491050586) (lf 139100906021037) (lf 139100906021037)) (lf 48934106603545) (lf 132507192090799))) (node (node (node (lf 253969) (lf 8523849825) (lf 253969) (lf 253969)) (node (lf 4094009387) (lf 14362001415) (lf 4094009387) (lf 4094009387)) (lf 55530236715075) (lf 53332690034767)) (node (node (lf 47832447049751) (lf 3375389) (lf 47832447049751) (lf 47832447049751)) (node (lf 11363464596172608782372) (lf 119856968712216) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 58829979607107) (lf 56631493189671)) (node (node (lf 12684861595) (lf 3539285) (lf 12684861595) (lf 12684861595)) (node (lf 136902151184565) (lf 136351925076026) (lf 136902151184565) (lf 136902151184565)) (lf 1080978823360118928) (lf 62129722712109)) (node (node (lf 125906229436579) (lf 3539327) (lf 125906229436579) (lf 125906229436579)) (node (lf 69823350956091) (lf 138553766936676) (lf 69823350956091) (lf 69823350956091)) (lf 66526426767385) (lf 132507192074417)))) (node (node (node (node (lf 1335443) (lf 2089175) (lf 1335443) (lf 1335443)) (node (lf 88858040197222780681601030) (lf 12885991488) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 105015911309487) (lf 104576584825608357357961242)) (node (node (lf 1187977) (lf 3187075) (lf 1187977) (lf 1187977)) (node (lf 1433647) (lf 10200743953) (lf 1433647) (lf 1433647)) (lf 8412634141899923931268) (lf 1144036915530088606)) (node (node (lf 119307817394327) (lf 3260721) (lf 119307817394327) (lf 119307817394327)) (node (lf 11437260579666835947558) (lf 128654135607336) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 5436448837) (lf 62129454227529)) (node (node (lf 14966595743) (lf 3424613) (lf 14966595743) (lf 14966595743)) (node (lf 105016045559963) (lf 13422608456) (lf 105016045559963) (lf 105016045559963)) (lf 12544200349672429617172) (lf 139104127639725))) (node (node (node (lf 319495) (lf 8523833451) (lf 319495) (lf 319495)) (node (lf 128104984289445) (lf 15704563818) (lf 128104984289445) (lf 128104984289445)) (lf 4362592305) (lf 68725987057755)) (node (node (lf 29138736029715) (lf 3227913) (lf 29138736029715) (lf 29138736029715)) (node (lf 16040583343) (lf 14362001425) (lf 16040583343) (lf 16040583343)) (lf 118211393167559) (lf 6913024067)) (node (node (lf 32437539397651) (lf 3440955) (lf 32437539397651) (lf 32437539397651)) (node (lf 35737953558553) (lf 131953475846196) (lf 35737953558553) (lf 35737953558553)) (lf 1695823) (lf 136905372803241)) (node (node (lf 725166411895472272) (lf 3285391) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 35738221977629) (lf 119861129461846) (lf 35738221977629) (lf 35738221977629)) (lf 12617996333166656897094) (lf 62129856897103))) (node (node (node (lf 368657) (lf 2089087) (lf 368657) (lf 368657)) (node (lf 102815948431523) (lf 12080021511) (lf 102815948431523) (lf 102815948431523)) (lf 4765294659) (lf 121510733455517)) (node (node (lf 117110136316053) (lf 3195157) (lf 117110136316053) (lf 117110136316053)) (node (lf 8855234388183685070992) (lf 16912449553) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 128106595131529) (lf 130307766132933)) (node (node (lf 837756402579759250) (lf 3457353) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 106115288719541) (lf 138550679928886) (lf 106115288719541) (lf 106115288719541)) (lf 16040714439) (lf 131407546245323)) (node (node (lf 55528894275619) (lf 3539321) (lf 55528894275619) (lf 55528894275619)) (node (lf 139101174472885) (lf 139652607492186) (lf 139101174472885) (lf 139101174472885)) (lf 66526426882121) (lf 140203773485231))) (node (node (node (lf 9961593105864873607174) (lf 8523817025) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 7315267629) (lf 786439) (lf 7315267629) (lf 7315267629)) (lf 55530505183301) (lf 69825498701911)) (node (node (lf 100615985504407) (lf 3359011) (lf 100615985504407) (lf 100615985504407)) (node (lf 11363464596172608667668) (lf 128653061865496) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 129206509478091) (lf 108202919607636519910162470)) (node (node (lf 14832378013) (lf 3473751) (lf 14832378013) (lf 14832378013)) (node (lf 106115288604825) (lf 116561118134336) (lf 106115288604825) (lf 106115288604825)) (lf 5704933395) (lf 68726792478797)) (node (node (lf 125906229502117) (lf 1089543) (lf 125906229502117) (lf 125906229502117)) (node (lf 34638576148527) (lf 16643981414) (lf 34638576148527) (lf 34638576148527)) (lf 136903762043081) (lf 1085498367919587536)))) (node (node (node (node (lf 1089541) (lf 2039929) (lf 1089541) (lf 1089541)) (node (lf 819750800968704134) (lf 14228168788) (lf 819750800968704134) (lf 819750800968704134)) (lf 140200551833775) (lf 122610379350219)) (node (node (lf 1204243) (lf 3260675) (lf 1204243) (lf 1204243)) (node (lf 4228243499) (lf 12080021521) (lf 4228243499) (lf 4228243499)) (lf 1630279) (lf 6510338141)) (node (node (lf 119307817394325) (lf 3473717) (lf 119307817394325) (lf 119307817394325)) (node (lf 11437260579116744491030) (lf 139649252048936) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 7315628109) (lf 57731139051561)) (node (node (lf 12819095703) (lf 3359079) (lf 12819095703) (lf 12819095703)) (node (lf 104466222637210) (lf 138551887888456) (lf 104466222637210) (lf 104466222637210)) (lf 121510330671253) (lf 139104396091597))) (node (node (node (lf 1368199) (lf 8255266875) (lf 1368199) (lf 1368199)) (node (lf 8560118005452542083208) (lf 16644087928) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 106115691421857) (lf 51133398294557)) (node (node (lf 29139004497941) (lf 3244301) (lf 29139004497941) (lf 29139004497941)) (node (lf 91882494649641645491191824) (lf 786449) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 40136939708425) (lf 1876069)) (node (node (lf 50031738707987) (lf 3277119) (lf 50031738707987) (lf 50031738707987)) (node (lf 66524279136281) (lf 102266795671606) (lf 66524279136281) (lf 66524279136281)) (lf 7449731147) (lf 1117024664621449384)) (node (node (lf 2617548835) (lf 3391859) (lf 2617548835) (lf 2617548835)) (node (lf 95509714830349899919622172) (lf 128657222615126) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 12617996332616565440534) (lf 61030076833839))) (node (node (node (lf 1417361) (lf 14093884496544365527102) (lf 1417361) (lf 1417361)) (node (lf 129204361715875) (lf 12482723847) (lf 129204361715875) (lf 129204361715875)) (lf 5033746499) (lf 139103053717661)) (node (node (lf 7822230220957683957892) (lf 3277079) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3557187603) (lf 92369177608216) (lf 3557187603) (lf 3557187603)) (lf 7969930299079227113608) (lf 129757943210180)) (node (node (lf 1286173) (lf 3342667) (lf 1286173) (lf 1286173)) (node (lf 106115288719529) (lf 116560715481146) (lf 106115288719529) (lf 106115288719529)) (lf 53331750412361) (lf 130857723322538)) (node (node (lf 55528894341157) (lf 3391869) (lf 55528894341157) (lf 55528894341157)) (node (lf 139100905971869) (lf 16107044960) (lf 139100905971869) (lf 139100905971869)) (lf 66526963769429) (lf 1974385))) (node (node (node (lf 1302663) (lf 8389599345) (lf 1302663) (lf 1302663)) (node (lf 90673421238059478307651620) (lf 835591) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 97926681079912863791333380) (lf 52232909938719)) (node (node (lf 7896026205551489900678) (lf 3309861) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 103366442524820) (lf 139648178307096) (lf 103366442524820) (lf 103366442524820)) (lf 120410416439491) (lf 1908841)) (node (node (lf 1302559) (lf 3391835) (lf 1302559) (lf 1302559)) (node (lf 7084382990303170461848) (lf 125357211287616) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 6107586627) (lf 62129722662957)) (node (node (lf 8412526040113556504708) (lf 1187973) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 69823216705567) (lf 136355146301546) (lf 69823216705567) (lf 69823216705567)) (lf 119311307448473) (lf 1085498367650955440))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 811091) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 30239724216359) (lf 12080021509) (lf 30239724216359) (lf 30239724216359)) (node (lf 106115691405471) (lf 139654083887216) (lf 106115691405471) (lf 106115691405471)) (lf 1117012018962530456)) (node (node (lf 1695919) (lf 8389402689) (lf 1695919) (lf 1695919)) (node (lf 11879686309) (lf 16107233392) (lf 11879686309) (lf 11879686309)) (lf 125907840311491) (lf 122610245099679)) (node (node (lf 84628054252200188107210772) (lf 3457321) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 31339772796967) (lf 109962437656616) (lf 31339772796967) (lf 31339772796967)) (lf 1053955576194228418) (lf 66528037642343)) (node (node (lf 6375596059) (lf 3375457) (lf 6375596059) (lf 6375596059)) (node (lf 1531963) (lf 138551351017536) (lf 1531963) (lf 1531963)) (lf 46734814781461) (lf 139104396091627))) (node (node (node (lf 1122437) (lf 16711884985) (lf 1122437) (lf 1122437)) (node (lf 89464347826474012186542088) (lf 786437) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 9371810785588751483038) (lf 122060556427418)) (node (node (lf 3422740499) (lf 3449251) (lf 3422740499) (lf 3422740499)) (node (lf 11879702695) (lf 12483436602) (lf 11879702695) (lf 11879702695)) (lf 56630687899719) (lf 53332555735073)) (node (node (lf 7969714099905612644488) (lf 3424567) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 855785096552431766) (lf 116560312827956) (lf 855785096552431766) (lf 855785096552431766)) (lf 14027432133) (lf 136905372803301)) (node (node (lf 53328528777241) (lf 3539303) (lf 53328528777241) (lf 53328528777241)) (node (lf 35738222026805) (lf 125358553464916) (lf 35738222026805) (lf 35738222026805)) (lf 990910679573102740) (lf 9298240007368016167084))) (node (node (node (lf 79791760533807327459983364) (lf 14020088513050138345532) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 58827831877675) (lf 1187847) (lf 58827831877675) (lf 58827831877675)) (lf 7121298999747529801888) (lf 53332555767837)) (node (node (lf 83418980732527781374738436) (lf 3211535) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 132503030849705) (lf 1187942) (lf 132503030849705) (lf 132503030849705)) (lf 128106595147973) (lf 57731139018789)) (node (node (lf 102814874558611) (lf 3227973) (lf 102814874558611) (lf 102814874558611)) (node (lf 66524279119913) (lf 119858981978166) (lf 66524279119913) (lf 66524279119913)) (lf 14027448519) (lf 67627415085163)) (node (node (lf 87650737709102135901454371) (lf 3252619) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 103916399665325) (lf 14630518874) (lf 103916399665325) (lf 103916399665325)) (lf 53332287348821) (lf 110621361578709332567638062))) (node (node (node (lf 1679517) (lf 140203706269886) (lf 1679517) (lf 1679517)) (node (lf 1053944579064430763) (lf 13422878792) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 111063963566275) (lf 1135028616360984732)) (node (node (lf 47830836387863) (lf 3162395) (lf 47830836387863) (lf 47830836387863)) (node (lf 3959840787) (lf 109961363914776) (lf 3959840787) (lf 3959840787)) (lf 1663051) (lf 57731273482311)) (node (node (lf 85837127663781805736280084) (lf 3424597) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 136901614297241) (lf 12483084346) (lf 136901614297241) (lf 136901614297241)) (lf 132505178595529) (lf 62129722712165)) (node (node (lf 125905424130211) (lf 3408255) (lf 125905424130211) (lf 125905424130211)) (node (lf 35738356244535) (lf 128658162139236) (lf 35738356244535) (lf 35738356244535)) (lf 66526963769417) (lf 132507192107241)))) (node (node (node (node (lf 1204359) (lf 2089209) (lf 1204359) (lf 1204359)) (node (lf 56628003266595) (lf 12482723845) (lf 56628003266595) (lf 56628003266595)) (lf 140200686117047) (lf 51133398278171)) (node (node (lf 270353) (lf 7584096321) (lf 270353) (lf 270353)) (node (lf 15906218149) (lf 16912539772) (lf 15906218149) (lf 15906218149)) (lf 125908377215173) (lf 140202699579551)) (node (node (lf 88520954929301) (lf 3309867) (lf 88520954929301) (lf 88520954929301)) (node (lf 31339772698647) (lf 11275075624) (lf 31339772698647) (lf 31339772698647)) (lf 5167996997) (lf 66527500754985)) (node (node (lf 10805829787) (lf 3514795) (lf 10805829787) (lf 10805829787)) (node (lf 94905178124558541550600218) (lf 119860189937736) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 12544200349672429731860) (lf 130307900350669))) (node (node (node (lf 1105927) (lf 8389615723) (lf 1105927) (lf 1105927)) (node (lf 128104984289447) (lf 835589) (lf 128104984289447) (lf 128104984289447)) (lf 35738356260913) (lf 1810525)) (node (node (lf 10403111059) (lf 3383707) (lf 10403111059) (lf 10403111059)) (node (lf 16040452267) (lf 13422960712) (lf 16040452267) (lf 16040452267)) (lf 98531217785703672605851654) (lf 6778806339)) (node (node (lf 7969822190145161560200) (lf 3211577) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 31339772813337) (lf 125356405981236) (lf 31339772813337) (lf 31339772813337)) (lf 15906480325) (lf 136904835899561)) (node (node (lf 106113677910173) (lf 3457387) (lf 106113677910173) (lf 106113677910173)) (node (lf 68723570860077) (lf 136353669906516) (lf 68723570860077) (lf 68723570860077)) (lf 52232641470487) (lf 62129856929895))) (node (node (node (lf 7379382255801213173892) (lf 16980345020) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 10994736874783114616866) (lf 10201653272) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 869299194036617376) (lf 105181121531399715726917660)) (node (node (lf 117110136283283) (lf 3326223) (lf 117110136283283) (lf 117110136283283)) (node (lf 132504104607917) (lf 16107315312) (lf 132504104607917) (lf 132504104607917)) (lf 128107132035269) (lf 13134550210374361710628)) (node (node (lf 120407194820755) (lf 3342663) (lf 120407194820755) (lf 120407194820755)) (node (lf 66524816023577) (lf 128655075131446) (lf 66524816023577) (lf 66524816023577)) (lf 14966972619) (lf 109412288176133265261609034)) (node (node (lf 1351717) (lf 3449251) (lf 1351717) (lf 1351717)) (node (lf 139100906021021) (lf 131956025983066) (lf 139100906021021) (lf 139100906021021)) (lf 53332287348809) (lf 140203907735759))) (node (node (node (lf 385041) (lf 8523849793) (lf 385041) (lf 385041)) (node (lf 7315234859) (lf 14362402902) (lf 7315234859) (lf 7315234859)) (lf 46734412128323) (lf 69825498701915)) (node (node (lf 84022336846697872777953286) (lf 3178785) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11363464596172608782356) (lf 10201333784) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 12175256455500821782594) (lf 61029808136231)) (node (node (lf 14832345243) (lf 3359063) (lf 14832345243) (lf 14832345243)) (node (lf 101716973658265) (lf 138550948364346) (lf 101716973658265) (lf 101716973658265)) (lf 5839167571) (lf 68726792478821)) (node (node (lf 99517413531813) (lf 3211649) (lf 99517413531813) (lf 99517413531813)) (node (lf 35738356211759) (lf 139653278580836) (lf 35738356211759) (lf 35738356211759)) (lf 119311441764553) (lf 132507057856689)))) (node (node (node (node (lf 1597587) (lf 2089143) (lf 1597587) (lf 1597587)) (node (lf 96218610196643) (lf 13422362629) (lf 96218610196643) (lf 96218610196643)) (lf 140200551866551) (lf 104576584825608357357895706)) (node (node (lf 1319057) (lf 3195139) (lf 1319057) (lf 1319057)) (node (lf 3288719399) (lf 10201735192) (lf 3288719399) (lf 3288719399)) (lf 8412670170696942895236) (lf 1144036915530023070)) (node (node (lf 101715094462601) (lf 3375413) (lf 101715094462601) (lf 101715094462601)) (node (lf 11437260579666835947542) (lf 131952670539816) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 6241787981) (lf 62129454227497)) (node (node (lf 10671579287) (lf 3457381) (lf 10671579287) (lf 10671579287)) (node (lf 103916399583387) (lf 128656283091016) (lf 103916399583387) (lf 103916399583387)) (lf 121510599237829) (lf 139104396091621))) (node (node (node (lf 581639) (lf 8523833435) (lf 581639) (lf 581639)) (node (lf 6789194545579406164104) (lf 16107044869) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 4362592289) (lf 53332555816989)) (node (node (lf 46730922074131) (lf 3260681) (lf 46730922074131) (lf 46730922074131)) (node (lf 8781505959783715651750) (lf 14362484822) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 963880284776317062) (lf 6913024035)) (node (node (lf 50029725442067) (lf 3522875) (lf 50029725442067) (lf 50029725442067)) (node (lf 66524816023607) (lf 136351522422836) (lf 66524816023607) (lf 66524816023607)) (lf 5436465223) (lf 132506789159081)) (node (node (lf 864779649745649808) (lf 3309935) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 68723839311925) (lf 14362083414) (lf 68723839311925) (lf 68723839311925)) (lf 12617996333166656897046) (lf 62129856897071))) (node (node (node (lf 630801) (lf 8523735135) (lf 630801) (lf 630801)) (node (lf 129204227498147) (lf 12080701492) (lf 129204227498147) (lf 129204227498147)) (lf 5033730115) (lf 139103053766861)) (node (node (lf 117110136348821) (lf 3227925) (lf 117110136348821) (lf 117110136348821)) (node (lf 3691421747) (lf 16912621692) (lf 3691421747) (lf 3691421747)) (lf 128107668971721) (lf 130307766132901)) (node (node (lf 981871590655615122) (lf 3490121) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 101717107974313) (lf 139650191573046) (lf 101717107974313) (lf 101717107974313)) (lf 16040845519) (lf 131407546245291)) (node (node (lf 29140078370853) (lf 3187075) (lf 29140078370853) (lf 29140078370853)) (node (lf 139101174472877) (lf 15301640288) (lf 139101174472877) (lf 139101174472877)) (lf 48934106505241) (lf 1080995317913600174))) (node (node (node (lf 1302673) (lf 8523751521) (lf 1302673) (lf 1302673)) (node (lf 4094009381) (lf 1106016) (lf 4094009381) (lf 4094009381)) (lf 55531042054213) (lf 53332690001951)) (node (node (lf 118208171548823) (lf 3457315) (lf 118208171548823) (lf 118208171548823)) (node (lf 103916265447573) (lf 131951596797976) (lf 103916265447573) (lf 103916265447573)) (lf 120410282221763) (lf 13208337187768711561254)) (node (node (lf 12684861589) (lf 3490135) (lf 12684861589) (lf 12684861589)) (node (lf 136902151184553) (lf 117660629778496) (lf 136902151184553) (lf 136902151184553)) (lf 6107619411) (lf 68726792478765)) (node (node (lf 6641602578041397330052) (lf 1106053) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 34638576148511) (lf 16912449638) (lf 34638576148511) (lf 34638576148511)) (lf 119311441666201) (lf 1085498367919587504)))) (node (node (node (node (lf 73733) (lf 8121032761) (lf 73733) (lf 73733)) (node (lf 819750800901554310) (lf 14362001413) (lf 819750800901554310) (lf 819750800901554310)) (lf 140200551833759) (lf 122610379350171)) (node (node (lf 1543675923) (lf 3293443) (lf 1543675923) (lf 1543675923)) (node (lf 4228243495) (lf 12080783412) (lf 4228243495) (lf 4228243495)) (lf 47833655337027) (lf 6510338137)) (node (node (lf 101715094446217) (lf 3506485) (lf 101715094446217) (lf 101715094446217)) (node (lf 105015642742935) (lf 100067638165556) (lf 105015642742935) (lf 105015642742935)) (lf 14027432139) (lf 66528037642313)) (node (node (lf 14966579351) (lf 3408231) (lf 14966579351) (lf 14966579351)) (node (lf 855787295844155546) (lf 139651399532616) (lf 855787295844155546) (lf 855787295844155546)) (lf 120960776315076) (lf 139104396091565))) (node (node (node (lf 1630343) (lf 8255135803) (lf 1630343) (lf 1630343)) (node (lf 8560118009301034123400) (lf 16912449541) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 106115691389105) (lf 68725718605901)) (node (node (lf 46731190542357) (lf 3260685) (lf 46731190542357) (lf 46731190542357)) (node (lf 97318524526761) (lf 1187936) (lf 97318524526761) (lf 97318524526761)) (lf 99135754527527676485877828) (lf 59930162520133)) (node (node (lf 10404224882845128286226) (lf 3350935) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 35737953542185) (lf 105565330604086) (lf 35737953542185) (lf 35737953542185)) (lf 6375989319) (lf 1080992018976014504)) (node (node (lf 2885984291) (lf 3424627) (lf 2885984291) (lf 2885984291)) (node (lf 106115557187765) (lf 131955757547606) (lf 106115557187765) (lf 106115557187765)) (lf 14564384919) (lf 69826438324303))) (node (node (node (lf 1679505) (lf 17114718431) (lf 1679505) (lf 1679505)) (node (lf 129205167055019) (lf 12483354682) (lf 129205167055019) (lf 129205167055019)) (lf 6644392003) (lf 1135028616763703500)) (node (node (lf 1237015) (lf 3375385) (lf 1237015) (lf 1237015)) (node (lf 3959873587) (lf 98966247473176) (lf 3959873587) (lf 3959873587)) (lf 8560226109437932765320) (lf 129757943210148)) (node (node (lf 1946378261) (lf 3178833) (lf 1946378261) (lf 1946378261)) (node (lf 106115288719513) (lf 117660227125306) (lf 106115288719513) (lf 106115288719513)) (lf 62128917192777) (lf 1071986469458493610)) (node (node (lf 88253503491431971867082756) (lf 3416479) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7084401006900703232156) (lf 16643981408) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 53332287332377) (lf 7584211053))) (node (node (node (lf 1433735) (lf 8389599329) (lf 1433735) (lf 1433735)) (node (lf 11879686315) (lf 1106022) (lf 11879686315) (lf 11879686315)) (lf 112713432342723) (lf 69825364418639)) (node (node (lf 7896026205551422750854) (lf 3326245) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 101167217803412) (lf 98967321215016) (lf 101167217803412) (lf 101167217803412)) (lf 129206509461699) (lf 62129454243941)) (node (node (lf 2214846491) (lf 3440987) (lf 2214846491) (lf 2214846491)) (node (lf 9150449853405433594024) (lf 12885737536) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 6107586579) (lf 68726792429645)) (node (node (lf 8412526040113757855876) (lf 10200743941) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 69823216672799) (lf 138554169589866) (lf 69823216672799) (lf 69823216672799)) (lf 136903762026649) (lf 1085497268139327664))))) (node (node (node (node (node (lf 1204357) (lf 811059) (lf 1204357) (lf 1204357)) (node (lf 56628003282983) (lf 12080685108) (lf 56628003282983) (lf 56628003282983)) (node (lf 140200686117051) (lf 138555109113976) (lf 140200686117051) (lf 140200686117051)) (lf 1117012018962432152)) (node (node (lf 927837191354318982) (lf 8121098337) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12685025453) (lf 16643981319) (lf 12685025453) (lf 12685025453)) (lf 125908377182403) (lf 140202699612367)) (node (node (lf 84628054252196339615170568) (lf 3522857) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 31339772796951) (lf 116559507521576) (lf 31339772796951) (lf 31339772796951)) (lf 1053962173398221003) (lf 62129454243913)) (node (node (lf 4228112407) (lf 3408225) (lf 4228112407) (lf 4228112407)) (node (lf 67624193450027) (lf 139650862661696) (lf 67624193450027) (lf 67624193450027)) (lf 48933972254741) (lf 132507057873101))) (node (node (node (lf 1220741) (lf 136904835801273) (lf 1220741) (lf 1220741)) (node (lf 89464347826477860678582280) (lf 1089632) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 9371810785588483047582) (lf 999920078253801626)) (node (node (lf 82814444134824463330082835) (lf 3482023) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12819243183) (lf 12885426193) (lf 12819243183) (lf 12819243183)) (lf 56630687883331) (lf 106389051217826615441096736)) (node (node (lf 7969822190145161576596) (lf 3473719) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1515577) (lf 117659824472116) (lf 1515577) (lf 1515577)) (lf 14832771277) (lf 132506789388489)) (node (node (lf 53330676293657) (lf 3359083) (lf 53330676293657) (lf 53330676293657)) (node (lf 33539064504365) (lf 14227914836) (lf 33539064504365) (lf 33539064504365)) (lf 1761367) (lf 8855504637150434525356))) (node (node (node (lf 79791760605864921497911300) (lf 139104127525053) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 58827831894059) (lf 1105937) (lf 58827831894059) (lf 58827831894059)) (lf 869299194305118384) (lf 68725987057693)) (node (node (lf 99516071190675) (lf 3244303) (lf 99516071190675) (lf 99516071190675)) (node (lf 132504104607919) (lf 15704342545) (lf 132504104607919) (lf 132504104607919)) (lf 119311039013063) (lf 59930162274341)) (node (node (lf 120407060603027) (lf 3342661) (lf 120407060603027) (lf 120407060603027)) (node (lf 66524279119897) (lf 12214599734) (lf 66524279119897) (lf 66524279119897)) (lf 14966989007) (lf 61030211084363)) (node (node (lf 11208532131) (lf 3375481) (lf 11208532131) (lf 11208532131)) (node (lf 103916399665309) (lf 125358956118106) (lf 103916399665309) (lf 103916399665309)) (lf 48934106603593) (lf 140203907735787))) (node (node (node (lf 1679533) (lf 8523849849) (lf 1679533) (lf 1679533)) (node (lf 1053944579064422562) (lf 14227767303) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 1613893) (lf 1826911)) (node (node (lf 47832447000599) (lf 3244315) (lf 47832447000599) (lf 47832447000599)) (node (lf 1482805) (lf 116558433779736) (lf 1482805) (lf 1482805)) (lf 58829979623499) (lf 57731273252903)) (node (node (lf 10805813403) (lf 3473749) (lf 10805813403) (lf 10805813403)) (node (lf 106115288703145) (lf 128655343566906) (lf 106115288703145) (lf 106115288703145)) (lf 132505178579145) (lf 68727060930667)) (node (node (lf 99517413499043) (lf 3441023) (lf 99517413499043) (lf 99517413499043)) (node (lf 35738356244527) (lf 131956697071716) (lf 35738356244527) (lf 35738356244527)) (lf 53332287234073) (lf 132507192107217)))) (node (node (node (node (lf 1335431) (lf 2040023) (lf 1335431) (lf 1335431)) (node (lf 56628540137507) (lf 12483338298) (lf 56628540137507) (lf 56628540137507)) (lf 140200686117039) (lf 51133398212635)) (node (node (lf 401425) (lf 14167666970339759226944) (lf 401425) (lf 401425)) (node (lf 15906349229) (lf 17046683655) (lf 15906349229) (lf 15906349229)) (lf 125908377247941) (lf 1144036915530088654)) (node (node (lf 101715094462613) (lf 3522861) (lf 101715094462613) (lf 101715094462613)) (node (lf 30239992635415) (lf 125355600674856) (lf 30239992635415) (lf 30239992635415)) (lf 6241755211) (lf 57731273269289)) (node (node (lf 10805829783) (lf 3375461) (lf 10805829783) (lf 10805829783)) (node (lf 94905178115550791936065562) (lf 13422559304) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 12544182333624451366932) (lf 130307900350637))) (node (node (node (lf 73735) (lf 8389615707) (lf 73735) (lf 73735)) (node (lf 128105521160359) (lf 1089638) (lf 128105521160359) (lf 128105521160359)) (lf 35738356260897) (lf 53332555817045)) (node (node (lf 84672462880915) (lf 3178761) (lf 84672462880915) (lf 84672462880915)) (node (lf 12819226791) (lf 14227767313) (lf 12819226791) (lf 12819226791)) (lf 113812943986883) (lf 6778806307)) (node (node (lf 1269787) (lf 3359035) (lf 1269787) (lf 1269787)) (node (lf 66524279136309) (lf 12080431156) (lf 66524279136309) (lf 66524279136309)) (lf 15906611405) (lf 128108474212521)) (node (node (lf 106113677910169) (lf 3342701) (lf 106113677910169) (lf 106113677910169)) (node (lf 68723570860061) (lf 138552693194836) (lf 68723570860061) (lf 68723570860061)) (lf 47834326425623) (lf 69826572574827))) (node (node (node (lf 7379454313395251101828) (lf 139104060407996) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 102816082665643) (lf 11274616839) (lf 102816082665643) (lf 102816082665643)) (lf 869298094524989600) (lf 121510733455565)) (node (node (lf 99516339658901) (lf 3522835) (lf 99516339658901) (lf 99516339658901)) (node (lf 132504104607913) (lf 16643981329) (lf 132504104607913) (lf 132504104607913)) (lf 114912455598217) (lf 13134568224772871192612)) (node (node (lf 120409073901723) (lf 3375433) (lf 120409073901723) (lf 120409073901723)) (node (lf 66524279021593) (lf 131953610063926) (lf 66524279021593) (lf 66524279021593)) (lf 16040714443) (lf 109412288176133265261609002)) (node (node (lf 29139809902627) (lf 3473785) (lf 29139809902627) (lf 29139809902627)) (node (lf 106115557138605) (lf 136354072559706) (lf 106115557138605) (lf 106115557138605)) (lf 66526963769431) (lf 140203907735727))) (node (node (node (lf 647185) (lf 8523817073) (lf 647185) (lf 647185)) (node (lf 3288703013) (lf 14630469639) (lf 3288703013) (lf 3288703013)) (lf 55531042021443) (lf 53332690034719)) (node (node (lf 87421443301523) (lf 3211553) (lf 87421443301523) (lf 87421443301523)) (node (lf 11363446580124630417428) (lf 125354526933016) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 12175328513094859710530) (lf 13208364209916567371846)) (node (node (lf 10805813397) (lf 3408215) (lf 10805813397) (lf 10805813397)) (node (lf 136901614280873) (lf 139650460008506) (lf 136901614280873) (lf 136901614280873)) (lf 6107603027) (lf 59930565189709)) (node (node (lf 125905692598437) (lf 3277185) (lf 125905692598437) (lf 125905692598437)) (node (lf 35738356211743) (lf 15704342630) (lf 35738356211743) (lf 35738356211743)) (lf 136903762043093) (lf 132507057660081)))) (node (node (node (node (lf 1597603) (lf 1761463) (lf 1597603) (lf 1597603)) (node (lf 100616656707747) (lf 13422862408) (lf 100616656707747) (lf 100616656707747)) (lf 140200551866543) (lf 104576584816600607743361050)) (node (node (lf 1450129) (lf 3219847) (lf 1450129) (lf 1450129)) (node (lf 4228259887) (lf 11274616849) (lf 4228259887) (lf 4228259887)) (lf 8412670172895966150788) (lf 1144036915261587614)) (node (node (lf 88520954912905) (lf 3391797) (lf 88520954912905) (lf 88520954912905)) (node (lf 11437233557518980268054) (lf 136350717116456) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 7315529805) (lf 66527500738633)) (node (node (lf 12819095707) (lf 3506533) (lf 12819095707) (lf 12819095707)) (node (lf 105015911211163) (lf 131954818023496) (lf 105015911211163) (lf 105015911211163)) (lf 121510599237781) (lf 132507057823949))) (node (node (node (lf 1122439) (lf 8523833403) (lf 1122439) (lf 1122439)) (node (lf 8560118009301034123428) (lf 16107217008) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115691421881) (lf 51133398294605)) (node (node (lf 46731190509587) (lf 3178765) (lf 46731190509587) (lf 46731190509587)) (node (lf 1450033) (lf 14630469649) (lf 1450033) (lf 1450033)) (lf 963883583311200390) (lf 7181459523)) (node (node (lf 50031738724379) (lf 3178813) (lf 50031738724379) (lf 50031738724379)) (node (lf 31339772715033) (lf 138550545711156) (lf 31339772715033) (lf 31339772715033)) (lf 5302214727) (lf 136904835670185)) (node (node (lf 864779649611399312) (lf 3482023) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 68723570810925) (lf 125358687682646) (lf 68723570810925) (lf 68723570810925)) (lf 12617969311018801217558) (lf 69826438324327))) (node (node (node (lf 9887797121271134814212) (lf 8523735103) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 129205167038635) (lf 12214255623) (lf 129205167038635) (lf 129205167038635)) (lf 5570601027) (lf 139103053766813)) (node (node (lf 6641530511650192507012) (lf 3277077) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3959857203) (lf 17046683665) (lf 3959857203) (lf 3959857203)) (lf 119311039013001) (lf 128108474179749)) (node (node (lf 981886983952629915) (lf 3195211) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 101717107974297) (lf 105565599039546) (lf 101717107974297) (lf 101717107974297)) (lf 8781650092566125297862) (lf 130307900137643)) (node (node (lf 55528357437477) (lf 3219847) (lf 55528357437477) (lf 55528357437477)) (node (lf 139101174472861) (lf 835680) (lf 139101174472861) (lf 139101174472861)) (lf 66526426882073) (lf 1144046262788145326))) (node (node (node (lf 1433745) (lf 8523751489) (lf 1433745) (lf 1433745)) (node (lf 7315234853) (lf 15301640199) (lf 7315234853) (lf 7315234853)) (lf 55531042086981) (lf 52232909938767)) (node (node (lf 118209782161559) (lf 3522851) (lf 118209782161559) (lf 118209782161559)) (node (lf 103915996881045) (lf 136349643374616) (lf 103915996881045) (lf 103915996881045)) (lf 129206375243971) (lf 13208364209916567142438)) (node (node (lf 14832345237) (lf 3539287) (lf 14832345237) (lf 14832345237)) (node (lf 136902151184537) (lf 119859653066816) (lf 136902151184537) (lf 136902151184537)) (lf 5839151171) (lf 68727060930661)) (node (node (lf 8412490009117514285188) (lf 1187845) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 69823216705591) (lf 17046683750) (lf 69823216705591) (lf 69823216705591)) (lf 136903762043033) (lf 8892402629997261095088)))) (node (node (node (node (lf 172037) (lf 1693419987324829752) (lf 172037) (lf 172037)) (node (lf 1384489) (lf 14362386518) (lf 1384489) (lf 1384489)) (lf 7084410014100092207262) (lf 121510733373595)) (node (node (lf 1812111379) (lf 3326211) (lf 1812111379) (lf 1812111379)) (node (lf 7449468967) (lf 12214255633) (lf 7449468967) (lf 7449468967)) (lf 56629748359235) (lf 53332690018337)) (node (node (lf 119309428007061) (lf 3522869) (lf 119309428007061) (lf 119309428007061)) (node (lf 12819292327) (lf 102266661453876) (lf 12819292327) (lf 12819292327)) (lf 13758980293) (lf 66528037642281)) (node (node (lf 14966841503) (lf 3424615) (lf 14966841503) (lf 14966841503)) (node (lf 103366643761306) (lf 117661971955796) (lf 103366643761306) (lf 103366643761306)) (lf 120960776315028) (lf 139104127590605))) (node (node (node (lf 1122313) (lf 2072701) (lf 1122313) (lf 1122313)) (node (lf 8560118009301034107016) (lf 16912523388) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 106115691323553) (lf 68725718605853)) (node (node (lf 46732801155093) (lf 3293453) (lf 46732801155093) (lf 46732801155093)) (node (lf 106114751783085) (lf 15301640209) (lf 106114751783085) (lf 106114751783085)) (lf 99135754527523827993837576) (lf 59930162520101)) (node (node (lf 10404368998033204142098) (lf 3547567) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 35737953542169) (lf 109963377180726) (lf 35737953542169) (lf 35737953542169)) (lf 7449731143) (lf 1117020815994978472)) (node (node (lf 6644080675) (lf 3473779) (lf 6644080675) (lf 6644080675)) (node (lf 106115557187757) (lf 136353804124246) (lf 106115557187757) (lf 106115557187757)) (lf 14430036119) (lf 69826438324271))) (node (node (node (lf 1286277) (lf 17114718399) (lf 1286277) (lf 1286277)) (node (lf 129205167022243) (lf 12885426183) (lf 129205167022243) (lf 129205167022243)) (lf 13356277955) (lf 995415378645057692)) (node (node (lf 30238247673875) (lf 3408153) (lf 30238247673875) (lf 30238247673875)) (node (lf 3691405347) (lf 100065759117336) (lf 3691405347) (lf 3691405347)) (lf 8560262138234951729288) (lf 127558718357668)) (node (node (lf 4093878293) (lf 3211601) (lf 4093878293) (lf 4093878293)) (node (lf 136902151184567) (lf 119859250413626) (lf 136902151184567) (lf 136902151184567)) (lf 101553901283135817486237712) (lf 129758144315562)) (node (node (lf 88255274378863047984037892) (lf 3441021) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 9298010295745849426076) (lf 16912449632) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 66526426865737) (lf 62129856946225))) (node (node (node (lf 1695879) (lf 8389599297) (lf 1695879) (lf 1695879)) (node (lf 11611234469) (lf 15704342535) (lf 11611234469) (lf 11611234469)) (lf 117111478853827) (lf 69825364418591)) (node (node (lf 1253401) (lf 3211559) (lf 1253401) (lf 1253401)) (node (lf 103366241058964) (lf 100066832859176) (lf 103366241058964) (lf 103366241058964)) (lf 129207314800843) (lf 66527500755045)) (node (node (lf 4228128799) (lf 3490139) (lf 4228128799) (lf 4228128799)) (node (lf 9150449853405433594008) (lf 128655746220096) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 1744981) (lf 68726792429613)) (node (node (lf 1368103) (lf 10201636888) (lf 1368103) (lf 1368103)) (node (lf 96114251527134608856825886) (lf 139653681234026) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 136903761928345) (lf 1007715))))))
set_option maxRecDepth 524288 in
private def p2460640 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15b42c74905914e2412684c80b1a0f24544f189b89a0b1e840344d038cb22122680c3bd089133fe4ee89da99fb008400f82d505de0c4c67dcc49122933e62038c3a99ef26443788cf591462672679c2cf089932fe65f822499e30f244254cef859e113a676c3a3089d247e455891e99d70dd4167823c99d30f540344ce78b1e3396454896899c7163c670c995136e259a66fc2ef19bb25a466dc98d123933664a88cd793ba258a66acc7f1235334e1b381f1046d33464f189e0999f07c417c4ccd9946271a665c4a30ddd332635486cc998f254c4db89ce925f22b44974cc5915a271c40f4cc38042007c1774cbf920a229c65f4cc1891a138a65fc9cf103d32f6454895499771e2c4254cb9895216cc2a086ee996f216c4b88cb5939a279a659c6b1101532c62ba8677095216ca657c353195b0f4c2274cab87a6212a654c2091459329e16b83ab05d5329616a832b04120bbc37a89151947278c4cd4ca18b3e168417d8179193f14ac0344c9d88ea1b3264dc6a90d9532661e78068992f20e42b7880a992714846494c8f8dbe1b74296879900d131d636f86dd0a5a1242637c6ab0eca1d3a633c6ab0eda1d324d3c9e3134d3196291828300d11d563aa8bd9105a2f7c637884d18ca31bc3aa8bd910722f14312875517b23194647883317c20e4c4324c658eaa2f6441c8bc518ea05244198be1157a31bc4168bdf144e31941e58069078621245bc880d0f36319c5ee4c758eaa2f644168bdf10662f845138abd10722f146378a7518ea105c1cd8849079a0f2c03485230c51323e3aa8bd910662f8442e8c8e992b278c4804c8f98de1d545ec882d17be20e45e28abd144e323c63283cd00d2188c649c5231091323e3aa8bd9105a2f7c1e58c6598de1d545ec882d18c931be3aa8bd9105a2f7c41c8bc50caa2af4513865700d20f2c6478c6f073132462c5849b08ce1192647c75517b220b45ef8839178a195455e8a270cae01a41e5883317c2101c5bc880d17ba212c3ce8c66991b2644645c9dd1391322607580e91865321e57680bf165532164938c83936e2682637c2831095316e058858c8eab320c5ef8c5b0eaa1d5c12b8abd144e31bc1e680690a422122637cc5b0eaa1d5c6378c838eaa316c12e825f04ae2af453a8a27105620bc5f08bc50a0213fc27c8019010e01a46418151083205e41cd4c838eaa316c12e825f157a29d4513882b105e2f845e2850118ea0064640c1510c4931fe453899498fb07645864c7b81ce0c5263cc80108ea171c2c54c7784120c4a638caed0bfe2e3a635c0bf188b16d42c688c598e225b23aacc5b04ba095c55e8a75144e1d544628be1105620d45ef8bc5029e05240438c4100d21d6432a85550c4523163aa8c5b04ba095c55e8a75144e31145ef882f178a053c0a48c75118a01a43118c478a5e1d62622cc45109a1d5455e8a2702da3104622884a8eab1d54635862b178a20d45f0882f17be31dc3c28c4710c931de6228c6b0c562f144178c6f90962f7a3aacc5b188a31ac3158bc5105e1d545ef4c6b988a316c12e825718d62f1441a8c6f17c11d563aa884a98df21841cd4c6b957a29d4513862918ea2f844158bdf18d6195c0344c4598b6097455e8a75072a31bc5f08c4517be20bc5e2862b18eb1a243438086988b31bc5f08abd144e0f0c6348c4516f131ce451891705d931166398c4517b531ce3e3875898e322b44b04c4d800a076c6264c6f98b60e5412b8abd144e20ac41a8bdf178a0f340348c6b8caa18a262ec65500d1316e62d839f14ea2af462e8be118d623143b0875b18b6289c6348bdf105e2f1427f808718db105c1d04c6b98ba2f8462d8419074131a61e68c4098c30f341e5806898bb316c55e8a2710562f7c630839f10562f7c1e68c5c98c31d7c62083cd073d316e55e8a75144e31840b58c5b029e317c4628be1105631745ef8c410ebd317e3ad8761051e148c0344c5b98c205ac55e8a27178a317c4178c5a98c32af45138c6102a205145e2882f18c62f7a633c88917b5318e620884a98c3289c53a8abd0732065c630875b0ec2148c631801918ce052427f8069010e0a3415781ca98cf2f140aa882f02da31964268bde98c72af453a850109fa2f140438835082e2f82630c197157a29d451382b3010e1f442a78be10ebe20ac41a8bdf178a05246204c5f978a20bc5ef875f157a289c0b583cb00d214845e2882f10922f7a62ecabd144e20ac41a8bdf178a0f2c27c8068918b1f4c3e880869173231444bc057112e22e262dcc4117bd31663d68bd698af1eb43784c5591220012629c5010ebd31464448b78989f0014626c0571122275445b4c4b938e31264f18920988f2f6c2038b79188b22244068bdc9887266c3774c418f261e440344c3f89fe30f6343862298770ef41cd4c3988ea2e3a61bc4af09f6119261ac327065e0be45954c33841e0844618c00500e622544eb88c4985f23140394c2d914a277a615c9b913c6271a614c4610eb1309e06685a0984b078c17e4c2381a61682610c0d305f9307e1a08b3c983b2cf460dc34b15fd306660c8bb50bca2e2a60cc5cf0ba62e3a60bcc15167a0d0458e4c15865e0cd45904c1398262fa45f986fd1801304e6098be30e0a2f9a609c6ff0e222fc2608cbb70b9e2f52606cc0d181e2e7c2e78ba2981f176c2e48bb4981b2eb45df85c517b9) (q (ReplayFast.packedGroup 6 0x2b442e180970126207c4e388ad13361bb411a81ff0de21bd43db84a51b762b62376c5c315921aac0e684671b722ab423a8ab106c62b4440f89d1115223844e388ad133625b4490846b0d76026404b805d00b61bcc3d587b70ff22b643d486ed0dea36fe2528dbb90262ad2376c7b715b21ee40e685c3102a2a8437683e31b7e0d9c1b98a9d152a0b546dd83148ddb1bb43db8ad90f721eac52289f7011221944098667156a32242dc4dbf80ee01d41f1841f1b7e2a741e4884d0b2e0bfa6dfcaa1148a27dc04482e705aa0dfc18a85f119122ad2379c5c30dde1bc425284bb09462ad42f88abd152a1bcc550835b1b7b222c55446f39b76042437981a7153a0d9c5544dbb948a27dc04480df01c630ca379c2d5148a27dc04483150212041c0bf80b318650d8e04c8097012617bc2fe8733156a2a543fd8239047e12943d581ff064e0d8c1b786f315422a744d082d501ce229c49383169b73170c04c8097012601e403b8a490e6a1fec11c84dd047e1eac0ff849b064e1bcc4cd88ad138e207c56883630be6087400b84b69b6f22dc02b4db58132025c37d87111b3536ce6d4881e9b6321f45684daf8ada36b605f858c9b5721f455e4da98dfe2b126d3c71708ea1b226d2cce30d9136566ca8aac98ab224c62a4da390ce2b626d0c4a50b65367e6c88aa09b3b0e8c2278aa89b2f365c4e84d9b8ffa2b326ccc6fb012e2b046bc87111599365e672858c9b2b1c2c5624d9395422b646c8c40d0899363e05f82ec9b1b207c193844e9b1711d43648ce10b15362612282490c26184409b813b09d6139c6274d8788c2147c24b4d039b0a33a43cd8d029b0b2134425865b1a7d360e3548bf299db0bbc178832719d933a61eb8ce89b0314a429286da9aff324c2814d7d8a5612426bdc52b092d35e602d805d01321ea43fe4d77901e287c55a8bc3176621d44358bbd1ae62f026b8cd6d0f3e1e846b84d75959a21d456c4d739ada1e743cd8d7198ba01a46b7c3d7109935b6424884b07aa31726b5c3430082042a6a6cd3717261c6c5884d378e021c0c5824c5d8cae3172697c54f0a861fea694c7cd0aca1fea693c3d305f5322e645881e9a23207c50e8d109a3b05cc2978d269a2b0b3c2234d118b92343a67ec2b1047932a639a823e9943085411d4953936e254a50eccd7139127861458068860f34a44fe89f7003628e41838ca9102220345048a41106e20ac41a8833141a28f45108a3113c228141948a11078621344258657188128064b486cf1152265a4f0c9f700360dc41e4884d10960bec0bb8c40860f28e41838ca88dd3335c2c94307864e33f437d8811101e282450e8a2d061a0c2c18386e9140a0cac500872d0e6e344451446e9901a2904516880f143a34a44fe8d1519422864512856d0046007c2e286730b1e2584456896d137227842d9880b0dd2216a68ac6fb004600742e185fd0bfe17dc50c8a15144a287468e8d0e99fb0c9c69489fd101e20344148a1d145a29042e185fd0bfe33f450c8a15144a25842b684a50ce622b44b685b29a23285435484a51992354437a4ca9947234445028d2913fa008400f880f143a32a44088a09145a0b5417789171236247445188a71152240c4ca896919fa20a437d8cc914521cac3968a151a2a280268ec96312ce228c4538951132a34742614ca986ca0ddc1bc8a09142228044068ca899fb170c2fe8d36995329041f88ca919f934766b48d2e9a33278c4c74d1580420074104870f044925c64e689709a23353469489fd06e2008400e8d19142234446b586fb1a2a20446508a09145a2864687896312ce228c4538903132a3324514872d140208241124d159a5227f41b88d6b0bfa17fc50c8a15144a345468e4d6b905220342fe85ff145a290450c8a15144a12942b68d1d0ce6356646285b29a37278c4b64d1592c6228c68a8d589a33203468c4d118b860dc44148811194228245168a190b8e285439b8d1b1a2132864fb801b01a6328417d828b05f93546651898e9a231bec3958d511a2135a637d87251abf357c5164d51945a35445144d5f999228a26adc8c9136624ea694cd5b1a52039c50488151abe29026b3c79d1acb0f644254d63894a1bba694ca1d1ab628e46948813148135861b38cf29abf34a451c4cef86ce33ba6aec3bd05f1233603988a11199356e6a680e71ab320445044d5787560e2a6aac99b13c6253a6a9c5750cd2184a68ec9f70046008400f801b0b2618b43218a3d109a21241d183d307ae0f543b18a0500d20bcc3cf858f123628a440288a7132a1b3a68ac9511206008c010801d0df6347411284c31402157468a4d519a6a33226a7c79700d1241e1e9884c915722ac4834d4d901e28726a5c98f0d9935266718c9c9993008c0108cc89a8f1e6c3fe4d4587a6350e3ca884a9a8310041cd4d3f8f36349a616cc2d12c934f635486ee9a77129469cc6a90de934de6878a189a6b34ac4814d33855e021a49bc93707753446010801d0df61cdc6884d3193ba245a68ec023003a1bec68e84c31a5f157451a4d2d8e16207a695c9dd132134a64388a249a4f1e740344d2598922402691c98d11c13486244859c9a3f22944e548e593aa239268ec733145a346e1048a009a33290443c8a249a2f1ddc37e8c9a9a2b1ccc51a4d1387860e6a688c2251401343e011801f1a15343624780689a17) (ReplayFast.packedGroup 6 0x37be0e682fc91c3170c47081049bd711cc4128ad09bd311cc5688de906ea0dac54c81d9153937a62398ad106c6228c4ce81cd15921aac6e08a9903b22a746ae8de7812e025403b8075089a204440684289b8b039c6e1c2dd0629370604b8093046a08fc0ff86fb0e662b3462b8ac49b271c0456244738b860d8c451899d139211cc6e149db894a1bd2239c1cd159211cc4ed8a990d56364c1938db29b6b0f8c1fb844b07862a926c9c097012a024c11a823f03fe1bec40f844f07a62a746df8ad9158a36363db86f093b7025c04a81d90e322a741e98d8c91430d4c2274473839a2b2435586bb00ba016c56a87a908e62a646da8099012e024c40f832710f608d456681ff1bce1fe2323c7ab0de111ce04b80950e32207c193833910ce364a1b1cac90d5626444ed83631532076454e847315a21c643238dc511420e8c17a8dc115520f4c56a882d0eda1b246f588449b8311cc6e08ad09bcf1eac3788ac491430d8c54c864703b22a740e688a1152a034c17f48a186c62a640ec8a9d039a228417f48e1834e2af2450c3631532076454e8dc5114211cc56885c30e320c9c40f89c7115a24844e888a911c202c46f380e715420d4c6e14de7864e170c04b8095020e04141108abd034e2aa41a98aa106320f8c2254ddd81ce37461f283148c8f11cc56888a106c62a6438c81d9153a07440eb89bb1322258c5648ab11bae2af45688ab10ada169c0e685c30c0a191c2c680b105fa22de1b48dbc8c8f1aac2b685c3148a27dc04486430c8a2b5402b88b7112622446ee8dd105f211bc1e48005154a0b943234ddd823e0d5c17f8ddd154122861b18a9908e62b440ec8a9d1b8a22841b48dc2914311cc5688de3039a26441b18a9903b2075c0e88473156a37146f48ab1152a2b4438c8a9d12c62b242e1807900ba01644fd8de701620bd406c8015013602ac2828abd1bae29144fb8089114211bc0028891112622dc02b86450b1a15bc55c862b0d06368a450c6ab0d9222843b1862d109d379e6f38abc9bdb377c4264de786c62a640ec8a9d08e607346f34de995a22a7455e8de9070621f456a83d3109a165c6f34deb8c5a119c2d14de9953a0d4c6de4de795a2377c17f4de584121bd26e2c47315a237146f1cdab15a937862b88573189d37161b18a9908e637145684ddf87a636f26e2c1d9153a07346e282f89baf1aac3b784770d91228635586c90b26162c3b78dde88e70d8c54c81d9153a07440eb89bb1322258c0e68ac90d56170c23988a11bae2ad42f985f70bde2ab454a8ab10e361b243b1876d0ede2b54424862d0b26162c6efc5710179375e2e18dd1156217e4556871b15921aac36487630eda2b54424859705f937462b6858f01620bf2450cac90d56209c1ac836b15422aa46cd86c90e362ab42fc85f315622ad42b688a09b37026404b87630eca366a450cac90d561aec2e180970b1e02c417f8ddb154a0f2456a8d7911062b32239c3631532076454e81d103ae26ec4b181cd15921aac2e18a4513ee022402c89fb1b9a2ad42398aad0bf217fc5588abd152a11dc237856d017a1634321864515aa015c45b88931122001404d80d905fa0bfc1ac83c915422a9417086479076202a05eca4513ee022405a80bd189d11ce6e68ab50d8e119c1b18a9903b22a740e881d713b626ec4d481cd15921aac2e18a4513ee026404b847508e611ac55885fd157a2a540208dd1159a191c193882706b20dac3fd8aa115521eac07381a702122374456892112da36e4401880905c21d342da80050a7219a4450889e9b730c5c1048ac48c8f2af455a86bb00f201d402e805b00b236e42ba864715721ea4328884d0b460f2406681530c4a375640686969b731aec56486ab00ba016c6dc87a905f20f245528dd39076202c16e8d9d90222a82323ca4513ee022440085790aea001455c8891112622dc02b8dd3012e02543238845110a36726dccabd15920bf42cb884915aa20b4405888510d62aa456c8d5d102a36e26e8c363153211d45588abd1b9a076454e89bb039a2b2435586bb00ba016c3ed87a71baa375c5508dd111020be456a8ddd87922a946edc83b05ba202a6ecc1a71551375e55e835905fa165c424888115a9375655e8ab50aea2ae44408dd395aa19444244dd186d6373e4468aa886c70d8c5624dcd8be617bc5568475156123fe00288ff112b275c44a48b9917201ca450c4ed1142256a6e5c0e7062d0d8e1b18acd1b8e2b446e4c8871579371e55e880d1ae9310e32886909843278c62146f385aa0c521b1c963039a2b2435585c30132025c049807900ee1bcc1b187630eda1fe43fe8ad50f561f64399873515a2212c610823503fe1bc44cd88ad138e207c6df8a9d1b8b0f4c6e1caa91b83222c55e4dbf812e02541a0832f1b3e2aa2610cad112c61bcc35585c3064e207c4e388ad133630843774db995420b745524d0b81760bb2610cdbf15591bce0e685c3012e024c37d86ff0e021b1411f8ad1155a0dbc2fc85f30bfe2a745588ab5152a1bb605f8d0a86c726440e68ac90d56025c04a86c908ce36e4556847515620d8c56886ed064e1bcc6108a9d06822aa42268abd081a368e4388ad898430c9c04b809505fa0be40698a95069a2aa422683d3081a368c56a46f3864e2a84197833b153a308454a46ed95921aac0e684671b722ab423a8ab106c6))) (q (ReplayFast.packedGroup 6 0x26404b807900ee1ff43fd87850fb122a62f180bf1b2e207a451c097012a0c9c19a8cad1551224e04b8095195d022603c80750d2e017402c866515622ad42b686670c5a01e403a8abd0d2222a42e2861b0c3a203440a886115a218043028aa10112228c4e388ad12da16d406e88929147025c04a88a3089a2aa419a8d5891470c9c1b48d591551224e2e280950126272445189631b9a02c445b8122811303fc5688aa10b8a15b4333862d149227ec54e832f1b2a271c4e48893115a228c4b689630b6a373406e80b1015e00640dc8088914b221c56648938ada271c4e488ad114625b44b18c910b6502265508a9d09722b442e2856d148a27dc04489c71392272c45688a3114a25b44b189890b6a16cc2c58dcd013a03ac22980c1000a224444988ed12ba375421581a90d4e221c28985350abd37566de8ad09b2b222c6ca8aa89b8325d46dcc98d1251367e4b789dd137536662b684a508ea16cc462858a9ab321fc56a8099012e207c37d8889159a31ae3fe8795158a1bfc56048a995622ad46358ad10b9222a42b686670c5a01e403a805d00b22af434b866511162aa46ac8a951b3236544e388ad12da36ac40a8aa09b33025c04a83270676367a6cac099012e025440f86fb110e2b343fd87fd10c6211c2254d598b9215b404c8095012604ac0928373064e02c454c8dcd12c2258c45688a312da27242d9881f09361bec3918d9898d701e403a8dd4988b35646e648a981ba2ac455a856d0cce18b404c80950126370454e88a915a217242da8c4512da02c405f88ad152a25844e3812d0b160c9c233881f0df6138c6ca48a9956218b43338dc1153a037455a856d11522a542e58c6a91532a7404a809300b227ec45480f106ca036c09648a981ba2ac455a856d013202540498075149201744fd8aa101fa0b5400a80a9025a0c9c1bc8a991b7224a445489750b6a16ec2e3849b155a1384395849709b5370604a809300ea29246f58dc115a2204407d83710259370606e8ab50ada026404a809300ea29242e485b512da22b44b089c70b16119c6e080fb025a0c9c1b68dee9b83119c55a85c91bda00540788a951be237cc556847515820bf40f88a99069e37026f9c099012601e452484b709b537c604c8093064e0d546f7c81f15321bec39184e3155937b604a809300ea292407c80fd06ae04b26f5c0dd156a01d452480b1015203f44088ad10b9231162b68c449bd3346c4e34dc18e46207a6d5c0e70b6936662708aac9a0f2584676c0e7115a25b42da4827904e0bb2500c099012e1f1c3c287f8932b11d42c548a78ada162a413cd1b12291b3e1af8aa080b70d8c56486ab0b8602c402d8a951b322ac441385f70bfe2ad4556856d08ea163c4b388a7132a1b3c64e86fb1b35209e55e8ad115920d8c02d8a951b322ac4058882715aa047c35585c319da2ad42fa8aad0e2e11d464e8991132a228c45389c912ce164c3168a011bda2a72676cad115920d8c02d8a951b322ac4058882715aa047c3558097012a15b4438888b15b22aa4227844d080e0f4c2068aa5153a2a8416b8ddb1a0e33b26ccc0b1104e2b5408f86ab0b8617f406985fb0b2e2b4455e8a9d155a1c5c50089c9114626443658c2d8ec62122500c81f10e236fc56c48278d561db44138ab10bfa2382413c82711c336ac56848278b8637042ff8abd156a2ab432184751402373202dc3630d76170c4708c2d00b636645688827157937362b6858c9b832af42e185ef1b9a2ac436786431b81378e6b18ac4904f2b5404b8095110a22045548acd089e209c6bc4d9995aa1aec56486ab012e025443f8d9915521b2c2278991064e322a6cec9c9103d016e07f88e11b3a20345688ac90d56170c03b805b00b227ec42685971562036400980ab04c60e7c552883b102a204c5508ab5158a0b7419d856d1ba71bfc615c80b1856207a6cec8e11ba6213402e80591b39374e56486ab06c603fc4708c2d0162170c03c807500ba01644fd884d0c5a165c55880d9002a02ac282862b0d2e36cc5688dcd0d9e370667085929b67368c55e4d9d8b2e197a6c9c5050c5530b6470876315921db44258ad491c302c456485c311c22b446ce87630eda2b546d982f705ea0f4c6168aa91b262724451896310e62b64424862d0b2e2ac42c6856d1b7536ce4708ad1074602c41b185c3153a0d1c1798917114627246d94d9d91c22b441d180b106c62b2435585c31b3a2a741a382f31236229c4ca8da90d95367656486ab05ee0bd461686cb1322228c4e48de31b270f4c554834d103d30b604b80930df61c6411f8a9891c323844cdc80f156923865648099012e23843b18765159a20843fe48e181fe20842d386bb0132024c03c8a4900ba01644fd88e1155a17e406c8015092e12dc26e48e186c62b243558d930d96263c456899b101a2b1456c84a508e71edc377436395921aac0e683631146237c4ce847315a237a45548deb1b822a640ec8a9d1b3a0bf417c80b107460f246f88ad5156a20b43b68c2d11c22a52616c5c30bfa17fc5588abd155a15b423a86430b1e30b44224d9d8d5607346e08a9903b22a7455485c3154a37bc0588df1156a367454a85fd0bfe2ac4556856d08ea163c4b088ad1372374a6cecaa9153237bc0588df1156a23861a488e101ce36726f8c5c30be617dc55e8aad152a069c02083490215) (q (ReplayFast.packedGroup 6 0x1124144852f02e601a2740c6a9174939fe4388ba2912b22540024e5d9cba112a4a2c9c5128939f65d88e7b90ea2e8a73cc3c10362112273bc3a301620bb273ac95f1287275c4a14e738786212a738c7371cdf17fc4144e6d815605a406d4e6b839207ea734c0490245399e02485ff025539960738ae69cc707340ff82369cc309fc1cc4e5f841e1ad43784d5b80e6356c1ff4e5d9caa0e6a72dc25f073139660e682ea9caf07c46ae4e55831a059c0d94e519ca21bba729c5751741394640285b69c9f122c36d4d4f87420e640b58c5e8b6316c418b47a58f32353a3d1c7a300ce1e924a4c9d5129139361048ba69c970b741fb838a9c93019403187a69c8f194442684238c4a188c147816b192601a2210c42301021082722c0e70baa16da721c2ad04c5390632d865900d138fe032806707b938f62e288a698eb31d401586de9c7714a42b44d8b8d52362a71cc33105ba0f941894e379376202a699c03b1a6538d616287cf0ff538ce013802b0b4126562ec856f132938c60ec8e2f88ea0172705c2d705aa2cea64bc475192e1b2463f89be9b2307646c88dd49c0b2a240434df9901a376e4098bbe9b8b1aa43558bee9b6705ac3144d9f9bb6367c6d54d9b9a6a0892461c9d51185364666a82ea954b118428249918dde35443644963804e05d469f49219016367c2d94917804e00ac2d14059958a365c4cd8651156215b42d388ad181a2af456880890c5a016430289170c01236e03980ed119226cc46d491795a22b0437f888b10e2221c5548ad9159a228c48b8a01103e132456483631392366c4ee8df8922f2b043548ad10dfe026404b80950126228c40f89c9138e27744f1899112c6245c490858d154a162c058846709ba1cec1b9844f089a048c6c883d307c6037455086f315392a9650083630d961d8c42583a307a60f0c54e8aa512db0b5c17548a3864e228c6c88aa080bb162c67086cc80b32b0437f8ab10ada025c04a809300ea01644fd805d10e22b644458aa91b8a2a544b68db31c0a125c6c380150c56054c20383c3089536ce6d980dd0b6d25b64b7896d13ba278c4b189c70b1a382c40f4db38d5202540498125025602c41ae836906e62a8454e8db3153122b640688ac9c5b32141894cd98dfa11d425e8cd90b1522b655e8d75101a266c71686511562377c5608d97157a1714562862d15b222b433987311b322ab2716cad51c572af4435899e9c0b0264049849b094a3812714c6fd0d9125964e689649b7333843644993939a264a4aacdb912a936ce0ec8ca49b2f2ad46d98d969bd71aa43818dea9c4f1ac43db8cae9b672ad44098db2925724fc4954cc18dfe1c2c5608aad0bda3302710c87d15a926861b9844493372af44cd8ad113422292700c4a51b6b16cc3778d95990625ca662c0990126292403c84e109c611fc25b49a193362b4456289a115821aa437f8e21157a2ae43168cc5156a204c6d14cc590e22b6440a8a0115422b2445188391b7a15d433485cf198a380265ac099012e1eac3db87f90f0a2b224cdc99b133f203456c499b957a266c43c8aa89337388455e8875159a389c55c866d106a214c367885b196a266a367c097012a0f8c6da86cf0899266e4cf8e2113422b0404c8097158a1aa46ca87fd0df61cc43778aad094a266a6cac097012a01dc03c88470f0a113c3ec88231b29389e04c80970f561fe43c28ac50f6e2b226dac097012a36d2710c05900ba198a4d0c05900ba26843314cc18df61c2c6608aac9c1702c4193812c9343389456889a11c163882660c09901263302705c099012e382a712cddf1b8d388e6ba8abc934301dc03c89a11c462b4440687d69c472684710c8a51579387e281875e934326843e38ad91bbe378e7078ad09bbf1e5466dc099012e1c943fe49a18f2a026404b807700f21f643fe8abd0df61c94393872915a22ab454c85e519b62a741a2881f139e26dc4d08de31b75336e3ca8099012e1ff43928ad11bbe212a4b4c96919b60bb2645cc8b12c538763b28e149c37039c1998dab07e2370418a4cad812e02541b58cac9c3331244b04e178746212a70ac6ab0d95384e18886f69b7f0c54644831291470c9c6df88a31539231e46380729b8b224c04b80951152207c54e89c707a6278c22589211b89378e3d58dfb1bc537161f1840d080e2a846e28aa49c2312942db4893869a0cec1a38aa91542224c54e4c6b8132025c37d8c6a9c1f21c455e4e0d8f561fe2705c7950ff1382666289209c0f222c568498b931a262a702c4db1559380e2ba8daa98872b243e387f88113022456a8c4311c138064bc89b90c26202c09782d505ba2a7467c8aa49bf71f1c56286b11591310e4068dfa81133804044807900ea310a64ac80b044a32544dc4e01902637ee56c8dfb15aa37fe4358abc9bcb1aa46f24dfd81a604b26fdc08900f201d432886949bf3264464d4d91812e02546c84df78f5a37d635886ee9be70b541754df187461d8c4254ded816237b26f7c0cd05fd0e0e1be80d3070537b623385a09bab076464d4d199a322482044c05d00b202246ea86830cbd37560448dd5157937ae0ec86cc9bab2b644388d97901e2b426cac099012e1fea6acc7630d9133d605f82ee995f08243784c918412202c3788cf5137529164f38925939a24924fbc9e7139727344cf48b783b20bac66a8c9c915b) (ReplayFast.packedGroup 6 0xab415881ca9dcf3a0c3ac4a51810a15343b08a5104c13b96418882d16cd3b8e2a8854d08c93b860ce80fa9dbf154425b4edd905e20b45e54d8d8d62363276dcbd90c662f2a76cc3eb07ee2cf276bcecf1dab2ffc3b68bec9da71eb43a64ed18332054a767cbff1d922fb202dc05b15813b366e2876d0d913b2e4e089b31d931aac3644d139a262fe43b68be69bcb2fb458d8bf71bca2d52763c0810d2d1a4e014802705f91a3e34980830d1d3b1603f807b0d2d3b0e418882b16dd3b0640088030b6a39ae6e083169c6f38dc73585e50bd62bb2735cb8f0bd22b9271bcbdd15ee179c5cc4a898912136a540ca89150136660ce80fc98b331645ec4d918e2a1c7c5f4404f8126013a1a4c34915fe0ccc56d434986920cc456f4d138ece1ddc5f24a8995122ed42eb8aec9523198c2ce4a658b4205dc2ce40898112193c5324a8d905e20c45af4a898b9e17a45744a85939a173c4f84a6180262982540cbdd177e174457b4a7d96562c9c2e78b3494f301940a94a7592ea1bd4538c5af062d29b63708a4d83922932534c1d9194d299630d865314a201a2530c0cd14bb0bf417d828b03ed296616b833d14ab07641754a518eb20a0c3b04a4d84fe07d2524c1d7193528fe3818d909447171c6cc4019946e00624f8ca1f13e1278e50d89e293bb284c4ee49d79416275a4eaca3f13a9273651389cc938b28ec4e249c39486270a4e0ca33138126fe50b89be937b281c4de49b993fe26e24dbca2f136d26ce51589b2931b280c4c64983941e260a4bfca2312fd291e2008d12810f27ec043497b93f625ea4bcc9f912f100de0128036805b27cc016493d803624f24fac0291cd5013e012804e80970094025404d804a0132022c08b0089010e0458042808f022c0234045805e0112021c02f0085011e0178046810f27d404340118022021a007c00f010d0036006808680332a1400c49f194da00624f1ca6900312776530801893af296400c49d5951a00624e6ca7500312716544801893872a4400c49c1950200624dfca65003126f652a80189373293400c49b794fa00624d9ca790031263652880189307297400c497f94e200624bdca49003125e6523801880fb01f400c407b80f6006201ec03d003100ee01d8018806f00dc00c402d805a006249ec9f1003101fe03f8018807300e400c4057927a015a002c93d000923f649e88fc80e7260c039489d9306227245ec9b31179227e4d9889e913726cc44d49139366244a45ac9b3116922664e2889891ab271446a48b3938a22ca4abc9d712ad242e4eb890a91a7275c469490993aa2422475c9cd11d525d64ee8e36927f27744bd493193ba24c2467c9e3119d23064f188c0926b278c4bc427b927e09ea464c93f1191029e49f80a6921f24fc49a48e3927e238a47bc98d12fd23d64c68974838b26dc0e2480b9386202a479c9c1101523ae4de880a919f26e440548cb937e202a13dc90f04f5071647a81c4919323dc0e248c191e607120b2c8eb02c9029e46780a680e7232c03948bd919201ca02bc8c100ad22ee45d8056913f22f402b4005913e001244ec89d0009226e44d8004913322640024d899076362264bc6ab192d22de38d88b693231aa44c84d8b8e02362a644c031191130ce0198c329a3b025468e48a9868e22a20efc02103bd35e604b8d789ce30de47384e6786f2399a6eac7031ba934462e48d108577023c15d41a9811a06a20d5c08d0355031600f80c483bb00840ee40ed806203b2109c033042512ae01a84aa895b00d4256447b804611ea23cc02308f1011600e804480870074021455f8122157a023c01d008d030e00f80c298cf20b46334e6b84fe39aa736c36b1ab9395e1b38e569c77026471d4d7d805635f26bdc02b1af512de01e84b6896b00f425a449580561252027c037009d15a604c85688ad702642b540d7804e035a06cc02701b1036e01380da85a7025c16942d1812e0b42025c037009506de04a81b6809b00dc02641b3812a06ca07cc03901f103ee01c80fa843700ec10d40fd807203f2248c02b092107f601481fc836b02540da421d8076087224bc02b092d124e0158492893300ac24c41fb805207ea0fbc02903ed07e601481f883eb00a40fa4e55812a39526c3c0271cd92a9628f8aa491f300ac6c3489183c607b413141df8d521acc35a800503be22444ea88f89d63175c6d54e5d80ce0f82659cab1143639742038bb11d620b3c7468baf19663ae275fc04902553af627f86229d7713fc3af4eb9878634742274cb386ea39fc5d649bb93ba26ec6594eb78f0a212a75ac1b1089d3ace2aa85470ff515263fa85490ff93ac672e84071d5f2ec473d8baa9d5b13fc2ab4eab865a31ea754ce8f175d26b64db89ac9d4f01240964919939a24624d4c9dd13513a960b384489d471e343ac851f0db53a860cc839a9d3f15d45cf4d1d909634744264e838f0e1e2403448c3918601ca72ecba31d062eb4558888710fa2eac5d782cf0786111c1b98e5c9d3b0a0c1314e51894a39426fac4a51be90a86150829f06253a6e05d83b905d93a6672c86e2917f015c4c188be9d2f15d42d94e95900a1b22749c63317413a0e5588a1b06ea3a0c748cbaf101a3a3e5d88e8d90d62e8a745c6230a461ff2744c7f50a521fea743c19308993a1616a80e7065a0c5c6e085b89d070f0c425884d088e)))) (q (q (ReplayFast.packedGroup 6 0x41ae3aa8b60a0d32af4007800d139931360e98c4ca0cf1abc16c8974a0c700d444b906299bb0bb466e858ca0cb0da46ae50638a7a062c617429d862a0a7418b50618aee12742db505f81660b6c1764d0d8b3e16840bc8d0c99333be464c505d8e5e416e02484dea0b32ffc5fb8c578d62315a82bc00f002200e282ac2cd0895414e2b78612a0a31b2c28c86cca09f0b343fc4fcd8b923e124fec711161d0c1e00f801d060e330c7e689fc824f0d74093504d99ca23ca6c7c33f1b1d412e2b68b06a0931acc4ba5047851e0f72822c4c508be124a821c7151c3941061d1896c9c3b076470e503f99ba163a81ecc7f119540ee0ec82249a0b1e7c6824f9b9f36076455f503988e212f281bc035006216da81ac8c3206722bc02242958452089414a82ba9f8f0b5c1d48fc6a06318dc2c5502f94b22f1a816c70d17e140ae05f858ea053173425290278dde20142d95025891a1b6a811c2091dfd408635a82030de1407e230901d8a3e124a80dc4a5097922ce45988baa00f401c25e50199852124280bc5ed0b390a5e14b8226a02b19442cf50138a3e18a2808c6dd0dc21cac248500f8686363a806c811169d402e24685a0a01315dc2d950079a36253a802c81116953d9e5168f66a00715b42d950018d5223aa7ffc5450ad53ff676886289fdf3fbc3114ffb8f061b6a7fcc6e11fef29343af4ff18c6a3fc27facbfb0d562fa27f9c20917ad3fc609b86129fdf066431448f1835222f44784fed82d202ac06b4f2d806a00bc7968a629897312c77f4feb8f16213a7f4c78b0dc1342e16b83a91a153f9e2ad84a109813f963bf8a489e830b747a04fe38a3a15a27f0ca9d001a004400789bc9fbf173c5e14e938c863a4a7eec173025914ee29d845d186105fe0c3817f02113f6e35487030d993f66007898c9faf003c4e24ecd8e863b3204ec09d0af216d27eac2cd08993cd679a8bfa9fa713e42b44fd19022295a7e7c48d0dc53f3648e8d23020d3f2e246859c9f9325b47aa81cf189d028e2bc80a30b693f1e06082f09f8b15cc05c858c9f87320c4654fc18d5222da7dfc53f0b653ef638786f688db230c2368c2e9b671944424884d1b66108a7ddc6ab16613ee631683a310993ede59987b1165d3ed6426884b0f423172236cdb708da22527d9c6731f093ec65eb8faf8f6e2f626b5c7270fe91a962b8857311290a7e48e8d2319ca246c4a98c7f017e17740208475053e35ac35284c29f5b030405c8db7117631547d5c8b3040601141124fa999761e2c39588490dba0a2c62e4fa79f1e31046b64fa58ada2f0a7d1cb8707ca2d527d0c9691b993e7e467898f0d953e7663f86ca9f37022c0478228853f11d438d858b100a327214cc299053e088a7ccc45912e911b62b8846d0b153e5e4078bba9f2b28ac3c5879514661ebc51b4f938d562eea7c8c4750b253e3e32b8d6e9f1b203c50f4f8b901e2eda7c4c5710d6e23aa7c3c2550eb53e162b685b49f0715b44754f8185ae0ea47bfc0c105d93df60c9844a9ef70044006803a9ef301041134f758f6e2fd2723c1d90da136ce1eb8ce9192614b43148f750b45108e42684231091245e328884d10920a3c48b8e471b661e2c3cf806902d605d431485a31eef15345524db38ca22134424828f122e391c6d9817500d2324c3148f7581563b426d9c28f0ca2245c2cf85a30bf214b4249806908c236ca7b9c6b518613dc648a8f15119d3dbe3228641112d3db61a28f5585ae3d522c2c2ef100a16143664f6b99f6296266fc0bf19be36b27b4c5710ae63152093c0f7024d36b62ee8dac935f15f444c47818f02015c4d74f67958629ec45c4f658e1a2f8a7b1c1d91bdb34ac69886cd1bda0bba7b0c6b71ebf15ec4ba4f5d840e080c6184f5b8be216727acc6df0db60a340fa4f579b0215a27aac3a703ab07541754941929225026bfc78b1afe39044244f538afa15ec09c8c309aff1e84425828b05021b843ad875f090e153c6bf4f51926625f46c483889e9f1e2c424884b0db614ac7a6c1790cbd3d2e7a58ba30b8e2e3a7a5c5c50b9a2e227a4c78b0dba2124425828b1c813d1e3588e009e8b08245be4f4386ee20a27a0c3f706293cfe6d58b4e9e7b1ac45f94f3b97ca1ac45f14f3997ca1edc5f14f3787f60fe445c4f358f6e2fca799ca3b15a23ca45fd4f318f6e2cba797c13b189d3cb62ae84c09e570f945c34f299e36196c32c8c4119d2212a790c93f0c263c843084f2797aa2edc3348bc695732ae4008800d001e25fa726c32b1c9a0c4a792c6a9165d3c8e16b89749e4316cc2da8f1f030225d409e82d91132239a78fc6a90d5e3c3a78ec837107a2f4a78dc849109a0f5c6204f1992ea279278bcc9308ca14b429588489e2b1aa45eb4f138c5a30b2788c1a9113e23c2787c0350a6e12b4002894c9e1b190423b858a9e171aa44ba4f09965219a45934f078aea16d21a0cf0706960d0457e4f0796060d145904f059e0a0ce41a28b1c9e0b2bf41978afe94b30e9452c4f03906e20d45af4f019e023c0c5e2867917693c0e336867317653c065f08bc30cd22f4a77fc2dd06253bf65ee8633179d15462a3855109c13bee12f8d4e9df303541e882fa9def039c2dc4ef59dea2bfc1a78ade9deb0cec19c8ada9de72d343b68b489de32f843198bd29ddf2fb438c8b1a9ddb064c0d94eeb8f4a01a424786e09dd3) (q (ReplayFast.packedGroup 6 0x12946fb48278ada172c05f88271b5542862e58e1aa13f04b4094818f036942763c28758a13736845174fff89be3ffc2715099944628ba84bca231455424e37a80e51eb942464348018a11b11dc2378c4ea0b31cc481ec88100313e562e2856d1b5623146d64f478df6002c004800714563e543c589b71e8e28ca81ac6b11b6940662a686289c2b27ec0058009000e039c18a892911ea36ac7c2857513c6245c4bf478f83b638523c6c78f0f1a01a27d4c2090d660c5c07488989e930dc4767c0d305f53a8e2db8d559b2a1bd264fc4a50e1e010437a8c619aaa1302218c20901ce129438780411c8a25cc4bb890511c624ac113810908620c624aac73109c51a6625384a9186110be1ec83db00d10d96425884907b20f6c64f41e997ee20445aa880f1786208c1938ad914860b540f48467206a10bc57d8379163608244aa8bb10ada0d945f68699173a122c6308bff0d6227846828795180a1c2482c899d12ea20e45e98fb510760f345b749e19096212436e817913c131867d48f4e8d332ec423384b9094a1c3c34c86f50dee1ac43d58bff1d461e2c80c46998b8e15b44ce89a319ae32f447a88a7097a16cc34c8be092ab2fdc5aa8b1b0412119c16a8ad9148639dc5e9857506ca2fb47a4848d17fe2e743588839094a1c3c4ba899d0de910be81a81e917ee20445aa880f1786208c412832712aa2e1c073846705aa31847678bb10ada172c05f90810b1e25844b58c4911c60c5421781049d9f2fb4354846715b2290c73b8bd30aea42345b79015109621346c287631c8230143c986fd17fe3b3c41c903ca02b0f2c1e69014a11b0f9478e8315211324ac40550159c8201a429688489cef245c328884d10920f2c1e6852d00d13186073846705aa2b64521908917623d24246848f17fe2e7435884a50baa39dc2ba8bd3122e31847da4e7795b2290c2db896f1a6225d441c8bd31f6a39dc80a508981ce0b5456c8a430ada172c05f90810b1e0e8c1d28961109621345b78c491a0a05b418a83e3073525564078bc310222d54073903503d2119c16a8bf7064e2b64521837512aa2c6c5ce8209062e248c66b836517da35c42468bd317c22ec4842c56f0c5e36b2815c56d0b9640aa81acc0b206a2e747958955901e2f0c5fb84a503d2119c4088b5505aa0c9c1bb837515f62c6c07385d504121c3c020831712aa12fa81ad03517da07a4233881116aa0b545fb880f17860c9c2468bb10ada0f845c3837706ea2bec58d80e70b9602fc10483171c32163a1f0c3e11815420e3c187f2a10315b42e580bf12d2163a81acc0b064e20444078bc303d2119c1b283751e570f845c34e1d88be12da63cc5d10ce23bda1f0c88517c10d965fb86a90d762d5416a8ad7151e2c6c10481d90e063f6c4c78999194631244558de50de20c5c11284a509520a8407580e7206907a64088b5505aa0b9c5fb8823064e0d94605908906f20ddc58d8b87041242041da82eb123624544828c8318920c4c1f183e516de07a45f686a9147e1c0c3b1877704461bc460282b70f561fd20f4c6df1eb207a45268399074205ac1f0436590222d5416a8bf7101e2f0c4118825064e387458d820921020d945b78c790ec63cac426908317da28fc6ea83a5131e2e1c6248377062e039c57d508395b2290c3d08cbb1f6a1e547208bff17a63c746028bb10d6215bc4ba87090f5a3eb64ce86f09e571d8c10482d515b2290c1d182eb147e24545f68c491a0a0c4c1eb8f2a98f32c6c8408bf716aa082416a884b0db60e8c5f682eb0e06246c4828c83044a42146f243659046387458d908117ee20445aa820905aa0b9c4078bc3064e2b6456b8a8f148629041b2884b109239cc36d83a307960f343168b8706f62fb41758c5d1c8201a407f8703123624745f08f011762142c4828ce50b8a38f451182231b9a11bc15c8fac86cb387458d881116aa0b545fb832715b2290c3b1836507460f3451f8d0517d90d9670e882510460b9c5fb880f178620441938ad91486213463c908d17622fb45328d852126318c602836517fd38765fb881116aa203c5e18823104a0c9c1ba83791c3a2e1a63cc62d0ec615b45aa82d505ce2fdc56c8a4316360824840908d17da1aa43818dd5131e265c4cc8ca3119e33944558de518f2089424d9082a11b1b7c6828a4d210f05b41cf5081839a07648464e1d85aa0b9c56c8a4315f6039c70e909116de425c46f8923062a0f8c8408bb10b96421c082842f05d9425e57d8e1d05ce2b645218cd71a620bb41d1884b109a18b48498bb1212b172c6d750938b4239047f68283073d424616a83e5074a423e18a8c7398e6248a846c6df17d942264128afb1c3a203c5e1881116aa039c16a82e717ee208c1938c0b211224548438c4917620c5c18a85a114ca08241f18fed16360dd48458b8707ca2dba845c39b07420a041f0508990222d5416a8823064e0bbc17681cd076a1b7c5c38bed06ea076458d50878b9615b448a891d1a36348c2db8107210b126c2529083807e137c5ce50818b4216747f68e4120ff0e6c14083a09c3b02c405f85a117610d963d686fd0d560dc41bc836516722c6c5aa8e1d19ef082467b4e9d87360e7c1558e9ca0fb07c436e507b8d5640f470e5079900e0baa83bc35906ae2a0283ac50d08f141ce3aa883d16c141c623a856f20df40f4364506d9062) (ReplayFast.packedGroup 6 0x289a0dfca43000e002400590b280c321c4521401b800e0024005815913aa283c02f8a43141643544de8a27070e0ffc196806113e2006c4f185ef1c65006e196866d106e0fdc16e89f913e6006c317856f1b5a337c4b08cd1189224d4467885b062a18440df82a101c6037c29d43ff80be290c5058a27070e19b4507883705ba27fc7c680250aea170c2ff88bc870f282c02f8a43000e0024005815913aa289c86a89bd141e20dc16e89fb12fe245c50d8a2f070e0cb419589ff1f1a280c01286730ada39c445e4387800e0024005815913aa282c02f8a43144e27ec4bf8917143628bc86a89bd141e20dc16e83ff070e02fc4ff8f8d0bfe19cc2b688bd942e00ac0058009000e00a441086df136e28ac25287538d522482349c6730056002c004800700522134425862d0d261b7c84b89b68d2715b433990991e8d0ffe0048007001605644ea8a0b00be290c513802513720c44030ca0f07ee0b743398060804b009c012800706ee203c0968129035e03f21c3ca27145e0024003800b21aa26f416e8a43070e27fc7c685ff0ada285c1ff892319ae34c42c68fb905d90ffe5218a2706ee0024003800b07ee0b740128029062a0c4c06e81ff21a60ffc221823521610ffe2b68673145e21343168dcd12c2346c84d43878012001c00590d5137a0fdc16e83ff05da0e8c426862d0d2636b41c389608d27002c00480070ada0c421ffc009000e002c1fb82dd122a0e1e624831501ce0c4640789f0834334c4534415980be290c4358a2681670bf421b82fe810f1154276407392560c5a02fc00b0012001c02f880d215a271202fca0b00be1a4c868405f800e002c004880d00be2712030c5d11c29017e0048007001606844098a1f0cce282c02f89b9217e018447a89d102b2207a030c0e70056009c0058009000e36ac7e6807280bf0024003800b21aa26f450582d50342199c05988530056009c706881302b226dc76f8a1f1b3242fc40f89c9139e271c6988c831a3628cc02f8087052642f403040738aea42ea030cd1b05aa10ac4fc89f30056009400580090036018400385b50b66368407580e9062212a44df8699117a01cc72f86b5127626d44ba83ff10760e1c3e288c10fb6073c0e9856b140628ac39784dc80bf0024003800b21aa26f416a866713f227cc02f8027004a006c030817b035e1a248668125024616d42d98da106e603a44df898d0bf6197c42683a307860bac50781cf0ea528ce333805f00560094005800900c2001c2a3868712fe15d46d089bf09b617ec32f884d0786283c528883d146538360048007001643544de82d50cce27e44f980250016002400d80070052204c0ac89b7143e42fc40f89c71892346c189831503fe0844104820f01d603a434c8a030b660dcc11a90cd0aee0b0c0438533186506860598a0b004e00940058009000e00a40d089bd05aa21941f1840f0822203440989c5143e03f43498159136e087485f881f138e312418983150412039c50189ff06e608d421f8122946f21ec00c4a2f8b8a3e32503c0eb0b690686013802905fa0bfc21b8864816702cc503800b0012001c40689c5144e002c004800721aa21f44ea40b38016002400380b3102627c2059c00b0012001c50590cb215e20344e28081004a00a405986fb034228dc4db821d0e1a280c167823883431c14517415980160024003907b136d02ce004800b000e20344e285a7150a0cbc16a841102f61eac4fc89f300be006c030881f1392273c4e38cd71906312468d80b314360564316865f11523f1434489ff035e26dc72f8e0d21b60682706ce5f035e05ec4fc89f3004e009400580090036001c0ca814f0246283c1b9898d04121bdc77f875387e61a620acc0090016001c2d38a85103e271c68d89c91a62289c208808300be38344ea8849109a0e8c1e182ed017e27fc0d78753205225fc0ac86690b6a037442e81a0a0531a243114753801601843a98504816720340bd87ab1c6628bc0058009000e271419785a7150a207c4e38d1b139e320c51389f90036397c05989ff0bf6285c81484a50ce216dc37786f70d663222059c9d11a46271c68d8c490012002c00389c50b4e2a14513832f05aa27e44f9801b01fe039c6d58607053a0c5c2db86710972082434c88c3016622bc0238106a1b7037414e86990b6d42fe01580270016002400385c30b9242fa83dc02b00521bec37f86df14551c5638a907aa1a7009c0128377024542be015802700160024003880d1026271450f856d215d43360058009000e1a2434690d2a19743343e7800b000e002400c880d2195432638490c8a1b3233c4e350cba196271286bc3c307314356013802907a60bfa349c327065e1a4c50350d392fe15d450f50cda19a43464068a3aa19b021c0058009000e1f3486650cf877a0e62866c0192197221c51350c98f5a1ac464850c78b92373228ac5130a2a229a862c16302be3732861c3731dd928ce4dd8a32a18308642048324a16342c44c650bf8b42278a85ec5750ada42ee4bf89e3217319442d150b787e20c4a35eccd712ea1af42c550b58aea1842859c9c510e2289a858c209145d42be2ba89e312fe168c32890ad93aa383643e8a26856f0adc2ac8e0ca1571ab43578c54853f076414f82eea15321e4521503f88ea32741778805207d429e4b48592a14b1ab43578c4ea147))) (q (q (ReplayFast.packedGroup 6 0x2b546568fe10d9e32d404b80951c5a113c1e18de69c5b0c9c1af837515422a6488082d50e0638b48994cb5957a32d44358ad4a26b21e455e51338d521bc2898c1fd03953ece2e28fb2996b1ec465a8acca25f20842ce512d847e08f4895c1c703f544a63c28848a24f19cc2e88c7b1b823bda892c2d505d9448e2ba86791b4144860c385b49f7f1924238858a8cff039433f85b48a8315047df511f83d60bfa88ec0d905fd446e1f88c7aa233140431151178eb62b2288ad017096d266e328899aa22705441cf51118eda1b2a887c475155944361018898a217199c334910a9c0315b4700510b8c462ae2884c1510c51310e04c80970ec61db46215107865628fa882c2dd1f85440e4ba892318f5440604b809303fe082454c83750e6608f287fc09501260d5c09550fd825a04ac05480fca1f7034c2cf4e1d89c2387427150f986a60bea87bc2cf0fe943d61eb8c40a1e70f241cc50f18eca1d32538c80914e14076614901ca1df097c3af50e985fa0be40ba90e8a1db0be41e3c3c5078e01a2875c2fd05f21b7436f81750a5a43a61478068a1270e6c1d08179050201a2813cca31a36409c2d985b90f8220142bb85792125409e6518d1b204d439e1b7837100954396297817900d126be2bd89aea1c70f2c42550e1909a21241e68d3ea1bf15bc2ef8c2aa1bb31041ed884c835b436c22481ad00d1436e1668446a1ab2a84007800d0022275a456c179115a0a0462f50d3859e1ff2868d0cd170a21cc60550cd90ce21fc5c349f38bbe27ca865c0cd01aa055280cd0190c4926e654a800f002200344dc475385aa1d4a85fc2d506520c4a85ec17501ad22b64568e40a177408c18983150412039c57850b996662c844468b2aa0472ee48118b5ca16713446be5009907a25d26d2c4751b490d962299008800f001c1b24e77800e39da80ac007202932660038c98885f001c2175057800e415a682c0071a091e36003878c98c7001c6314f29800e3ca24f0c00713c134360038d0c8847001c2114fb5800e3ed27d3c0071f4d35b60038d6c9ef7001c7bd4db3800e36ca775c0071dd53c6e0038f1a9aff001c6bf4efb800e3bea03ec00700f93b160038ec49dcf001c7734089800e022203dc00700f500e6003803880ff001c03f403b800e00ea01ec007007934760038d1c9d73001c75c4e41800e39023d2c0070f49353e0038d4e9d07001c7414d85800e361269fc0071a7d340e0038d029ae3001c6b84ce9800e33a26b9c0071ae531760038c5c98cb001c6324c8f800e323a034c00700d1317e0038c5e9883001c6204c69800e31a2635c81f110e31ac56650b187460bc2857c52d092542b62fd80d6a15317ec092509b8a3e140a7bfc16b02a5385613382909c1b09fc130497b800e3dfc1e9807d1c2a25ec1b382d30512212a4bdc0071c2a3dfc1e9807d12f6241c4258e0d051214bc16980690f4e05dc0f88300a13314bc4254e1587a6213400383d31c2a25ec84c8c631efe212c682852f0f4e0a3417c4e159efe385400c50999efe00641e99097089e38561b58e151389425e1e98173109941ee3ea88649eff0f4c7bf879d10953dfe1e98f7f109940fe0b7844a9eff001c7bf836712f60f4c4258d3f0f2a05dc0fb82fe9f2305cc0d94f8d82da05527bfc97b07a6212c0038d3f1e8f0bec0bb884c9dbf21bc4e14e0d9c1a27143c28e338032385644389cc9c1b001c4bd8c4107b61e2c3c9884d1b5f05dc683c2fb05fe0dbc0fb4c4d88ee11bc6264c6d8d52338c63682991a0d36662db853d0b6931b664d8a4918d9341e7ae8c2f044609cc44b4299840e0a643784ce383ae31b60e88c4e94870b54513c81513ad28760e982d905dd27ee206801b86b60c92005ca1d0b1d002605f8a2e800f001c0058009144e006c4fd89c510e220545214a3b8e6620a2519c7ff0d9503e60ca80f8945f1c6c23a8ce3117928ae2528a1f8aea19a42d942b98572075c11143b9874a0b5c51f40bb877202ec17941a78aea069a45ec1d9117a201c64e41a78cf216d2082c1a70209286e25b84dc942f15d433485b49427190c4534a0f8ada25d2505c56d0b6d280e31189ff8aaa1d624fdc811003527e6170857312e927ce23a8da7100a163a4dec3c905fd25fe41689ba92d3172c6d546938ade18e42c6401b8036284c5138693215107561d881d4927702e40534693944e006c509888b21a119f615984268a37097463644a185aa0ca41f780eb06290ece1d98f7e893b19f425085b28623220c00c4159825204b4030c18f01f9017e41c86b111e500ae3348eb0805302fc2e589691b5d009e2f08f90804b15bc2e58daf0cf2341a00dc01b000e0024005815913aa0f0c0308a3b109a00a473689bd00be290c505802b004e127401289b90b42289c316800b0012001c50d893b06211276513849d1f190a7e05f829e893b170c1e1884d0c5a0024003800b005239b44de849d13fe17f42ff8a1b0d26285a24ec67305aa002c0048007065a039c49d89e30a3625fc41a85750b6a25bc4bb892b062a24fc24e49b58e6242424c6c4a51d0924ee3398f9491831cc441448bd83b21c6c81f46c5813e04f229dc8f3101625d4672891f1392163c17786c5103d146e01580272171127630983e3025e0e6a0dfc3bb113e24e2030c05f00c1006e02f801b037d0ffe28d86d0870f1274618406180c2) (ReplayFast.packedGroup 6 0x10bc63150dd80b243744244f4780b20f247a38c62a21705dc17d50d1a1a2301a880c0590f2a393c4f050ff80b212347e586db0dbe2994297828d00d13656104870f0de928ee1ba8a3a826736542dc40b7802e13f413140a7912e225405b8133014d377e0ca8ddea1e305241cf50c1a1822cb2484c735193d23ee19d8b1c83bb082410781dc913b077444e88fa8d8b24246db41858c2e18440c286c4a1831bfc59750a385821fe283ac6ab1855415e208840f1fc1401e16e8c2a9fe3066c0574fe78ec615643f94fe586f23a9a7f1c5431fc53dee1fb82dd06353d864408b329ebb21ac59c4f318ec6362a711c4751c453c861fb8f1f92ea3c3e4f2885a9d570a2c1cc4e939d262ce274ac7b713213a4e7988b309c9711d42e3856d0d523684420896e9c5b11d42e3856d0d521294380884112de26746d088550ddd21066958cd70d9221042c54e2b894a1db44c84e2588ea1294711c701132138862b685c71b15383e58f82dd1639383629085049ba30ca46e84e0796c607645804dff86520cf457f4dfb8336107a6f9c62b0c4605b40a94de780c619926efc0ad02a5376638086fd172d373e02c800d20ad37267498ba30c722f126e3c8f90c56188c6e1c16d0a5619926dec4671bd536ee2378dbe9b6320e46d4cfc31bed041605f833f0209368e2b685c51242202c25484a7125636fa6cbc5c50ada1bf425284750aba401c6d04c7398e631ea6bcc059001e004400689d49aeb12dc699c4df09c2149424b4d2583b2337a671c46709bd336e024823e993f012411e4c6b856202f602c80bc853f0d0c14f44318baa10c2626c3332235209e16a88268f1f1dc43c7466180b205a4034465d8cba01943304ad98aea3c8245ec71b11790a7e38d829e804300846714ad580423132218c33108611a6601a869895a300cc7ae4acd8baa327a413c32d104d23c604688f095931aac87843b9867a0ee20eac33d03a92b1641e8ff0958317347f3445b88b63c3a22ec45d1e3d2af641c8f6094a3155452844738d6211ca55ac7031fc92ac638390a2955b20dc7254aa986b64302550c45520e907a640681e895330724706454589be151427149dd80b2003c0068011136d266e02c800f001a00444ee40f9815a03e2452c0591a6502f60078f7a812f238c4b540599592025c56880591c4a2b0204cc3c31099025e05e8abd114a026404b8d790ff902f605e8aad00b22b0455e87271149228e1fb8efe9127190c71e40bd957a02f455488a3112523861948df29147228c05e8aa900b22b0455e8ddf1c0d228e5668abd1b9e02f605e88a31af2388a05ec0bd11c2228c71148e180b2336c56048a3901a02f655e8ad111c22b546d18abd0bca02f423388a313362a64424499b957a18b46cb899b18d62ac44e48cd71c792a6655e8d79114902f654c805915822af436d8d79159a221c05e8d7495332a64568805915821c946e34a99957a22946d48ab5158a129455e85cd0df6016456087291af236c45508e0f15b22a6443e888b15aa32ac5544a9995320ce41048d7900b22b0440f89cf19061b8437a8d25149a1ac488b4db19c1e205456c4da98b4e365a6bcc05915821e545644d258f5637ec3784ac995922b52662c0bf065a0bb2660c0d318870db417e4c2d86ce0be2564cabd1c5636c254eca711b552a5616a8a4980e6269204ac7251051016604a8ad9101a0162500c32b03b2391c4cfccd512d9224e4428ad486c707240fb40938792213a03cc25f0eb501665688da915a22af47108ad1157a0164452407799ae34ac6f3407587ca370a02dc36d0bf6034c7534059958a025456c8abd00b2173c6dd4059812a2b645008ac90d561aec02c8077152a026404988931392273c4e38d2b1906346c02d8aad00f22ac442487630d921b2c233836309b6138c24d80750e6a1bd454c8dd504122a7455080f721fd016e04a8ad91402224c4e48d2b15921aac35d805910921d8c3648da708ce016c5584893812a2b6455e881f114636f203bc09515b22af403b899f15a902f64068ad080ef02f463f89cf158a2af403b8ad10bd21bfc449881e817b02f456a809515b22af44cfc80d1b6102f605e899f159a2b14354809515b21aec02c8a0110921d8c03c8aad0e021b24233805a80f3025456c86bb00b221243b18a01158a01e41b185f915a21bfc64d407980f2025456c86bb00b221243b18ac50d520264049880d09c63314568846719821b2203cc6bb00b2025456c8a011a4a21243b18ac50d52026404980790df6326c364836308ce445426d40bd8d76310c02c8abd156217744cf8acd012a2b646218ac50d5201dc56888930dfe207c4e88d23139e320c5008ac91bae02640498d79155a30b464d86c906c6119c23784e309b61cd424d8a990dea375452481d104422a7405e810b120e37626bccab118862b14354807715a230b46d34c439562267c5668ac50d52025456c8ad511c2310c6bc86fb0e62443c3644d79812a2b6435d8099012e1fec3e38d78933f37245688077812a267a03acab50ada126c55e807700ea01e455a84b70b66118c8854de79d2a162a6f1c017092d349623f805a996b0b5418b48ff85aa277c492831680b7167402d85a283771abc0dd86ca842723fc1094095812a378a656c3171a4a0892367c2d51d550256562809510a6388a04ac07900ee01d489a8aa91bfe)) (q (ReplayFast.packedGroup 6 0x484c602886b17b5484e434920ea4232f845d885c517850c7e0e5831f0435483e4408be0a41b30144368b809127224c5e1520b905620b45ff489397c2224c5d852098dae021400b88170c46189427883970922072c397821aa40f2efc3398bdca40b213c8f6520398222fa27efcbe11fbe3022900c84923d947fe3398bd4a3fb0be417f836d01b147ee6018c0b10de301a8fcc68722ca47de40691eca3eb300c5c2888d17bd47ce441888116f147c68f891f315ce17445d151f38b8a172c57651f1976a2e7c2ee8ae8a2cb47bc2789164a3df189c1c9884e896b005c248851f0a4a12d42ab51ed9d42300c603888717bd47ae2658525092147a661983128d0b052440786250d0a46b4006906910e23f5a878c06909f23b9a0cac75b0f0e3a0c1e390f0815b065405680fca3cf2fd431c8bc8897b12942b684bd197a23ca8f2c06500ce0f7a8f1c1d9067a08928f0c7272049477e1f983f5185d47764d4899c9a5b0d1c69651db840e1eec37851ad801e46b26d4c6b11b51291e62e83d50cae291c200814f088e112c1ae81b2953b25bc4918a9ca3b340645528628a3af19447da88490f1634140b5817523ab40643148aa50b45474e3fc87f3054609f439482d0a19b43345c1886d18114746453858b0ade2eca8e7c069232646623eac08101061f528e6c6ef199a207a8e5c52b232547262ba86690b9e16ca8e3c2e5119d47160f68300a387034c8a74f2f826e3cba8e0cb0d0e3e2f6a8dfc849109a0f5c68251bd81ee0d7419251bb8836107400851b98b42299406b51b7858608d28daceed089546ce43d8c04a3630a9c3fc51af89ca18428d6c00d0022270a8d5c501227546a6008800d001e27c28d3c88b133546964438018a34714bc03441059f2a039c67a88270c861914320810503b606fa8d0c6ff065e207a8cfc56d12414676297919d0896111c0b9837700d20a0c72a839ca33b14bc144806902da0e6a8cdc375088e1124164817300d140e628a9038a32f211c8cb5199819e0bea8cbc2fb019e34fa8cac6390c2d464e1e883cf00d146462968068a31f1894311814909f201a28c6d18b15c60cd456f518b869a0cec59e5189907620e45af51799b0a45e48c3c84b1092461632c842ea3070a04132518187a60be44258907051a14bc3d35173848245ca8bfc2410eb545f60f182f8a2f7213442491798f3610ba684ca590d523422811cb4320462c228b5d16b1781096e12d800ea2ef340c8bacb7511162ed28b9c933071145c610b8740a2df2ef48b6c887176945ae43e8bb4a2d30e7c0cb8154a2cf0f041df8068a2cb213c8b1c3cd22c30f2c034515f909a21241e68d04a2bb139c45c515ba1c236141e58e40a197432c17f5159894a24828abc25307313d968ab8f65161d455e37f8719162143d65ee862f179d016602c90f4835b01640d648ad80b222b2872c05921c9439e02c90e6a127016484950e980b243a2876c05921d9438602c90e0a1d70164875400780b2001a73bc0591ced405602c90149933016464c442f80b210ba682c0591a091e3602c878c98c701646314f2980b23ca24f0c05913c1343602c8d0c884701642114fb580b23ed248bc059122d3e9e02c8fa69adb01646b64db380b236ca775c0591dd53c6e02c8f1a9aff01646bf4efb80b23bea773c0591dcd003e02c800e801b0164006401180b2004275cc0591d71390602c8e408f4b01643d24d4f80b2353a741c0591d05258e02c89629b0b01646c24d3f80b234fa681c0591a0535c602c8d7099d301646744d7380b235ca62ec05918b9319602c8c64991f0164647404b80b2012a026c059009901a602c806898bf016462f4c4180b23102634c05918d13e361cf8399032e3e328aac6ff03b6326c13c82eaa2a71aa437f86c8a2a30164329864f00d1453e2f885a0a29b05c47674e118ba63842888c6ab2221452e14581faa2930164217884b051a0bfa7ebc05900223f5a702c0590d0e1a2470251478cd237e283ec05903e241f436f852d21d145166518c491b2a201c18b4ff39fe62d1a1e3c059078d450e147828d06014506067836905f544fe02c8c410eb53f6602c80111fb144f60b68dde9d433a8443d887d17b53a865ee88811801366e43d887f170124de0cf8ea0885b366c7ed42718656082438186a903b21b344c7899919463124455891f22661bd418983170532088c17582ef0a7e061c138842d02be230c49b5139981621d45ef511790ee2e1288ac5cd1b413d1e32786288fff1ffc605882f17a51ffe415883517a11e4e601882b18090d5602c90dd221e44e43c58785108e31043c9816d02ee196c88a8f4707360e7c3aa82ff064e097c0e681f71a0e0d541b3836d0ffe445c4438c05106a2f3288bcbcf106a30223ffc3e30eaa1e143c5876318261ffc40991170d962fa44458b7aa22f31fc4e7898f1892200c606881f16a22efc63d8af6a22b437489c8785222e443c781911516c22dbc406888716d544ee3af8759055a098289cc059222e212c1e490dd16c20f4c5ab910f1e062dbc21785210eb21f1c4469114a26b0164007800d0022260a88bc05921ba443c78e883d222e0f4c217817916ee148489a8bc4a26f217c3ac513580b222345e687c71dcd446e1558260a22f20f486e910f1e3a0e144258785222a2f14443880d179d44565b4883d1799443e02c86550cae) (ReplayFast.packedGroup 6 0x14942b444139d9647640cb8fb10c46147c23084129d97212492891ef045a3b2c9399138a4f3003400c52778bb22ed293ac9d52122270a939c22d23de49449398ecb070a23e41c1831f08ce1bec3988733092a1264027801100ce18a431186810aaa07dc33387f905a210fc2008e6d22ca02b46c392210246488c931c86b24c62e8a939cecb244d49c64338fd6991b32347664ecb91f20e0c23386fb082a101c61e90d5133600440068d79092a27044d9876d1d96263c651887f1fae1cc439b80191fb22774937c20918ad307e60f8b5106522e0a60fcc15183d47be928884923dd49b66b68424a4d721c45ed5269980a2f844438c08a3df23e41c1926924d647bc9059226a4d723e4314526991f230f453cc6290022003453c8496a4cf302c9078c04a4cb12948cf526390d62e3c5eb8bd51c962ed2928c84924a14986930883710662d9a930cb6f10762ffa928c8f90c4649444309138a4bf15b438a4fb181563ec2772cee516da20ec5fe525d85ba495e2b690c8a3f747ec8d9d1b3181221a4600525185660a9c18f87f8a41b2e542ef8ba8a3df125424c801514f10c7e2668525093108b6116924b001e0c7c8f79253241947be36b91eea41b0c7c116924b001e105c8ec8393109e100c15382b3002e495c92c9117a41a445c605520da41a494292dcbed16722d5458d8bf7170e3b5416a832b076a28fa92cc7310ff214942495257863e47641c9884f045a492c00784170806433218fc22d2496003c15588a5063e1b5c0e551b390ce46ca925c19f2473065c3124d138ff21ce2313cd1324962faa18fd25301020c7c00b801323b2054c7d88065082748f4249431f845a005c18f84130dae3b5c8f7800f029e067c3138aa509f2097c248875b0e4e1f5a8f7c2af226309640e54ed7882e10640074413863e08b400b84670df6125c47c849500ce43bc8f7819f001e229412c8403082e104c91c87370e623b5c04991309daf3b5c9069117a22e300a906c8692419492e5fe8765180548e60cf800f082e100c866884f072618a28f7d1ef0c4e053c0078403082e4334905c73122713b5e58d8c0b17ee2ffc6028b551dae08244c78ca318ad20ae905882a863f492c18f872b24714956761883716d9494e15982ab0eb50c7e00b849711f2019418f5251970e220c602482b9056302a927c7f923d9493683782dd167a22345a3524b802e1244032851f063f0c7c1c1c19f032e189a18fc01302a618a2116c31f070608b42688083002640642cf8fb182d2054a116c083063e0214116842507063ec42479233248644e2924cb2b248f2ce4922c8751665490e3929226a48330645cc8bbf0b9a2f727d8c083063e005c009849300ca054c80c4c7d90d63ec463e847293b72f0c5fb89db1739482676b9209247f21ac5ea4f5d9eba2caa116c383063e021404180130d0e30fc311901909e2054c031816902d6059c132822d247b13442cf4d5785ae355a91dc76d07562802116c01709261b5c91d880d0e82072c40a822f045a113c20f523b8e5210b60e5881504350e0e00b842d0dae0e0c2789011092248e63939200a46f04a4095816f01b548d635886f0a40b2eac2b68bbc9fe72ea43588ba6896b3fcc5864383885a12d41c1884922e31c9489cd21522710e0e18f842d0106021425a8429084a1b5c1c192050aaa1d648b8848b23da48ce674884ea463464c917c35305f148b65ae856d16b545c600b849122e248b2902c0830026189c0a9816b240948b60e5806704c90e0e041831f010a0e0c25ac42d0dae0c7c0418017002612d40a9806502d6213c8089219892247e639391ec885b0c7c0428083002e004c24b88f900ca054c25a842910220c7c2169200896b1a1c313442d91f202140418c3d070710946b99226863f02148fc9019072e0e0c36b8729063d0e0e25a90190726213c8fc801707c6119c37d83830e621ccc24980670a3e43bc61e86230cce1a0490c81cd03fa3d24408922310563ec45cd8beb16322d4c57c8bf504120cdc020842c9f633ec4914cf3b1326272c3668472a4472e7458d8bff18162fb45e18bf716aa2bec2528ecd0412039c19b9145131d4866399808524313ec64f3885b10d63ec2904cf3b241111ce5f28bb717c62e442528472a4131b347668b3103b22c4a1c1c4b520320e4c42791f90706489a415c82b10662ff28b2c43d0ff143461b48ece870740640a48083002e30f4278849309a2134c39a8813082a01a420381b50b3e0e0c87e8fed03ce43b225ad1f9002e12d43988725092912d68fc801724521c9c394849100ce149425a90d10d02488a868d1f9245212d400b87270922147c39486d7010a459431383970396086c20090cda19a434225ac7270d0e1f3490484b4a45347e400b849711f2125403385250e6a48a2915cc0717be222c5c252298c461a0434392238aaa488a913d227244b4894603887117bd489e5f08c0910fa302a911c0852446100440c5213a4264896433886b17b9488e16887f8a4272f8443e8c089d2b44e49098d13180a2fc45fc8be7177a486c74a522197d62a2c5698bf516322d4c59b827185aa09c290fcc0b178219cc5ef51ffa3fe2eda90ecc05177a19cc5ed5035977a30145f88bf924361edc81a521b97e212945cb52198c520e5c90bc8110436072a8fcd1f9242a212489cd13918053cee6e28f3aa42b))))) (q (q (q (ReplayFast.packedGroup 6 0x26d2342c685102e1704552819b1e93021421446858b82377c3154627845a0e0c328852b0d0a067c431868723de3d243138011001a35e4007906920b2124a809d1f323e93d263438863033e3d247f5cd7925263812342c22d0d0a3af600a846113691a161c1885f045a4544328852b092613343428a79101a3af476291ec9d972f7c2e78bc09d8b1f348274ebd902a107a53cc85f154a00344dac3110c55217e0418197154a18aa342c22d0706133432882b30c4f0a9c406924e870708b447c8d7b002a0c441c186270c5519f634b8085102210a2313c861033e49b40cf80850d2e205c6b68420879b45d440f89c91a56335c36688a717490e0e233822d0a5623e418f8d7b09320e0c905922707073b9400a83110df618ac0cf88630d061a1c00891bb054e103c79d87f90c4e47cc5b68beb18062ebc5e0856d24990c460b6819702a508b611683110cfa0e0c36b9253079a26d4243924b091e217c53c92a100fe489c39287d70eb6095c03486850d2d29e642f92531902463c312807f04ae0e4c3ad82910fd61f5a42fc861231e095c42f875a879b3fac1e583cd072201a428f875e936b0e0c4da8a790e56489a53cca7906220e0c92989b525361d642aa901d244d29e64da831107061b5c88c862309f24a6c8089218936b218433e8419080e0c441c192530dae08b488c8c810c4601fc4ea84f9253640443938d9b1fad21a61e382fe870719f41c1884f07960f341c9901300d10e0e53c8383249619f44348ecb25420c441168ebd08fe270c4ea89b5244d3af680f8629072e1d7a53cd24b0cfa21a47658311080e218c343899b1852212483488851af121a6925867d062208b488c8c810c4a188c03e807f0726407c4278d7914f2270c43480190e6249c253cc22d062219f4640911900fa01fc92586250726213c6bc918f04ae101c3ad87c723e50e0e33e8311045a23e41c191090c4629e43ac88630aaa004475e875f0722213a75ec49500fe489c39887d694f30acc614807c8cfb212453c867d090e08b4925831124a63af4528800d13aa3b14913872524293b1633e924b062229e4929822d090e3af4528800d10c61d6c8f7906904c209f43fc903c9d7b494c31286231d7a054c27f806302d6446c427875b13aa3b144e18867138a407639287d69d8b3af431184ff0f8e28de00c888120d119f61888a7924a608b451b819f14a20044006867d0e561c9c00c8ec5109235e2762c19f001a21ec7eb4a37862229e4929822d223219f4395872724723af44248a369d7b3af40064a3793aa28dc4e2467da53619f42484a7990923b2c116831114f2492c93e8ec5001a40642aa8fb1247a4072762cecb045a0c4453c924b253e10a4952847f102e3b12952d01f0c52054c031913aa53f3b2c188924b187e35e4116831114f2492c7658c3f0022003493e886320d24074949905913894a4e0089292a03b40743ac527d8c46189480f8fb124793b2e929831094f323e41c1841314f229443114a7991f229e233ec0672275104e15987588623212411684130cfa0c4424391d92546054443092270e4a49d2188c22d08261b5c33e927d1d964a7c392872b253644e48848407187a266c00883111af14a7e116867d253e489a951cc812506188a94fc407253d49f604282ab054e2a94884862900fa0e4c0a4848524f94a86006854d22114a7e7658417253e1a1c702899b10fe35e294fc4171d9632049418c3d133635e443f8fd68cfb212433e4defa32637ba92bcb6f17fe2ec46028b1b16722fdc5e18b5505ae495a92ecb2716662c7c58e8b31164a2bf492e8b2e959b2fec5cc8bf3162e2d445df8af70d622b3294ec3011f6218a290cc72723f519f633e841322e24862945d28b17614a6e28f846109214866913867d8cfa104c1169219091e476442f880d10c2188c55285432506051c034904f23d9486640688610c46147c2309218a5332f6c5eb8bd9168e49bc5865297a3260bfa94acfd7252721f48345291a09a229a33ec8490cf94a3e5b58b3505ae0e2a93ec29100d119f633e841324fa1c9488b528b973a171c5e1528997fe2e746028bc317ee12942b686b10f5a36d293ed0cd0cfb218433e52299af241a443e8e049e930a9c9274ecb81062a941c1467d902a18943118197154a021420f4413845a3b2c925841323b205441c98149109e4a0c311867d0806101c7a48e9588ce1bec34b8ec50aaa151c23f848300d2413c74a4f498d0246b40088d791a2721ac4e6467d9d96104c11691d902a24a0c31186670726213c0a4839724960f8c23392892516109c33e8085054e01f423f848300d20a4468990cd222e3cec0e6882b0df61ccc3fc81f90ab23d24911922917822d4c5cd8bf516322be4566c209159948a6914886d13ce49f2946c7b710b5344e8f7880f1a254a2e20b8c3d002235e44cd888513994a2620a881121994a0e552846100fd104e4248413250644e2703ce07163d11ce4c989cb0d9211ca943cbfd16a62cdc5e08bf515f21edc3678a45948a216a942cb55065e2ce24c8c4a513214a0e209924b250649ec2145283882649fa63ed2091eba263c4cc8ca3123e31f4940cbed16de2bec58d834314d149fe4089226a4fb216c5bf87b716f949ee15382b3010a49ca7bacf7517f949ce8f787f88827218420951f3a3e62e044428bdaa4a30db417d51ef899a) (q (ReplayFast.packedGroup 6 0x105688b8414833306647d84a719946312453886f493ef27dc42d527b97ba2bdc2ee8bac982b305460f8b1c9de72db41fb8b5294c33bcc1fb927a80c304b453080610251105620a92269c572fa45fd8b99177e38ac5f9527ba4f62d8a779cef3169149ee7668b669de72d347798ec8a4db407c249852b0c45492e0ec8b36882b105488bc8491e8f19446bd4415845a133440a80b3216610543d78e958f9e0b1c3fc47af8d0e1a247f5441590261cd42698dc710ca12243e787cd0fd60e4c55286530b3618ac05684150842063422690a9070110860068152882b464c8688e5508950e4e311927d01062a92116d01f0926125439f80650a4a14ac7a38c3d2052054c00687cf058a1fe20fcc3e516f502ce116852b0166108420a8a3710be07e436b84870e4a2044406924b00c60e4c2138e730cc90e5e1cb87b10f5e2fba1cbcbf10f6e2fe21c9c403072e0f2c88b41f9884208b49368651110602cc2108415045a49b440891510b3628dc42f80170e66203493d8427077e0e4c0fc845f86d60bea1c9c22d24da45440598421082a204451b885f08c2117c406927b084e203c3288653002e005474a8392a4db02cc210822d0a561264398880d2496018c8718664a497317489c4415845a14ac21087f1082a1b5c80886511107203489c4415845a14ac21087f101660e1423384970926166c3288737110644e420a840723e64882441c3c710460bea3f8c7250e62124a210c0b3045a220c1c1842123d90e5e15582a705210e4e315839707260a443f8926c8843220c116852b01661084230845f146e217c2439227082e492c008854724a718ac0b68664946f11843af925318520e5c315819f146d220e11680b324e2220a94acd6d214d48ae7569174910702cc91591fb080e220a927cb49065e2cb2915c22d249e02cc328922b244d49ce12b875ea49f493c059822d24e3438c62e526d852248643f585570021493e059842108c2117c18f92272497105c20c80110d0e1f342ab4421845a1084328924b244d493639487350925217e0cf885e9f273e4c5db524b845a108432880b32457101c859d22b208b29445c1888517b9294643e887f16f126d60cd8dce884308b46bd8d7d0e4e02cc6bd91ed0707317413ec3cb1f6902ce116852b07061b5c059925304fa10844da8725159a40424c6cb6116762c045b78b1f16b22d945ae8ae1041219cc2e6898c8843005c2108a51033e004280dc61b0eb215543eb4ebd8b2a42ca4dac27d070608b481e8d7d0e4e218e91386279ae2429a13ec0b3045a189c406827c8c4f186c431875884fb08b405984210706189c246865122a209f439491ec84fb02cc3a087c70eb21d6c27f827d24e5189e40980b3070608b437d8d7d0e5e1c9c929852b0c5a26d42088d710cca05b431584ff0c4d38ce43e8d78936b3aec8f644259c662712210c0150a0226d2059c38301663af480d90450842067c34b8085084a35c48b844218e4a067c340801122e2108420490a7a14e490e91c8bdb10ee2de291cc87510f22e02853cbe1180a22345c35045a0360e0c059819f208a489c34b80851ae21092822d01b07063af4059819f0d0200448f790450842102490c9269214e46c6600887517b9429e439886f1701411680d92269d7b08b41c18ebd0ca2406c8b8901b045a40f475e501b90c202ca75ec0b3045a0e0c36b852b0c5a1bec6be90110e5e1c9c75e91fb0842205c82244219ae2108275ec62d0d0641148f640b3845a3af40594f4985fe0be41ab80d89bf72eb45b58bfb177e2fcc59a856d114e1ac416b904c8d0b2eb45b58b1715ee2cd405f834305ae429a21bc17702f20bfa059c22d0d0a02cc21b8acd8ca244e253cc0831e9110de059822d0d0a1944921838281671a14059880d203a08b2059c22d07061a1440a885f0ca245442cd8653091a1b5c1f184670df61ca4392804f1026490453c855923de1fc40428543083e18ac0a98ddf0166004c1338291087610dc0918acd1e0a207c4e789c712a631248118dfb10fa2e6c80d8bf49bf72e3c80d8bd694f345446fd840f1d8a29e26fdc85f2432107a342c3830dae08b4295862d0df635f48599011098a1cbc3938dfb23f6195c34290449bf714ac808862d102637ec822cd711d77303423380071d76411482ccbdd180222345c15045a2ea0d047564ebb97562e8c4468b729d5b322c4534dfb8a5640448f64d9b85ba4322441c67d180e30044418b828cfb366c5c288891805104e1ab82fc870708b41c18dfb033e186c209867d185228de2aa80108cfb0e0c1168dfb0c36104c0cf8ead22a23aec328852b0926133433e91390ca2067c3438a368cfb1cc4913819f10c61a1c827867d083d3ab66bd801714a200426fdc22d23ea3ab43288dfb208a44e275dc2551d76003a822c6510e62489a6fdc22d1d5a37ec8224a379af2003451b5045901a407632891ec9d5b23e480e8d7a9bf708b41c191f5099a14ac82287c71852125c2cd865122a23ab47c3904f101a19f482c841f1bf6065c057807a86930d041a48b82a0b31f1c8d8467d883a106c313cd79001a4a521c1c6270706067c82c92390cf948f68c982faa473203c82c5219856646c21c1c627045a0e0c3289059241608b48fac52b203e407424951bba3762f7c43c8b84a37721b44358b78a0b3189c1168383207b1944913501d802a) (ReplayFast.packedGroup 6 0x3e1e72d8ebd22124c2275ec62107351256877862109293aae31483950ebd30f6501822d0f8e1d6c8f7825721e20f0497444258f8e1d6a162c849244e10947c3822d01664b8c0a79201058a1cfc75584cd0d0e003c74a90e121650b1639a901f187a003c3e78259042a0b1415a4ebb989232d2755c22d01663aec1298eab1d793e1e42486d7084a48043948ebd244d3b7e2a385550ff13af61168f871d7a1a1c8f78ee89d7b188c75d8aa504a602142164ebb8c46189428f814900d1109611692a31eee442421289c521c24c0a730d10d1175109611692a31eee44244e28e61045a4b8c0a884249cc33b7c00c4db997ee2c6c5ce8bc316aa2e1c2188afa9a23301458d8b5505aa4322680d24b163128666888a1893e34b545a1449584be0e82087c22d0166043c24a852b0b36454433ec3c71cc221a224ac495104212544078495045a043c049867d21f602cc2cf89f124da407c406913901aa3bb424980671fde1a5c04285550e66208c92c8d0105a127c606680d5101a122439883c700d2455c93a467d8dae123c41190ec892b08b4049810f092a13442cc867d203e44244f84a13877a43424f8c73f13e2078c98449f18e7e4af4859467d8dae123c4344495821e167c066822d01264c24116810f0166024c87d859f01aa03344f8867d0a3e1224026873f1fde47b424a8c3d244d19f61e3867d00d127c68f686d7091e3bac1e3867d8732094c984449583c6003c12c8215058a0e6417a8234821f08b405986fb092a18b42958ebd1af635f41e386d7098a1cbc395872707360bfc17c843702a2187406c810f20ca19f42e08eba936f0bfc08f82f8892b08b405991172212024c23386fb223a125c24a806522621cc44f89275102626da4f8c9f1077a404a4f8c3990392218a4dbc9e3136e26cc00c89d5139a27c435487770b8a36e45095131845a024c90592269dd3003c8988ee9054a1fe2905c0b3045a445c049910924164c2461e8f87001e09641cc83bd216533b667689c6a6132714981c9d510fa273288ec22d01261b5c88e87251cda404a898d131001d447611680b3222e024c90591090dae1c9c2488065216641961de906522394a0e3e390f08faf1d6495d87d6a41708b404991ec8cfb1b5c24583c710d20e641cd81490cc2036412990650cfa271288bc51f11f20f1c36b8399073621a40a8866104ae094c941422da2e2445c116920b22e24c0c39887f1203e14ac410930a98fb4c244c6886b18fa4c361fb8b469d8f0214763512785ba449a985d2a50b3d4c0e9819138a60f208c983828b05f5482e8b89303045a482c24a53099de64a1a8b8d17123ae45c4116872b1afa2122944d28917614c1e41182fca60b4a948ec8aa501063ec2893c337224d45c6116917126072034116530197c62c445be8a59165d4bfe5be83e516954b3648a8c491c7149de223844b06ee06ca8fccf4b171649dc5cf4cc3a59a2f02431c2ff05f20dc406c422d845a330c8fc86511afa1c9c431822d198647e43288d7d0e4e1cbc31686fb1ae2204c75d529799ae229a8fcd227198614ac11686d701661bec8fc848d0ca6166c8a88813248247b4859872925f61eac3e787c70f9a4a5c964828123264bdc702862b084210b40a689c4a5ef4be443e8bf517822c645cd8bfd25ee2cda97ccb8f176a2f5c5ec8b0d16564bde35892f69c73082471c5297859a112c2238291252e205497c92fd835e0e0297dd04f10ca151c8f752f98f9e1f1c3e6800f04cd47e68fc8d7c9987212466152f196de2ffc5fb8b1b16aa3e9416e82090d624bc446552f7868a473625291cca5eb15b42e39158985b464c61652f3870211327d1cfa316dd4bc664189daa5df2db45b0864316b54bb61f88b56a40f481c60452eb90d62d827d2cfa517614ba68e9875a9987330c91352e78592112a501c4ff14050afe15f829093ff13fc4ff52e5850e0f7a661c84919854b8e31286290d0e2a92970cbd71ac62e3a96fcbb91b562bc296ecbbb1b562bca953d0c915b531466288bda8ddb2e8c5da8b2b0dda2bb2126c38f07160a6c126502990624a9a661ccc323da3e1e34480832052189428f8aa50f8e3e1a96dd2b100d148a63e38864998748a48f64a0599862812914d229187e47bc11687c704b61d6c3fc91d3059a0b1c1305229a45247b2752c16b1d4948a605990b32592188c34391ef10ba1fe41639228a5b3320c6ca52d7894a365296acb3f1b422d2a969c4a50d624b4616e8920a59f2e9c5cf8ba3222a2e2281fc175207d4b365da8643173d4b2e223844b06e63952964caa5082a1a1c43252c7924a24ca95fd2bf16814b1616e8b50a5870844960c0e90d3102a60548038a57f0f945b9422da22e08b295ec36705f94aee3ac82ad0ebd4ae6197834715bd4ade0f08234a12300346bc800f212246b295acbc1175e2cdc3768af8a56742a4094837303694ac63e982510eb508b611691eca55f07b417c52ad8ada41ba1c9c39323b206642cf44158a9e2a92116c415045a3d1c89452ab96ae0fc459d52a98f8e489a953c3ab071d08b6116922684b7096c3ad4f87828605347c38068a54b188c0cc8628845b10543e3822d0a5635ec8a88493099a413c859422d882a1f1c0598c3f045a13348598865209e1fe434482c70eb6003c1304f879f0e01ea950cbc117ea36845cd4e0f9c16383a94fc3f71681))) (q (ReplayFast.packedGroup 6 0x54c0c6808101063174059831f1852314c3f58281222d0c7e18f87d9209e433236bc1fd24e2188608780db057a371a06dc0db101a07f408780db070714ac88e427d8502212a06dc6d704fa45c405981fd0c5a0af408783830cae11843158ddf002a054c0c688131ae2480460684810c02005423386fb0e521334425804f102a219400383a30f56036c09286850c42222c97c46d784fa45c400a81fd0706195c23082bd0c56054c040808318ba120400b86d70a5643346b98ce90e821f5c1648e149c573b647d14dc3885e26da646d05500d11fc65848bb917762d0c10492348c432dcc5ba8b3d0c423ab21c1c27d22e2118415e81fd021e370c315427d8fe2203413e838303f909f613e91ec8fe3482c13ec10f057a07f42958727253618ac0b6806904fa043c0fe852b0e4e4a6c15e9252849f2c1c1048b40821f043c406920b021e0af40fe852b0e4a1fc400a8731203e19448a88653016618ac1278c8d02a6020c04091ef0fb2413c7954c8d9e560b348b3844b088e0ddc72a424f821e1c94398901f057a18ac0fe852b0fe219448a880b31852314c95d87c90fd60a04008818d08963caa116c6a91ac5043e0fe865123da40f40fe824f102619448a88653057a02cc087801508c211fc315822d02a6063426690b31e761cfc165924108ce1bec97d844d0f560c9c6468c0717822e6c8e68bf4991b4904715887d103e2f546468bd8899b1f1c614422d81660af40fe852b049e043c230915108fe1cfc3158651249642ca087d03d016620540fe852b049e19448a88467045a043c249924d070a424c266922102a2053c8598e951d8a4a4c7eb424f83fa19448f681fd0ca2121c087848d016640f4409822d0dae4544329852b0e52424c0a8861f029e49cc12790b2a4b31ac437a424fa4821bec97d824f0f561f3497b8fd6a4970b2c8b392caa47700f401c85c08c370b348b38290857b0af4406861aa4472f644468b7e8c3707f429582bd0c36447688e920ba52a44e288ec7250e62126230dc2bd101e0af440681fd0ca2454430d80b31e5644e476382cd1dbe47bc34b904f03261f6422590c385021d7a75ed167073904ce6fa84a502650b165ac8b0517262cfc71c8b70857b44740fe8ebd0cae3174162852b0166480439d82bd17ba30044468b830592430a15ed20924d21a1c3448011057a4584861cce90896430c223520990de49aa900cd71237741648b0cc511116455e4438b80a23b3af488e91319ae6433288ec1fd1d7a317416286870d1247bc00887cf21453af616292270d123af281ed03d03f9445e22590cc858b07f4059822d0a56187484941fd83fa118442482c50c453ba68fc8b6d17362fd45e08bdf16a62ebc252867305ba467a239cf3b08e50b1616288831dd144365cd8baf16322fac5ef829f15f1436e1de836b18f93ff67fe8ec916613ff67648e47162531f61cc82a3088d17be5ca8b1317762cc45d48af30ada404c004424fa2ce093c03442c59092443477487310e4a07f423082c5002a02cc2f78c7d09313b46163844a98fb01947fe45ef901a3cac2308017002a120c399872518fa203476887330e4a119c37d85ef16de2ffc6058bed16362ce491d8b549da30d7c768862898fb464c1b590db035a07dc94e45ef8e661cc4392866708ce1bec88b85fd0bde31f288bc725072531f67728c7c9da33a94768510d90923ba4406910d1e5746ec7958c0aa21b3ba4392910d101a1cc433386fb222e2ec46058b9d17da2fdc725880f1785445e77487330e4a07f400b8731221a126403381f71cda119c37d880f070a199c9318811244144360fe8ee908c23fbc406862902920b1439987310e4a119c37d8483102201a488685fd0bde488c34b8edf059a46ea886c1fd08c218a40a484831dd2204440682c50e661cc439280b308ce1bec407910d2376302c91190fb24b544360349167059a208c22350138b8e172c5724f7f97222e945db926517c53ba60fe84610c4607f4230801520263ba43148fef1efe214280acb890bca2e8a0fcc1f916c5404e0fe84610c5205247749015202543368458c09170621e45ee508ba11621cc4388b78a1172f844458b86a027438439c847d2025419659281d9160d40562429013a2c2213a774c1fd08c23fbc9138ebda3da1a1c00890b323de3a52689c0e719690afe4e38d1b2541093e12782be983b177c5c74a038ada3682340cc1d0c430cd419c8b02858b3fbc50192bb002107f6162884903fa188c28f87f1110507f6162880d109207f489c4395a5164a220fec22d058a119c0878849072a3ddc8848d131fde1bec39287310e661fc4033852503fa18847748085242d18861c28259001e204434092212412263c651849517ee2e745e184a51bc912564358bd9096a36345eb4395858a2034059822d092a0b1480986211d7a0e52809c7250e62407c8848d1393aa344c4e14f8797da3aae43a8bd4987b2d345dd882715e51886059822d092a0e5461e80b3045a043c28f862111f2407c8b384d10b3e05d48454c3d816608b4162810f0e563aac94d851f0c420e848b382571042422c0ba8d0c872b442493a42c5a40202cc11682c51f0e30f48098629072a1d7442492a8a027147c47c901522ce42ca61ec0b3045a0b147c38849187a3aac866851f22cd3e1e72d88511f0e32048c789c513aa095c43384251385) (q (ReplayFast.packedGroup 6 0x4dde5c08b4f1c722c529bacbef16fe2d3471c8b12a6e72d1c5a08b1d1b5a2b7a792cf2516594dc65c083a516654dbe7d488ba9da71ac476953658322066c095523d86ce48f2507c2dd141d4d8e9029363169d311e27c8c46a5fb103c2088d78a5d32db45d78bc116a615b416e88cea26f2ebc5e09095166d3f4e9b28bf288431f3c207886484b71f1c3c191371fa61d6c12d92e9209e3a541304167831a059c2105135874644d422592fd088d4db60f99151079944d67f083ab226941564189054a67b18942d181971f614c4e54c86e0a4fb046c08f844c9ca30c3437a4c3f89fe4da47288c3e842747545d6856d042631944ce881517f62d446fdc83b26c536ee6f3881516a20f8c40991d50df63194211862d18ba359c59a8c1f181a2fcc3548bbf175a15b45b582dd17f620ec4ba899d12de248c5678a87147237ec65c8dba98cb1e1499e437d8dae1cfc2b28de726d21f34702855726260df427887f90f523194146842d1bde01fa883c2dd0756441a8fad1f524f94dae2bc867518654da674184faa6cf065c9a153659c722d42109c6fb10ca1eac40a8d630de22d445cc82090e6a2c5a0ddcbbf159e2a1c51c86fb043e1cd45cc9241094a37d42358da11a7216e43dc857903763224109531590764c529b1c2dd12e929d64e38c49139e320c4e4833904120b7453a5361868a29a208bc2cf06ce0f348a883cf03da4aa46778301022e01329afcbaf0b922f02951cac325462aaa9aec00f002226ca9aad35517214d6e2d18a5d05fa079c8a853598dea0c3c4675357902a107a9aacbe3174a280c5db535396ca2d745ac922d1b414d0662e879d2681107e04180850f9a107c4324d93884200446c94da796c62d9c5ac8b5b0eda369a9a8c81318194d3e5878b7b1c722d229a6cde7102640fc2d1859f09a2181c39f81b126970dcc22653478ca64d1a9a4c4171df601f29a3c62502864d1693e93438c4a3ec42d14fd39fa61a1c2b4513780ca019c9414fd38f8e219489b84fb1fa54d0662e8655059615a43fc533da67a4cfe62e8848a67b018c3e3827d227d30de0318c36856b103c15a533588221a244324de79bce4cd4934533b87460f0c17682d716dd4ce602483730bea48da996c257265a314c4e1533781722b5299acde7241246c2999c651109a21241e4842f0a5a148c998d2a50b454cbe3548c9b15aa1b222f4c5e90bc62e8a996c25722254cae62e82c9088d4ca61978b4e9e4720dc79153278bf61672992c2af088d4c8e1b383d3255e317298dc4f109ea12da887d10f21b9472e98e80d318464c6c8a851b797be17a457c4981a3864c748e590d0842b08548db464d80ae260432646f3865e1bca990c16f02e20bea98fc851089e06c469f531d8bf643ea98dd14301654a465d88bc31f4a4a428e3cf69238e3152949c78725254a5694a91ad138609748894f7d833e3df298cc2d510661aa40ec832b1c4e16144ce531785560e6a98ac2d7119d4c4e3f582c7059a1b5c03484f10aad4c4614690e8a61f33846ea530b934a4c264958318a3ab19446c29129109234fc4b1816b23a94c0e7f685a2a5f727248d052f98ada2d0297bc79d07aa2142973c79d109141a60089068a5c7459c201844a8b0b34ac698858512e91ba669680bf0dd22722954c36703da08d21f5c3e307d60fdc5c192a916a14af65b082d716554aa6674835b1a294a8e048808b156612942604de18b26162c0608de0a53b14b43d443c5878a4aba94ac4fb252a003a8d5c01723554a563e5825aa52713e4877528982ee01a27f8cc1d1fe2003293ac1490c5549c636b8fd7829e41fc7eb526da1de396c27c9166a4d71f0425486eea4b70f1c92d52658f0e13e42b384890c9e14c27ecc00d1fb1498e4ae855ea4b70e6c1cc814924b541ae41b906a840f081c3e19132a4b7095c0345253806a00cc37a4d598df6119c6ac80b2a49b09fc1b1524b88ee1df436452338786214223cc94708f148ae0ec9110a4171edc5bf51ef96ca1edc5b351cd89f248ca8b8c9ad13d141268248fc8984717ec611513181e200e288ec6b30ddd39460b6862a9c27174c2528e131ca1445e591832f167d41ee592832f168130de06a8c36a0ab0eac16b8388a07b231c7d4c6b51f510a5e10382968da71b4c0595015877e0a0c1cc4fd7a2a21892768cb9b1712190c5c742b58f9e0b1c15a4ec5973612945e04e158ac61fe26f3d131244d377e1048e2705aa321485b4c37a2a2168a60ec151190241fc1cd862b22a205e42908664922330dc03f410f949a043c0fa48f986d2473a36bc00d1fad1a162b68e108c431f2c12e875a89f713fc3e48758899b100c76843cd8b3a168c06986068577230c48882ba873b0a2c8a843838f6e36d21bec4fb00210d260338de6863f40542ed8c1c857b2c345ec8e27168d07f61cd839f0556098a087c28b0739036e1b58a5c816702cc40680b3021e0e0c0fe40b3821e036c47c81fd0a56125c15e86210c56317432b80150c5a02cc18f881321c6377c0a98083010206341a4907b04fa314a1a4cc0d0932134c268849708ce1bec266873510963cec40a8007074633a41be812b06921a1491583cd20ca2e9218fc10f01b623e40fe852b092e0af4310862b0cae317400a80b30dae054c0c6831f0e76433467492e6863f043c06d88f903fa14ac24b82bd0c4218ac00a86570dae) (ReplayFast.packedGroup 6 0x2b04466930095832d844458b56919b271c62489c926ea20ec56092f912e907760218117010e1cfc3698fb50f2a212462e828b0dc1045e3288422810f010c6f386fb0c12045c39a872f10263cec9a881dd14722a1c5678b6b17e62fec5d68bbf17d230045ee883b0ada1d9440a8b5105ba232c4ba8da920de320c4d6896f0952129c23b8c571da6084464480870b6a256c33a88cc83bb204c44e8889083e07745f8888717ad2226444888b17b5107e8ab8b7883bb210441d8f3b102a30440ee916d083d30465a78887168d22765b4888716c10776420883b03b921065fc888717b1077679d8609083e221c5ec8bd50eca077220fd36317ce27248d08b332646241a0eec2dd17b62f645ea8ba30f5a15b446588cf20de36a463f8c83135a271c23b84a91936315c7698c6f2342021c12281dc822f010c08b92010e710df63cf86551091045e0218de710261ca479d811704272dac5f98bbf17d2084c6b98dba822f379c021831f102a35cc08b8bd7061f222c5be41179bce010c4098d7322ea379c02187291e761bec211841f18ba4d046b387ab182a207c4e78c8325c2358c4458b708087379c37d8ee5008647b44098815022e0c3c4208727216611ac37987e522d60df46088a810b9e2f7c5868bd90eda441c53e8369239521066f38043102a045c4098ee50df6306437987e522d60df423547e596a621f45a3437d86fa21f44208bfc86fb2c343f28bd8861f379c02191ed102a045c4098ee50df60c3c3938f3b06fa2d945888ba717722d2c19c856d0b92401a1becf3b113a21f47728c0d161a1bcc5a3837d17692b0616e89c914ea412c4ba430f80861bec6f38813102a045c44e887d1dca2f645b08bd7176a0c3c5a3489d9dca2db45e08bf517fa4d7c5a9884196321f96358837d867229d440f430f8d620b74187856d0b92232c467897f1906271c4b7881f06720df4582430f960e2e2419c8a750ba6207a08bc30f23da1ca479d8de71026010c23586f3022e2ff43ccc87d17b11bce5b686a390fa2d82235cbd710fa2fd208bc7350e5242cc167842124823b9437d846b17d62f045a98b9b05ba129426281171196233c4ba8c83138e25bc35144c58f561f346b18d7925fa320c4e7881f064e0cec22681af15f1045e5e085770e6a2e6c2528ad3151628f43948beb24821bec432933507c64bf48fa93430a66193c8a881170dea2694641892b139e36fc8d08327166e32649574117978215e42bb8b9b094a2b4c51e8bdf248207fc6448c33022e19d459b85b91b821bca235c7350e52490410f86fb10fa2f545128a7315762ed45c78b470eda0b7423585770af213143d58d63133a320c69589a9139e326c3a791a1048a092444e44c5976a1cd45c784a5157629cc512872917aa108437d8865268e4cd41f191f5268a18b43278d930a66131437a899d134a34ac67f892b193621146df81cd074630d2262cbb51576289492081ff1912045c595832f1c121bca187c04323da1ca479d87351bce204c77286fb0f3213145ae8b6516da48b46d38b5916c6263c25288151946346c4678b3b1a720c3c70847998e523cec39a88130df62ea45f78bfd177648345ca8be50ada129423a881510822d344b7899d13921a8e7088d39061a207a262c04323da1ca479d87351bce204c77286fb0c1213145f58bc117ea28f45698815175e4d7c5a992e9173611d42b682dd131e258425e86cd0b16163c8378dd704ee1a8c0b0c1610c99131602191ed0e523cec39a8de710263b9437d887d102a2f545da8b8f17462d1c3b6847505ba4ab2235c4a50ba61db44bf906f12de26742358e111972322469c437d894a394470840439dca379c37d8b6b17e62fec60386b123da204c5df8043162e2b043cc873f17d21db440a8b5105ba08248838b3506fa1eac3f28caf01662694611892b27050df66f3873f216610849a393350dae0df426284c90a964df42d04799962e379c4098bbf180e2fcc5b586fb0da61c9c5cc84a50f321eac3f587cf0f9a1f946b186d7102a26748598b511a62104416e86e1039a4db459a913506560baa3cccb6b102a21945a883e3267a08246ca9151134a1e6449586e11dfe07cc648c32b16692b060218b171bce204c5df8bf30d62301c5b586fb175a15b45608be923b61eac40a8b5105ba32428edc76d0d622b3c51c881510ca2d441f182dd041225fc4658923133a31fc18d91db1a72326c07580e903a21a62560cde710262efc5f98b6b0e4e2e64252881516a206ee16e8fc31b29010e6f38813177e2fcc3588c0716d62b3c5438a390df6087c39a872917322fa4252876d17ba42cc210881516a20b740dd87ab0f9a08b44c886d7133a268c235817b1a5626a44ba8cbd11ea326c3a78579037a091c44c8c55118e22bc5608c79008506ee5b5881516a20b742108bdd0df61ac45df873517321ca45f4876d270e2eb42528acf1472219499a91f50dae4cf4299862d0c9e4e244b7899d1ac634e43dd81ff022e2cd41d5884513be264c47586c9037615dc9b553899a5633fc64d8845039a0eac6168b34a70f15b423a906f05ba4e1640a8b50a27b188c89e862aa7072bdc47ec0e7066e0c5a0eec95b11fa07729c0c58d266f030499b508f81d202e4847537f881e104436b4f839f062efa9becfb10c554dee5888b130d622c1c5848b1315fa15b498a537997e2)))) (q (q (ReplayFast.packedGroup 6 0x18ac89e81671b0e048a3c3c1b102f205dc224844f024629e416389b486c7010c408834906d6203c4148dc706c617fc025838d1d0619949b491ab0ace286a1c6c3d122150d8e2e1880f06d60d243168609009e180c8e780650f0e1484623936922764aec3af862b227a1eac009816704820d8c097886302460e8c0588da71d5206ec1c68d4d172233663878b0e83772f7c5ea8b6120da2e3c35481ba871b0e3466c8b5d17860fdc5a14cd98ada37344b08ca31a36068443591f517d90e366bb856d1b9a25844978d1b03423b0c435838d16dd068690f92a08087010c0d089171cf51576252855d19b14dae5978b25165a2c9c7108b22a6bb2ed40148aeca6832dec5ba8b3d16e62c0c5bc8ae303b215b497cc32b19bd4abe58a8b6917e22f9c5998b811ed64dda73dc043101a39ea887c65518ba10bc146884a9cf706840218e7b1ae21c948534e7b8086203c73d4f87889e29e40c888a49cf74d048878e0f0342010c37d92f90e6e1ccc98492af1c1e4c2473d8f86a6132da46028bf117562f9c41b86a926bd4be688781a100864be4398930926d63e1a984d30917e14be60d0873d25f24d72924c87916f939ee85386a90fb620fc3048fa724c249248828e7b16de2f0c5ce8fa505ae358a73dce7b10ea4db65128abb171e05845da536b9cfa497e7d390a69cfb39f4930925f10ea2dbc59c8b1b1f4a2ffc16b8714a4bf4af45868b2b176a497c5ec535f972e2f6c2ec8bbd243a486c8cf535d97ee35cc9a3cb7d268b21e45eb53419022010a991d04d0b154c2e43c8b20a613443c0d0804325f21cc45b48c0517ce2ccc58a9205106e1aa416b88cf131e24546ea8a590ec635b45c052f983421cf488786fb25f2108a983cb0516460ee45b852f99ae638c4316865710aa34fc70b4e3197da38be5bd887917a921568fc86a925c2308442a922d16b2381c7174c2196722e7458d8fa51c61215642a8b8f10f22dc242ac6a908ea3b344538a23094a258442a8c20a5c32ec45d1887916e54abe5fb92ad90ea2f5a887c043034248fc887929fa14e4a4691f928186d6460293ccba917763ecc5ec510fa21e068291fcd6718ba45ea906c32b06862b7a900c6b11ac73f0c6b151f5845a2e728f7c6750b71476e67f8844a2db2f9c3d88beca26f44dc57c515797622f0c0148afaa26b07cc8a186e0a24f01ec03f807d1b2544161cb87ad17fd412e5ec8b8f0d6206ea813c00f24f1318663086ee81f703ec057499188ea2e720b0c56d08ea171c1168991133a1dec3bc8160a00f00349ae41a18342220c0214fb585ba2cf2730cbf71bcb21ac5eb41a183422fd4021851797ae0ade406822990d62fda0d0c043101a1cc4399804f0e4a1bec0d08b1b173a2dbc6058bed0d52145c4078be1178612942e68e6116720b5c0ec82290bfa20445aa8de5065637b2114cbed163607645b783ab05ae129457d928100820d0c48d8a3f120a254c64187630452130415b822c9cc32f0c58d881116aa01846f282dd04122bec4d2833701ce01ca6ddc32b1a0320445aa4517808620340d08bb118162f843218731173a17643928bed08ea1aa47618b6f101e20445aa82dd25210686021880d0e661c9439886fb24aa06845b68a3d15162b4c5cd8beb16321aa46dd880f17be487c5e084a50b9a3ed459b8d0105ae24842bb85790a2e2be42fe881120962d4a28bc4a500820d0c813898f120224544a78dd5044a3d5468584c10a2e39827dacb1916da20447da8b531de6449c57c4dbb80861c940d08beb0d52010c40692550e62203c4088ee880c3034c1b885fd00c106860218725247e010c3988dbb101e203439986fb10d62c345c78b61176a12948038f5d102212d45a38d39065606844ce5007961a1bec4088fb5096a2d1c5768d3907ee401a825c32b1b2a37b66f6899ca00f039c19b930a9f6b034c2fe90fb260e454279cce4501ce0cdc98489769d9b2c245ba8b27067a0b5c45b4e5191ea23ca704c36b2326352623a82fb05f202c40e68d489b7f071c01d4dbb80861cc46dd886b171e2e8c716880f176906ee5868bb517462d1c252856d037536ee0218725247d369e5eb8bf7193321ac5fa4c8ba47e2fb2637c86b17b130fe5ce886b171d29863398a22911321ac5d8416199ae058445347f18b5a2e2c5e08bbb173e2edc61f84750fe2354476645ad9e763b942d692f11112322c7798d63133a320c6958a61141e15b423a8c6f1195283e94f8b5a82c305842c745ad8b4e3cec77292f11112322c6b185ad133a2db45d78a0f16a5322e5828b9517122d6459f856d220a389a2d6cd63133a2694641892b13d2216c2d6856d1c5a25d4637cb4905ba2d8a2d6cb5b1682093c16e831b0b5a232a444c889186a47bc3db856d094a2c4c0dd8b4c987f2f0c3db8bba986b2e543db8b9c982b3ce45f6488997521edc5d840439bce010c60a841f98ca107c6008bdd111a3e9c5c1441f98ca22247d3841e982b30548f640a785ba1aa42b688cb101641bc641847708de1bbc3788e5f0952084464480a7185d30560218de7119b1f1c1a0cc3f042721948598421266a4bf40eec00f001a00444e6887d0dad021e2e48c8b218d010e0218117010e0774900873a83bb010c6f3881303ba1c9c79d82130086045c0ee87271e76379c4098c0d010e1bec40a8d73084645d462e8d670682383c40f89c91a62) (q (ReplayFast.packedGroup 6 0x35cc91f880d008631cc21191ab21d6203c1f8ce711fca3cec2ff8829064e383c93090bb141a2a8c5b28b5b14b62d745ab8b6f167619cc1f88da2a177383c9308e2b217546ae32a865718ba34fc425910b850e3b6285dcf3b1ce217fc41492e120960c9c0f48fe510f22df45088aa714be2dd459e86731b453f968858bd698e7203c6394ed98ffa15242b44c7381b648fc707880d1ae6010c7f28e2b21d647c46b9923f1036108c316865718ba34fc42583a3050e0a2c76c87f50a921f641588237064e4b848258c7322ae15b4847cb7510f22ed27f2cb5b16c22d749168b5716de2b8459d867321413b6682593411bfe3f9476c9156a0972cac590887916713f9697091f1268237fc8ab8c7310f215b45da4c739e7631cc5a08b3d163a2b7c5a683a5235531ce79d904b1fca31cc5ba90bb15c53f965938add16623f9463d4c739e760c1c1d291cf18e6423c57851cf874a2eec57491aba62a24546c7508f98e6423c5768a9314962bcc577883b262a368c4b089150d363e044b68ad51c79412e5cf8b2515ce412c5d450eb86fa1e544f050bb96fe412e3678fe590764222732ce65173d036e40780da9ef73dec387870716293dee5cb870916093ce633281f1047e08ec161821c9cc32d1c71c8b0c91132d6c5d38b9f17622b9c5a08a0f17122c1c12780e7094a3dec79c8927100a4b6206dc80d01b644e2332c1eb21d5036e02180db0f0e22241b5880d23560e343d286651c5b14ac36d48899022222270cd0bb15b531ce05f832d18e52226441888917822ebc5ef85c516a62cdc3c380db00862034605921f24aa3bcc7168783188e1b6c7fb846715f24ad470c86ce9c5b3bcc5fa8bfd250e1ac47fb8ee8911322244414cc38bfe3f92444c78701b6010c406867f1c5a398233fce0f0f061b6c36e8467039a311c7fb90810cfe2b845ad8b6125de48b458f8b3b065a337a33fce0f0cfe330c4448bb48cff3d748258e8d10d62d1c33f8aeca10328ec16784cb0ff9412e5d88b3916aa19fc57d4ff78bfe3d0a716c80d1c5a3f0e1b18b609c5b20347168bb510d62f0a716c04301b61e1c707880d1d863a3c2b68e2d1f860ddc7a185ff1fce0b3c435904a9fcf1fc43118625253634bc36d8f570f4a1fec75282b30fb13f0e4358f5d168e2f6457683f712fe248c3674ed1859e0dd43f886230c4a34bc72a8aa5089e1b6c0b587a49c5b2f849088b3917fe190c1d586b12646233c23389d9108a1d8c36d4c47988e371a6eec1f106de43aa470c1cd11c1371e3c186db0dba4a6c7fb4d8786f220a267dc64906662b72638c7830db61b7494d81f303d644ea623c7830db61b7494d81ef03ca44ea46fd2bb15321d7a3c3c80d1e5512f62e3856d0d5212f233fc2dd07560cb4840464b85ba0ccc6ee40098686002225ecfc309791926194832d15c5036e40680da86bf2e4c2ff8af083570b748448e3881b744e406d8f2a82070a2c03440db81b646ac081832706ea0d7c1bb8da703562f7c5ea8b6117c22cac5868b47096a29a41fb8cfb1dfd06ae4078787188e190c6e3410381b646ac21580431052170c4078d8717be28945398abb17aa2e8c5b08bd717c241b45958bb5257a0eac354856d1e46233c46f896f133a258448a8c710c96192425e8ed10bfe2bb437680bf0cfe403c1788b0d039a076c56a82cf047e225c070803f11de06ac08144bd8ada1aa44658c7f08ea1c0411684bd0d921eac7f34c71965642547168c709b0f203c6d380431052036c8d58609102218943118e0f1b0e330c8ff85ff239e28f45458ad3175e2fac605921f166e2be45a98ef30d524954906c32d1b4547fe8e7920c9b0f20a42e191ff1b0e17fc1678e551a5e113c226816b032e0f7c452828b046d47fe8ff920d97d6302c35492551dd147fe7078ec30f0e21ac5f68fa523eb29845ce51cf8c861e1a8d5c04306d6203c41486250c4647d48d5919309f2148c28e91cea3eb180c06c82fb232613e42918567239f13c43f987fd05521f6206cc0ab02d203628d5c2fb02363ec40cb8448a27b1c0c8884c5b9012316c17d510d96de4bac5b640db81b63caa530c6a908ea4c8a1a4cb55167e2d0c5308b4881b718b4408834901b60c9c1b5837506ee369c885880f1b8d442e5ea8ba317c22cac5868bd9168e381e381931881b7010c06d82cf0fe3054c886866482a714bc70340db8086203c41485c306923cec77288110c5a182406d8e0f1b4e361c3f88d4d17da47fc7bf40db80860d241c686650a5e1484293862b0fe61ff415487d901063ec40a9801301b50d260218349059e0dd4885910d82f205cc227510b9d061994703c5270ff90d26407834886c721ac5b74349808620441b18da71c1e18b430483491b0e0c9c1bb8dc717be2e8c5b08b2b176a2bb41d580289b8f383c3c38c47111248b458f8e0719be2b82623cc0b188e2f026c3c8111c1e20a42ff8d8717be2e8c5b08b2b161a2ed457683ab241a00a26c3ce0f0f0e361c9168b01163e381c570920d19bd361e3c38e0f1aee22246058c479de6311a444cf5d10d622245aa8b1b0656455a623ce0f147a2a2c5698beb18162d4c58c921f166e1aa492a8a1b8656368a444c3ab1eb91e1e4448bae86930d8c0218811009e0d241bb8787136b3d7459b47879c1e44340f48e6110d606ea1a4c811069220a430187870cca4da487885210f96) (ReplayFast.packedGroup 6 0x2f0c5da8c3f90ea2ef23eec80d06c61f745b48b6110ea2dba3eecc3f0ada20341b1866705ce182416b8e91227220fc6b88fa71ada49843b18975119625bc63f8a031d5e39f443a8bd51cce1f7273ecbed173a399e7338e7c9d5f4d7c5f38e671baa2c52748c2d70ada47c489c8fa724c223ac4ba89e712de204455191051bb2216c43a930c987f20341b18eae90ab21d45d843639ae621545b68b61101a0d8a42acd730cce423c748880d25d647e496682d7187e302c42a8b9a987f15b416b88311242129461f52eb86ee17fc4604e919ae63a42847cd730cce20347548811211d4b7e84a8afaa11f47c484792cd978648365da90b190d62f02847d08f15da2f7c5a383ab104d423e16b908f147a2b4c5458c0b15f23bcc5a988372419423e2b682d7106225d4435896f1bb32bec6d58b54823b0034008811c94b34b3452c47dd8dfa2e3c9b68a0308ea1f744b78d2b1c510cfe5f38dd9067d045608a902b901a429a733c5ff00921cdc2a88697033a064c7334fb992de3e124dfc00d0022003c4df433f97ce2e5c23a8a0314460cfc4b74f139076368a1f8c8271f723e5208ec00f13c5045608a8b57101a047219fcd2b1e261b2208ec11d16c104560be866705ce0b5c95d880d1e564ad46c7833f07e247e408a8b71170e21562528837233d04568fc856d256a0b5c42a8733102204549308921094a3ff65ce8879171d21561d282e71c623ff46a6862d10a90fc695a8731102204541f8433f9b1e47c419f4d8fa11e2f0a19fcf2b05ae15b419f8b8716f2297c5538ae316f620dc79180bf1016233c4b7891f12c216d4959902b212a03843168ad52162213219fc56d05ae0e9496c833f1b1e00a448a862d262a233c894883717fd4b66576887915f53b365c583a51d993ff66a682e7109244a496c8763131e4c1c23a8ffca5b30b9c42491290ec60ee49bd52bb901a4b8295ac72521d54aa67e2932ea50f14a42b551ab8aee129c4904dc3859207bc8874cb9935a232a0bec0db17e605f43548be91b8632e46b891ec997335cc3548be90d622fec21192270f8e084a0bec0db181a2f745df8bad0ada2dac5f98acf147239ec6e192a90fb621d48f69269102a46ac9438d71083e2d444c7896112de26746098bfb256632e46fb8c5702fa129c6448fc50d3616d2954cbbf18024ad49544d478ace351a95acd7318014ace06086450b194aa65ee82d70ada301c91388310756190c21088cf264620544b089d9122a119c5a89095108a2bdc3b192a9194e073436386e317d14aa6193832b162e0b3c2a486d726fe06bc2264f6f9e1a3d1c44b8f6f253f03042c6528785ae25d48abc83b22ad3d1e3bd81db1935370e06d8bdd1706221406d82e7180e3d1c06d8b6b219a2e0c6068bdd175a31946e141058b8a0412937d26125e1384e3858e12a4bf012492f455d8ada1572374c5df0dd1392e3808e4a908f211c73951018e4e44028a0c3d1228108b6380822ca3d31c249374f4f8ade3d3a49dc2db127544163ed9104a39f0c5407580e923d131b63818c6c820b0cb408241618e2605827a8c8391ea13ba68e78ee887270e4c2ce4a758e1a29d212dc42304b53fc60a88ff0a4bf17ec9594db18d6236c26bbc80d1aed15762ec855c8ddb47c437650398b8e40e28ced0e526550aee04782ba9bbf0cf46ef4c7d880631f2756c5c91d5942460089090a14315b48504847908e46728a4c067229145161049144a1b7100c86d42078e06081a30dc0670c3519f6033867ca32b166c98240098bc20022696c5eb1a593d3e4179194927715cc49d4d7f9afe3d3a501c5c7140549763e99348a4af0b24954502985ae40a26abc8311aad495637f881e945717345154e2b870a38aa67dc42b19f548d6328859c983f0b9c60f51ff86a6349a05bc085016d473e4299254a137118484d50e5851e43928d5d31522af3e9c5fd420d912e36dc617820d18a9443e1b98cdaa177030432290c69f0f2234600420d8f6a08343784f4781b641620becc0117e62b3c5438c1317d21d94997413f82fa04fa79fc6b10dfe3c348aa8cb91b6e230c6e8c7bb042248d26e1c0db166a2fcc5fd86b110760b5c5df856d11d624cc4ba8923262a24544b083a5159e2a1c51c8815183e2d441d983e5094242fc6e88da301d20e24108820f0ce21a6c122846c98e71e5442444fb9746222c5b944238f0613ea10dc09f0499036e06d880d0436497c2114aa3a3e248145de8af5243a3cfa506d2df1695189e5d88aa31809108e40886270846036a313c80d0436036c31380db0caa086c4068043141a31cc1b8910f1b8620a2639d2611c1e429c1bb880f18e620a492b8fe50bfe21d49844aa397da2f0c5fb8be11f4a15745ce4a0d81b6086c406929f0c5a203410d80db00862834639880f154531ce62e8d6d05120a3432a8ce906ea4cac7c382369547498492b8fe524ba21d45d58bbd15ea2d3c90e8f94941b2034853821b901a036c0218a0d21d6204408a411d90f22dba08ac785109644a462e828118a646ac40782870a9212dc3fa87cb05163d1c5518e710bfe086c41484df022a04743af81cb0c3e02bc01b4aa3a2521e144258c5d247e383c8d5880f050e0a2c1d1862d1ae631cc8258aa31bfe4d02639c7fd18e60c9c5514c739052135c11f4a0d90222832551d2e12096455c9ae887916ea00a45714a0d81b6))) (q (q (ReplayFast.packedGroup 6 0x1b746228dc7149a4bac73e848122ce444c7708ee9183a047474589e29dd341a474589cc983b15b43c186dd039a3074321886b16722c6c57d82d525f13b866bc89d51d1710149364c458e4a0b3c8408f570ff930765a98a3790d62d5227cc80d0f0e35c489c43c7890a28dc92d419584be13e40ca87c9001e053c1cf9293078d0e462b68c4481df054404180ef183a0bdc8898937072130760a880af1dc23fc2077c0c701de02ba27cc7cb04ba06521c8c151231e3074315839109f24a2417d4e7d8f2e393a73dc06303e6323a737c3c700d205240fe4e058e5a37726e5c3c721da0bec0f980cf00d1361e3958e6e9aef1b8405986dc999341fc1314c99894e4472638c2d516a9317e5ca870f1625311e3928ffa987b0b545a347878f0e40aa4ffcd0f19c233223b0c035006200cc75145018a02054428d45018fa6097492e85010ec11e1e40d80a70f0e23e687086550cae458c69f884a89430ca44928971094242fc18a92c30b651fae99b82ea856f13fc93a936884d321e483441ad81d64b0206dc831106e302a053c0db035a029c6048bdd1cfa489a053c1ad01b6303408a8b35177e2dac0538d7117e609a43588bfb23da1f1c211933504b61b5a134d385175a2f745b580a71ae2301c32188310ada0b74467932312c2119c2c680b123da2dac6b88c0710622eb42b682dd12ea248c5f982690cce39ec36f86db03e207cc3cb8b17232623e410482fb15ee0c9c6e542698ada0b744ba896f0fae280c57b8b9906d21c9c89a86db0f2e23e2053d38517e62fa43548bad0ada2f745438acf14720b7415b8d73120e3e9c6b68c01182631745fd876304d220ec3d680a712ea19d40758fb8856f0b745f486a9175a15b45ee8c071062190c4ba88cf2646248c4ce898f12c211d42c68b99016247b415b8b170e06082437887ab27062c5c5f4836922820bf417d81cd249a44f462f8bfa856f2eb45ee8c070c8615b416e8831119e25842c680b106ce1cd4167923d056e1fc42b386671d150ade2b682dd119e25842c680b12646119c4ba898712de24843eb8f8509362bdc06e80491cd213740d185590d4d06ee11f823b054a08720d6c0db022a2cd40d68c07247e41620d6d04501b704544ff81bb1932311c4ff8115056e06ec64c80db0d521ac440687eb17d62ff489c836b03591fae08a89ff0376203464c9139101a3f0c408811513fe06ec15b880d0d621aa4403880501b6182464587251d0e1fac6bb8bb48fd70dac39288290b86036c33387eb25d631c461e47eb8b5a21ac5a38aed096a2c341fb83371b56370418945ad96aa2c6c57d8dd904120cdc0738e6a835b1e0c21187250db61a5c638848b033e464c0d642b7837632645958d871ec22cda0ddc1bb17ae2cbc7b782b717e906ee7028f6f101a44e44068f6f221a20444068f6f259a3dbc06d880d1f0e199c2b68ee90fd6036c40686970aaa151c7c3836b0cce06ec39288291d661fcc166879711f2406a0ddcf87106215b44068f6f01b6199c2d687330e6247e40dd864306920b7449084a51a6f21ac5ce45ad9f0e1fac06d880d0d2e3dbc1b586671d0e20a480d92eb228206ec9b485ad1a6e412e4358beca037170c2b6901a8fd73e1c4068f6f06d6036c0cf81931022112422683d123260f3c82592cd01b6199c2b687eb1dd32f7c6058b531dd2171441b87d7211f4bac57c504b8e4a1e9436d848b253614ac7f747eb859e036c333904b0df61cc43f590f10b59412e418856d1052170c80d92eb0376190c435834917da2e7416e84bca03720c4825886b2035412e5aa87d715f5406e5a387d715d93e1e4068ea91edf35c47d392909d2326746ca4e3b8bfe2bba702cb2b1b0e2ccc40688751671361e6b98b37101a3d724ffc11513fe40aa6b5caef169231966d58dc10c9527fe4068f2b247e412a3ebc2dd1ca236aa0bec7630fe9045608a8bf302fa319435486b117d22fec6c38d6b18123b1c912878b1ae627fc3eb901b239935ae5f486891c0a35c48f6825b8fa60b1c3c18d6b04b5361e08a8bf318ca1ac45fd86a917d205f48668e051b0e42ca632c115181a2f745b58bad02fa319471d8c09244a39f66b98875180138ee16b8bbf0cce381471d8d711ae6455c6098c0117d20a4c2b68bf3150e2b3c51c88f3119e248467288f5131e12a47c28f6f185e03ac9c24e3b9c0a0a4c21582d7177e15b45f98a870cce301c1d588310c863e0c479892123da26244ef8ce511ea12a442292b3212a3e1440a876316a23a54075855911e21a9a6c3c78b25624cfa632c115175a2f745df8b6b170605f45f990cd110a301c7c38b8305ae2a1c5678a390cce20545a88c1f07ca368c41d8c6517f531be5f6878b17fd19fe3998d8688e711cc4f3436383d220a208ac17d022a19fc5eb8c6f19320d8a637c67f188f20346d3467f901a38ec64c910d100a1aa4358880d1c7644e43338d731cfa311c975867f2599311e6b982e71d221c946238bfd187b31bc5ff467f9ae60b9c8f88e9110221c9461e867f18162be45a98ef31b563abe6e086ce987b2ff41d58c3c9d0f0dd41678eb30d2e067c7434e9199162faa73ecd731d5138ee40690a7101a1aa479592b51c6132666b88fa71e751f763fd8e3b0fe9045608a8bd70fba20345fb8c991ae621d45f847dd97ae0d8e5be880d10f22fda08ac17d022a0d8c40687dd1ccf) (ReplayFast.packedGroup 6 0x1c745c847138e262fa24d0c1af134139865fd8be90eda301a1d8c3b1113d39763438689002131e634c80e718f230cc65a4ded8d520b546ca81d91bd938a606485a0947f1db451f4e0d892220242184e09910a2f62700c7dd0ff202cc2b485a30a3a4a926e3cb7d15c62dd45b88b0309222cf26d3d30116c9360673b92349a9f1944999884d1cee42f42d145979f6240fc2cb81b30c52112c8f2850481af40fc06b4c75986e01a2524c491094a20147224491894a082419b80e7149236520facc751eb207d403384909a9b2d745ad922d167625a45704c1d983a2dca69bd321036915ae293856a9a4b324c8844cc9a49a0e7a1d0ccc9074134465e18b3916aa1b3c57d4ce197624b7c5e1478984ae1e243ad4cd980ca3972662cb2d05aa2d2264fcbb1173a2ce458d8afb00122fb214fc29f16f1320639b8379193d31c62528752986b30d45c94c678d621d3a622c6a919c238a260ecb75167a2b8c523c56d12d1286e6a68a1b172128de5db8b9117c62d2496b8b0e8bdf17bc5f24a1b99b22f8a4fac25d1a9d07ee14681fa939b07a459c482797622f0c5aa8b39104e2bea4e1c16f089d2446602870707292246026823e90ab189c36d87f18a4601a23c3cbff1a222ce2376c2d51989189e36f828d0db5188697591388bcf28a453b8abf117116b65f8887517ed13e6024910f047a27d40e3914b0731134e1968cf48933086411e448596c239845bc40ef901e03ba211c99b20d221e48d643fda62e0e7a1f8c7fd0fe60aa416842bd97ae2c3438782bc853f2cf45b88ae316062dec59082d5053d0f1e0fd81ba867f0cfc5c485dd15c90cfe2ec85e715cd0ca627084df0a4a15aa15bd37916d1078618a8f4125d906863158e0d0c490656194833115f905f6296849881df20340778bb50f0e2f0c0be8d73216105f60778e66823b41346d640ef901a1e1c08e8d731b4e1e1c08e8d731d5205f43c3836b1036029c1de82fb023a436c7368d7301de06845ea8be117be1aa40ca83f117b20e7c3db876d01b238949758b8e832b03bc5ea881b014e15b43c3817d1cda04740ca81e1056e07dc6a691f9171e019c70441a18ada05f43c3836b1036029c1de82fb023a436c73680ef1ae617140d083f1073e036497583c720960cfc69b43f1912249320d0c5c50ada0dac1de8e6d1ae6065415b83c7034207dc3c4886b26590f1e5f5833f17350ade1b583bd05f639b497580d9073e0adc926433f8d521c046a4417d901a1e1c08e8d731b4e0cfc3c3811d1ae603bc40d80a7070a2044754882b1e7615b40be8b2b144a2aec5ea8be117b22f7c7f28b470f6e1db451d82d51c4a170c4bf88cb1016233c5c7892312de26b448f896125d6319c3768aed0a1a0cb40738dab198a31ec74d829d0b6e0edc831417d8ada20ac79d85c502fa190c825886b16722d5476a82d51b16233c5ce896125d64b7a19fc787023a35cc19f8da6856f35cc167873306ea3a1c3f882b7231e189403380630f120efc0a786210ffa113c05e8569121206ca19fc11d0f0e35cc754811d102203bc3c38d730fb610ac40d80a70ada0cfc595875514e62f545f08bdf168e1aa416a8975119e240c491899d131e078458684b503b21c0c1958207156a088c189926b07fa0aea0f0cd73059e1ccc1ba8e870fe2320488c89cd231e097c0f087890c350cfe2b6811d102203bc3c38d731036029c1c285c502fa190c0d0904b0d520cfc3398b3916362d540ec870306560b546108cdf25d62bea19fc1a10c8617142b68a231eba21ac5ce92eb18e216b20d0cd73059e1ccc1ba8e870fe2446415b918f0c4a1e241df814f10d64a520bec5c50ada2cdc5f58a3d243e1aa419f92eb1736068423a870112de48847008d2b059e1ccc3d5817d0d9104764068787023a3dbc89c411d901a047219fcad316a6041457c4229880e05864238098823b44e408e80ef0f0e206c0538609107e35b41e180991f1e31741448a4704522f5c5d18a2515762f545ed8c591fca05841ba919d171e113c2028e71036508a61148855175508a63c3881b014e02646b68c5d0512291c3168f8f023a03bc2b685c504522ce45f68b550c4e0b5419f832706ea0ddc58d8d2515f50cfe04c8d6d18ba0a2452383c30506444c1468447089e101420180fd1f2246b42ff8e71105248dc90b84d3122108a6339822906ee21d45998b4f07e22bd2114c3c31e76111c22783e3080a06cc43a8bf117f220cc51a8a8315962ccc3398229067e0b547388a1b162908a643a8b4e823b20343c38fa72271041616a856d12d225bc4bb8d3111c60412077c7871036029c6b8811d1cda0ef41b581eb03e613e43928811101a436c07781fd1cde05443cb8d810db61fcc242807f0fb103be0f981eb0846311c3c183c70452270c43589cd01de41a24e1c9c301de4a52114c9d501de35e208ec80d0f0e13e46b8881b014e04746228ea910221c942b6822917ae2cac5f08bd917be2c3425a8b4705aa25fc1958923133a32d415e80e70e1e2bb47fb8b8e845320442e28c1d045220442e28c1d0ada1c9451b8f5d10d60b545ff8b1b0d6225fc19582091246267465a80e715f63fdc5ce870f13b531163c387251ae20b3c1ba8e871da23fdc7f34a37902228da60ec56d10562fd459b921f17fa2d4c16a86b111e623d40d08969211d047640887251ae2108c62387830c42)) (q (ReplayFast.packedGroup 6 0x383c430865322a23cec16683810fea1d8c87282830896111c776832706e618747b2916b1c661f9423586ef22a6096415a4381815a035c246885d1e7605448a88f770242344c8ea880d2166205470786831dca119c37d80b30e6a1ebc3b182830c3a3c1415a916b0fca11ac377915304b307fc8378a71131d05467bb8121232a02b4244848d1a26475440690b30b3e132c26887f31dae1fea090c6890d0e02b4244847f1a26475440690b322ce0544884825900fa38cc4e240d7901a344c8ea90b3015a035c316865322a2193c16681210842205451f8ee51c1e33643e680431b2605ec20888130c4e3cec2cb838114722b3c5ee8b3516d62fa46038bbf1cc22bdc5a88bf307560cb442280e713be2464492897111d625b482f829d0aed0e060908d1323aa203485980d70c9e194c51f842119b21f346c98411015a454416688151026010c3138597029a46e45408f3b02f61eac7078ee5097245ac37987e508d61bbc37f8c3321ca460c14587fd09ae34bc1c08f05085a113492a9127034629d42d74d2f8dfe08e411f81ff064e1bc46669254829b00540a64c3382f6112c22381a3031a0c9c1c081a1043e16be22885ae8ddf2f5443e8bea8b5f207c4e489cf13a234c44ba8c831a4628142bc8e5f0dde1bc49298895095216bc4588c33008e04245494597a16606bc22683730c3a3d942cb4cd9947e344c8ea880d216610840218cd8947f344c8ea880d1a5e42ca090c85d01ae054434486831a26475440690b322a20b3432980ad102a218451f87f521ca048251fd0b30df61c9c39a85971f224bca2cbc61d216617ec2d080b102320e8c2cb461d966a2dac5f48c071cc23aa22cbcf3b1c1e3b948b586f30fca11ac7828597103e480c7658a7d0b9e2f6451f8b0c8b2f272453a8d31098b0bb457e41198896046422341518c3a193c68991d5101a42cc203909281af02b474386890d0e054468991d5101a42cc05688610b3a168c2fd92a5098a0b1c06b80150b2d054668991d5101a42cc0a88d2f9be634ba0a8cd1323aa203485984070d0e02b42ce85a30bf63fb4314839b098a054485e4311829a059c188844a9dc33e442254c8d9dc2464c6464ee18ace148c98d87fd09ba0b3c0254aa5924632d220ac415154a159469487f31daf0b343d44ed1809242a266ccd13015a4cd49a1865322a2193c1668d291b2505360a68d928a0b17ec82d4417809208e20a8c0151a26475405681512212105c1cd85050ace148c74a8cd89d7f1e948f04ea996a22c5c8838bf28243111c2258eed024204642d04e9b95363e6c54b4db3a69e2d8a689cdb3101a47b479491ba98f31c6458a45778aee074c63c48ff81ce23fa60fcbc115f22cdc5a983471a250dfe1bf823691f7307c60b8b348a974ae447d8adc88c7152c23181a09d170dcc75f4e87a64e37ba72ec1eb0dc113163448687015a397400684c50a0939be5fe86ab17d5380602584dc898b0194244859d215a168a08bc32b16a102b626280ad101a045c46684c5022e47da69dcb9b178234ec5f54defa6061892616cbb5045a2f52262c0ad101a1a1c34484c51e523fac056880d098a3ca48f687c70d121a1c280840f04b63a1c16380891c024d34741473f8d6646aa303c80907151316056880d2166194489491ba845f205486a40ad90262034117811723da42cc9208815098a28e45438acf17322fec5ee8bf3180e2efc5a88d2f0d62010c5b580ad05ba18b432991510c9e0b3476c876321ca1e941468be90c0e2cd48688c2c8c0f1c0416e86b1105a12941d5884513be264c4b889cb11d637d437a85770af21ee464491ef0e7d13161178117101a42cc40a91ed084249048b5846b0fca37cc0218ee50de602b432991510c9e131416683cf1db21d8c3d2828d1e760e4c6f786070f561f3471984110896111c0c6832706ce18ac40f84e5139229d44d4874d162502b61178043022e2034859881523da108431180ad0c491316406822f022e42cc40a87e51be61bcc16e8ee5008611ac8f6862d0ca6454432782cd1db21d8c3d28f3b098a21f45ea8b2b23420eac8ed89c8898b0e4c85988150fca47b42108a3d15a62e6c59b8beb098a0cbc92a821310ca27244e3853307c625d46248577239d37ce08b880d216647b4210840710ca1f347eb8e32985b2bdc6168491162d34be4068421080e21943e692708e7f1c04888822d03a61eec3dc8c308c0f1fec3ee93350a8637ca08fc2cb03da08fa056c0ad023e465455292c91a5e167c21e82cf087e181c1e6c04f0245047e1178625101a0f349b391d50c4a21943e681672686168c2ce81431fda047c73743938dfe1c2c5c8422f901a1a1c3448db323aa0e4c32991510c9e15a48598feb059a3a1c2078e9521ca1e9414184470e7e08bc15a43939b6647543448687101a3fac6d991d5101a42cc74586870d061f3c74382c7081e38041c986d30f4a40fc2d143938e7e4d341c9860706e61134223811b051e46442d14e8b9b6647543448687101a3fac6d991d5101a42cc20386870d063a1c74580b3202a14b436987a89c6738cc8344e8b880e203416385a30b3a49f43034e878f9e0b1c3ee4259801e096476b8398998f331c2614e6f88924b942264db3901a47b48eb880d203a39bc40691ed1b66212442693331c92411a737c80d203a20348f68099237505360a681a09ccf) (ReplayFast.packedGroup 6 0x1f340a6814f1c661b5a0a6c1a10741035e0fc8689216602249a891ed081e1f3c16384210cce053406b8291014e3b9437987e508d60afc1be887d0ada2ff435892d11b3e129457c8b9b06d21c9c2238e8923250afe5d18bd90cea15b4358896f1b3e0484576872706d23a2416087f481af05340fc90b3081e47b43e784210cce0b1c149868901124d4442980d7014e3b9470786f30fca11ac27c837d10fa15b45698a3d17fa2cdc15f81ad0d620cbc74487f51b3e207c1608af90e1a0dcc58c44f99746289455d8bd9165615b40d686b1065e367c40f8aed0df61c3474487f5161a0dcc16040d785261a24859842b23da035c1be856d09f21c9c15f8bfb16a22fcc6038b35173220b435882d522b10afe394887d1e0a0afa27cc2c71d121fd48b392e30f4a0ff40d88e54857f1bec39382bf103d035e1c28bd717462f745128a7315761d545a38bd916561ac42b682d5065e2484479880b235612a447a892b01ae473c0758d5a829b07e4859840f23da108433382c705261a2404493511e76053414880a71dca1bcc37787e508d60b7437f84f906fa21f42b689ff15a62ff496888eb11e6367c0d6893311ea2be440f8fcd07be0da418580e9088e1a641d18249071113e637f82dd1746289455d8bdf17b215b40d68e4b119e367c40f8b8f131e2bb4193833922222c340e6804919510a461de8c3b18fa112c0a483691dd905360fc90b3081e47b42108667058e0a4c344808926a20a4405387e5029a1a1c1be42918d120a4427c837c8d1345ac5df44f9870a3cec85991ed0ada1a1c51c8acf17f62d445f98c071cc22fa459a882d1c960b5408288cf17322bdc4c78dd5162e0dcc39a84f88d0f15b479d86ef0fca11ac43e86ff0ec22b4c51e8bfd166e0b541978a3e86fb2eb443e8bae85232f5c5d18bdd144a2aec5da8755168e2f5459591a105aa06b20fcc815011203bc0fc8d7303f235c479d87e70112029c9a88c1310822274148883b23020c9c40f89c910ba221c9b14291913a210441d8c111e7605344438be716664d8c97d8bf0829b2cac197814c83f302249a887e7237648fc0fc80a70086305c87591751e7605344458b7316fe2df41488b7a83f346ec91f808926a21f9c33386870d12282c3e780a703f20df43ca9101109215a48518c5c83f32b0460b91751e76053447c888b257e4bfc0fc8b7f052315b492a8291138d23e65608c1722ea383c79d814d11162dcc52f8a1116fe2a9c5be8f13167905365eb8ba317b22f54595814d138e49523f3c7e711f128fe8d089c9139e271c6958cd71a62320c68d90bb07be3cfa47cc08901de23e48dd4a0b8dae469c8344863886e218a503c8f50b6d17a62f48ae70bb62bb2242c48517ad068600b81a08fd7335c69887eb0b1527f60588e688e3b1ed438e49c5859e24244d8d10f11ff071c10e48db859e0d9c6698665043921865a1832f164d1a0e5a7832f16650a7645d8db711321a0c074829c90bf07c4371485d8cea2e8a3f3c4070786212c80a8c5d01311c7e13f82628ce312a4338467597ae1ac433a471d842244ca389c0350062282c5354683918631540748d988ce319c48014675976a2d845a3856d1bf505365da8b6117aa15b40a641f983f22d22315c71d0e3e2c1230ec5af180231e45f345af9b2227f458b442d885a30045f38717172d10b621687131731165e5cc847517d115de5d18c3917a9135e6418d3889a32d6c2ed8b6088c72d845a383e516f110b63888e66882b2f5c3828bda87bf19d45034381866a306a1a0c7c721050c4601888da835b15b44e489c712ea346c35a9003035a3f3217ac89913610b06223844d22ce464c14782b582e20f7a148cb57262a2c82133cbd70e162e3a12cc39317261c5c5f141cb9d9a2c9a0b3c7d715ed054656d8c6515fd0536355931482432f5c5d18b8f14062ed206bcba31f9a2ed2056cba31b9a2ed2044cd1323aa203406b87c7011204841a040899a26035c3e391d5101a42cc99a80ad24ca140421082c7081e054412d8089269a05320a8cd13015a49943e382c7081e05443fd8653207e168c265859e82a33a0c03482c10fe9053674192da81af344c8ea80ad101a42cc06b814d084228fc0a8847f091209648c986230c56194c8a882cd056a0c420a8cd1323aa053451f8ee5101a42cc40a842101ae02b461b8c2319b2204c54087ab0f9a010c0a891510c9e0b341e78d930822112c223818d064e0d9c73d862b0342012c79d84e508c6005c26e82670fce0a440e6816717f62fa47308b5117e62c5c3a6870323ba32ba0b3cee522d61bcc3f2846b0dde3d9492a89c914ea34ac5899111163105460218c23186e4d0c3118625267a0634646414d81ae344c8ea880d216602b442e886102420b1c0a6848902a2464c32990d12369053661b8c231dda112c226919305ea193c2d141218d121a1c68991d5101a3faa06bcd1323aa203485980ad01ae123423f84890242108440a8a3f1dca0964311862b0c5a194c8a882cd056a084c6c98167029a1eac42f807b089611340218f3b074643948c1828b064e204c3fe81cb085a133c0ff837315020e0459a8c07177e398457b8b5111fe21121c0c46b1a5e1bba15acd13015a010c6944259815a12242468d1323aa010c20a4121815a035c2468467101a344c8ea90b30d061a1c3448f7702423b9442e881502a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x674088405b80d23414727403b975a43d4054858c807303c401d803906e6349c08d83d306e60be4119844e807300ec1e982af01e217d42fd85ff00720dcc024811905920b0c03488db018e046c02d897b037626dc11582151032102c19242158822112208cc03b07a60dcc024823d023247fc992810c82330abc88781ed00d2078c1b98049047a00ec1e980f1018e046c6df85bd023206ee23e8011095e233201dc0f10bfe00ec26484c723da0b3c91388151c6a043208cc22b0376087201dc0f10646046c1578215007602142ff89910232043488782f711410c8e15782150076021407885ff06e6012419189910232158408684dd102a16fa157c03906e6033c0d88e68842b00e40248373035e048c04080f10bfe264408c910f021a0bdc0ddc40b1341046616791ec821b0dcc02489b1047900ee07885ff06e6012401d80c7001a0c8c1618991047a31ac8f685670fee14b426e403b81e217fc4c8804906e6085407885ff23da0dcc024811f00d20dcc02482cf0ace242426e847d007503c601c8373009204a40868e8b018e06bc07882af09b6085425881190966387426f83290a4a047c034411981e212cc01c8e8b00920dcc09480c709b606bc10a803d00222aa416181bb047a0bdc452811889631704258923a89b739c4078803900920dcc09480c7132247b41b98049059e159411e910f09c2071c257803a855f03c402482af09661542157c0391d1606bc157421583c6085400742af8222204c4078de70d29044634880430d2d03c6078803900920dcc09480c701a6043402d897b1d1606bc257801115520b0c2588111081e22946408818822300e4745804906e604a406380d3021a016c4bd81af095e004416183d3023103c60248373007204a406380d3021a016c4bd83d301e201a40f69257059248c410e82af023103c623e84df09b61cd42b092870a4e213a01cc11100721cdc10c80f113020434416849987a6241c190c84b063b14bc32f410d86e6033c0d88ea681eb30045f98c5717f503c601c837301ea03c418e8499019e043441683d31e9208cc1908444905b00e4259c7371321126607a80390e6e1cd48ff91ec863b044406985a1247a14ac98e40f580721cdc39a811106e6012407a90fd021a270210cc0431bcd03d601c87370e6a0dcc0d7819b23da0f4c22440f3815220b42c640a98ade15b45d9405b83c60f4c8fe403982220dcc0248039010603d407981af1e72016c05480171ae902a60888373007206bc75380f30092066c0dd82f7089100e610c811106e6012406980c7019e043401c80a9063a137c25784b11b9e03f416184988073005c0f186651942003c01c84b31a650c76054847d232601a4164831c919b158426e4113979a2f6c50b8bbc82230dcc2ff81110226233467789c19a4e47b2466c8cd06e6044c2ff83d3132247b41678d291212358420888a493231cd48f648f987a6489a46dc3731a4d233608885ff06e622766939226905b37243178bd0863b16f411e8445063a08722dec08501020b0c11e88a508890c8e8c991c500d100e601c80fd03c6085c11d421980920dcc10c882d0479086610c837305fa08ac0f185bc84330dcc17e822b03c60bec91e8d27009206bc21d8e71064604a42fa889d010a086415888191173010c3488864913b087442ec815244d16fe29687fd23f50c8e02481130646087404282b11d120ca42df84b7002a03f22dec3730092330c0918ea70b7a0c8c40c821d1083103c226482d86e6349c1678e7123d91f9e050815f189d1ebe1b58ef88f1b1cac2fc90fe825b03541b885fd229a04b23bacb9d170e2bec5aa8b1b101e2fdc6dc8bc3100a3832343c2d105460a9c1cc46758db615243fe84cb1ead165e2b78bd28a03076402e8a2f0172030485244f986de273225ec7371bb900ae2ba802a883f1e3437081f303d644ec290806886fb482493442bfa20a2fda149cbb113222fb212dc5971759084e144828f089507e60f986dc835b0044813414d83de323a06bd18d24a9029e3b9877511750226008800d001e2702021c08901de010c40980a68087010c06b91ed0f5e2332053c08926a2010c04280810526205428087d301ae1a248f690b304260b1c12d840f014e199c37786f30fca11ac37f82dd029a0df443e856d13fe2b4c54581a1166e06b4193836924aa33b457c41ad808611342239321079e4a0a0d0c56d065e46844e489c71a56335c6988d1b22aa42ec786867107be22e20a6cba3144a2aec5ef906d035a392c8d09255171e2cac1938339089a2c3499087351d0643da06bc41f0087204c04480ef102a07e434490b301124d448f680d70f5e053402180a71dca1bcc3f2846b05ba068415f837d10fa2ff435892e9138e12f437788db09f22c6225ec4bd24aa2e6c193833906762c644e28af8857f1bcc3f282dd08d63b945d18bdf17b219d42b686b11392233c4c782bf0dde236c58684f986721c3440f42bf8dfe12f492a9111171e0c9c19c833b039a2c3457682cf19b5068623587e50de61a2485991ed03420df443e856d17fa2cdc358832f262a25844e3881f0e1a1c2c58c8b9b059e34a471992fd05222be489b869b1b3d0a460d7934a83432e8c5ef8bd9165619d42b686b107560cbc98a89c9103e24543868267194e1bb458681cd15da0b3c887414d8f5e42cc8f6840710ca) (q (ReplayFast.packedGroup 6 0x82465782e105be0a6469c853f08a60bd43e241df8022003c006803d0dae00644d986a900862ae42188d79105e25d4695802b1fb22ad467f8cd70e1a09a44bc893d005a07340e887e713c608bc3238011001a003c16e898314863f8402181df077a432a3f3c82f0c721a4c925858b08de1b1c3f38844886334c46958011001e003400c89b3007a1b5c0158fd910463f841a28a4303b210c2411c011001e00344bd8646852f20e44dd41dd8f163fe20d6c339138e31241048eff07e60fd416e8d1b196240f453a4089938e31241048339139e320c38686f1100e0c5c18981870d661bdc8108d1b120a384c07380e90d3231548198296803300ac7ec803d0dae1c341348dcf0022003c05e800d1046266c192881f035a273c641881521aa08240ee89d51a063ca400c8c570111077601e81dc864b0c9c19c832513ad06b601e86d7001e004400689e31c66010c55c856f00563f6401e86d70e1a208c4cd82690022003c0068979127a00b44bd8fe120d20d14521881f110e18bc4e481ad19ae34c43ca8fc52566212c1d183c319d2260c285883d2091208e01e842b14151a563548dd28c8f00f4505402b807a282c834803d0dae00ac43891ac806f3104427402ba0d200f436b800f0022003401b80bd00862ae401586fb0d2a06b4167823d04720c9c1b38373039a3f844dc8a430c8e208c4f146478c5e15bc66f402b9b9e02f44fd90d5007a1b5c1348011001e0034015881f065e308a015c02b13b9077e008800f001a290c16e8fe119f2260a015c02b149226fc4e38d1b1b9e02f44fd90d500862ae4834803d0dae30446e780bd13f643540218ab920d200f436b8011001e003401b80391d160dcc0918fe10bea17ec058832f2352278c3178086805729244df89c71a36273c64189c91a62373c05e89fb21aa010c55c9069043e00f436b82690022003c0068979006e24f4016802b137200e41b98fe114860cbc55b80b105de0bb440981cd04ea46a408882352392285c658843f094e03a4644886503be191a55bc011001e003452489bf00723f8452181b1139e320c6e780bd13f64354834803d0dae09a44bc893d005a305c4d9925f156e4ce44f187352352068438e80188057271c68d90d500862ae4834803d00561b5a611cfe112f638ca60bc9c71a36373c05e89fb21aa010c55c9069007a1b5c3978ab7182326e4015c02b147d2ade6e780bd13f641a401e86d70022003c006810d059e4692524c9c71a36010c55c9069145628fe40991a89047340c719400b9a5a02fc0054695807a1a5436b47b599621c142ba8da1094a384433d87b48d2b1c144ee403d8022003c006803d0032203441144319baa37c4175442385ae3422192c40d06490ca67068805086100f64068423101a00f20fac62f0cd23e5201ec0bd0022003c0068037020200f47f091ad12f60ca2080c73319d500f617391ad001e004401e80ef1572040434a91a90cf228fc0fa9006947f46a44df800f002200344f190690c5e288c4ee4695820226fc0078011001a00f44f180ef157215bc7ec82e7006e373c34a89b3001226e41bb85f7246d1a56007801103e904068d6803d01de2ae40078011001a278c40890d525d641a434a89b90c5e00948d485f3247500f640890d51fb20cac0078011001a00f401b880f13ba46a41048a3f137e1cc497585f909be1e344dc84671366076438181011fb528fe40890d506561c3c252871513720ddc2fe88291bda1c94803471584120cac16a80e71492370465a4329a0d221ac6bc41f58e4a07d2134ca3f065209a440691ac86531c544dc8329035a28fc40791a925d62adc4df426984d2266a38aca3f101e46a42e8906886530ca44df8c11147d0ca63ed83290e29208e8d6887520d10ca651f85c3001e0044006803d006e208c19447158fb628fc60b85c30022003c006878d136630cc611873713363f6440691ad212225ec6c08f291022203c7f08ab9011243548d482d5106a15d438a4c23947e20346114c33947e170c4144c17801e004400689e3182e46a42e29068984721dc8d64c1b8b0e0bba60bc80f147d2a161d28fc0947f1b5c0078011001a2a144098a3e9823203c8d48ab78b9a41a2538c87120d128fe83491ad10e21b5a47fc8ff047d1ed60748c890dee1bd43da8f72945f2ec43218c0a863b241c6558e49063927fe1b3907c8b97172c63249c589d21ee43a649c1a1ca05e4370852b08c2430c03443c586ce0f124dbc5fd06ee203c975882914762f0c5ce8bf70df61c9458d84a51bda2fb24d8c043134320545a24539956e010c56b4003905e000c04f8f4f20a614e427748db8ce619a45aa8043168923360318662905b091c1c4464b96f22d1c576864b16c11a5e7788c0a855f2e8c2bb82af0b151a4687083c9109634fc21b816d199117065da856d174516fe7d280430151042e1f183990b7902a608580a9173d16f67d18e2b2555154676a8c0a89c32e6c23a8bea821702a47294097812e042a26ecb4710f22cf226dc833106a2f2a264c0e70ba2285a263c5fd1c5112ce5158bd2896307cc03444af893e128c618410185aa263c4cc8c491156247c65a822502020bba23ed0f517590cfe5d28bc70c5e2f52191cdc917a22f7c3178bae855f0cfc5c785e115d9085619782d50e2e437a0ddc6b912e90676767918521f5046624d8ce281e3) (ReplayFast.packedGroup 6 0x30ce06881790b3d309e8b1865921c1308e2fe837101a604a260ec5fd1e85289e3178bd28b5b1cdc5138b390b5a2ec42fc8362982303bc78045ad8afe03bc2bf880f144e2ce42d68be117a63c0431788111ce225ea513c73706de077c4078b6f178639c4408882917ee2bec5aa85c30bf216fc07784bd1e023c745f686a90fad16b64079210872b169c1ca85b5072e32da2b5cb97132a2f9a1d8c56b1c390c1e077865d03be18b45138c1110221ccc40780a918460c1c5e28b2b168e2ed416a88c51ce22e3c5eb8121144625bc5ea82970a7e2f62183cc2301de18b432e81df0b5a289c608880f0e6620446138c33060e203460e43078c5a03bc32e81df18660c1c4068d8e860f03bc32e81df060e21e44068b38860f03bc32e81df19f647c4054862d070a206c16a8f95060e2bac5498a4b10f225ec1b1860318722bcc41c910115de1aac4798ce511ea3f141ef88390d5623cc99188cf19ca23dc23b89150b1a4acc8299337027a0bac1d888e898731e143e3884b0fe6159c8b14c3396ea2c8459e8f9515c5309e61180ef0c5a19740ef85ad144e304440780a90e66204473891f9101a309c5ba8b7116422ddc59e8b8716fa448c16a8a2312de0a5c5bd853f16fd309e60e887917a62ce45ce8bc317ee0b546d08a2312de2fb414b853f17fd308e2d692ba983b21e45aa4c1790222d1a608c5ad20552ade66b8969156e373255cc6b117b12ade3b18e170fd525a66958cd7255123165958bb515da425446289688d1b1a3400c4a71901e2e7a513c80d144d292635882d51072047202fcbcd169e2fc45fc82d500bd289e0778a2694872ddc4c1c879178916b6077865d06ea0f0c739852f2336197c2038173089e0b3c2d68bd3178a21d45e645ad81de19740ef8cb31ce614bc1e1919b07c6101c20083750cbe05cc22782cf0b5a15bc4c18be117b641cc5958b470f620b54513885b13ce279447582970d522f6465d8bd4930703bc32e8e730a5e0f0c8cd84071306289e4078f00930732cc4c185dd01fe03bc316865d03be39cc29783c323360f8c203840106ea197c0b9844f059e16b451389e714862ce4407897a948715bc41a8a7110b621d43548fb7169e0b5408e4a2792ca4214923498381de1974739852f0786466c20383750cbe05cc22782cf13062bd443a8afa930732cc2b780ef0c5a1974739852f0786466c1f1840708020dd432f8173089e0b3c2d68e71101e47e4780898313ce289c5218973190629245118a7118de2ac46024a71906a216c8b68cbb072d29265ce8875172d290e2d98a2b243621d45ce4a27987e2f0a4c1c56f03be03bc4b889f1144e260c51fcb2314062c9a4c1c56f1ce60b5447588351072260c6374a278d521ac49aa8cbb1f2e28ac5ca45ad8b5a2f5a505c65301dd27ee1cd901502da01a2012c0ef174e2f24012862d0132479a269c2d509a5278e5fb8b8716aa2c6c71c8b6e93c32c1c5d28ba70d521c0c36549dd84be0e7a4ebc6b31ebd2756208840f0019124e2498c2700f526fe36e86db03e6123c03445e98bd249ea4dec28d03ed26ee5f68bd50cda2f1a4dcd11b055601fe202801880fb2d3c19d8af480f701ec03f807d003126ce28e875891270a4c44948bd817e17840ec832b05aa33d466a88bc91ff1ccc2fe8811009a23fc11e499b8ec61ddc7398c0a93071aa435d8bd30c5e15bc2bf8b9d052617646c593230ec639cc3ff497b8b7e2f0c67088c51bb125e641b883d1786010c5d9493d9e0602a442985bd1c16206c8f88f0102ae363c97084dd0c920c1c49e8a5f154e2df45bc86a91b4524f642990a125b1105e5748b0917162e7c0048bb686ff105c1bf48e38bae380a1acc35906d6055a431cb5d05ba2d0a411c72721fd1f9e17b88508f8b454498e4721903642ca007ce27190a003a36bd15126611a460188033196a295a323c37319e5172e2ba8d62870719e41c1453f8f1614b642486db0a562782218cb9715ea39c458a441d883a0062213cb77205e2c2a1a5c92511d61aa46d94157976e2dec6b58b6281f7020c0ab80fa864b021421342f588ea2b92141c3c9073e07f403180670506197c0494299a68a2fda134c59d0b3e14b433041df8792213413481df04f3194407742698792212c426852f017a004c1178c6300d23a740559148845f018c6d741df8792212c426852f017a3e341418e4100d2218c0bb81c91a0d06fe1e483711d9e0be417d80ef019e031c0df827f00d2212c297884c837f0f248b490f2817b0f24425884d197634143d0816d086e07ac0fe403d86d62dc45718b730bc20dbc581804106b22cf41938c1d16ea25cc4bb80e7120a238c08380b1007a0f244de81cd017a2e046a18690817b2dc43908f45044900f660e897712562b8c59e8b7501ce2d5c16e8f45062d00b65ac8b8b15ca2e242e58b3e80571c649154019801a2772008c2ef05d6057c13c81be801b00f436b800d14e246b2007c3390412228a006c02b1fb200f436b870d04d2010c55c800d103e272400c8575147d00360158fd9007a1b5c6e78011001e02f4006834b0059006601e86d70022003c006802b1fb21c341348dcf017a10c46bc8019139e207c43f802d864a266a00cc011001e003401e86d7003226cc3548043157210c46bc882f12ea34ac429802b1fb224f401689051906077c89e8fdb1a2e289c354870d0672))) (q (ReplayFast.packedGroup 6 0x2a479d8811101a286c01287d905660ab41fe844b02164984707835924dd09960548f010a5a3cec3168307036a498470791f911d623cc11889e711ea216c4f883f726a5049607d879d1c82317440780a90a5a1e144068f011e76204469f817702e605b4872862d0f361d8c09282a923f215a4042803d004a0c1c11892611c1e29e413288eb0896042c4f3821c804b203c0548f3b1022203450d8025089e0c9484992611c1e0dec9374025901e18b49b580a9101a3c0479d8811139a00941bb832521264984707837b8b7a0d6678c821c804b20344e68327101e204420b837b0bde112c1f18a79073e090414c9005004a2bc214cc8330f6e216c8b88c66807b47e40ef8cd505f605f44448359007a0a646c5802c855303ec3ce8e4118ba203c054852d0f0a20347808f3b102234fc0bb816d21ca18b43b18565036a0a941178cd505f6005c0258825096e137a152c80f01522034780881103c20e6c1cf83fd07c6090400c8405054a320459c42a589b63cec408880d043a279c4f2899311d626a46628239054a0b546ea8afe854b2cc4749874e84732cbc16a9004843b20344078f0110b608743db9346843b2dfc43c8bd883c33cec9308e0f11d623cc467880b13ce339447a89151256078497585bd1b4e278c242885b10f2482a0f0d26123e24dcc6a68a0d25ba32140dbc3f7251906d631683071ce216b493091f102fa383c47588f313ce339447a93731a9a28341fb928d25b905f61b782fa824b203c054880d1e023cec408817702e605b4872862d08ce05f46bd84cb0aca133c00a8017105208bc4e681b5024a0c1c33f91f1127a34220dac44b25d626e48f8839f1c1e498468993231a2d049679d837b024a037407e819b2126383c2de9261054a23cc46789e711ea245442d92790f6e369a07dc52d1092212c1d18179101a204440780fb000e14ac0348ce922c60a0414582871c1e16f43fe87f50a921eac0db91d50b2a166c780909b043a20a476c875f064e273426792610fb2216c11c808113ce0dec0da8919124a42a452a80dd03c106de29580ef0cbd03ee4078811101a212442581790c5a14b426280670a16324c0a986550cb2149c05487f30552110465581df07e20dbc41485c3046203ec69b81b70106046c3ec88df05f908c65b785ad17da2ec45fb8b551e3a0b748fa40fb90222034655880f268e077c42486551e063c0465585bd0f56216c4f38659015214b407d886320022eda07dc97112ca0dbc0ef8cab1092196432a80a91e02324c42581790c5a16d42d980dd09363c5c07d80b11b9a4b8207dc2a905fa237c0f182310fb201ec09180fa88831fcc3d5880f015220347808811074618b42968c4d1ce6110416784431052170c4138f031489209e58d8bed17622fdc41387030d524bac6104a458b862044707880f148a2cbc5d38bb9200a2f8c5618a7b16222d941958fa107ee1fac7874a4590222acc5968b0f16c62d24195820907ee291477f4ab38b862044707880f0d5223cc467897519ca23d448a89e510b6283c991858d0e26008c23780b11a5e2c9c5848ab316ba2d0c1958f811f8a3f22697c5c3101e400c2da849b01ba0f349758e00879b0f343014c4d82f20fc418383dc898b21244258179074601a42178ce922c60a1c262434b977219e45e442a59c1e24641a58da6843b0a9410e87d9002e387a262c7f50f562044707880d0b7a203c2968ed91a32197c78085f91052168419389cd01623c0c42d89e7123224942628e7109ba0bb456e8b21189a2c9a262ce0f1b4e295463b84c494ab2c745a48a5515fd34668ea80ee8a5b1e54392852c9a2f2d6c5cf8b411fe61f5a689cae715e62bc435893229a132ce456e8b2116522c7c5938b1d0cf23192152c2b1054a1fd267dc7271cf921064208cfb1de921066808d0916190b1e16388409a13222c43e888716062c6458a83d31a0f212c8a08d3e9a0333ec78249fb8a5e43944fd4cfb961a21c440a8b1a83871ad44ba81c30de90bd617a8ae69887031c621432186422132669c3d31e36334c6314cf5964e3c2433980431671332607383371b5637047a047918f223322679c0cf1fb907e639581f900b60f6c66a4ced833e04424e1c3d31a7e1fb44e182fa99d71e146554ce381ce132419b82091cd5336e4248f4d10951b56425884d1a0a1b5421b4cd9819e0d5c17d441f817a1e2c86e8cbb000e05e420f40cb819601ea0fcc7a103f115562aa8110896312c417c4cd586e24662169c449089e0a9c1694cd386d60e32664c78b197621240bc80690516270480847918f2221240eecc930a560772661ca2b1745281e50388f2996f0d1c1968d0118111f263e487cb003132a63668c7f139e15fc02e881f181203bc5e9862f17c1328638188bb1f564232488cbe112220f5c1ea8ca100b71cac02d4ca1922235c41e18b6f1e3a33a43cf8bd30cd217142b78b9d102221246498bf716aa14ac25292d10dc21ac446f8bfe991b13940ee49119ae22f4c33485a70afe32ec5ff8c8d173a32ec4258bf70f2a2442646cd7117a619a42e2856f0b5a204458d8b5522022fdc60291e9134623d46ec83771b0d32164bd8b38864b020c1924c8197da2fdc5aa8b1b18fb0cac63e437f8e6a0dfa63ec2d51baa346463b4c7990d62c32637c2dd21123bfa61fcbc510d62f4a61dc75b0a9e1d7a61cc80f23e1) (q (ReplayFast.packedGroup 6 0x2e245838ba716824b3c10484a509ae25ca016c0fb21c218b4012873123f20e1468c80a9005a03fc39986fb0a5a1f6c41f810514c628545c88b2317162c145558b71167e2e4c5c782d50656082413886a908ee054448d8915123a31fc4828c83119e33946ea82b922661d14959878082a311dc0ec81d507660bbc55b80b912063282082c0fb21c218b4012873123f21ccc37d852d020a28a453b8abf165a33145878bb716922dec5f19355065612944b7897312ee0e4466b8d3112a6320c49580c1207207549b78a36820b03ec870862d004a1cc48fc83851a3202a439986fb107e11d48e8896112ce25ac68d8c7f12a6247c38989f1254604146d08a3f04e22c22082c0251ad211d468c87330df62cbc5be8b1105aa391c0ea81950ec614042858cda81f7346405480250e621ccc37d852d1c1e03ec082815116b62d745ac821d16c90546054815103962e340abc83d02ad05465d0883d02a1072e05481051c1e0a64354821d03962dd214cc4751c1e2cbc5e48b4b16fa2c446d392ff107a06541d28915116e28044978f3b0ec60e243e3917e843b171c35484a5144624843169129024904165d28b63176e2e445f185c7269e37046d040fb9a3202a401287310e6614b41188f0302a2055c0f085c7043a14b401287331a3202a41188f030e62055c05482311e0605440f085c701f60414638934684632ce45f68b6f170e2c6c5fb8f1d084508765878b6316922dec9aa8be31b8238e20f0cbb716ba2c9c5ba8b0908462ee20abcb9116462d645828b7108462e4a0a8cba516b62c1c5d38b2508462dca016c0250e661cc4296880d0eea00b48ad85bd1b1e05440ab89e7124a192c2e682c482af456c7818d8510b608743d588ad2251054614c82a91b1e26340828aeb18ca2dda016c0a9046200b487081e10c5a0b440a88b8915ce2c1c5d387151649054614f8879118900b6118802d20262222016c151005a2dc20a8c15705a2383c118815115ba2b9c5708adb15c62bc43248a8482a3383c0ab8dab12de34c46d386a90922371c0a88b0085a32c7457f8b4115be002459f426384c62d12154c98d020a0b445c38b0305522dd2168c10505a22e745e18afb16360ca45fb42d1820a383c6c785751c364b62154c57519924b6457142999b1e15d45214263978e2e345858b2915d622f45d0423998fe3272118c417164d07865ea8b2d174a2edc5a48aef067e3e52041c08301021f620dac80f0c0505f658082d715f903ee9858b2a804b05f407d8d3f004a21344b183d722f643843c287630a5a2034408880f24c216f40da91d50b3e17e42d185fd14361dd42338473043906d64088e0f1e7620342de9261101e03bc05488eb1016279c495821d13c505f607d8d3f004a21344b183d722f643843ce87850a5a2044707880d101e49842de8f3b02fa03bc05488eb13ce06d410e85ac836b03ec3c2802521c22034930917b1022383c296879d109a258c0be8f3b101e03bc05488f311ea23ac4f38d3f07ae16f40da867f0b863c0410e92cf0242289c11841b581f61e1401290e1101a49848bd88111c1e14b43ce884d12c605f479d880f01de02a4405892b11d6279c69f83d70b7a0874688417d8b3e17e42d188250bfa01348578017078d02be057807a820b13745aa403d963e2d745b18b6516c22d7c5ac866918e10096406802501f634fc0bb879d1c8231743c290e5101e00f41678811060e16f40928f01015218b4296817d1e76383c0da88eb23f2279c10e8230807b14b407d87850f3a31744078f011c8202a401287ef0fd234fc0bb817302da4394316879b0ec6204408282fb21ce0dac41282d1010a387401e41059e763c04054862d020a098c4148239064e04940f08975119623cc8fc936b14363dfc481892312de31fc672869120de1b2c74d9381259d098e1318f3b1e0202a41548b3917a62ffc41c829885533cec05484db12ea267414c8b2d16622bf45978b1d0e06389a14cc97512de170c14c8bd5174a4d5408e8e3a8533232c63f829920ca278214cc8f319ca232c63f85c3212a4c8c23a82991baa0d7a14ccadb0bfe2c12131cbc3164e2e7c5848bb717722d0c7038bba84733cec3478f01015218b4849868707fa0e7c21e840504c620a400c8013002e170c07e8509079a155c2ff849b0552136c4908358820b383c66283850d0e0ff41cd839f07c610f4202824104c620a4009823901fa0f342ff82a9053228c45638b4d16622f645dd8af3020a2ea21bdcfbb16590d665938b9f176a2ba47c9811c86932c945078ba7174a31f4583432596960d245a342af9e763c7c7bf932308ea30d2156cc7d16150aa659c8b1b17da2fdc9878ce0845f327c26d8a1b1e7625d447989e519ca0abc1178c151376216a117c8cb18fe1b2c1179064854b2d945ac8d8b16b509965b782d7167108be1328b3115fa2ca41178b2284cb09945898adb0d560472132c1d919be2bac5798ae5045f1aac38d9070824b46245b3883d1795042e2cb8bb0804b03ec69f81770f3a390462e852d21ca18b43cd8763101a20444078f0101520494012822f19aa0bec0be803d002e012c412849712a9009609287fb0f5603ec3ce8e4118ba203c054852d0f0a203478088111a7e05dc0b9816d21ca18b43cd876304ca009415281e1010a154c1cd839f064a098c2278017104a125c26c4025901e) (ReplayFast.packedGroup 6 0x1cc4399852d174a2e245838b4115ce2d6c35482dd092229c2014c009004a1cc439986fb020a00a48ad8b89160e2e9c5a08ae7164a4194127834300820b54656880f1cc900a60e58d1902a22cbc5a5880f00520d2c10ec80d17ed054670781050012072c68c80250e621ccc37d86a902a22e245d08b0715ce2c945ad9065049e0d0c020883d1929054608286a91c1e072c68c80250e621ccc407815115fe2d1459d821d163905460128731101e04143548e0f03963464399815116162c145848adb160212942ea80e7107a281a0a8c0250e62203c08286a91c1e072c68c820902a22e345c58b5916462b94073883d0656422418b4151901e04143548e0f02a22b742488b2682a30094398880f020a1aa470781cb1a321ccc37d81d9065605445758ae1043b20f42118d031b8d05461048041092208945ae89791156202a082c0250e621ccc2968b2d161e2e445f18b4915de203c38a8bb680130a644068025102205442bf81cb1a321cc4399852d020a002440783771e0247e410e8e731096212470783a30c5a209c1928f0300522cbc5308b228013041414c881102a215fc0e580250e621ccc2968c3900120b441108e0f05aa02647398b230c5a3cc2110c52d004a1ccc39881cb0532002408286a9101a15fc64f88111a32098c41a815112ea08844ce862d0c5e3c6c15e8b8e820b0a64408880d1a3214b44dd8104844314b4012873103960a6440687330afe327c4088d1904c620d461c88f3264633942bb82210cda041214cc02505320542004cbe300122e4a110c57f08ea0bd45c69085164508763cd87ed19d2078668e844e82a320340a8417d87ca31ba0a8c0250e6205447fe8b7082a334640a88b771a32260c5e9415182a205f40ef81cb1a32009439886fb101e20441108f0103c22f0c5aa8bf716de0b7410e41e18afe47e443c81e084432cf45be8b8716ea2d5c16e86a91e0619e497a41e197ae2ed435484a514460e0c31690dd17b105f62968e3080132cbc588800915e10546407857f0396346401287310e661bec296817d02a22ce45f68b8716362fdc945829303b20cf43548ca882fb2f1c5d98b0b17922ca423a81d91fb6263c5e28f011a3644520a8c0250396346439887330a5a05f48708f010c5a38bc2bf91f908ea162c4b089671a3631fc090815103c22ee46f58b2683c3288c924417d906a00940e58d190e661bec29681e10cf238c49a385c71b4225cc641895312de34ac25284750d52087469c84bf193a08840be40fb978e2c2c5a28bc917a62ddc59482d504120cc407d90b685330dac1e989c31095072e68c81cb101e02a2138cbc90ade2e9a117c06700c6197c97b41cb9022456c68c80250e621ccc02786fb0a5a340c0e585fd101e07540308575005a2f1c5c68b0b16522d145e485ab065637b20e5c0250e6214b437d873322b6340c68c81cb101e07565ba8bb717162d0c5848bb916ba38e407d9179164d072e40488050aea2e345858aeb168a12445e4403d978615d45e94029805a340c01682d5101a00940ea81cb020a346439887330df614b401e80290c5a3c6c0ca896f04e24b3a014c52d004a1cc468c810505aa203401681d5007a47e40e587330df60a64152802919023c7478d822e807b47e4154803d173a2f0c10e8bf6807b3c0c1fb803c8553283c5d8429985aa0a647268b06853347e416a827119ae1af48e88f03052509c68fc82d512a225bc951812102a21c4c1958c7720460c4c18a8a2d17262fdc1ef849d0b66081410080e9070d00a629680250df61ccc3988d19020a0b54406802d03aa47e4316829903960a9478e82711d6e336c1d18527104e0d241fb802906562c145848e21162100a675b83a305aa00943988733009e408c18a80291f4203740588e1906ee048c14fc443035e1f243fc42998ec61e14152812504e349bc1fb822f855e0d220eacd19004a1cc4399852d013239cc423862d0ec61e143f683e31d720c9c1bb822e8397041401680250e621ccc49189291a56335c47a81cb013239cc8fc92cf0c5a1d8c0a8858b1baa11d45c941cb820a00944918d2b1ad224a447a892712a634c466b880d05aa00b468c87310e661bec29681951e363adc8fc92cf024218b41d192a326a605447e2871325663c342c588271e460cac22c8fc8832b3cec092897482a32c145848da116210416016852d165a33145a48105101a2fb2082c52d004a2f8c3998b0f06560824082831307c60fdc0b08b62820b14b40128be317aa34645e38731172224a447a8a2b1f1500b6407802c81f7249c6418905124634ac35482091b2a07648f184bb1fb500b668c80250e621ccc296802d22b6383c07d8b9117162d645c68b93058a15d441e86a9211103ee016915b1a320094399852d01f62d8c5db8bc717c64d3c49488f514562f5207dc02d22b6009439980fb16ba2c9c5ba8b43161229645dc40fb805a456c70780251a321ccc29680fb165e2d945e48b7d1b4e4bfc2ba883d074a24544978935119e0e2479d824122521e143af862d235d03ee016915b004a346439980fb167a2c7457f8b3b168a15d441e842281f714b401287331a3200b48ad80fb094a1aa46ca8b0b16022bf42ba883d18e2173458640fb933a34c407d85751652109c5af40fb934a24ac4d188f5222a1212016c0251a321cc439986fb0a5a02a40168b9f174a)))) (q (q (ReplayFast.packedGroup 6 0x11dc28a850d19d22f9c65d82250c2225f449f89870d4e06a4476894918aa12b416f86b511d5090e0818c010b9e0df40218bcd0cd206742fd8bab0c5e38f41b290c7022603a42d3920507be47240f491ed097210ac07f8acb150628d412782430abe1a9c4c4898b1a3e207c13c8b33018600e44688b1512921c3425642798606017e37d805f1825090e4ae895f1292090c461424f835223c447688ef1292090e62a88d31286225c25682df0d6a083c12180c308f6076c92a88c913a5044e2d38fb30226010c60241ed807240b458a41e98206300419c832f162a00e459941c381a6241c1b49187228639020dfc339139e271c0448c831892346c8a28d9501d620144038fa90a820a84463419d8206169c3008b97020630042e78bf124361c2c8f6837d1e52010c5fc8bcd0d6215d433491c9004a25bc47a89d100862f3414b881f060a060e40a8b4e820703fc0ce8103037e170c2fb8bbd049e2e5c0778bcd17b619a45d58bf10c5e288c5f384a5143e23d42b781830e5a20344ff881122722ccc02fcd7f00bd060e5cb80ef179a19a45d58bf10c5e288c5f3818303da063a0c1cb1517e23dec2158bab172e03bc5e6862f094a287c4b78cd71c7a11c42348971131225cc641893f0cd20e442b78acb150628d482986110386057404f8c55113223b44ac827903d213bc0c181810e8620341ca427980e2156c0d486a6849f2f6c91c833c83db08a41aa879083d324fc2b790530c22070c04f889915a2256446386f70f7613ba0dfd00d101a30144418103175603bc5e6856f17e207a4414832706f20dc41bb8b15170208240df41e9820603bc5e6880d180a20d44418bab0ade06745cb8bf10df6203c5de85c7224619e481a896f19ae24fc8538f1b17b618b471e856b0c22119c396841f1919040e19e81032485056606886530b3d040e441880d180a0ddc0ac8811169e040c59982d50bfa06745cb8bf1101e3ca473b8829177a08a45fc8397179a1bec2ba920082b317f40ce8b9717e207b47bd8279180648d45e68159101a203c7948c05177a2fe425285750d620e0c2e68bda82b317f413c8c03102207b40ce804f098e07a40ac80d110521cf468282630dc2093c42541e983da040c599881103d2248c698833e83d32e045a78b1506562fc410482d5216e07a219fc2791806040c5998811169e07b458a832b05aa17f42d080b105da0bbc9b881d916d2098c5f34279901a48520acd14f02b107b64088b4f02062ccc2fe819d172e2fc42ce8a6503da2f9c407880d22722ef42528c05246a2f6c90e8bcd0b9a15d441a875283db1cb431391a30db5063e601882f0f2604b60218bcc820717f406985a1033a2044030810301a60dc42fe8cc11d9e09e40f6807b090630cc03441038bfa004c00a84c7188643ec0f8852b092501860698371009e04b40c7880f00c2123c767810305f9063e61183710bfa37f40c784c7238603f20ced00d033a0cfc5e680ef0f1a2f9c1ac8b3317e217fc25c80ff069210c41afc2d50d520cac3818f628693067419f8bcd01de0d6459982d500861e345f38c0509722fc407f8923133a10c4104832b0e060d221acc3770f8a034c1e782fa86970824195870320750cfe5f8819d06ee361c5f386a9067e17fc41486fb10222d3c07f84b908620cac10482d5101a203c6028bbd106a15d44ba8923133a0d26189885722650cfe0ce83771666361c4418cd323010ade309861102ba1154627419da3e606720fcd1cb01dd06760ce880f177906766018b8109722fc407f85a7033a2ccc19f920501de2f347388431102237fc5a78209067a06fe59982d5106a42dc4918975052e1aa45fc879117cd06762d38bf103f22f9c35481bf16d20dc42ff8e7110220adc4068923033a03bc78e9362867f20443c68be705ce2e0425c8bf101fe2d3c7388431255e1c0c1948bf91bbe0cf64068c0486530ca41e58c691c822122194c84d0cb6318a192c6ab062b0b540ec8f9e85eb101c22442d181a6427a162cbd71f5e2f8215cc73306ea28ec16785f911fe02143ee42af86de17f406990fb24a20e7417e42a995da0cb45a342a5968e236c5a14299889e111c0c88f90846308c4077427986de3092118c231122d093e0ba828b05ee0f72114c229008620ac930823184f203bc6c0884d0bfa458c6928d4e845308a4110cedd04422ff2114c231024a093c114829884630494127822910722ddc004823085330024911822484c7457c72087a121c5093e26d8bff10722f4a118c755111a08965e6883917f1088641c8bd0843b1f443e9801883ab289c5d841cb95e64a9c57841578012429a0a8c41f0f2104165aa8bb117a62bec0858bff167218bc52440fba10a15bc826402d89d24572004c811001100a616b88f2804b12946aa8da08013072c68c80250e621ccc027852d00520874004915b101e01840168b8d02ae2d62016c21d00120094399852d0e62013c014880f00c200b48ad81cb1a321bec0ea880d046219e407d4009820a002468c80250e621ccc2968ba517122e845838b410d520544538421d820a002468c80250e621ccc296880f1a062e945c48ba1160e2d045cf86a902a312946ca89a311ea330a082c009174e340c407821d001200945d380291a321cc4399804f0a5a01841a5802c80530414014800922f22e9a082c02922f200a40ef8009004a) (q (ReplayFast.packedGroup 6 0x44431143e1895614dc29e861084a31abc0eac2e3119d05863c58cbb0a7e3fa442489c10e5e35f200bc0170a9d055e145817500d103963e5875b04a243c205dca99010a426a02ec8c517450096012805d0e5602ec01e853f227202ee012805d01762ce42cb800917c22044975880f0f1a2d5457d8bc324222ec40778cfb01ce2f4c8c98a1708be25bc0588430817700240128be101ca2e1c05d881125d6203c2fc8b5515f62f0c5d8824318223e52072c00907c101762cb802500ba17e40728b39017600f40ab8f291815055e01280e5167201742fc921501771cc41b1405d97da2fdc3548b1b0e06039459c81d9004a2f8456b8a41151e2ec40778bd303aa042c2cb8157181644e49758afb068613742ee908505b60b6402e896712d611dc2378c7f123e226455a80bb1175055e2cb80ef02162ec458d8bed01ca2ce40048dbb180a20440ab8f1d0766002460280e516722fb4408816113360f8c640415797ee1aa438181d916aa154c16a82090b0a0c544808223133a1f7c65740e581ca3cac0ab80e5901e00942f092eb01c917861b58bed17ee1aa458d8703004a2bec4088b55066e08242f085f911820396602803d19a603922f0cbc301ce2f842e8836b17ee2ec42df80ef03aa3a8c7808a9d1d8212ce66b89750fae316c1de83b2892302c4233935a804b2c6c0128afb101e2e745fb88110e1e1242012cb1b10222d54012806116720cac259855d807a16c485344b3801226dc7954025901e20445aa8be1173a2f0c2e68b1b176216fc2ae8009048612cc3928bf701de1c3c10484a51e0200942ab86b108ce3fec5ff44b38012302c5e18b9d09662f822aecbb117c22e745e18c05214e44e4488823117da07542ae8bf68967224c4b08d1b17ee03bc25945bd81a6086a2cbc597214d16c679491388ad70d7c4ce45538ad62d52248cb55178617542a98805101212422a9cbc316aa039c25282091c8a3a8c4bb88071256154a0cbc197002516ae1959055258e31da2a7c75b0ebe153c281459780123caa2cac0ef0ffd15ae16a88ce81cb483c605403da2722f845ff8c05057e08c45fb86b101ca2c6c2d6880f173a2f0c01e8f010e0e15aa072cbf70462203c01e80e48ad712942e68db481cb087c408856a81c303940708c308ad72d545ff8c0504522c6c3c38d9b03be0eca2a8c5e10aa1157e4a1847a8ab7126c2dd4557a0064a5c4b74553978623f45aa4551817e36922a0c9611a36069a15fc397057d14b61828bcd17b62ef45998b4f1d5e1322192cbc5161a2f645ea8b47165615d43b283248a2b3904872828905310afe40682bf1809142637f8bf68a031c3414b8d9c89bf0d3c2f58041197d086e17e81f31a1a0bea000c0c50002086a26ec64319bd136e25285d51ded133e26d83d99c820f6426744db89b6341406a83db0b461b6417f44db89ba136c3f386e089bb168c26dc48f085e2142267ce4103e6133c17f44d9890e1b82267ce4103e6196c682859b0dc10d6626783591669135e4438b32899f2c8485c8009166e221459544cb8d5211d46738028898f08242d886f8898b20444068b5510d62d1a25dc5750cf603942da42d186da0b4224ec811183a1ccc0304499819204a2239c68b0d19110e41f84730885125e2ba85d31855124e15c80ee89071fd42a487d8812f02fc04b4473901a20fc2a8886b088106ee16f81ba88ab149c2b4444188822f52221ce610dde21f4220c76d17b11026204840b003110f640a927e8863335c07944279c122dfa211c2dd0672044a1d9c80d16de2d8443a886b0765105e317855c87670ecc5b6440596b228ac5ae43ff900e1bac18b43cd83a60f1c8334125879a049206dcb6d01b6010c546407188f639d42af40038ade20bc3098611000604f403884ee87d710341ad8446879f0ffc2c543cd808649821e5c2db01720bba1e3c801100a20242c243b380122da21cec2dd1132225446391df1059025e04b858c841b494c10642b7803e0ada0d0c5c903410e562e987b481e715fc07942a18b4e0a8201dcc0d0075002e2f1800a87071ac41c141b7906606da1c8c00907d5003e386800e870f1ac44e2437d8b8a19c21bcc6fd1e8d055637e871c819b206c1be407b819a01ea0a2c14500f5052e0a5807a8193032403d40c7818e01ea055c0ab00f5026e04d807a802b00540aa40138026055207ec01301f90dbe5ec888b16fd0d66590888b16550d263c5878303d247b20d6c83d03590cfe33d80eb1f990cf65e88bdf0cd22f02182c10315e907a640681e88543283496a85b51b42039c5724279a3ce2e9a127cc0b16da2d4c5e08b1919922be2121ca2f17c108963218dac83db010c0f4c78b0f0644e20cec46720b9051e0a3807a81b7036c7618b6c830714bc224844702e60a24034412d8b4e19a4096921c82271c6483a405f820630041be8183020630041be8043179a173c02f811319622fc202fc19d03d20c0c2fd810318020df402191ed0b4e48142e788f513a2017a089c19d03d20c0c2fd810318020df402191ed0b4e48142e7811319ae33944e4805f903e07b402f8b3283db040c0f68c00835342644834113820647b4600837d008606742fd8bab0226056c85d84991665044e0818c010b9e0df40218bcd0cd206742fd8bab0c5e38f41b2811301d2169c90283df239247b425c842b01fe2a0c51a82430a16) (ReplayFast.packedGroup 6 0x6d42fb8bc30212244460581051c0a2ce2084c1b50bee2f0c5ce8bb117da042400480ef04863c045118bf682132f0c5ce8bb117c2301489c823117a6105c5fb4105907e0b9c396881106c62d5416a8be1242a3cac08482cf06ea07a43cb82c117ee203c4158bff0d6209c45ce85f91ce203bc082427197862fdc1ba82cf0b8612e4252827105720acc47f4271978603bc2df8f011241042641f872d242a09c479540018002042490941cf865e2d1a085c10b150d06f63548bb6823f2a1c51c8c30821721fc52f4001808604244988d3110620eac41f82d700023a84859810b17ba2f5408f82b5037a2f643e387590eb609041c483e309fa48a20decd3107560b5c084810b17ba06f45868345194e073c7aa883f144a29cc02181a7095a33fc418844d108a1dcc13c89750aea204c344444d944a29cc256893105ae18f431f88bb09ba25fc5eb42b5821606f45868d3102122f741a28ca71eaa00045ea8a2514e6010c0d3883f1d4212b44988cff10620eac16b87630f061e944228edb02b618f445d84dd12fe11aa0dec10902162f740008bd5144a29cc02181a7107e42cc75084ad126234c467f883107560b5c39482cf056a0f8c208840d081e41546ab87e520d204e409d832f0a66152465387630f0606f44228edb157a0e7215ac83f021242cc75082cf0002042c5ea87291a622f7408f8043034e12b44d4893119fe20c41d582d705ce0ad417680b1089a1d8c3c18797108a3b6c160862d06462af41b9835b15da1f9482f84f910ca1fec7598569091a168a27cca2514e61eac3e687cf17ae41a41c38c6702f609241ce444d859e1ca487b854909f21f3c8348ba30522321a15ac2cf0e520c9c1a3844d15da06c4647411f875620fc1738385039a25b41a2832f068e34043f28aed059e07bc20683eb056a191a085c1090086069c41f90b31d42000467f883107560b9c43e863317d221143b1810b023e2fec3e3875b149a144639490f6823f042402181a710fa0b5c08f410b8212010c0d3887d05ae042c5fd811f97e6047c6fc410b99fe0eac41881090086069c31988450ec6000443e8be9107e42cc750810b0f8e48a43ac84fd8a9a426c37044f98e520b3c37185490ffa123c246856884f324c455e874904f1137630689af037a40a2000c043021200040d3cbcf10fa2f12000c1a70d7624fc67f88310756000443e8633108a1d8c22187c70eb213948a390b51bf1042e49887c70eb2010c08483e326fe415427e84f30482153a000c83f021234c469583ab17ba137400081db12da207464d846a800333fc1d5883109ba211431e863f144a29cc02184ad13520b5c45d80011db61aac4ba860b135e09243a84001944a33fc1d5883109ba211431e863f095a22ec46a88bf121a36dc31c810917ba29cc41f89311a620b5c3a188150fca0cbc65382ed03a600044d7905f0215137641f81092166069c6988bdd26c22c341678a2514e61aec256893110620eac16b876308861dfc3be87c7102a43dc3fc87e50e6a3f8c1978bd70eba329c4eb824103a609e6797838e834f3a84084c80d0211047e2ba897e821742ac4ba41098216042441f8279004a0d8c39991388217047c0d3810919fe20c41d5810b101a2fb40128bd3176218e44228777180a1ccc154c4f91051042e08f81a70212335c40685c317a62ec4085863917c236b42c58afb0bfe0a4a08fc1a70212010c5f6811f1a562fdc07786a904f216746ac836284f30424698883f227217f457d8be1055200920d3c1091a6220fc0d382790086009407785fd17c22bec93382a9996e329c44281cd09ba2e1a13cc1a7021220c41d5880d19fe20fc012872d0d2e211490a8f2b0ec609c61678674849b021404088b8834f042440680250e5a0d8a084c24d10da34c41d5827110d62de40848bd5027e25b40d38b0d0e66204460e82a8834f0cac60b413f839a076426e8b0c821309c4436886b16f22894539824d126234c41d5872510221e3460e880f168e2e3c5768bb5155a0fdc073832d0baa41543678ca71a16417c0de8929039a348c47a84dd034e418458688990082239c09f810884e3214c90a424d81de214c61f824d1d1a214c43592150ade18e45ea8cff075620c442287631a62335c39286db0dba119c0e6858b12da170c1938828849b33fc41883ab107e14445168ba714f62f2413c8271108a1db43be877f095a24c4698883107560b5c79190670d5a1afc797824d1f8e1b12288c85310620b5c3548975187e15bc74744ad895a117456744dd94761ccc1ba82cf0bfa17e444844ad90fa2aea22ecabb10d611664068ad688af115c7cc42af88b21844801850d08ba14dc23d89410959053645788b111ca225c2888519030a164208fc04309ba03bc0218009004a047c2fc8a3b1e55047e021814d17da2fdc3548811004a454416580090e662d545ce880f0e02178c08f8b39055e307479542af97862bec026832d01ce08f40ff8a9513b5047e39982af009a047a2f1c4f90049137656680ee829b010c2f1814d09ba302a2f1c0430432178c01241ed8086489a0a6c14d008617ac2f780ef007a45440f681ef1aed17be02191b28bd7010c41f802523f5053602192130086009407791510ca605322f1c72d0431178640d92268a7b009458d834518111376021865118ba1e840778c09008635b484544319fde))) (q (q (ReplayFast.packedGroup 6 0x12b43e6829118d5049e01886ff14ee1c2c531870522022a0a04bcfcf03de3902019c031012e2a1c382870b0dfe2a0c5318a7710ce44045454031822a29bc2ba8033006200d40938a8702822a2c0a585bb12de25cc49f8c831a721bd437b8a770d621eac53f81e9105e29cc3ac8633235d052e3348a728283049c543811514de15d4018803500122a0c0a58a7f028237da0a5c127150e04545378575005e00cc01880350a7e29dc69c8141934623d42dd880d0cf22a3a093c11514de15d401785a70282299c2e487130ec225bc35886a919ae29fc53b81270a7e2a2a093c5c910f618e45418127114d0506539887d110e222c5458a831a06297a093c4671ff5045e4388a72822b04545438043151e045c545886f10e62a0c6b98a5e822f0454543804310ce2a3a08ac043151e025e5398875150600244358a8a805f00cc01880350df6025c543811714ee34e44d188f5005e2a0c3988a63022a29bc0218a8f14e6173433985b8822b025c543802f15061cc4531803500661bec08b8a771a72268c47a8a2b14e500be539803500661bec08b8a771a72268c47a8cbd005e294c3548097150e00c408a81270ec216ec2e88669149629bc1b881f8824f15d4537804310ea2a3a08bc097150e1bec01980350e4a1cac5418a6314e6173408a894f1946346c37a8805206d00be04b8a870df600cc01a8a771a72268c4d28cbd1156045c541802f0e6e29cc08aca630b9a3cb2017ca77005e045208bca77005e1ccc08aca4f06963f4204bc117022a294c40d821914de15d437d8033005e00c401a90371d46025c4b986a9068a254c6418a77149e1bdc394872f1506298c3f084c0822b045408bc5cf14e5045640d821914de15d437d8033006200d475186b10d5229fc53b841f151621f45394097903e37a481b408f951a20f45e8408b99ea2caa036c25f04ae052c0a084f700d101563c2800919562cd4045805500da212a045c785195600245f48849197614fc674872903b9015600487851732212c00483c316d61f6c6b98055107a3ca45d6856f0f0a32ac59a82d708ea2fcc3548bdd21ea1764991406d99d21e14004856722022fa45f9806d162e1cd4869406d8012023c60483c316d61f6c6b98055107a3ca45d6856f05ae01b40ec8703011602464678d4a811f33a43c287c7011b324c3ac408b83b201b425c80091e522eb43ed8ce91ae601542b783c316d60b5c28583a30e8620dc0458bbf119e2454175811719d2159c00483c316d60b5c1d18f29175a1e1480782f115ee02c42fa829f024d022e028800916d620dc38181d905ae2eb451c87db107e169c2b68f83022a233c791893300aa263c48a896f133a19e404586cb1f8e403c178820724d61e042c380b904da3e141c481870621022e02882090cf220d42b7870305aa0cac0ec831511e625d44678ce511ea23dc4818923122a291c1a5822311460bac177804504e6057c2c4814c80df1cd487b406d8012360a035cfc501d2150202acbcd00122f3a029d1f906462f0419e8baf09c2155a023c6690ba23a1200ec051003a22cc023405180a2025c567405180de01b4035805500a2014c13885e701220ad4112805300aa01ac036806f00a209c42f3808d011e2a5c167822715ae14e40218abb10fa12f45698aaf045e0ca4045856f0c5e2a6c55588a90e6a2a4c895910e86c70f0c75b427184e20ad2158c2b1021909c655d808f152e1ca4445887d154e2b4c1b182cf0f2a054c674884a811b023c54b808d155613e426e8aaf01162afc1388acb1576222c43e8aa715a60d8c167879502a63b6226ec4dd056913e60468aab011e2a5c037806d00d601540288053056a1ca42f3808b155e137655d84bd911621f45538d0315a5022e2ef808a856b09c4565408d9576089c29c82b5011e2a5c445888710fa2a9c5658ad30652340c256808d153512b61678373121111761e1809908b327ec425444d828a01a220bcc9322c502360468a9286c7221c43e8acb18e62b4a048c6ff1585022e15a808b012211d438b8cc7103d0ad61128abb056a221c56542b595760ad454d832f153e21c440a8ad6856b2aec0478a97056a0ca61e98d1d19dd0ad643e8ad285530b2410b92b684f30f4c917408f812e2b3c047822790e22aea047c097159e023c112c225154d023e13c8acb095a2b4c04b8acf011e0c9c1a2834f15362a4c48383d3232e212a047c4ad15a609e45658ad71a062abc55d8097159e176c035806d00a601bc02880551ece1c34047808b103e273c48282270412205454f4279812e09c4567409784f21162046c08b011a2abc2b7862f0bba025a13ccabb08ba2b4c0048875159509c64438aba84871c6440f422591162aea0dac50917d904265f085db176100f61b38d5c804b0094084855c804b2ec44078bc3004a00f40778f01055204246028be1004a1cb439b8bed173a365c5fb4109807a009451d8596820b0ca448b403d820a17e42fe804d004a165c1ba803d059e040415c82b111fd00f62cb81050b6200f2082c597004a04242d68595181617fc57d85f30b7e2ec42e18be1020a2fb40da8b39044a25842df8bf70d5220442a941b5804a0dd42d682430b2a2bec2df8bc317622f844088bf701de2d543548bd31e0213243eb896f16de335c4ba83bd18b5041601281090b5a302c08284bd167104265d880250b2e) (ReplayFast.packedGroup 6 0x1e340a38beb166e1c0c1af8fac82672fd45cd870f026501865fa822f14762c641048811183a4bac37d872500c21bc45f5856b166d02ae118880d101e44e42cb811f147603bc1178025102221ac5da8bd7161a12d415e899d134a24ac0558859029e2bb460e92eb0e4a322c24e835f1655053e0738337063102ae15e8c8313d202ac406802510d62f641628bd7046244e407791510b2e0b343278a0b045208bc42d81b707c60ecc849814f077e49da15ec80d004a21ac11891390b2e047c51d8b0d17ae03bc4088495057a1c0c5c7878d17a9047e118880d015644e407791510b2e0b343278821104a17f42fc8ed921ca0a62055c231101a02ac795405180a2047a070c0511e2100be017805101c10e760178051073900b6028802f00590ade0178051056d06fe0178051037d1376017805112d112be0178051095d0226017805101110e56028802f072913160178051211900460288010853b00bc028829c8983014401787ea834300bc02881a0814f014405344bd80a2473a188c0510621128602884a0841b0144106449380a21e02243c02f238d11b6028864c888b0144017932e857700bc15d443180a200bc6f0441f80a200bc8ef43d1805e01447974399805e42aa1b8c051005e368a1a5c02f135d0086017805100410cf6017805115a90c76028802f18d90c3e028869885eb00bc35242f1805e3da215cc051005e3cda15ac02f00a211b2002c02f00090a9e017889a853f00bc44a428f80a200bc7a84273805e01447a94271805e2262134c02f18a9097e0178051185d088e0178051118d067e028802f1185064e028889e80af014402b417580a222ea0b7c0511b6d05ae0178ad882870144568413f805e01446c4411580a23222055c0ef022a16742cf91d9015602cc414836b06ee3fb2055c0ef022a16742cf9195070a476423380ab0462203401288110ec61e8c1348a3b051a39b47f6922125d621ac7ae816f027e2f5208ac0ab0462203c077880d104220942fc913902d6168c08a90190c4a18a476381110326067c7f187d908921fcc0ba828f0fe1045640780ef046202ac41085f9101a44e40b585a30bfa20944088e5502863fb4111825f029e0ef408a8019089e0b3403484f10ac614c212fc80f01de08c405588210bf2203489c816b0b464a947d88fe301061fca111c80f01de17f411880ab104217e4406913902d6168c7f688250446019c98842238ec6203c07785fd046202ac41085f9101a44e40b585a31fda20444128e550286097c50d85c3045e009403485230dae188c6ae8667039a05bc099cbf517822e6c7ba8bfd15f2039c099416f94363cec6458223092905ae80f84311fde188c2a385551d661fcc144929c815708c4077880d10221e3489c85970e4a307413888250156168c8ec848f1caa050c3d28c8f00d20a1476c414382d605240a18ea5089e0a9c21440ab84e22094118880d22721c9440780ef0b2e30742cc86db0c4e1b7c3cb87a50156055c330816f1bde4064676844884e308c440691390e4a03bc2cb8c1d0b3a167c41491d906d63fb20a3cf2b06d62302055c0ef22a2051c055862923b2148c63a40ab901e03bc8a88269104220943328271186e168c42a80ab08623b8c3114271891e1b64874414781de35dc0f582710da647642438147137d09c689786da84bf1ccc51d849306ea0b3c60e88ff009a33f2117c811098a2d4c406802500122d3c43a8b46844f0ae451d8375059e1f2c2fc88fe844b1c943d289be8447354436541ab97e62dac5c18b1703562d42103cbd7061e2fca102c3c9210e0c820a6c88b1f69052e9628b6a81b7010c18e408f811e036a0a0c81b23d9049e6f181f6822f045c093881b1026489a08bc1170086050208bc1271302045a01ac3d305a600d46b24127824e010c0a680cf022f0f4c0a5410b840a0844588401380860da41de8cf9080e06b475281af002a004c063c0c705f5033e09380cf0216045c11141ad877a0bd208bccd7029a010c1038051005e00e40fc916b10360c8c606836908d61c3450c822717a2045c0d68224844f0144017916b0646206c60681a710fa06b405682258de602c41de82fa840f206c6068039040d088e067814d0072206c4e48c0d040f207c235870d03f3061c58c41ef9036207c2d78b1504862f9a0c3c87d161905362fd80d321a2464c24485a0824f049c2f081419ae60332093c81b024e0504913814ba2820c820a0c81b11f1049e1b4881b01a6227208bcbc1010e2eba08ac40307320a8c222410b8fca0f4c5a388871a0e2d3a067c10b06722d1c08b80cf168a010c08a40cf82160ce45a380cf110e2d3a067c60921a2042c19c83690fca349c11780cf035201a208bc10b06720f4c3f2411590e22d52085c039108100d6227828905a500ce3b184e50eb900be53d802f14d6203c543802f14d6045c4098a8e80630d9c667872903e20f44647402f805e00cc4068a8e805f04545378035150e052c0188a870dfe29dc3828a83022a29bc0198a8f0e1a293c0938a8b005e1e0c53f87970aea25bc14b810b14a60b5440a8a56821707c48748367021500be0938a8b00621bfc53b870d149e1c2c5318705150600cc547811514de00bc0a0902514cd052e8e48a728283169c2e487130c7225bc66b88a708ce1b8c0f88a5310fe42540008a5f1496296c87b82cf080e)) (q (ReplayFast.packedGroup 6 0x15c09a829e8197052c46740b397ba2efc903866900862f3a04acac5005901ce30c8615069618d40ba40619e0a2c5c6488b5080b7101c22e4053938e346c4e78c83008f4d642db4003901a016c795880d00b6203c012920d101a018402d87ff101e3c04117802500e60b9c16a80cb00062fd45ef809500a62be40728ec5009a02cc02381ff020244e2029c5c317be17f42ff8323175e3b1443a8557233e014c60184670d62311c5fe409580b6000c0658073101a0184407822f012a2e6c072862115f1039602d8bdf17ea15d411782d5101a01843ff84c912de335c8428baf0f1a3c2c5f5409597be2fd42ba82e70ffe3c0425c85cd094a1d4c5f580e501660dd404a40e586ee025604a9138800701cc406805b045e009400185170206041489c886b14762bb458692eb183a2e3c39284a501c904162fe886b15d903960728bd4820701cc117832d01ce145c00180cb0aea0b5402d880d101e01847808025102244e443581030b6a25bc4bb897f12562f6418b82270969040e406802510d6016c89c8073045e0cb40738517000620442e185d514762e3c08f84b50f1a32d45ea80ad86be248a001c073019608bc406806100b61ffc4078025015a37947a5857505aa3c04012873f10d63a3c0908b8f12de25d44bf86b5000502b6030805b064601cc0658575045e0b9c406880f1e02009405692eb10d60172065c80d00c2016c01280cb178901ce0308073178a016c4068025019721ac5e840738206016c4068073227102b602d888280e701cc398836b0aea016c4068025020a33ec3328e7b015a464c034845f019612047fd8f7510d60b12082c06100b601cc1b588c10bf20c8c2e192eb0fb615d440687ff101e3c04117815117ea2f7c57c8baf020a046c264415180c2016c191836b101a1ffc4078f01045e00944358e8f17ae2bb45ea8a4702371aa4259896e815b018402d836b118217e419185c325d61cc440687ff101e3c0401288111c0a33ec3328e7b232601a422f9321019602c40b4844909020f8c7fd885b03fa279c127896510d602b2039c36b0aea2034030805b0ffe203c7808025102205444358bf5173644544b989711906279c039822d10b62fac1f18ef30e4a0ef41cd882908be112408d8e5480e7203440780611e02016c012815110d62fd45cd911512e6320c1b5822f0f563dd40ac811f0e1e08240398d3b15f21c9462381e9093a20a461491eb0fe5056602d8bf5101e3b1403082271c0a014a0a8c05b101a203c0308f01045e00944088bdf17ae2e3c252815112e625dc641892b02b2215c16287c30f82066c1138e0506463a3c5118bd483372f5c2528a25023e12d46ca88070d6a1acc18d80eb01d209c4111415997ae016c4068025101e20446168e05023e12d47de4151971e2f5c26d8121093a2bb2081c80d136a016e406822f004a002402d82d505ba0ecc0ef92451655016e004880d00c2009402d8229106a2f340a88f29020505460048061101a009402d8835179a3c0c0ef8b29179208a4117810302b202647398151060e1d8c1568bc6820721dc5bb405b901a016c2cb4065854e23a202dc009101a203c03080251022056402d80a9020614b4032852d0aea21d45e24103829e3ca4004928080b700240ac805b057e3ca4406880f004a20440e588f311ea066c0818aa283970184004815900b60afc7948151101a00940cd8009107e2fc4354810483371ec495641519afe1cb40a84159845e203401283e307ee11741d9405b901a203c0308f01045e009478f885b13ce25944b8819b00b6291c5da8bb300d642140ac8b268337066c79d8f29037b3a045d3419b901a203c0308f01029e4b3c7f9872b1afd053e8df86591c8233a43d0884a80b70024182880d101e00940a791bf0c5a016c032c8751769016e2bf8009060a279c4b8880d101e018478080250336336c032806700b621d4090419b80120c141178d050f3e07a43d0817702e605b40cd837506ee072a0cdd0e503d215fc4b88965101a203c0308f011022060c22782d305860c1c396842914f220a40cd85070b8616cc2c5849b08ce119436f81e5015d05661b58cab120e0e34682414f901a009495686a91d5501ae0de8bb88007171c66b8d0f127e19e431c80010d263efc03580c1000a0a9c4ad88e90005051e13782ba826709a40b740738e1e01ca082cbe700122faa077c19f02dd02ce0598b1880e7129410480e70baa0cdc7228ea312ee201c03940e58d520d7c74840b397822e6c57c8715166d02ae4fb913280c303bc0308105101a009489c8597044e047c05585fd06ee30749758159009e4da474180e5016600642ce81af26ca3f548a8411f98f22c62055c80f01de0184082880d2272165c113822f004a204408f886b176a2f5c25a8aed01ce0cdc0998b8f0f1a17e44608bd506d602ac5954133845e0cdc4078bb501ce2f5c0778061020a203489c8597044e1c3c25280410e2a17548a28b2b11ba253c3d7836b020e12fc1128490823f20342cb880f01de01840829139045e2fd45e0921f15f208240738337023e2e6c38784db0e2a25cc59b8c830f5e089469d411f845e03bc030810517ea082440691390f1a17e40a38beb166e02ae1af8aa480c3203c077822f101a009411891390b2e047c51d80ab17ea2f045ef921f1eea2ff458c86b10412018457c85d10266) (ReplayFast.packedGroup 6 0x29f411e85cf01230b5442e8b46808b196c69f4017839e206c0f38a7d047a173c606801705aa4af45a380450cb2340c10b40459036217200bc1cf0fb6021440d81e714fa08f42e78a25150203fc60c84b9181e30342e18017018a2f640488ecb20da00ac8f08bd480571aac015898f1332233c48f8579008902463288bc50aea41cc2d08467091a2f5438c81d90d560242062c1cf1036303406286591c82194413e854e818b073c042881b03ce29f411e85cf1502303c6068c190b863b2c0a0809b10462f5204dc09b20da1f6c51280ff09720324022c1d90e320d1417782eb02be0edc1da80c511a2235c1cc8913116a064c022877d052a34d43654141a0da0d148f08bd503b203241758a6907462d844ee8e5b21de05b430f81968193206c48a922717ae010c3548140802f073c40d81e714fa02141a2823d0b9e2a046068c19016203440648ebf17aa1c640ec82ef1236245463f8c4903c62f6410c8b4710ba1964720865104aa005a0f1c0850e32206c0f38a7d047a173c606922b0d563b2c3288bc50aea41cc46741cf9036079c53e823d0b9e073c16a92bd168e438442e41cf810a206c0f38a7d047a173c60c8c0d1502073c0688ebf17aa076405883450b860bbc48d8c7f03c62f5a10cc30303b2087c5eb84b50d5232942d4831683c73f2c2ce8dbd17a9073e40d823d0b9e303460c85c30b4a12345ea8f151036079c53e823d0b9e303460c85c30b4a12240e782d5257a2d1c0f190b3042f458c06641e39a0621720e7c0851036079c53e8345047a173c6068c190b8616942468bd508ce076438c86cd1332247c4c782eb074603346818ecb244e41b40218141919e15d45e240cd9b0a42ca04bc57520e625d2042c23d0b9e170c40d8c0d161a02142ce8097047a173c2e18c191036303458680851502122403480d10b3d025e11e85cf161a025c7658c1910362a04066881b17ae05041658a51244e0dcc8878d290516275422340cd961a206c4c840979036021404b83d51099025e97391ba810b206c0f3823d0b9e2a046068c19010a0c9c1b98361168e03340338721012e19445ea8bc50aea41cc86691bb1b0a1cd4165879d0516458c3fa837f16c2118c3e381ff1b8a31ba066c81b150202141b98284810b206c5408c19009230342e1824f010a390403484890a4e264427140858512170c60c881b181a2a0412781e714fa08f42e782c9039e2f6c5eb8415010a1cbc10c8bd5178a078c354857520e60f540668b4705aa085c46584a90f66320c69e40cd87aa0b241f580cc842f2f5c3548a2505aa0cbc40588cb1256320c794844718b20f8c64c84bc810b01241d88085042e04320e7c23d0b9e0a2460c881b15021cd46e18bd500920a9c146827f039a12b40ff85c3181a093c0f38a7d17ae1aa437f8d031d96078c154846708fe166c36682310252263c5a381cf01ba3aea154cbd717aa01242828545093612dc69c899d1a56326c62984408513306440d8a81009208f42e78b7905124584153828d051621fc4258eca854f1cd4165823e8513206c142cc0d1c8242ca127c0d102e63a9a0f3c23d0b9e206c5408c0d1832170c0f38b0d00920db401c824f2639079e40d8c0d1502306410f81e7047a173c40d8a811832045c5bc8c0d10fe3b2c8bc91ba84df01241b6824f99e60b4211ec81b181a45bc8bb916a83cf170c87d90770b7a034c767841314ba16840bc81e7091201a2118c3610252427c1549130842f01241b0823100d2151423f823d042e44c424c423d84760a1411e4231891215842714213a3fe2d120f8c7830e521d642a187f28367021404081108307204c426884b0ec608c40c18407081a052c5b58bfb18022fcc3d686b100862f3c41c862d147202cc5df8575119623ac4d6897d03e1060e0c18bfb18022fcc3d686b100862f3c5ee81b3166a0da41a9836715ee2d4458b8709195e268c47a84c91bf106ce5ee818300862f3c5fd88390c5a14bc60081b317d2341432d8bad0ade20545f986b116a20b54864826e83672fec6008bf30f5a1ac43b186bb0dfa39243d38289042620545a8824f03660dcc58b8cf71ba9093e3ea8f7d10c908c6426862d10961d8c7948cbb18c62fa40ad816d02e608c459a8c13049e101c1cd424f97e61aa40218bcf175a15bc5ee8b6b107a0a9c20680cb1026093a153c2d700862f3c41e856f089220545f986a916a20c54137c11d162e0dcc57b424f981a263c4b08fc5088908c60218bcf1e522eb42b7884d18c605b40bb815b19762fa4316884b0ec630041aa90f919f22fcc0a58bad0d521bf4065906f131e2584237847719360734180836906ce17a457b8b170b1a02d4010422fa4d203348d8422da1ba43348dd87c70f0a212c0bc842f0a423b9a114c17707b60bea023c8091006328c68d8046844f184c112c93f12dd088e2528382805b091c122802c84372bac3348aec80af015c4a341cb839613ba0f8c13f18cd07a61f3802c83cb19648858e40812f1cbc32d8d05012d078e03388cc825b04b45de40e1875a03820efcd3f10a2390416682988397255c12f419b81a60db40f882fc82eb23540ba415981a60d5c2f8821a82a3106c20e41358e960e3a090c8df0dc1047e3938fce82372124425865919d100be1238249005d041624490168207078c01e410197f62cc41978b4c81cb25344a5837903a6))))) (q (q (q (ReplayFast.packedGroup 6 0x1d62056c8130746010c5e7802f080e2dac41e840d02964dfc29983e317ba28e45df80b30aea02b48f68ce907a6142c59a8029101623dc4878ac5251e0e2409c8245048e03ba056c043179e2efc2ba802f081a02cc21c840702962dac9bf87cd015a33a43cd8e14815b0e8c5e7883d07c628e46038efd11d60a3a017cbdd170642cc8dd90cd016a03341d18c2716d601144248c7322521d8c69f89631fea2fec0b8917900862f3c8a3881317d22cd45f983b9162e0b5c41e8a39177e15d401488eb11ea00bc14783e9015900be2ba9115173220f447589ab070e202c4878a390d421cfc50b80dd1da22bdc017838f0c1e1d42056cbe9166a20f401488f705ae23ac4058a39051e04fc0f4843303b609ea022d179184e2dac71f865b008a3904143828105162fcc1028bfb0d6208b440a80ac83d32cd416b883d147200a447588f7051e2b140f48610845b3b7c9ab40ad97062d441f2917911f62fcc59a82d700862f3c41e80ad0f5608b45cc8ed90df60a0e2e58df8845b047c47d8b5100862f3c41e8b3517062fa41168b1706fe07fc0be85751bb508b67b58fd2815b1fd43fc85690e4e135439a8be9015a2c5a102c7c7227d02d68dd90cd016a204c60680b3008611f45e790b317062f7440a90e116a2081459a88fb05aa08b45fd827d8f0a1f1c4258417213908b65f98bbf175a15bc4468a3910721ac413f83711f0624844c3843507da0fbc4be84a509521a9c0cf823d24c508168668043216608b407141ab9e7a2fea05acb6b170606ac5a883e5029643340218bcf107a2eb42b791bb21662f7451c914717e602d447d8b35074a204c6fc8c0d06e21ac435486b517f62fa4250878b22e610920d5c8152199038e1e48321040a10dc0b681c9050502d65a8822d17f62fcc3588bad219a010c5e7856f107243d48bd8bdd170628e45b5814b0356032c1f2880b11d6258448780e30746212c3ca80b517d1038e2b7883907160e241478137027204ec1228247049219ac34e82b4816b2f745d68995173220e42b786b111d626ac13f896f12460f943b18d3f070e05dc0b9828915ee17a4199858b0b1a31bc03a827d08de02d410780e300a10a261b68ea71cd2170c2fa80dd142e2efa142d17b008602f41e4884b0642465c102843706da493213fcbad0ade0a5a13ec21107da0c4a12ac4112451093e1a78f78847b139c31b861084630dcc75a421999ae20147f9858b0b1a115c23880910d721ad45f74009872e002479a885310e20b1210bc5ed1f9507e659880bf15e5079e1388958830b13bc0c241e38b8a0cac16a873f0d521d4c0ec89751196202c46793230952240c4b7899d18fe247c4b0847707be0f2c959831c827b2c8c05f8ae4813f027c0ae813c839f18bc5304197934e233c3a6874f05c613ac27382450265057e2b78550815b0b540568c768103020420c83a082af118436d41418f2e38b2096c90b04bd026e0968bda812302e406081328057000c00bc83f0cce02cc75086892166489c002887d00862f1483680170436199c40a87e500862f142ba8421000a11ac04d802b065e0ce45958841019e00c41678b8f1e4e031425286a900321f3443284070de60b7404b8089940e26741868d388057199c210809b08d620543f28043178a19dc33d8575144a207c4e78c83012248a4015808917b2014c17082df01933744187409187c6101c04882dd0de503162088290813711ac386809b03f2275400c82cf0521026e23586fb04ce1c3469482cf03f102464e489c713ae312425e40898cce20543f2842110ca00ac23587ab0f9a25d400c8923133a06bc32381f90672131a00bc57510fa41cc41f8017102a1f9200bc0ff144a0cec00b82dd05aa1bcc5958cf9080e0ef472a886508d633bc3d581f9010b1c34044881e802f039c19d801700560f8c63d8929125623d44e985b7103e1b945eb402ba4522ae4235401781ce0cec4ba8a071246272418b881f0dce11aa002c5c3103630646068a81047a173c00b8bd5091a00142d080d11a0a3f2c32c86e102ae212a002c81b000a47b200bc23d0b9e001404281e71036303435d8bdb043e470440d91ed22c208bc7948043178a41cc40a8324800b206c0f38a7d010a0d1411e85cf183230342e1801708fe02448f08bd503b200ac2d080b1000a266448f82f307463612002c0851036079c53e823d0b9e3064606809123c22f540ec8719002e114451284b9181e026c40390510009026e60c823d0b9e206c0f38a7d010a005c2e18c0d012247845ea847f005616840589235178a41cc2ba81d9068a3dc41774005900e0b6416d86cd000a11e2015c09b010a206c0f38a7d047a173c2e18c19181a2a0404891e1002e12e46078ecb005611fc91380430f8e1d6427b8a90805741b45ea87db144a03fc40d802b17b1026e2e18c191036303400b847f14c9024640d8c0d002e306423f85c314ca1f6c042881b03ce29f411e85cf144a2a0407f8c190972303c3d28e831a7e2f545ec8ecb20da00ae048802a802f1f6c042881b03ce29f411e85cf144a2a0407f8c190972303c60685c3039e005c0228ecb018a41b404d87a51d062f540158bd8813741b4022852f21ca1d8c316834500c603440b6809b16c20eac42289df12320bac53481cd17aa123439386de8137402c5ea87a913ba026a062c81b181a073c00b804503ce) (q (ReplayFast.packedGroup 6 0x150c0ab850281e31f1c3c187591fc603c4409800317322f74272804301322efc059857517e6445411280ae81e3023c3c187c700aa474a057c003008602645df8575016600346038efd0c21023e3c18424801b003411080431055003600181ed0ffe003404c882f0f8e063c603888720e5003600181ed0ffe023c13a800d015e1d6c12e84730eb21534088841909ee0aa48599167073502be006875903da1ffc047827505520264417851b08e6199c14a8beb04f6153484d850301e214840018099105e301c002808f0ffe20545a98bf5015e02c407991a1053242ca079c003013220bc5e08c07000a023c3aa88011392271c66b8d1b01e64a847588baf264e2be2154c1ed011e09ec00682a78eb601b43ac429999f22cda13ac1ed04ea21943ff429584d20a540f687ff011e101c432429583da023c3ff800d0eb609ec3ac806d19f2153484d800323da1444536400d86920032144c32f166d00360068145800647b2006c00303da0264417827b107a023c3ff881521662fd47418407078248a414389f5073624dc4de800d028a05a477182ff08ce4882143c40707820b3c965839a84f707b40478efb04eb07b43ff808f080e09a600190b283db000c0f6424b8f9e0062120c00314722dac5fd813b026e04ca116c5fb21fd01d616e908900e9072e14c885082ab1cfc31786a903ee25d44798371264603ac186899d11ee11dc0aa8c5703961842109c4a50aea2482105c043013101ce03986310c2900b63a7802d0e9907260e4871e825b04b412541f78aea39442da41f187662daa012c025181104ce27584e70265079e0e68fe8833f3f8c8e9419586ae10bc66c84b0831317b4805410b83ce13b205bc3ff0b6d02a63e388650ff23b7c0f885688133000c5e78bc504162f240018bcf178a067c5e8809900b608b204cc19f17a202640ca8ba081332f140018bcf015217940c48bc701322ca40fb8189178e02a423a89c71a36272466b8bc500062f3c2f282691766474434d8a028153000c5e78bc5110e067c5e88003179e02645948b5f05ae06245e38bc5016e2e842ed826904822f4c5d980a917962e345108bcd13621e143e3832f0342468403783f30216312a102cc491dfd02de05480b7179502a6054819f17a20656681820481531d0c0c48bc700062f3c04c8b2916be0b5c5e28ba10bb602a40ca89c903ef21c48d089a117a502a613480a8831302645948b5f05ae067c5e88003179e2f1451081f71742176c438888717a62f348df8795102618b44258bb3015233a4649852b0a4e04845e581250d6223cc4ba9323023a339447a899d13923f141be8189171a084c393881f21a60d1458541898e1637d42528685140611a43dd925903120454188426f8f1632ec6748c9309160482109c19f17a2000c5e786fb0e0a1c345e68b0b0f2a0b3c4258d4719d107de0cf814f17a1069e1de82ff05f60d9c0fb409981322f2c5e28003179e069c4438bd119d62f3204cc26f178e000c5e78269000a1d0c5e281a7110e2f445e683d3120e02648bc83290352197c5af812501522c2c0bb8423042509be00181a717a22f140018bcf110e35145e640e3853e107a04cc0991a06038a134cbc500062f3c438881317a509060018bcf10e22f12116c87117a5082e4458b76840b2f140018bcf110e2f3205bcbc500062f3c0d3888b17a23ca45bb406d84ba095c036801909e602dc22641f18a5226ca03fc40300fd014e029881e83d30b3c1b38446835700e42fd826f2639067e00181a6832f1cbc83e417597ee010c5e44171978e010c5f640ef907225d4172819681872d1c0018b5111161f944438b3d1a062d3a056c0030fca2d42019c02f015a03bc017817117f62fcc9bf87d1015a101c206814b16a22dac20783e300aa301c01986a917d207c43c18b170eb61d641208a990a8616ac8b282f9166900ce0218c071dfa2f3c017937f02e22fec4098bbf0aea103405987d1015a101c5b5814b16a20f8c01d883d101623cc475890f11ee277c1c48611108a0904019403b9dfa2f3c5df8575016620f40178bdd14720ebc1d583ad12ea23cc59a896f19ca23dc26486110c262bdc09d90d1175a303401d91d1018614340ba417180862f3c017840716d620f4206814b26fe14cc1f18bdd147205c43ed8813177e02cc2ba8f3d0356340c6038efd03d225f44d5828f158a04fc3088613075a210c3a784e7027205bc0cf87bb17e507a60218bcf0aea101c5b5883d081a052c47541ab80862f3c5df8575005e1034059840716d620f40a58b5126fe14cc1f18bdd14722eb423e8c0d12ea202c47988eb12424c8c4b788f7051e114c2da83df047a2b1409f80e90356234446b819f04d2064c1058275119106ae017840d16a22efc6068043179e15d4059840702962dac41e897512de16d40748bdd11e623dc5628ce500760f8c51c847d11d60a3c6cf8853085606ac06189ef0756223a0d5cc0d08fa2eb45e78bbf0aea02cc41e8bdd147225d447988eb1b3e25bc67288f7051e16d401d823d158a03a40c983a7018505c6056802f01df060c8f640ad815a06ac056802f08724dfc3e88bf301de1aa48f68be90f0605c2056c02f08720e8c0218bcf080e2dac41e840d26fe02b45fd88130fa22efc2ba80ef180e47b477e81710ec6211406589d882e31fe43ac85651fc503be674805909e6) (ReplayFast.packedGroup 6 0x155a1dfc93f12ea414c17183d087731bfc10343b58c562c543918b968767067c0b48765012d0dee0cf876702d10d6635887b91995022e045835881df272407789c6811703f459584d7102a2c7459580fd0416214c00b8b31107221f459b8d0300b6204c2df8b1f164e0014045837b16464b4c597437b965603f443e8b37220203f4595887d166e204c0458005164e016c58f88531a0616fc1058017166220e440a8b1d165a0dec1af87d715fa2b7416784ad0e6a34a4062905718d622e2161cb2b01fa176c2f282c28703383c1e1845881e303c459543318702063c1988254811f201404741a185aa0682023c807008d06fe25281be847b20e411e43b18c12198a1d6c6090cbd00563048014874b182432e40998c5202621d0c62301310e7632780988733194c04c43978cae02621c7c61f013105260a48098870f13d404c43838caa02621bfc4ff01310dde3ed804e811f201c04740798e0201e21bac83b073900b641c802c86d7130466e40858672021202ec5c100b906fe2e981be86c347c44bd42f985f24a62111c57504450d7e41d8422849f307c0b340718a2601c211ec56f04790246391824e803f007c04843578e46137a011c02309890d568a3820a869f212c0a241a987a606a21a5c839070d0d2631789948087010c0884341a36e059a0cbc36d032d041632c810486671424012426784ce0882195c41504410c96430812286471bbc04b432189a207c218ecac103e10c6e37981f0863311ac0524317a2d6048a189d11702ad0c469278096860f41ec0874305a50a0092180d17502450be68e0822085e73bbc01242d19a020952165c35500190b2615d82c5902a0a52161cb2523c22c8a15fd1e1091a17ec53287a48007000c79a4033800600ca05ac003016900be001802e808b000c02242bd80063cf213fc00304fd033600180cc8203000c08042bb800623ea030c00300c10ad6001861c8167000c05941838006060a065c0030195052e001814a80a3000c02842078006081a156c0031fe90aae001842c8553000c2f440f5800603d212dc00304b50a9e00191ba8547000c730429d80063e0a14cc00326fd0a5600190cc8513000c913422f800608ba143c0031fbd09f6001922484f7000c9204275800638da130c003150109760018f3284ab000c58b422180062f7210dc003147107b60018b828357000c302419f80062fea0c7c00316a105a60018c0082cf000c603415780062e62091c003177d04460018c0c821f000c5d640fd80062cd2079c00315ed033e00188188153000c3a040a580062fca051c0030e71025e0018be8811b000c39d404f8006304a00bc003011a005c21590b28087000c54081ab248100ee7838575014a028c47988f70c25005e001804f011a00340218099002e2e0c6038be9102a204c5a88bbf17e615d435480970ec63a0c01d80a9050e2cd458b8703062900ee0018b511dfa052c5b580cb13b221141d1803a812f025c001804f011a005c5f48b8317e61aa4021809910262efc2ba80b30f8e20545a88c071dfa00340548b350eb20b5427288f311ee184204bc003009e023400b8be917e61aa4021809910262efc2ba87c7102a00340a588f311ee02bc2728758811b1f1c3c2884b012e02346744097a252025c13e87c702f20f74140913e812f1e143e3884b011a10ba00bc0032166025c00b804f102a204c05480cf01e321f459b40cf8086026405dc005001a45ac23587e50dde15d435491a105aa436204bc017009e010c04c8bd516f220544098407168e2f5c914866701522cac16a809681531f1c3c484071df6013c67c81a7054e05a474140978dfe1aa45da8575000a2d1c006897500f207dc4e48b8f01ce02ea00bc003009e0034021809904d22054409800501522f7c5eb8b47176a2f545b086a90dfe0b742ba809700f225bc4e48b8f002e3ac405dd1a115da033c59540a984d21bcc4098005102a013c0068043013202a4061916b08d621f437782dd0aea19a435487d725a225d457c8ec51392033c8d08b368153204c40a804f0086026442985bf017648a41f1916b0cd202a205dc853102616fc0028815009e0034333916b08d61f9443e86ef01521aa416e87d7147a2ebc1f992d115f206847628117166d02a6002800d22d611ac3f2887d0dde1aa416e87d7147a2ebc9688af906e23b1408b8288811f1ab4357829c811321fc5bd40798d5215d424b85d3094a01e2029c5d3094a014a03cc975011101b60018b51177e059c5b5404f8006013c13e90b3011e1f1c3c180790eb201b402184070a2233e4914810f09f9013e02780f301e2204c00287c70f061d640478043013202ec37d87270e523f8c0548a990dc2147c94d80fd24522054827916507c63bd40348ef9103e271c6248d1b204615d4150821b054a1b3c04540fd8f8e1e0c3ac8043011e02ec393819e81531f1c3c187590086023c05d872705560a8c05440bb8f0602ea027c7c70f061d640478043009e1c9c05dc6dd01763fea027c7c70f061d640478fe3009e1fdc1518a990db9013e3e387830eb23f8c0798813011e1ca402781112452205474a8255209e45943fc8a9904c210fc37080fd02564a6c2cc812282231f1c3c187591fc6474c04740f390261f1c3c18759011e010c2a681b321364c4a078c0f10e4e0d043e387830eb203c439380430a3a))) (q (q (ReplayFast.packedGroup 6 0xa7408880c70e7e25f423d8ac5014d046639382210416043c317856f0552012c40981230166031c0d58119124105060cf8095004a082c017802900ce02943588839012e1d8c0ab81410e8e050c12a870f0505050e39482cf0ffa15247ab414182ae0294409820b0442048c0578225145504b604a80250052025c0cf80a50d62082c41c80670ec6478440980f78166055c091827b0425029e4a280a6818f04449914095805e1d8c014809700ce031c04a80f7025904de055828881ef067c05286b10006214c0878833044215bc336862f04fe3c7c4b7822f051200bc01882cf0e5200ec07e848303e204741fb80f3031e03dc5544095812a07c4429876300760a22098c18f04aa0c9c19b806101e633ec6e5412d815609f204ac19f0442019c063810f014a000c12a80950ec604c413e40958d6220cc10d856f0cda18bc475880b1e3e02544be83fb07f209dc13690530c2204ec27584e90286232402840c7818e09f207fc20911f903b614d812c818f00bc4298d03045d02d61cb819880cf019c017409385aa20540c740678052025c0338093016a052c21e814b03e20b5c07e835d05c60b74172810f01fe088410d83d323fe09e40ca80b103d6031c228829f102e236409180b3022203b41c38383026d03b640488030c5e37344b08d1b126a3e14309818101d902d63b18e73016a063c16a80fd00ce004c14440b58ec639cc21e409380ce00a404b8763012602d450980fd05aa063c0a0884f08790506014809700ce024c05a8a1301fa0b540c783c3087902d60f8814b05ae0d7407e8ecf01a6464c24785a28127019c0148097033e1d8c04981f102960b5c1ae80fd1d9e16f41ec81592326170c0b3812302820dea049c067142603f416a818f0052025c131843c80cf20244018029012e08843b180f3016a063c0a582d501fa0ef40dc80930c5a0f640b3837b034a019c0f9817a80cf1d8c0148097016a052c0c782d501fa06e404983d902ce0dec0d2843707621d8c0148097016a052c0c782d501fa06e404983d902ce0dec0d2862d077a03cc40488030442019c2958e5d03fa07ce09782a3024602cc11341a5873a0e6403481f30c36094c43484d900f5024e05a814b031e0b5407e87630126069405a818f05aa03f40a587630126059c079880910060884319820f102633e409180b3025e089e11384c8841f02d40c7814b05aa03f43b18093051106e60878221016a063c16a80fd02961d8c0dc809302ce190c1de80f31012200c123820f05fe05ec09782a3024602cc1138a468547204c144424785aa03f43b180930349083e07e80d919f20a220dcc0b5031e0b5407e8763041e06e40b3420f907e083a0a0c0a5073a050440a91e10df600941118156816b02d421e420f874a06961058288816b1d8c73981f105ae06e407e40298ec61aec151802903e239cc05a4199870601a20bdc39f07fa072205ac0b502f504c6055802e807739cc01740298d7605ec01d82a30ec600a411080250cda02d4055c84b10920e0c67440298ec6067c35d82a3076600ec0bd8199004a02940018029037202aa08ac249034902ae0c788330d5606dc4f289f91262279c7c489cb12320fdc78f89eb0ee21dbc10d80fd1c0e095410182f1003e05bc1d48fc7155a1bb41c486c3026203cc12380ab1a7a07fc2578157095a0452101c6ab0492074c0d2c20f119100a635d82a30436067c11086ab0ee200ec012817b0ec61dbc1d98199000602540528833037203f405a81a50052202c98a88cb1e3e339447a891f131e320c1f182b704060e4412a870303b23f6c8998fc703fe008c8de83cb068603ca15bc57f0442086c091811106fa4acc15c41a588560c0c10d82210d561dc404a88330ede1d8c2b88203003e0bd4178892d129605bc32281a504aa0e4442d89e712ca24647e38f810d8e0d442ee8592834b19142b681230ae21c0c0ec8fc71236245448e8c7f190633444c58fdb193a44cc69e885b0b0207fc25583e30a6a46f435381a501e5080e355824903a60adc12a87030406408446489a4856f0924419839110b6279449882b687230e441c18848856f385c1c441b9995600ba04ac8330ade18bc4758f1f12fa0fe41fd80950c21066616b80fd195602d62bf80b481ef037407b8fb3024505ee35d82a30766043c681802e82a3052c79041378742066404c411581fa063c15d9124814317ec6904045927e24c456281370c0d00ee35d83b305461d8c01d810f1a06361402288488103204c088403b8d76067c15183b3010200ec6fc40818102204c05940819bf20884105862f0ade15fc41c821b0ec62054424884b014a063c0bc8a23075a055c29387f30e6a0f6c12a81e301f900ee110820b0c5e171435d819f10720ecc3b8876f0d56169c059821b0f561f3c3e680a5003205ec040896f133a045474b803b19620954253870302861bc2040c20b0aea067c41c821b19ae24fc4ba83bf1b9a162c82981f101420adc09781b90101045635d83b30442082c31785c50afe15d40cf883905461dc435585a70166045436088a72646258449a861120a6054402d80b482a307c41718240822b029410582210b8a169c059896f1d2e129c2ba85b501ba32c44ce87cd0f5615fc355821b0de207fc08a818f02a2006c05a43db8ec645e465580b4877f20e449f83bf09d618421e0c4a708de) (ReplayFast.packedGroup 6 0x5440f8404d90a608ba022c72910bd00fe11a82370e6a013201dd17d00f5006601f8019041604dc15d401980c20aec01d803f012a03c40508045057600ec0aa816700aa040415e8839003203f416a80f482ab028402282bb00c2025401f801901fa0b5401d882f02920c14435822082930b3c00b80c502821ca439a82ad01e9011640980a1057600ec022805505110116182814902ca055401d82bb0142059c0f88061059e00fc04a8327008a113c22381af0325011605082210576059c08080a5060a000c0148019043600fc1d180ab07ee1ac4419866d036e279449889a9008a2ab409c802c832710ec53c842910a2115490c4165814200ec15d8061059e0c9c0b28eb902cd05961828155907e09f20a4c061057600ec01f80f1012900ee01d814481cb30ec0a4403b857600ec674803f069d00ee0c98659060e0e0c2b780a1057603941108169003203f416a821b014a00ec0b281f1107a08bc137881306220ddc09180b302221aa40fb8753061612a40aa4165857600fc739403b8142029432c8307070615bc316850b0442006407e82d5007e040401487ad0d6220e447588cf12fa26ac769803b09d620e4014874f12c215bc10d81f10492091409f8241003e19bc2c6802d0d3e0ea40b24193807e21220a4c25724e601fc1c78ebc820b191432083bb032624e2072c22f01ca028401f82bb014a39cc10580a103e220f4072803f0576046c1838169044218bc0ab85d90ade006407e82d504361c1c5308097237e060c1d18ce9192614ac090810104fe1eb4358899d0de223ac1848355051d039605080e481e3060403740a180320cbc0458b3900b321c4595403f812a006403082bb00b2050c01f832f01e100fe15d8061012a0164193803f003203f416a80a1020a043a050c03f012a01640a48221057601840a18167041618cc19382cf0142055c00c80fd05aa003418885d90ade298405241498576018404a80590512050e1678142820b0b3c050810502860a22082c20b002e340c156800d102603d607b80a48143012439a912d051a08fa04ac0190a96025407e4059845e051410581491026048c2ba803f0142055c00c80fd05aa05a415d80591e52097415688391196320c55880a480b30aec105803f01420aac0a48157003203f416a83110ec60c1c64b819f00b2060a072c16902ce220411040a1829203f401f83110ec6006415d84b9045e082c110819902021e8c15680a10b4e013c072810f020a33a40c140e582d202943d6883905aa086c2bf856f0c5e09fc46788f3101641bc6d8899d131e23dc23b846f07c203d472f86cb12960c34072893b053d0286117820b0332040441c8149007e0ab43d1832705760184110801901fa0b540b483110ec6048c059857511d6232c4678975131231fc4b0896f034a068c0508307022218bc2c686a705d21f8c36540a1830633a487280a0834b082c2ba8049034a043c2fd81831d1633a406e85290ab62a220d2c5750c5e17147c2858d01ba27f20ccc149064e0aec01f822f0442082c00c80fd05aa05a410d8311028a3ca46208059060e06c4224856f009e02941f18299080e204c29981f1024602cc088883d02a9056673c87a482930064197808b02922ce201fc019057600fc0ac808b065e05140cacd0507ae060a0acc03f045d05264378682807f006403082bb059e1e543cb803f04fa0c1201fc32701160cbc01982c080330aec030818f0a96006401f8b4f059e1ca40a48b55018a05043ca80ac82830b3c87b8549049500fe0c787db028100660c78141007e063c2a5806105760c9c167814916aa03141188447081e00643e680ad04164c7c69f8d030ff2149c1d64149831e028e4388b46807f0c4401f8b4f168e2d2c0ac8313031e0aec0ca887116aa082c6818813060e0c94152862f144500fe01f81590fb6028a01fc18f02820c445a586a902b20c4c0c787170a960aec0308327059e02b40a48ce907aa156429285271d1244b45a387ab007e179463084a5064a3d6c1838475098625444a78d2b1946327473186f0832b2d4c43e818e82b3063c5a3815910e20c120c0c4ad0e6a0b3c1584159831e152c030804905760c9c0ac82cf0e6a12b40628d29047e31ac74488a5038e43dc160879503f505660c7814182822d1a0a4c2cf21a6050e3cd8d3f19d208c204cc14901310506117808b110e4ca2098c2e7068a0b42096c72f0459046640a8b52814f075424340678d6e019a04ac32d01e5019e35c801e805300a404b80a706f6059c033814f005d019e04a80250052019c105819f1072029435880a702d21dac3b4881300af0884087862f0ade029410d812301660a7408880c70e7e25f446780f720a6258425c858d08f6057402b40a7833e02943588095004a082c41c80670052025c11087db005e10ac096810f0ade18bc053883f1a86204c674812301660444063850b0e7e03dc44784b90abe27b2053c221012a0094105812d021e18bc2b7802f033e00a403380a50d6220e404b876302821c9c05382cf006243dc2a480fd0f9e275400c8291023a03ca053c0970e4e12e40b382210416043c317856f014a1ac441c8763023203f440980c7014e233c421846703e2245437188150262396208cc097041620e405286b1023212e400981f11026029e3b98221021e18bc2b780a50d6220e410d81230166)) (q (ReplayFast.packedGroup 6 0x1c11780450352241c105836700be0eb40038045120e0d9c1c6405f800e32ac48381c30a290116003822f0416214c0458045029e46fc02f8131011e00142df881501ea033451a8b1517e22ef45a78501010a2fe43d58178819b08bc0458007008a017c098808f000a046c4e38d1b139e320c4e4814f10a616fc066820a8137221c5a38b0d17ae41cc5d18bd90ade432202fc22f000e01148df862d029e022c1058853102a023c00285bf01ea04a45a78bdb17e22ef45d5809b1f2a2bd402f812b17f220e435889212646126c0ce921a8257001c0a7853f02f208740b08233018904a61178045000e20540a78853011e16fc00280190116082c08d89c9139e271c6418d1b019b221c06640f5800e383c2038380819b34c45a38a2517ae41cc5da82d513ae03d41ca8cbb019a2e3a08dc81f110e0caa07ac0f517ad03965ea8ba501ca2bba089cbd7174e2bc4072c62f1151035e2ed81ec811f204c1174045845e2054117820b011e00640458b4f05aa013c5f38bf10d52035c5fc883917b601145d585db0ade30aa022c08f17b60064117808b169e0b540278be717e21aa406b8bf9146a001c105811b00b61d8c5b48045103e01ce4098004808b20e435482d51392273c4e98d2b1a6224c449f89a912ea2af4641820322aa0d2c2be8dd1053e09cc20f804500e60e2c1d4813281af08bc003820b10a63ca440985bf000a016c40f8b6920122722047c0e5110e0064117808b04162e8c2b78813000a2f545a38a25174641cc06b8bb50e221d0c04740e5910e08bc0038f290032022c105881301af00145ea8b4717b22ed4839871105aa1aac0cc40cd800e0e8c67482eb0916079a058cb4715da238c5da409997ca2e540fc89f280d32d2458e8adf167e02fc4f94037806e001c1cb8383188201a412b80e4806f001c1e1884f006e02641bf875700fe435a01ac00706d200d204fc16308d9023e40f89c71a360cfc4e48cd703aa047c624893f1a6234ac16a8975079a1ab404781db0ef60bac17783cb0da20e9c2c48271044e239c4ac8677030902062b78e9e805f15d40894007852a001c0668080800f001c017407599721d3a032ccd7013e3f14032400780ea0a54003808b0416033416482a7002e350c6398795074618b416280b1167a2dcc5be8b7f05aa15bc41c86b10a024c8c4058b0308ce247c3948e9881630b144458b47054e035c0588bd700ea0a54639862d1a860e8c3ca8017000e022c164820b0252272440f86fb17b215bc41c86b12646202c233891f11c21b8a094c2a701ae02c45eb8295041615bc00b80f5852e2f6206bc295000e30f404540b1819a2e8a03ac075005d0286052818f05aa09fa03dc77908ee311408f4075858a0a5407a8295019a020414a820b019a214c003808b102616fc03d82c90142272479d807512e9028611881ae80eb0b5403a407b90720dba03acb3d11162d1a024c1bd20122d6a003c007005d0116335807a800f001c40b8044800f0a5407a8007052a082c066804905520c7c0cb80bd09f615bc2ed811512461212024c0070b860a5410580cd05520c7c10781f3042620e419a8f3b01420c8406b856f0bb601d40be80dd03fe12d4628873506da012411d812902560bdc68e40a1800e033415482a7052a03341424045800e03340884007858a0a5407a82950162082c06b856f054e0dbc103917b1ace02f46a18795063a10bc0038527008a0fc405086fb103e272408a814d052d04565ec8b4717ae2d8416e829681630a5407a8295102a02c2077c6ab1392271c66b893f12ea346c128811f0b161634309861105ca3a5c1df847502ba04e422d877101de1eec18740d7819a13ea058c1a5054e05ec1b7829522f618b410580cd0d5620e418e84fb0ade08d45088b3d06be0b745818975119e23ac40593231392263c4b0893312fa11dc23782070b1a1bfc06b80b106da0bf40e681150d961d8c3b8884b07a20e8c09a8616846b0a5410580cd09f615bc18e88390d56222c5a3833505ba25d44e48231a4aa081a0bdd17b079233c469f843702da05ea113ccd71f8a335c2b7858b08de419c032809e84272d042ed8b46813f15bc66b809e841f2ea42ed8bd883fb1c34586409f927e163404f905283cb375c0f241fba2f6359c05a41798f16212465d81790eb61d641408c9300d107ce5b985db16f107b60ec88390ade1aac40f811313920b6416d8d2b19ae1e3c36681d5004507ae40f8ead139218b4698904110a107963c7816e83ab15bc31d929e838f1d8c69f86cb0d92056c19e41b98ade0d7a0dbc8a915f5068e00f82ee823f15bc23b9030819b033414a80f5802e0a9a066c0f5019a0a54105808b005e0a9c1b782c922b6047c41c81af0d56204c18e82d7005e082c1dc81a2835f00bc0d2cb7b11162f52066c0f5052a082c04581a504c6049401782a706de0b2418e80cd18e6204c3ca82d703ca081c37d86b10345069601780f5052a022c10582c9054e0dbc8ad8839063a0b5c1038f3b0726204c0d1c301000a06662ba8c2a823f31cc6a187951c820a2c08f418b880a2d920b2cae109922d720aac6690cda2f0a0a8c717173904de5c88bb714562f8a080c669054103d68bc82a681430cc434081ec812b062c890407b8cde097a016c10f0ade20e43a180290436232c4758f1f135a25f41fd874f005a18ec09f4061831e) (ReplayFast.packedGroup 6 0x1ac5d140a1906a020c004804d000a1e140038ceb00f60d6c167809b0a92434c204844719d2159c0358b8881371cd44388b8e813321c45eb409590e22ed2041c007009a015404b82ad00f6025405280090246043c2b6804d000e01540cf883300521edc05980611ce605ec0a18082812b01ec087804d000e01541568097014a001c1ad8009024615b40268055033e20cc01482cf0f6e38940ab80b30e6a351c6748d15089e0f8c20084091e3e07c42a482d71a7e425c07e407b809a01d66818006809b0024003803502d2048c03d86bb009a0094105814f237e065404781830aea205407a8ce90786142c290852b03e2048441e80a50052067c35887ad00ea091402b407b806a01ec0268815004901ee01a8097014a1aa402780090246086c0b48007031e01ec014819f0f5a0134012820b0aea20e404780fd00320b5404a8da91ac625d4465906f0afe016c25484a7124626b40f884bd1592107c4a18aa0812b00d40c7808f01fa0b5400c820b107215d40b480a50f5a1aa4003810f014236a4465880b20de26742538c7f123e11dc72f878f003e0bb41d18182811f00d400383d30305020e0c780fd0032020a03dc035031e025c05286a9009e0024091821b02d2001c047804d004a082c794805b0aea08840598111021e07c40a5807b0c5e20f496883c100da032c4ba81f7095200e44c78961133a03ac07480fd06f20754106408f806a02940918169000e055c794810f044202cc6cb40839066048c07980e705aa043c8f880bf0ada25d4405910300ea25bc48f809507ee366450e82ed04d603b2004c007011e0b3c409800b00121e54394853f21a6009c04d8082804f1e5476c852718e5002e19480068013023c0038d03011e204c003800b0286009c79d809b00122f840128bed173a2ec4149831f04b2205c04c409f8ade073a04ccbff16722904012800700322d5440f82d5139234ac66b878f193a375c0e984310c5a191491981e5024a0bc44ba4009813239fc003808f0016050c04d8099004e205c004406b84b201aa004c259063e002441f8019103e27244e78c8300d221c46958d5f1a62335c00c8bd516562f5c5ec906b171e15dc5a38d3d0f1e375c1e682d5093e007c218809f05d90266013800b000e023c0a1809b0052067c11080990149026e40b80f08133043c04b8007011e050c0ab825b0e023b244cb8ce5069202aa013c00b011e204c0038055004e0c7c12c809b01322f845f68b9d17620d2466b89c9103e205c00c4099811e002c04d8027000e015404c8e7e8137001c0a180aa8133205c034406b90e22f542b78b2b17ae2e3c95e8b610d52132c86f88cb05d208e2034c83510e22f545958bd7171e2d1c35482148017023c4098007085620fc154800b004e3cec04187631a7e056c0348bff17c200945208b3917da2ec457d8bf7068e02fc37f92551392271c6958d3109ba01ac8a9878f05da160c98a810480d3023c409800b004e020c3ce8007059e1cd46a38ce900d202d44264083800e0b3c39a8d4719d201bc241885101060acc7704069811e002c01384b9055201a473f808f102e15bc41a8f3b043e006402c90c1003a2f545778cc501f5007637f8bd7169600745784059803215bc41a8f3b000e207c4e48d2b12ea33147078e7300b201ae16d81c680d3023c00580271026205c04d4027800e0b3c39a8d4719d23ada005c08f1026001c013802516722fb45ce8bb105262bec5fb82591a5a002c3748347017e1aa44e485730c5a028a013c2a9019a01ac01388171cfe016404682590032207c4e48d2b19ae3cec003808f01561d8c0e3809900d220cc4fc40279e76086c04b80fd02ae043c12d8029033e03cc05280030e023b242a88833017e388c4c789970ae615c42518ca3134e33946c6874f0e9a009c0e0850f021501ae06680db102e01aa06dcf3b012e03f40ab810f005203cc052870102bd0336003808f0f0a02ac047800700aa1e14167806b06b6072c1e18e7f00b215bc41a82590552044c072887116c22e3c64384ca80d739fc12c82a90032207c4e48cd7106a15bc0668975198a01ac59583491645033679281130d520392051cd2b1a62071c99d8850813703f4012810f055a063c11080f3106a0b5407d401d817e0b54479880b023a3394691891f0c8219142c784d303b60cf400e80df020d02364388bd480ff21c45ec406b906a0064051856f05aa085409e853a80c702ac3ce8d3f016a35ba02fc007078601fc2254049830608ba01ac0cd000e08bc02281a907a6241c105885300be0eb4031817702e60b4c8ff8035064e0aa404785bf009201ac04d8b1517e214045fc406b800e08bc02f80450092036c06689070352082c1d68173006a023c0d588530b7e0aa402583d300c60b4c193816d19f205dc8ff8cab10c61b5421b86d91ffe0ed440f89c9138e045468d8100809301140668007045e241c0d4820b00be0eb40b98035011e06ac42985bf0552012c1e9806305a60c9c0b68cf902ee47fc65587630c5a1e2c16582b503de02344e489c71a56346c0248807086e07340938fff0d9604dc5ea404999ae06ac154804912ea162c03584671ffe0a84334857680bf0334003822f008a133c794805f064e0d4c047800500b63cec092811b17ce2c545f88bbd169e2da453a82428237001415a881f139e320c44382f8819b)))) (q (q (ReplayFast.packedGroup 6 0x271c698897526f628147b682ed1fe608640338b9480b32d9c580850116c90136016804500b20042016c045002200dc3ca80230016383c031801900122c345d18bd90ade01aa00ec009161a2d1c5f08bd916c2003e0078bd68023001c0228d03008a018c022800b00320024003801d000a0204008805b002e383c092801f9eca3cec6154011805a00740408005000e01140058019001210ac41f815500be2fb45e18a4116aa2ce458d82f31762007c12182d503b218bc3c289c9138e3ab41b58087009a34ac66b8d311a3611dc1b28475218a02741c28011146605aa02fc871005b00740028045001600640048bd5144a2c345da8b4720e62cac5d18719048607640f682d51392271c2c28bd91a620f3468d86ad20f2005c3c2833f07462f8402688510cf20e143168064803b0074409802d10e20422016c00b00320114409801d005a1d0c0048f650fb620fc40f89c91a56335c6988d5f00be2fb45aa8b3916362ec45fb82d503aa047c6ea91550925017e438801c805b00247b28871003f2fb45ff8b391636035c5d8401d97ae2e8c2b78b2b00162d1c16a8bd500122c340ec8719102641cc5128019000e10ac41f86a9119e0c5400f898f122a0e1436684770021002e003800b003a0d4c016800703f6241c65582290a5e0eb2016c00707a6434477c81de803b001c0058d0300be0884005801d00c62054012866d01fa1e5401181f105ae00dc001c19f014a000c358802c80bf002c00e881700de017c034c08b00d1017e00e8007029e002c00e881700be01be00280370f2a008c0318009161a2ed459592bd17b20d142ba806b8a022f5a034c8711671017e40a8059806e1e540118063001200ba01bc007001232ec89481dd19d100be098887117fe2c6c1328bb117ee0424013c56f0a01008e7398006803b205c00e401f8262007c5f68be116360bcc5b782651762042441e862f0ade090c4e48cd71a62419c35e807703aa3f147b68022803f04c441a887117aa2c345b092bd174607642b7801f17ae1aa4467898f122a306c7ed401f85ae04c4438883717aa2c345d1871903b2090c4e48d2b19ae34c41e3906712ea0bbc7b68f8107961ab401183cf003d00760038037004e016400e88150012017c092800510e22fb45e18bff167214f458d8265005d017e092800517aa2c345ec8bb516564af41a2802e80b30074003800b1a06005c3c2802706c601360408005001201345f68bc314822f8459c853d17622c6c1798b6f04ca19a40ec862f048607ac41e80871392271c23a80c1017224fc2c286bd1a361374157404d90e22d8459582d7001204c40028871106e2f545868bb50b822e8c38c81d9048607ac4e4845708ee34c48338f6d03450076003800b00aa03f404b82ad102e001c00e81f1006f100422e401d804e048c2ba800b003a001a013c06300150076004825500aa067c0149315131e3754052400b902a08ba004c007009a00243ca872921a60b3c0138d4719d2350a004c059000e0134004805f001600740918bc3176a2edc5a18b270416016c681801705aa04945cf8f9301f60854574807b17150076026805900be00dc0348575000e002400c806b000a01bc02d8e0f024a007479d825918550076026805900be00dc034800700de016c0928e0f0116340c004806b000a00642ba821f097201fc0418f3b12ea272400e408397aa2e945a481f515dd007640f9255003a2e9a03fc00700f7050c078406f801201ac002805f0032013402c803700d215d40038bed17c22d545ff8b3902aa0b5441c86ab11e625d447a89c91bb2207c0a180f102a101ae026805900be00dc03485750012001c01280b3033e0ab407e818f00b6340c41c82d5022201b40a1814880d3001c0048d0319d6005c3c28bb116722fb45f08bf70c5e05541b08a2301e22e7201bc05f00b2001c0268009041607ec0b88025050e29045f08b551a06006459c8bb1006e2ffc5fb81a10dfe46846668dd0806f082c003804d1a062ec40fd8b3917c229040048287004a00dc199817516de207c0d089c704220fcc102405f80b2002440a8bc300b200240268007059e0d6c40a802517da2fdc37f80a317c20554143857500be3cec03483d3114201d40f490971762102469f807f0a921cd45ce4069809a01ec092857517ee009400382cf04ca2ce44ba81f71242272406e84a5103e2aa45ce83470e6a2bec0a1848280bf001c16780551a0633ac00b806f17622ce45f68be10f9218bc199840b052206da02cc04d010601ac429805f00b2026202fc007059e0f4c1b38cef03d2425c75c81911a7e026c0c94059814620d402f8f3b01060024002806b009a001c00c80a1139201a46818081196625d466286ff00b101a6002808d0aea025202fc0830132001c0268d030f0a33ac0358083059e002400280a301020234659923300d21cd46a38549075a05cc02f408d906a006470786950119028e031804c81434954046409b800e0b3c39a8d4701e233a40e5407f800e0f4c6a4406b810602640418009000a01ac026806300fe028437d809b10e2088c5da40a1809a001c1ad82cf000e0284674879b02a62122050c1e1000d018e031800680d7013403d80070f0a01ac055406f8f0a001c16787f900de3f8c84e407b800e0d6c1e184011a2901ae41a808300120134002800719d601ec05084b910e2) (q (ReplayFast.packedGroup 6 0x3cec04a89c91a56357c67f881510fa082c1f181e9074600bc4d48931022a2f645a3857d0af6182c1a583f506ea0924032401980020da42f885bc800301fc0048001102a0062010c70b00a500060008086801f18cc5d140038e4e17b40c4848d042e05dc271856700050006004808b001e003400580010416017c1108633024615d400b8029033e024c0c786bb014a1ac414b80cd00de25bc393897d13be1324057802f01e6139c1db822d00ad00465f78a3117762d345ca8c5f1626174c0df881e8003002c00680090116005c105800f000a00040408011006e01540308063009a0b5431786691f2a016402880370cd2018403386b10a0201a403d802d015a0f8c39482cf06e603c40c08e8901450046004820b002e022c005879900020034008808f0102001443e8b47161a0b542804011801e0024105801701161e6400880d1196618e443e809900560172008c0c50041000600580050012082c0008037009a19a402880090116003403082d50416002c01b8575002e018c00786b1052e00440348923103e02b437382bf0139000600780090416005c045800b0f32003400080750066031406b80b88067023c358803310fa2ed45a38b8f0aea014a062c4070e520b3c1b980c502b20502000c00b0002023c004820b002e022c0058799001a035e358800510fa023404c802b15da0b5407380bc81a3001443e808f011a025404c802b15da1ac42ba8d9e8003003c2468727000a002404585fb025a47843d286df01a229342d290e502da0e7c000881f00ef21f40fe808e80431ca41678373018a05043d281b1058e043418f887d012a099c0104001939200043514075800a01d440f887d04cd01d64e489c70002346c0c58b6080671c343858b04804300046ce401f9f3a01da007c02101fa002403f801701260ab401480330442017c10586331026048c2ba8075001e23dc4ec80cb005e04bc1d183ab07360252003c007003d027e003809e814f001c05340cd800e03da02bc00700ad031e00380c68197001c6a9400380060ec2060c00725a502fe001834080f3001c03c4053800e014a036c00700d902be00180ae817b001c0fb40bb800e06ea05cc00308d502d600380ca815b000c76240ab800e2982054c00725a1028e00182c08143000c737409d8006093a04dc0070e7d026600180ac812b000c18d408f80060c62046c003062d021e00182688107000c13e407f8006051203dc00706e101de00388ca80eb001c479406f800e23aa035c00712e901a6003892080cf000c51e4065800e1d42031c00317f901860018b5280bf000c0b3405b80062e1202cc00315f101560018bae80a3000c5fa404d80062f7a024c003181501160018b9a806f000c5e0403580062faa017c007108900b60018b18804b000c5b6402380060c8a010c0090116000c1058813102a02ea00ec003000e15d47378bdf009a2be2008c007000627244ba82d50231003e00382ad0126233a006c8150011002e409800980060a22003c00d0007003c0018023000e340c0474003800e003c0048003001600740164003801e0024005800300c608ba005c00707a6350c0474003803a009400e800b0022052c0f880030441004600480bd001d002600e8007001e0f4c00480550091002600e810f001e002c003819f055a0024105808f1956204c017856f107234fc0598111228201b2004c01d055a067c04b8025045e20cc00e810f0442002412a800b031e086c0078063002218bc2b7866d029607c403088eb11961efc3de897d047a2b1409f86110c2613ac09d813900a2008410081c4803b001c00783d30016002401a806319d60044092801d10a6241c65588131a8618b469f80050b7e450477a8037008a2c3c5868b1316022c2456d86ab009b19a43eb40458012002c007803500c6001c6758011003a204c1e98d43120e18b442985bf195634fc8a08ef5006e00140928045009a0b7400f404d96c605946f48242808b01145ea4037800a04945048aff169a2d245a08b3b16860a940778242803b002400e8b0d10e22c6a00ec007006a003c0058037002233ac031801d16aa2ec45ff8b6f067215bc16e850117ed0076005800f10e2001c01a801119d60072022cba317b206e45b040378552045c18f4011800e33ac0bd400f801600240038019001e095407e8011006e053c681802f04ba025c0b4818303e2076482183a3133d00de008802380ea08ba008c00f0012001c0088023005e00dc0cf80550a7e09bc0544037801e043c011820b0ade004407e800b031e0b540048255107200dc0b490c9014900de1058839000e46fc00780fd0016063c16a88130f2a350c67480a50a561b6c358872701ed00be02d80068047003c003802d001e009407e800b031e0b54110802303e208bc03180038cda000a011c011045e1e540114011801e043c07e822100120954005818f0436001c04b8011041618bc2b7881300b6029409180b303e220f40f14011801e001c008802d80aa08ba008c00f004a025c08780fd0016063c0048255033e381c052400f800e0114681804500221e540118063006e002c004802d0222084c161820f0642204c084802f001e2c32016c02d00d201140088037000e1e5401181250016383c03180190012013440991bf1a86020431683a319d2142c29580590db61bec393881f1392) (ReplayFast.packedGroup 5 0x15677c800080a7395c000404581aa0002020c2ff000100ce17d8000804f0ef4000402586ce0002008c011010d008e37f80c88023000400180130011003e00082cf077a33e420392ca8007021c00780090006004440a80528023003c0048815000621f4019400f8006015c03f80010072009c0068009041600c418f800f004a00d402a805100c2011402682dd013d003e18f800904160254007808f10fa008c04c8ba300222e3a013c001001a000c013819b0062012c43d807c804f00340018041004d015e0068027809621f4013404180020034004820b0072204c02b8025006a014401b80610082011202bc0010012204c01c800d0416023c43e8099012a008c0468041171d014e016833900c1012e030833b00b1010616e807880672c3419c8b46804f2d1c19d8aec804318fc029400f8c72003a00ec81f1392271c0358c491a3602da008c56f05ba02aa001c00300fd001600080d30bf6402a001c087000a014400480250006011402685e50e16082c40f89c71a3628ac00c40038002013400b806300a2082c0088059017e0074018802d0096205403082dd0042000c67180368043009c02a401d802202fc00b820b102a018400e8019902600da008c05d00010016043800500221c340474011800200cc0188186800b023c0088009002e082c40a80210032001440f89c910fa2ed42ba811480430004004803300222054018842b002e1f6c13a881f139e271c4e8890519063124691887d012a02645ec8b0d096a2e3c57682dd1ba2010463b835701220d640bf81468033000401980310096002400b820b00060aa402b401180020da401980310012005c1058815022e01942de80190b86030c008881f0d62272401082dd00d615d404640658012005c105831f00af207c4e4887d174615bc08a403f87720222019c033010d008659d8b5d16b215d40104033811e00cc37f887d17a900ce04780010066002400b8f3b0886082c01f8057103e0c7c154805d902a045a02bc9c9138e34ac67f8d5f004621f404a915319362e8c586846f08ee075c31c856f014e014c0b7403f800200cc004803f1392207c18f8039055100fe00b820b10fa2e8c2b78815022900ce04780331eca00fc40f8073001100fe0198f6510fa002400b8443007d014e1d7802e807f27246958d5f138e31244d480170416008c5b08bd9161a326c1a581d1102a12d45a381151dfe15f42bd80e2806721f401986ff17a900ce0048073103e00040048815059e0d9c43e8017088627244e38c49012a00cc0008d2b0012005c1058023022a2d1c8a98c9b0aea3bfc23381cd011a07fc8e1803e8067000400480170886))) (q (q (ReplayFast.packedGroup 4 0x4400b8813002a0364035804100ae390c12681c8802b002400b8003080e01d403280010022001e72a80270896133416681c900820114775400180fe000400d8063002201640288015000e016c1a68295102a018400c8001006a004402c80670aea175c0739255003a273c4e382df008e0b846418d1b0976008a003c0150002014400d80a100c600d4008805900ce000c0138025102a101c4098061009601f401b802d0aea175c0738209000e02141218ea305be0b843dd89c7061e346c25d402580020124000887100990056000820b0029006e0008017002b020c02440018002002400888151dea082c4098073103e271c68d887d002200ac05840018002002404380030022009c012806501b200ca000c0110016000400a820b10fe0a9c1038b7514222b8c00b88150bae15d48c58427167a207c07389c9139e271c00e80bb1906346c17080471ba212ec1874015852a00060018027004a01e401d800100aa002c00d80cf0416019400a818d00d1006e0018025007a009c00884011a8203e400d822b088d00ee02e807a800300ec00040438086000203ec1e9000101ee0d3800080f3040c0004075a19e0002035d11f000101a60d68000806300c4000403d807a0002009c0130001019667c800080bb0f1400040398072000202bc67d0001) (ReplayFast.packedGroup 3 0x48c2ba86b112fe0334491800501fe03ca007c0030002002410582210c66002c05981230aea025c0528017033e1ac400782550e0600340c78019002601940798261025e36ac11280ca8033000c000820b044218cc09185750052052c037801f12fa075c0e880cb048202ba007c001001602cc004820b024615d40528017033e1ac400788150086052c036803901990056000821a8007017c000c001002a0144386800300590056000800300ed00460d98420800700440018053010d00460008011007e00047b2804f0006003c0088867036a0002008c001006a1bfc0284001810e01fc0018009080e01d403280270002)) (q (ReplayFast.packedGroup 2 0x194203807501b2072402040038002000c00a818f0222043c09185750166088431980a50d6207c40a580b50182367c05480c700de02f404d89d9130a12a4038897d01d6008401786a7047a0382002c0010012002c007803104aa005c0cf80a5102a063c002814b00260194203800700e9001610580030002) (ReplayFast.packedGroup 1 0x3f80870002003c35d842b0012005c014819f04161f6c0058011000a00340018013004e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2460640 : (runProg 6 (evenMask 217) (s2460640,get4 s2460640 0) p2460640).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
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
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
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
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1324 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1443 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1596 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1597 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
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
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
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
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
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
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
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
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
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
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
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
  intro h58 h59 h64 h112 h115 h122 h123 h125
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2460640 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R u57 Z2924 57),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z900,Z3905,Z900,Z900⟩,⟨Z1561,Z4162,Z1561,Z1561⟩,(R Z2270 u112 112)⟩,⟨⟨(R u71 Z311 71),(R u64 Z3278 64),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1091 70),Z3970,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1722,Z2419⟩,⟨⟨Z529,Z3508,Z529,Z529⟩,⟨(R Z1321 u122 122),Z4034,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1895,Z2650⟩,⟨⟨(R u7 Z697 7),Z3749,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1425,Z4098,Z1425,Z1425⟩,Z2119,Z2777⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u123 Z3086 123),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z954,Z3921,Z954,Z954⟩,Z1582,Z2317⟩,⟨⟨(R u1 Z376 1),Z3328,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1130 7),Z3986,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1751,(R u64 Z2447 64)⟩,⟨⟨Z572,Z3572,Z572,Z572⟩,⟨(R u123 Z1367 123),Z4050,(R u123 Z1367 123),(R u123 Z1367 123)⟩,(R u70 Z1940 70),Z2666⟩,⟨⟨Z735,Z3789,Z735,Z735⟩,⟨(R (R Z1480 u89 89) u125 125),Z4114,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,(R (R Z2167 u105 105) u122 122),Z2797⟩⟩,⟨⟨⟨Z161,(R u64 Z3172 64),Z161,Z161⟩,⟨Z1004,Z3937,Z1004,Z1004⟩,Z1624,Z2340⟩,⟨⟨Z440,Z3380,Z440,Z440⟩,⟨Z1193,Z4002,Z1193,Z1193⟩,Z1824,Z2553⟩,⟨⟨Z609,Z3632,Z609,Z609⟩,⟨Z1388,Z4066,Z1388,Z1388⟩,(R u7 Z1978 7),(R Z2698 u115 115)⟩,⟨⟨(R u1 Z804 1),Z3840,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1510,Z4130,Z1510,Z1510⟩,(R Z2218 u105 105),Z2823⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u123 Z3256 123),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z1051 u69 69),Z3954,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u65 Z1673 65),(R Z2378 u112 112)⟩,⟨⟨Z478,Z3437,Z478,Z478⟩,⟨(R u57 Z1232 57),Z4018,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1850,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u6 Z651 6),Z3707,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1409,(R Z4082 u112 112),Z1409,Z1409⟩,Z2038,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z872,Z3880,Z872,Z872⟩,⟨Z1533,(R Z4146 u112 112),Z1533,Z1533⟩,Z2238,(R u64 Z2867 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u57 Z2928 57),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z907,Z3909,Z907,Z907⟩,⟨Z1565,Z4166,Z1565,Z1565⟩,Z2276⟩,⟨⟨Z315,(R u64 Z3282 64),Z315,Z315⟩,⟨(R u70 Z1099 70),Z3974,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1730,Z2424⟩,⟨⟨Z552,Z3517,Z552,Z552⟩,⟨Z1327,Z4038,Z1327,Z1327⟩,(R Z1903 u69 69),Z2654⟩,⟨⟨(R u7 Z704 7),Z3760,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1450,Z4102,Z1450,Z1450⟩,Z2135,Z2783⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z3104 u122 122) u128 128),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z977,Z3925,Z977,Z977⟩,Z1586,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u65 Z396 65),Z3337,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1146 71),Z3990,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1763,(R u57 Z2490 57)⟩,⟨⟨Z577,Z3578,Z577,Z577⟩,⟨Z1376,Z4054,Z1376,Z1376⟩,(R u70 Z1947 70),Z2686⟩,⟨⟨Z760,Z3803,Z760,Z760⟩,⟨Z1487,Z4118,Z1487,Z1487⟩,Z2179,Z2804⟩⟩,⟨⟨⟨Z187,(R (R (R Z3205 u122 122) u125 125) u128 128),Z187,Z187⟩,⟨Z1022,Z3942,Z1022,Z1022⟩,(R Z1636 u128 128),Z2346⟩,⟨⟨Z451,Z3386,Z451,Z451⟩,⟨Z1200,Z4006,Z1200,Z1200⟩,Z1833,(R Z2562 u58 58)⟩,⟨⟨Z616,Z3642,Z616,Z616⟩,⟨Z1392,Z4070,Z1392,Z1392⟩,(R u71 Z1994 71),Z2707⟩,⟨⟨(R u65 Z824 65),Z3859,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1514,(R Z4134 u115 115),Z1514,Z1514⟩,Z2226,Z2835⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u64 Z3266 64),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1057,Z3958,Z1057,Z1057⟩,Z1695,Z2383⟩,⟨⟨Z490,Z3446,Z490,Z490⟩,⟨Z1283,Z4022,Z1283,Z1283⟩,Z1866,Z2606⟩,⟨⟨(R u70 Z664 70),Z3713,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1413,Z4086,Z1413,Z1413⟩,(R Z2059 u112 112),Z2756⟩,⟨⟨Z878,Z3884,Z878,Z878⟩,⟨Z1537,Z4150,Z1537,Z1537⟩,Z2242,Z2889⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u123 (R u121 Z3029 121) 123),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z916,Z3913,Z916,Z916⟩,Z1570,Z2297⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3317,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1105,Z3978,Z1105,Z1105⟩,Z1741,(R Z2430 u112 112)⟩,⟨⟨Z557,Z3545,Z557,Z557⟩,⟨Z1339,(R Z4042 u115 115),Z1339,Z1339⟩,(R u6 Z1915 6),Z2658⟩,⟨⟨(R u71 Z720 71),Z3776,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1456,Z4106,Z1456,Z1456⟩,(R Z2142 u58 58),Z2787⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u57 Z3112 57),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z989,Z3929,Z989,Z989⟩,Z1595,Z2331⟩,⟨⟨Z421,Z3352,Z421,Z421⟩,⟨(R u71 Z1155 71),Z3994,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1774,(R u57 Z2499 57)⟩,⟨⟨Z583,Z3591,Z583,Z583⟩,⟨Z1380,Z4058,Z1380,Z1380⟩,Z1952,Z2690⟩,⟨⟨Z777,Z3821,Z777,Z777⟩,⟨Z1492,Z4122,Z1492,Z1492⟩,Z2188,Z2811⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R Z3210 u122 122) u128 128),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1034,Z3946,Z1034,Z1034⟩,Z1640,Z2361⟩,⟨⟨Z460,Z3412,Z460,Z460⟩,⟨Z1210,Z4010,Z1210,Z1210⟩,Z1839,(R Z2567 u58 58)⟩,⟨⟨Z625,Z3653,Z625,Z625⟩,⟨Z1400,Z4074,Z1400,Z1400⟩,(R u71 Z2002 71),Z2725⟩,⟨⟨Z849,Z3863,Z849,Z849⟩,⟨Z1519,Z4138,Z1519,Z1519⟩,Z2230,Z2846⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u64 Z3270 64),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u6 Z1071 6),Z3962,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1704,Z2387⟩,⟨⟨Z503,Z3472,Z503,Z503⟩,⟨(R Z1294 u58 58),(R Z4026 u115 115),(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1880,(R Z2616 u59 59)⟩,⟨⟨(R u70 Z673 70),Z3719,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1417,Z4090,Z1417,Z1417⟩,(R u57 Z2072 57),Z2760⟩,⟨⟨Z886,Z3896,Z886,Z886⟩,⟨Z1541,(R Z4154 u115 115),Z1541,Z1541⟩,Z2253,Z2904⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u123 (R Z3050 u115 115) 123),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z929,Z3917,Z929,Z929⟩,Z1576,Z2302⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3321,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1120 7),Z3982,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1745,Z2437⟩,⟨⟨Z565,Z3566,Z565,Z565⟩,⟨(R Z1347 u59 59),Z4046,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u6 Z1924 6),Z2662⟩,⟨⟨(R u71 Z727 71),Z3783,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R (R Z1476 u89 89) u125 125),Z4110,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,Z2158,Z2792⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u57 Z3122 57),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1000,Z3933,Z1000,Z1000⟩,Z1615,Z2335⟩,⟨⟨Z431,Z3373,Z431,Z431⟩,⟨Z1174,Z3998,Z1174,Z1174⟩,Z1799,(R u57 Z2506 57)⟩,⟨⟨Z596,Z3602,Z596,Z596⟩,⟨Z1384,Z4062,Z1384,Z1384⟩,(R u7 Z1973 7),(R Z2694 u115 115)⟩,⟨⟨Z792,Z3833,Z792,Z792⟩,⟨Z1500,(R Z4126 u115 115),Z1500,Z1500⟩,(R Z2195 u59 59),Z2818⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u64 Z3221 64),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1041,Z3950,Z1041,Z1041⟩,(R u1 Z1650 1),Z2372⟩,⟨⟨Z469,Z3424,Z469,Z469⟩,⟨(R u57 Z1225 57),Z4014,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1846,Z2586⟩,⟨⟨(R Z631 u69 69),Z3665,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1405,Z4078,Z1405,Z1405⟩,Z2011,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z860,Z3873,Z860,Z860⟩,⟨Z1525,(R Z4142 u112 112),Z1525,Z1525⟩,Z2234,(R Z2858 u115 115)⟩⟩,⟨⟨⟨(R u71 Z303 71),(R u64 Z3274 64),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1077 6),Z3966,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1715,Z2394⟩,⟨⟨Z522,Z3488,Z522,Z522⟩,⟨(R (R Z1317 u89 89) u122 122),Z4030,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,Z1886,(R Z2620 u59 59)⟩,⟨⟨(R u70 Z679 70),Z3733,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1421,(R Z4094 u112 112),Z1421,Z1421⟩,(R u57 Z2080 57),Z2765⟩,⟨⟨Z895,Z3901,Z895,Z895⟩,⟨Z1549,Z4158,Z1549,Z1549⟩,Z2263,(R Z2909 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u57 Z2925 57),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z902,Z3906,Z902,Z902⟩,⟨Z1562,Z4163,Z1562,Z1562⟩,(R Z2271 u112 112)⟩,⟨⟨(R u71 Z312 71),(R u64 Z3279 64),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1093 70),Z3971,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1724,Z2420⟩,⟨⟨Z549,Z3509,Z549,Z549⟩,⟨Z1322,Z4035,Z1322,Z1322⟩,(R Z1900 u69 69),Z2651⟩,⟨⟨(R u7 Z700 7),Z3756,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1426,Z4099,Z1426,Z1426⟩,Z2122,Z2780⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u123 Z3087 123),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z973,Z3922,Z973,Z973⟩,Z1583,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u1 Z379 1),Z3331,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u71 Z1139 71),Z3987,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1752,(R u64 Z2449 64)⟩,⟨⟨Z574,Z3574,Z574,Z574⟩,⟨(R u123 Z1368 123),Z4051,(R u123 Z1368 123),(R u123 Z1368 123)⟩,(R u70 Z1941 70),Z2667⟩,⟨⟨Z739,Z3791,Z739,Z739⟩,⟨Z1481,(R Z4115 u112 112),Z1481,Z1481⟩,(R (R Z2168 u105 105) u122 122),Z2800⟩⟩,⟨⟨⟨Z162,(R u64 Z3173 64),Z162,Z162⟩,⟨Z1005,Z3938,Z1005,Z1005⟩,Z1627,Z2341⟩,⟨⟨Z442,Z3382,Z442,Z442⟩,⟨Z1194,(R Z4003 u115 115),Z1194,Z1194⟩,Z1825,Z2554⟩,⟨⟨Z610,Z3633,Z610,Z610⟩,⟨Z1389,Z4067,Z1389,Z1389⟩,(R u71 Z1988 71),Z2700⟩,⟨⟨(R u1 Z806 1),Z3841,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1511,Z4131,Z1511,Z1511⟩,Z2223,Z2824⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3257,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z1053 u69 69),Z3955,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u65 Z1679 65),(R Z2379 u112 112)⟩,⟨⟨Z480,Z3439,Z480,Z480⟩,⟨(R u57 Z1234 57),Z4019,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1851,(R Z2593 u122 122)⟩,⟨⟨(R u6 Z653 6),Z3708,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1410,Z4083,Z1410,Z1410⟩,Z2040,Z2753⟩,⟨⟨Z873,Z3881,Z873,Z873⟩,⟨Z1534,(R Z4147 u115 115),Z1534,Z1534⟩,Z2239,(R u64 Z2876 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z909,Z3910,Z909,Z909⟩,⟨Z1566,Z4167,Z1566,Z1566⟩,Z2281⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u64 Z3283 64),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1100 70),Z3975,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1731,Z2425⟩,⟨⟨Z553,Z3519,Z553,Z553⟩,⟨Z1328,Z4039,Z1328,Z1328⟩,Z1905,Z2655⟩,⟨⟨(R u7 Z706 7),Z3762,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1451,Z4103,Z1451,Z1451⟩,(R Z2138 u58 58),Z2784⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u57 Z3106 57),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z978,Z3926,Z978,Z978⟩,Z1587,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u65 Z399 65),Z3339,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1150 71),Z3991,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1768,(R u57 Z2493 57)⟩,⟨⟨Z578,Z3579,Z578,Z578⟩,⟨Z1377,(R Z4055 u112 112),Z1377,Z1377⟩,(R u70 Z1949 70),Z2687⟩,⟨⟨Z763,Z3805,Z763,Z763⟩,⟨Z1488,Z4119,Z1488,Z1488⟩,Z2181,Z2806⟩⟩,⟨⟨⟨Z188,(R (R (R Z3206 u122 122) u125 125) u128 128),Z188,Z188⟩,⟨(R Z1025 u5 5),Z3943,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R Z1637 u128 128),Z2348⟩,⟨⟨Z453,Z3388,Z453,Z453⟩,⟨Z1202,Z4007,Z1202,Z1202⟩,Z1836,(R Z2563 u58 58)⟩,⟨⟨Z618,Z3644,Z618,Z618⟩,⟨Z1393,(R Z4071 u115 115),Z1393,Z1393⟩,(R u71 Z1997 71),Z2710⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3860,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1516,Z4135,Z1516,Z1516⟩,Z2227,Z2836⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u64 Z3267 64),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u6 Z1065 6),Z3959,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1696,Z2384⟩,⟨⟨Z493,Z3451,Z493,Z493⟩,⟨(R Z1291 u58 58),Z4023,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1869,Z2610⟩,⟨⟨(R u70 Z667 70),Z3715,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1414,Z4087,Z1414,Z1414⟩,(R Z2061 u112 112),Z2757⟩,⟨⟨Z880,Z3886,Z880,Z880⟩,⟨Z1538,Z4151,Z1538,Z1538⟩,Z2243,Z2892⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u123 (R u121 Z3037 121) 123),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z919,Z3914,Z919,Z919⟩,Z1571,Z2299⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3318,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1110,Z3979,Z1110,Z1110⟩,Z1742,(R Z2431 u112 112)⟩,⟨⟨Z560,Z3548,Z560,Z560⟩,⟨(R Z1344 u59 59),Z4043,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u6 Z1918 6),Z2659⟩,⟨⟨(R u71 Z721 71),Z3778,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1457,(R Z4107 u115 115),Z1457,Z1457⟩,(R Z2143 u58 58),Z2788⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u57 Z3116 57),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z990,Z3930,Z990,Z990⟩,(R u64 Z1596 64),Z2332⟩,⟨⟨Z424,Z3353,Z424,Z424⟩,⟨(R u71 Z1156 71),Z3995,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1777,(R u57 Z2502 57)⟩,⟨⟨Z586,Z3593,Z586,Z586⟩,⟨Z1381,Z4059,Z1381,Z1381⟩,Z1958,Z2691⟩,⟨⟨(R Z787 u112 112),Z3823,(R Z787 u112 112),(R Z787 u112 112)⟩,⟨Z1493,Z4123,Z1493,Z1493⟩,(R Z2191 u59 59),Z2812⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3211,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1035,Z3947,Z1035,Z1035⟩,(R u1 Z1644 1),Z2362⟩,⟨⟨Z463,Z3413,Z463,Z463⟩,⟨Z1212,Z4011,Z1212,Z1212⟩,Z1841,Z2579⟩,⟨⟨(R Z627 u69 69),Z3656,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1402,Z4075,Z1402,Z1402⟩,(R u71 Z2003 71),Z2729⟩,⟨⟨Z854,Z3864,Z854,Z854⟩,⟨Z1520,Z4139,Z1520,Z1520⟩,Z2231,Z2847⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R u64 Z3271 64),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1073 6),(R Z3963 u112 112),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1705,Z2388⟩,⟨⟨Z506,Z3477,Z506,Z506⟩,⟨(R Z1295 u58 58),Z4027,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1881,Z2617⟩,⟨⟨(R u70 Z674 70),Z3721,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1418,Z4091,Z1418,Z1418⟩,(R u57 Z2074 57),Z2761⟩,⟨⟨Z889,Z3897,Z889,Z889⟩,⟨Z1545,(R Z4155 u115 115),Z1545,Z1545⟩,Z2257,(R Z2906 u128 128)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3052,Z35,Z35⟩,⟨(R Z949 u115 115),Z3918,(R Z949 u115 115),(R Z949 u115 115)⟩,Z1578,Z2304⟩,⟨⟨Z368,Z3323,Z368,Z368⟩,⟨(R u7 Z1124 7),Z3983,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1746,(R u64 Z2438 64)⟩,⟨⟨Z566,Z3568,Z566,Z566⟩,⟨(R Z1348 u59 59),Z4047,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u6 Z1925 6),Z2663⟩,⟨⟨(R u71 Z729 71),Z3784,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R (R Z1477 u89 89) u125 125),Z4111,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,Z2161,Z2793⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u57 Z3123 57),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1001,Z3934,Z1001,Z1001⟩,Z1616,Z2336⟩,⟨⟨Z433,Z3375,Z433,Z433⟩,⟨Z1187,(R Z3999 u112 112),Z1187,Z1187⟩,Z1803,Z2541⟩,⟨⟨Z599,Z3610,Z599,Z599⟩,⟨Z1385,Z4063,Z1385,Z1385⟩,(R u7 Z1974 7),(R Z2695 u115 115)⟩,⟨⟨(R u1 Z795 1),Z3835,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1505,Z4127,Z1505,Z1505⟩,(R Z2196 u59 59),Z2819⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z3237 u59 59),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1043,Z3951,Z1043,Z1043⟩,(R u1 Z1653 1),Z2374⟩,⟨⟨Z472,Z3427,Z472,Z472⟩,⟨(R u57 Z1226 57),Z4015,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1847,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z633,Z3670,Z633,Z633⟩,⟨Z1406,Z4079,Z1406,Z1406⟩,Z2016,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z863,Z3874,Z863,Z863⟩,⟨Z1526,(R Z4143 u112 112),Z1526,Z1526⟩,Z2235,Z2859⟩⟩,⟨⟨⟨(R u71 Z308 71),(R u64 Z3275 64),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1079,(R Z3967 u115 115),Z1079,Z1079⟩,Z1716,Z2395⟩,⟨⟨Z525,Z3495,Z525,Z525⟩,⟨(R (R Z1318 u89 89) u122 122),Z4031,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,Z1889,Z2647⟩,⟨⟨Z686,Z3735,Z686,Z686⟩,⟨Z1422,Z4095,Z1422,Z1422⟩,(R u57 Z2081 57),Z2766⟩,⟨⟨Z896,Z3902,Z896,Z896⟩,⟨Z1550,Z4159,Z1550,Z1550⟩,Z2264,(R Z2910 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u57 Z2926 57),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z903,Z3907,Z903,Z903⟩,⟨Z1563,Z4164,Z1563,Z1563⟩,(R Z2272 u112 112)⟩,⟨⟨(R u71 Z313 71),(R u64 Z3280 64),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1095 70),Z3972,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1725,Z2421⟩,⟨⟨Z550,Z3512,Z550,Z550⟩,⟨Z1324,Z4036,Z1324,Z1324⟩,(R Z1901 u69 69),Z2652⟩,⟨⟨(R u7 Z701 7),Z3758,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1428,Z4100,Z1428,Z1428⟩,Z2126,Z2781⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u123 Z3088 123),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z975,(R Z3923 u112 112),Z975,Z975⟩,Z1584,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u1 Z382 1),Z3333,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u71 Z1142 71),Z3988,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1754,Z2450⟩,⟨⟨Z575,Z3575,Z575,Z575⟩,⟨(R Z1369 u89 89),Z4052,(R Z1369 u89 89),(R Z1369 u89 89)⟩,(R u70 Z1944 70),Z2684⟩,⟨⟨Z752,Z3792,Z752,Z752⟩,⟨Z1482,Z4116,Z1482,Z1482⟩,(R Z2169 u122 122),Z2801⟩⟩,⟨⟨⟨Z163,(R Z3183 u58 58),Z163,Z163⟩,⟨Z1013,Z3940,Z1013,Z1013⟩,Z1634,Z2342⟩,⟨⟨Z443,Z3384,Z443,Z443⟩,⟨Z1196,(R Z4004 u115 115),Z1196,Z1196⟩,Z1828,Z2557⟩,⟨⟨Z612,Z3635,Z612,Z612⟩,⟨Z1390,Z4068,Z1390,Z1390⟩,(R u71 Z1991 71),Z2702⟩,⟨⟨Z814,Z3854,Z814,Z814⟩,⟨Z1512,(R Z4132 u112 112),Z1512,Z1512⟩,Z2224,Z2830⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z3261 u125 125) u128 128),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1054 u69 69),Z3956,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R (R Z1687 u105 105) u113 113),(R Z2381 u112 112)⟩,⟨⟨Z481,Z3441,Z481,Z481⟩,⟨(R u57 Z1235 57),Z4020,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1852,Z2597⟩,⟨⟨Z656,Z3710,Z656,Z656⟩,⟨Z1411,(R Z4084 u115 115),Z1411,Z1411⟩,Z2043,Z2754⟩,⟨⟨Z875,Z3882,Z875,Z875⟩,⟨Z1535,Z4148,Z1535,Z1535⟩,Z2240,Z2886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u123 (R u121 Z3026 121) 123),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z911,Z3911,Z911,Z911⟩,Z1567,Z2283⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u64 Z3284 64),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1102 70),Z3976,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1733,Z2427⟩,⟨⟨Z554,Z3524,Z554,Z554⟩,⟨Z1330,(R Z4040 u112 112),Z1330,Z1330⟩,(R u6 Z1912 6),Z2656⟩,⟨⟨(R u71 Z714 71),Z3763,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1452,Z4104,Z1452,Z1452⟩,(R Z2140 u58 58),Z2785⟩⟩,⟨⟨⟨Z88,(R u57 Z3110 57),Z88,Z88⟩,⟨Z984,(R Z3927 u115 115),Z984,Z984⟩,Z1589,Z2329⟩,⟨⟨(R u65 Z405 65),Z3341,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1152 71),Z3992,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1769,(R u57 Z2496 57)⟩,⟨⟨Z579,Z3582,Z579,Z579⟩,⟨Z1378,Z4056,Z1378,Z1378⟩,(R u70 Z1950 70),Z2688⟩,⟨⟨Z768,Z3806,Z768,Z768⟩,⟨Z1490,Z4120,Z1490,Z1490⟩,Z2183,Z2807⟩⟩,⟨⟨⟨Z189,(R (R (R Z3207 u122 122) u125 125) u128 128),Z189,Z189⟩,⟨(R Z1027 u5 5),Z3944,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1638 u128 128),Z2353⟩,⟨⟨Z457,Z3390,Z457,Z457⟩,⟨Z1204,Z4008,Z1204,Z1204⟩,Z1837,(R Z2565 u58 58)⟩,⟨⟨Z619,Z3651,Z619,Z619⟩,⟨Z1394,Z4072,Z1394,Z1394⟩,(R u71 Z1999 71),Z2721⟩,⟨⟨Z845,Z3861,Z845,Z845⟩,⟨Z1517,Z4136,Z1517,Z1517⟩,Z2228,Z2840⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u64 Z3268 64),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u6 Z1067 6),Z3960,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1698,Z2385⟩,⟨⟨Z495,Z3469,Z495,Z495⟩,⟨(R Z1292 u58 58),(R Z4024 u112 112),(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R Z1874 u5 5),Z2613⟩,⟨⟨(R u70 Z668 70),Z3716,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1415,Z4088,Z1415,Z1415⟩,(R u57 Z2067 57),Z2758⟩,⟨⟨Z882,Z3888,Z882,Z882⟩,⟨Z1539,Z4152,Z1539,Z1539⟩,Z2251,Z2898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u123 (R u121 Z3038 121) 123),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z925,Z3915,Z925,Z925⟩,Z1573,Z2300⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3319,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z1116 7),Z3980,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1743,(R Z2432 u112 112)⟩,⟨⟨Z561,Z3563,Z561,Z561⟩,⟨(R Z1345 u59 59),Z4044,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u6 Z1920 6),Z2660⟩,⟨⟨(R u71 Z723 71),Z3780,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1462,Z4108,Z1462,Z1462⟩,Z2154,Z2790⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u57 Z3117 57),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z998,Z3931,Z998,Z998⟩,(R u64 Z1597 64),Z2333⟩,⟨⟨Z425,Z3355,Z425,Z425⟩,⟨Z1158,Z3996,Z1158,Z1158⟩,(R Z1796 u115 115),(R u57 Z2503 57)⟩,⟨⟨Z587,Z3596,Z587,Z587⟩,⟨Z1382,Z4060,Z1382,Z1382⟩,(R u7 Z1965 7),Z2692⟩,⟨⟨(R Z789 u112 112),Z3824,(R Z789 u112 112),(R Z789 u112 112)⟩,⟨Z1494,(R Z4124 u112 112),Z1494,Z1494⟩,(R Z2193 u59 59),Z2813⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u64 Z3219 64),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1037,Z3948,Z1037,Z1037⟩,(R u1 Z1647 1),Z2363⟩,⟨⟨Z466,Z3415,Z466,Z466⟩,⟨(R u57 Z1220 57),Z4012,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1842,Z2580⟩,⟨⟨(R Z628 u69 69),Z3658,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1403,Z4076,Z1403,Z1403⟩,(R u71 Z2004 71),Z2730⟩,⟨⟨Z856,Z3866,Z856,Z856⟩,⟨Z1522,(R Z4140 u112 112),Z1522,Z1522⟩,Z2232,(R Z2855 u115 115)⟩⟩,⟨⟨⟨(R u71 Z301 71),(R u64 Z3272 64),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1074 6),(R Z3964 u112 112),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1707,Z2389⟩,⟨⟨Z507,Z3483,Z507,Z507⟩,⟨Z1307,Z4028,Z1307,Z1307⟩,Z1883,(R Z2618 u59 59)⟩,⟨⟨(R u70 Z676 70),Z3722,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1419,Z4092,Z1419,Z1419⟩,(R u57 Z2076 57),Z2762⟩,⟨⟨Z892,Z3898,Z892,Z892⟩,⟨Z1546,(R Z4156 u115 115),Z1546,Z1546⟩,Z2258,(R Z2907 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u64 Z3070 64),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z950 u115 115),Z3919,(R Z950 u115 115),(R Z950 u115 115)⟩,Z1579,Z2306⟩,⟨⟨(R u1 Z370 1),Z3325,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1127 7),Z3984,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1748,(R u64 Z2441 64)⟩,⟨⟨Z567,Z3569,Z567,Z567⟩,⟨Z1365,Z4048,Z1365,Z1365⟩,(R u70 Z1935 70),Z2664⟩,⟨⟨(R u71 Z730 71),Z3786,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R Z1478 u125 125),Z4112,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R (R Z2164 u105 105) u122 122),Z2794⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u57 Z3124 57),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1002,Z3935,Z1002,Z1002⟩,Z1618,Z2337⟩,⟨⟨Z434,Z3376,Z434,Z434⟩,⟨Z1190,(R Z4000 u112 112),Z1190,Z1190⟩,Z1820,Z2547⟩,⟨⟨(R Z601 u5 5),Z3613,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1386,Z4064,Z1386,Z1386⟩,(R u7 Z1976 7),(R Z2696 u115 115)⟩,⟨⟨(R u1 Z798 1),Z3837,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1508,Z4128,Z1508,Z1508⟩,(R u123 Z2206 123),Z2820⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u123 Z3254 123),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1045,Z3952,Z1045,Z1045⟩,(R u1 Z1659 1),(R Z2376 u112 112)⟩,⟨⟨Z474,Z3432,Z474,Z474⟩,⟨(R u57 Z1229 57),Z4016,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1848,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u6 Z638 6),Z3689,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1407,Z4080,Z1407,Z1407⟩,Z2028,(R Z2750 u125 125)⟩,⟨⟨Z866,Z3875,Z866,Z866⟩,⟨Z1528,(R Z4144 u112 112),Z1528,Z1528⟩,Z2236,(R u64 Z2861 64)⟩⟩,⟨⟨⟨(R u71 Z309 71),(R u64 Z3276 64),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1086 70),(R Z3968 u115 115),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1720,Z2399⟩,⟨⟨Z526,Z3496,Z526,Z526⟩,⟨(R (R Z1319 u89 89) u122 122),Z4032,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,Z1890,Z2648⟩,⟨⟨(R u7 Z688 7),Z3737,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1423,(R Z4096 u115 115),Z1423,Z1423⟩,(R u57 Z2083 57),Z2770⟩,⟨⟨Z897,Z3903,Z897,Z897⟩,⟨Z1553,Z4160,Z1553,Z1553⟩,Z2265,(R Z2911 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R u57 Z2927 57),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z905,Z3908,Z905,Z905⟩,⟨Z1564,Z4165,Z1564,Z1564⟩,(R Z2274 u112 112)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u64 Z3281 64),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1097 70),Z3973,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1727,Z2422⟩,⟨⟨Z551,Z3515,Z551,Z551⟩,⟨Z1325,Z4037,Z1325,Z1325⟩,(R Z1902 u69 69),Z2653⟩,⟨⟨(R u7 Z703 7),Z3759,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1443,Z4101,Z1443,Z1443⟩,Z2132,Z2782⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3098,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z976,(R Z3924 u112 112),Z976,Z976⟩,Z1585,(R Z2326 u125 125)⟩,⟨⟨Z391,Z3335,Z391,Z391⟩,⟨(R u71 Z1144 71),Z3989,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1760,Z2457⟩,⟨⟨Z576,Z3577,Z576,Z576⟩,⟨Z1375,Z4053,Z1375,Z1375⟩,(R u70 Z1946 70),Z2685⟩,⟨⟨Z758,Z3801,Z758,Z758⟩,⟨Z1486,(R Z4117 u115 115),Z1486,Z1486⟩,Z2170,Z2802⟩⟩,⟨⟨⟨Z164,Z3204,Z164,Z164⟩,⟨Z1019,Z3941,Z1019,Z1019⟩,(R Z1635 u128 128),Z2345⟩,⟨⟨Z450,Z3385,Z450,Z450⟩,⟨Z1198,Z4005,Z1198,Z1198⟩,Z1830,Z2560⟩,⟨⟨Z613,Z3641,Z613,Z613⟩,⟨Z1391,(R Z4069 u112 112),Z1391,Z1391⟩,(R u71 Z1993 71),Z2703⟩,⟨⟨(R u65 Z821 65),Z3858,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1513,Z4133,Z1513,Z1513⟩,Z2225,Z2834⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u64 Z3265 64),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1056 u69 69),Z3957,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1693,Z2382⟩,⟨⟨Z484,Z3445,Z484,Z484⟩,⟨Z1269,Z4021,Z1269,Z1269⟩,Z1860,Z2604⟩,⟨⟨(R u70 Z661 70),Z3712,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1412,Z4085,Z1412,Z1412⟩,Z2049,Z2755⟩,⟨⟨Z876,Z3883,Z876,Z876⟩,⟨Z1536,Z4149,Z1536,Z1536⟩,Z2241,Z2888⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u123 (R u121 Z3028 121) 123),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z913,Z3912,Z913,Z913⟩,Z1569,Z2285⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u64 Z3286 64),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1103 70),Z3977,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1736,(R Z2429 u112 112)⟩,⟨⟨Z556,Z3534,Z556,Z556⟩,⟨Z1336,Z4041,Z1336,Z1336⟩,(R u6 Z1914 6),Z2657⟩,⟨⟨(R u71 Z717 71),Z3775,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1453,(R Z4105 u112 112),Z1453,Z1453⟩,(R Z2141 u58 58),Z2786⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u57 Z3111 57),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z986,(R Z3928 u115 115),Z986,Z986⟩,Z1590,Z2330⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3351,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u71 Z1153 71),Z3993,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1773,(R u57 Z2497 57)⟩,⟨⟨Z580,Z3589,Z580,Z580⟩,⟨Z1379,(R Z4057 u115 115),Z1379,Z1379⟩,(R u70 Z1951 70),Z2689⟩,⟨⟨Z771,Z3817,Z771,Z771⟩,⟨Z1491,Z4121,Z1491,Z1491⟩,Z2185,Z2808⟩⟩,⟨⟨⟨Z190,(R (R Z3209 u122 122) u125 125),Z190,Z190⟩,⟨Z1032,Z3945,Z1032,Z1032⟩,(R Z1639 u128 128),Z2360⟩,⟨⟨Z459,Z3410,Z459,Z459⟩,⟨Z1207,Z4009,Z1207,Z1207⟩,Z1838,(R Z2566 u58 58)⟩,⟨⟨Z622,Z3652,Z622,Z622⟩,⟨Z1395,Z4073,Z1395,Z1395⟩,(R u71 Z2000 71),Z2722⟩,⟨⟨Z847,Z3862,Z847,Z847⟩,⟨Z1518,Z4137,Z1518,Z1518⟩,Z2229,Z2841⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u64 Z3269 64),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u6 Z1069 6),Z3961,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1701,Z2386⟩,⟨⟨Z501,Z3470,Z501,Z501⟩,⟨(R Z1293 u58 58),Z4025,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R Z1875 u5 5),(R Z2615 u59 59)⟩,⟨⟨(R u70 Z670 70),Z3718,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1416,Z4089,Z1416,Z1416⟩,(R u57 Z2070 57),Z2759⟩,⟨⟨Z884,Z3890,Z884,Z884⟩,⟨Z1540,(R Z4153 u115 115),Z1540,Z1540⟩,Z2252,Z2901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u123 (R u121 Z3041 121) 123),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z926,Z3916,Z926,Z926⟩,Z1575,Z2301⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3320,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1118 7),Z3981,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1744,(R Z2433 u112 112)⟩,⟨⟨Z564,Z3564,Z564,Z564⟩,⟨(R Z1346 u59 59),Z4045,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u6 Z1921 6),Z2661⟩,⟨⟨(R u71 Z726 71),Z3782,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1468,Z4109,Z1468,Z1468⟩,Z2156,Z2791⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u57 Z3118 57),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z999,Z3932,Z999,Z999⟩,Z1614,Z2334⟩,⟨⟨Z428,Z3372,Z428,Z428⟩,⟨Z1163,Z3997,Z1163,Z1163⟩,(R Z1798 u115 115),(R u57 Z2505 57)⟩,⟨⟨Z590,Z3598,Z590,Z590⟩,⟨Z1383,Z4061,Z1383,Z1383⟩,(R u7 Z1971 7),Z2693⟩,⟨⟨(R Z791 u112 112),Z3830,(R Z791 u112 112),(R Z791 u112 112)⟩,⟨Z1499,Z4125,Z1499,Z1499⟩,(R Z2194 u59 59),Z2817⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u64 Z3220 64),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1039,Z3949,Z1039,Z1039⟩,(R u1 Z1649 1),Z2365⟩,⟨⟨Z468,Z3417,Z468,Z468⟩,⟨(R u57 Z1223 57),Z4013,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1843,Z2583⟩,⟨⟨(R Z630 u69 69),Z3663,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1404,Z4077,Z1404,Z1404⟩,Z2005,Z2736⟩,⟨⟨Z858,Z3868,Z858,Z858⟩,⟨Z1523,(R (R Z4141 u112 112) u115 115),Z1523,Z1523⟩,Z2233,(R Z2857 u115 115)⟩⟩,⟨⟨⟨(R u71 Z302 71),(R u64 Z3273 64),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1076 6),Z3965,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1710,Z2393⟩,⟨⟨Z510,Z3486,Z510,Z510⟩,⟨Z1312,Z4029,Z1312,Z1312⟩,Z1884,(R Z2619 u59 59)⟩,⟨⟨(R u70 Z677 70),Z3724,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1420,Z4093,Z1420,Z1420⟩,(R u57 Z2078 57),Z2764⟩,⟨⟨Z894,Z3900,Z894,Z894⟩,⟨Z1547,(R Z4157 u115 115),Z1547,Z1547⟩,Z2259,Z2908⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z3076 u58 58) u59 59),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z951,Z3920,Z951,Z951⟩,Z1581,Z2311⟩,⟨⟨(R u1 Z373 1),Z3327,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1129 7),Z3985,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1749,Z2442⟩,⟨⟨Z569,Z3570,Z569,Z569⟩,⟨(R u123 Z1366 123),Z4049,(R u123 Z1366 123),(R u123 Z1366 123)⟩,(R u70 Z1938 70),Z2665⟩,⟨⟨(R u71 Z732 71),Z3787,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R (R Z1479 u89 89) u125 125),Z4113,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,(R (R Z2166 u105 105) u122 122),Z2796⟩⟩,⟨⟨⟨Z141,Z3158,Z141,Z141⟩,⟨Z1003,Z3936,Z1003,Z1003⟩,Z1621,Z2339⟩,⟨⟨Z437,Z3378,Z437,Z437⟩,⟨Z1191,Z4001,Z1191,Z1191⟩,Z1823,Z2548⟩,⟨⟨(R Z602 u5 5),Z3620,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1387,Z4065,Z1387,Z1387⟩,(R u7 Z1977 7),(R Z2697 u115 115)⟩,⟨⟨(R u1 Z802 1),Z3839,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1509,Z4129,Z1509,Z1509⟩,(R u123 Z2216 123),Z2821⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u123 Z3255 123),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1048,Z3953,Z1048,Z1048⟩,(R u65 Z1670 65),(R Z2377 u112 112)⟩,⟨⟨Z477,Z3433,Z477,Z477⟩,⟨(R u57 Z1231 57),Z4017,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1849,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u6 Z650 6),Z3690,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1408,Z4081,Z1408,Z1408⟩,Z2034,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z868,Z3876,Z868,Z868⟩,⟨Z1532,(R Z4145 u112 112),Z1532,Z1532⟩,Z2237,Z2863⟩⟩,⟨⟨⟨(R u71 Z310 71),(R u64 Z3277 64),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1089 70),Z3969,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1721,Z2401⟩,⟨⟨Z527,Z3500,Z527,Z527⟩,⟨(R (R Z1320 u89 89) u122 122),Z4033,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,Z1892,Z2649⟩,⟨⟨(R u7 Z694 7),Z3739,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1424,Z4097,Z1424,Z1424⟩,Z2117,Z2771⟩,⟨⟨Z898,Z3904,Z898,Z898⟩,⟨Z1558,Z4161,Z1558,Z1558⟩,Z2269,(R u57 Z2923 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2460640 ok2460640)
