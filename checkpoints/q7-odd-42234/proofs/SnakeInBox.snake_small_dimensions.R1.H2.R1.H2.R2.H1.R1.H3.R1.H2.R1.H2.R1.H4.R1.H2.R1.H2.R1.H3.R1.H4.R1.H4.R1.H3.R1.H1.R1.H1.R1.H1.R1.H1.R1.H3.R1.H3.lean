import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2467552 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 59930565173291) (lf 286739) (lf 286739)) (node (lf 93469629776035) (lf 3326245) (lf 93469629776035) (lf 93469629776035)) (node (lf 855787295844155546) (lf 119858042454056) (lf 855787295844155546) (lf 855787295844155546)) (lf 101553901283135817486237712)) (node (node (lf 270353) (lf 132507192090855) (lf 270353) (lf 270353)) (node (lf 128104984289417) (lf 3293515) (lf 128104984289417) (lf 128104984289417)) (node (lf 1144019321196232862) (lf 128657088397396) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 136903762026649)) (node (node (lf 1253401) (lf 8121024568) (lf 1253401) (lf 1253401)) (node (lf 11879702699) (lf 3391859) (lf 11879702699) (lf 11879702699)) (lf 125907840344261) (lf 9371950412022486253726)) (node (node (lf 10805813397) (lf 9482770506746634698944) (lf 10805813397) (lf 10805813397)) (node (lf 3825623063) (lf 15033491552) (lf 3825623063) (lf 3825623063)) (lf 12175256455500821782594) (lf 13208364209916567371846))) (node (node (node (lf 303109) (lf 68727060930667) (lf 303109) (lf 303109)) (node (lf 99517413499043) (lf 3211569) (lf 99517413499043) (lf 99517413499043)) (node (lf 68723839311917) (lf 125356405981236) (lf 68723839311917) (lf 68723839311917)) (lf 5839167571)) (node (node (lf 82814444134824463330082835) (lf 8855513644349823500462) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 96218878664867) (lf 3473751) (lf 96218878664867) (lf 96218878664867)) (node (lf 141300197744825) (lf 126458467762266) (lf 141300197744825) (lf 141300197744825)) (lf 14967070875)) (node (node (lf 101715631349909) (lf 8389615707) (lf 101715631349909) (lf 101715631349909)) (node (lf 62125695672361) (lf 3506557) (lf 62125695672361) (lf 62125695672361)) (lf 98530627489893313900199942) (lf 141302345490593)) (node (node (lf 86441664369572614550798358) (lf 3547567) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8120639541) (lf 10201735192) (lf 8120639541) (lf 8120639541)) (lf 5436448843) (lf 66528037642343))) (node (node (node (lf 79790579942186610048679940) (lf 110016824881924623630434348) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 56628003282983) (lf 3391803) (lf 56628003282983) (lf 56628003282983)) (node (lf 106115557138589) (lf 131953878499386) (lf 106115557138589) (lf 106115557138589)) (lf 14564368581)) (node (node (lf 83418980732527781374738436) (lf 132507192074417) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3288703019) (lf 3490145) (lf 3288703019) (lf 3288703019)) (node (lf 1597507) (lf 136354743648356) (lf 1597507) (lf 1597507)) (lf 16980385949)) (node (node (lf 32437539397651) (lf 140754468831420) (lf 32437539397651) (lf 32437539397651)) (node (lf 8855234388183685070992) (lf 15033475168) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 44535120437257) (lf 7181459523)) (node (node (lf 53330676293663) (lf 3293455) (lf 53330676293663) (lf 53330676293663)) (node (lf 66524279021593) (lf 15435874321) (lf 66524279021593) (lf 66524279021593)) (lf 1941709) (lf 108807751456828358694338600))) (node (node (node (lf 918828892453732484) (lf 139104127590605) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 89464347826477860678582308) (lf 3178821) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 4362592303) (lf 116561655005256) (lf 4362592303) (lf 4362592303)) (lf 14430036119)) (node (node (lf 47830433718291) (lf 1007715) (lf 47830433718291) (lf 47830433718291)) (node (lf 12684992677) (lf 3359083) (lf 12684992677) (lf 12684992677)) (node (lf 55530236715075) (lf 17047683192) (lf 55530236715075) (lf 55530236715075)) (lf 52232909938719)) (node (node (lf 120409073901723) (lf 141304358904033) (lf 120409073901723) (lf 120409073901723)) (node (lf 33538930286613) (lf 11274616839) (lf 33538930286613) (lf 33538930286613)) (lf 128107668906181) (lf 128108474179749)) (node (node (lf 7084274890716363292816) (lf 3162395) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 1531963) (lf 117657945423896) (lf 1531963) (lf 1531963)) (lf 13893198023) (lf 136904835899561)))) (node (node (node (node (lf 1204357) (lf 109412288176133265261412394) (lf 1204357) (lf 1204357)) (node (lf 29140078338083) (lf 3457321) (lf 29140078338083) (lf 29140078338083)) (node (lf 35738222026805) (lf 128654135607336) (lf 35738222026805) (lf 35738222026805)) (lf 132505178595533)) (node (node (lf 1319057) (lf 140203907735783) (lf 1319057) (lf 1319057)) (node (lf 8560081976655523119240) (lf 3211601) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 35738356162593) (lf 17047388244) (lf 35738356162593) (lf 35738356162593)) (lf 136903761928345)) (node (node (lf 84626873552489231146975240) (lf 17249018089) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 11745452199) (lf 3539315) (lf 11745452199) (lf 11745452199)) (lf 8412634141899923931268) (lf 1585320401457250336)) (node (node (lf 1286293) (lf 3187075) (lf 1286293) (lf 1286293)) (node (lf 4228276263) (lf 15436144742) (lf 4228276263) (lf 4228276263)) (lf 120410416455883) (lf 13208364209366475784230))) (node (node (node (lf 1351813) (lf 59930565189709) (lf 1351813) (lf 1351813)) (node (lf 125905692598437) (lf 3391797) (lf 125905692598437) (lf 125905692598437)) (node (lf 95507501207548606221221916) (lf 136351522422836) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 6107619411)) (node (node (lf 84672462880915) (lf 62129856946257) (lf 84672462880915) (lf 84672462880915)) (node (lf 129204227498147) (lf 3391835) (lf 129204227498147) (lf 129204227498147)) (node (lf 141300197728441) (lf 138553095848026) (lf 141300197728441) (lf 141300197728441)) (lf 15101288653)) (node (node (lf 119309428007061) (lf 8255135803) (lf 119309428007061) (lf 119309428007061)) (node (lf 91882494582086001678942224) (lf 10201636888) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 127007083520195) (lf 15101206689)) (node (node (lf 14966595743) (lf 3227913) (lf 14966595743) (lf 14966595743)) (node (lf 3825541145) (lf 12080783412) (lf 3825541145) (lf 3825541145)) (lf 7315529805) (lf 66527500754985))) (node (node (node (lf 6198790635083801870468) (lf 132507057873101) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 6912598055) (lf 3277117) (lf 6912598055) (lf 6912598055)) (node (lf 139100905971885) (lf 109964048269376) (lf 139100905971885) (lf 139100905971885)) (lf 118761551593620)) (node (node (lf 99516339626131) (lf 141303419347153) (lf 99516339626131) (lf 99516339626131)) (node (lf 7315267629) (lf 3391845) (lf 7315267629) (lf 7315267629)) (node (lf 6644342851) (lf 131956831289446) (lf 6644342851) (lf 6644342851)) (lf 1008926177527169180)) (node (node (lf 50031738707987) (lf 141304358887615) (lf 50031738707987) (lf 50031738707987)) (node (lf 3959857203) (lf 15436128358) (lf 3959857203) (lf 3959857203)) (lf 12101532530700077023240) (lf 59930162520101)) (node (node (lf 53330676293657) (lf 3522835) (lf 53330676293657) (lf 53330676293657)) (node (lf 101716973658265) (lf 16107315312) (lf 101716973658265) (lf 101716973658265)) (lf 6376005711) (lf 128108608659657))) (node (node (node (lf 9961593105864873607174) (lf 8855504637150434525356) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 97318121824421) (lf 3162439) (lf 97318121824421) (lf 97318121824421)) (node (lf 11732417495893935505438) (lf 125357748158536) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 136903762043093)) (node (node (lf 47830836371475) (lf 811059) (lf 47830836371475) (lf 47830836371475)) (node (lf 1433647) (lf 3506539) (lf 1433647) (lf 1433647)) (lf 55530505183301) (lf 140202833862875)) (node (node (lf 981886983952629915) (lf 141304224751841) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 11363464596172608782356) (lf 12482723847) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 8560262142083443769540) (lf 1062977070777794724)) (node (node (lf 8265006124671490523280) (lf 3490077) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 67624059232299) (lf 126454038577176) (lf 67624059232299) (lf 67624059232299)) (lf 16040714439) (lf 132506789159081)))) (node (node (node (node (lf 1335431) (lf 131407411765419) (lf 1335431) (lf 1335431)) (node (lf 55528357437477) (lf 3195179) (lf 55528357437477) (lf 55528357437477)) (node (lf 33539064504365) (lf 17047027752) (lf 33539064504365) (lf 33539064504365)) (lf 123709085556937)) (node (node (lf 1543675923) (lf 140203907735727) (lf 1543675923) (lf 1543675923)) (node (lf 1400875) (lf 3391829) (lf 1400875) (lf 1400875)) (node (lf 11806208975238779568160) (lf 126458199326806) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 9150562459341049888920)) (node (node (lf 10330428900450345582600) (lf 16712016057) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 16040452263) (lf 3187075) (lf 16040452263) (lf 16040452263)) (lf 47833655337027) (lf 193520556703776)) (node (node (lf 2214846487) (lf 3260675) (lf 2214846487) (lf 2214846487)) (node (lf 1396149973103820822) (lf 16107233392) (lf 1396149973103820822) (lf 1396149973103820822)) (lf 129207314784459) (lf 131407143297191))) (node (node (node (lf 319495) (lf 68727060930661) (lf 319495) (lf 319495)) (node (lf 8412490009117514285188) (lf 3522869) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 106115557187741) (lf 109963645616186) (lf 106115557187741) (lf 106115557187741)) (lf 6107586579)) (node (node (lf 29139004465171) (lf 13577312605488510992432) (lf 29139004465171) (lf 29139004465171)) (node (lf 129205167055019) (lf 3211615) (lf 129205167055019) (lf 129205167055019)) (node (lf 141300197695665) (lf 128657893703776) (lf 141300197695665) (lf 141300197695665)) (lf 16980336853)) (node (node (lf 7969714099905612644488) (lf 1711436586065690684) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 106114751783081) (lf 12885426181) (lf 106114751783081) (lf 106114751783081)) (lf 8486430125394151096454) (lf 9445746397715736690848)) (node (node (lf 12819095703) (lf 3244301) (lf 12819095703) (lf 12819095703)) (node (lf 35737953542169) (lf 13422960712) (lf 35737953542169) (lf 35737953542169)) (lf 13758980293) (lf 62129454227497))) (node (node (node (lf 630813) (lf 130307900350637) (lf 630813) (lf 630813)) (node (lf 783718705347707014) (lf 3408193) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 9298023808194401697948) (lf 123158187999296) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 47834326425623)) (node (node (lf 117110136316053) (lf 132506789224625) (lf 117110136316053) (lf 117110136316053)) (node (lf 90673421238059478307651620) (lf 3539301) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 97322144410151951708749891) (lf 131957099724906) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 1135030265628426396)) (node (node (lf 87421711769747) (lf 140203773386943) (lf 87421711769747) (lf 87421711769747)) (node (lf 417827) (lf 16643981317) (lf 417827) (lf 417827)) (lf 119311039013063) (lf 59930162274341)) (node (node (lf 123705863954589) (lf 3277077) (lf 123705863954589) (lf 123705863954589)) (node (lf 136902151184553) (lf 2080785) (lf 136902151184553) (lf 136902151184553)) (lf 7449731147) (lf 132506789404841))) (node (node (node (lf 1302663) (lf 1957999) (lf 1302663) (lf 1302663)) (node (lf 101716168335497) (lf 3408201) (lf 101716168335497) (lf 101716168335497)) (node (lf 140200686117039) (lf 136352864600136) (lf 140200686117039) (lf 140200686117039)) (lf 136903762043081)) (node (node (lf 87421443301523) (lf 2040039) (lf 87421443301523) (lf 87421443301523)) (node (lf 7449485359) (lf 3375473) (lf 7449485359) (lf 7449485359)) (lf 97926681079912863791333380) (lf 140202833862815)) (node (node (lf 2214830101) (lf 141304224555201) (lf 2214830101) (lf 2214830101)) (node (lf 103916265447589) (lf 13422362631) (lf 103916265447589) (lf 103916265447589)) (lf 8560262142083443769480) (lf 61029942616163)) (node (node (lf 3422855203) (lf 3277089) (lf 3422855203) (lf 3422855203)) (node (lf 94905178115550791936065562) (lf 138548666662936) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 53331750412361) (lf 8855486620552901755048)))) (node (node (node (node (lf 1597603) (lf 129758144315562) (lf 1597603) (lf 1597603)) (node (lf 88255274378863047984037892) (lf 3457325) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 68723570860061) (lf 116560312827956) (lf 68723570860061) (lf 68723570860061)) (lf 8265082710607389065360)) (node (node (lf 1812127763) (lf 140203773485231) (lf 1812127763) (lf 1812127763)) (node (lf 58827831861283) (lf 3539285) (lf 58827831861283) (lf 58827831861283)) (node (lf 106115691421873) (lf 138552827412566) (lf 106115691421873) (lf 106115691421873)) (lf 12765696389844703002650)) (node (node (lf 101715631349911) (lf 141303956054201) (lf 101715631349911) (lf 101715631349911)) (node (lf 35737416622121) (lf 3391869) (lf 35737416622121) (lf 35737416622121)) (lf 47834057990211) (lf 15101321377)) (node (node (lf 6375596059) (lf 3416479) (lf 6375596059) (lf 6375596059)) (node (lf 1515577) (lf 16912539772) (lf 1515577) (lf 1515577)) (lf 129207314768067) (lf 62129454243941))) (node (node (node (lf 1368199) (lf 68727060930605) (lf 1368199) (lf 1368199)) (node (lf 25841275035683) (lf 3473719) (lf 25841275035683) (lf 25841275035683)) (node (lf 139100906021045) (lf 123157785346106) (lf 139100906021045) (lf 139100906021045)) (lf 186922681647124)) (node (node (lf 46731190542357) (lf 13577312604388730732592) (lf 46731190542357) (lf 46731190542357)) (node (lf 1053944579064430763) (lf 3375457) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 9445602264933595545760) (lf 17047486560) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 15101239501)) (node (node (lf 7969822190145161560200) (lf 208915598770236) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 132503030833321) (lf 14227767301) (lf 132503030833321) (lf 132503030833321)) (lf 1646665) (lf 6778806307)) (node (node (lf 1318945) (lf 3162383) (lf 1318945) (lf 1318945)) (node (lf 66524279119897) (lf 14630469649) (lf 66524279119897) (lf 66524279119897)) (lf 1712333) (lf 66528037642313))) (node (node (node (lf 1679505) (lf 132507057823949) (lf 1679505) (lf 1679505)) (node (lf 1384489) (lf 3547567) (lf 1384489) (lf 1384489)) (node (lf 1564735) (lf 131954281152576) (lf 1564735) (lf 1564735)) (lf 1540278906820018198)) (node (node (lf 7822230220957683957892) (lf 8892402629997261095088) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 15906218155) (lf 3457383) (lf 15906218155) (lf 15906218155)) (node (lf 111063963566275) (lf 136355548954736) (lf 111063963566275) (lf 111063963566275)) (lf 53332690034719)) (node (node (lf 120407060603027) (lf 141304359002337) (lf 120407060603027) (lf 120407060603027)) (node (lf 1482805) (lf 2080901) (lf 1482805) (lf 1482805)) (lf 119310502125705) (lf 13134568224772871192612)) (node (node (lf 106113677893785) (lf 3408153) (lf 106113677893785) (lf 106113677893785)) (node (lf 1116998273120764072) (lf 102264782405656) (lf 1116998273120764072) (lf 1116998273120764072)) (lf 14027448523) (lf 136905372803301))) (node (node (node (lf 1695903) (lf 62129856897103) (lf 1695903) (lf 1695903)) (node (lf 128105521160357) (lf 3162443) (lf 128105521160357) (lf 128105521160357)) (node (lf 864796144299262110) (lf 119860995244116) (lf 864796144299262110) (lf 864796144299262110)) (lf 136904298930389)) (node (node (lf 711652314142883974) (lf 1892567) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 4228243495) (lf 3482023) (lf 4228243495) (lf 4228243495)) (lf 117111747289283) (lf 140202699612367)) (node (node (lf 10805813403) (lf 141303419248833) (lf 10805813403) (lf 10805813403)) (node (lf 103366442524820) (lf 14362001415) (lf 103366442524820) (lf 103366442524820)) (lf 58829040083011) (lf 61029808365639)) (node (node (lf 87650737709102135901454371) (lf 3178789) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 105015911211163) (lf 105564391079976) (lf 105015911211163) (lf 105015911211163)) (lf 62127843418185) (lf 67627415085163))))) (node (node (node (node (node (lf 548883) (lf 109412288176133265261609034) (lf 548883) (lf 548883)) (node (lf 1351717) (lf 3375401) (lf 1351717) (lf 1351717)) (node (lf 103366643761306) (lf 123156577386536) (lf 103366643761306) (lf 103366643761306)) (lf 101553901350691461298487312)) (node (node (lf 401425) (lf 140203907735787) (lf 401425) (lf 401425)) (node (lf 128105521160329) (lf 3342667) (lf 128105521160329) (lf 128105521160329)) (node (lf 1581121) (lf 131955623329876) (lf 1581121) (lf 1581121)) (lf 136904298930377)) (node (node (lf 18143619768341) (lf 991288) (lf 18143619768341) (lf 18143619768341)) (node (lf 11879702695) (lf 3424627) (lf 11879702695) (lf 11879702695)) (lf 125908377215173) (lf 1843297)) (node (node (lf 12684894365) (lf 9482770504547611443392) (lf 12684894365) (lf 12684894365)) (node (lf 4228325415) (lf 15301640199) (lf 4228325415) (lf 4228325415)) (lf 12175328513094859710530) (lf 13208364209916567371814))) (node (node (node (lf 565253) (lf 62129722712141) (lf 565253) (lf 565253)) (node (lf 125905692565667) (lf 3244337) (lf 125905692565667) (lf 125905692565667)) (node (lf 68723839311901) (lf 126455917625396) (lf 68723839311901) (lf 68723839311901)) (lf 6107603027)) (node (node (lf 10134659219) (lf 9372026984762097385646) (lf 10134659219) (lf 10134659219)) (node (lf 102816082665643) (lf 3490135) (lf 102816082665643) (lf 102816082665643)) (node (lf 106115691323553) (lf 128657491050586) (lf 106115691323553) (lf 106115691323553)) (lf 14698504347)) (node (node (lf 119307817394325) (lf 8389615675) (lf 119307817394325) (lf 119307817394325)) (node (lf 62126769446957) (lf 3539325) (lf 62126769446957) (lf 62126769446957)) (lf 98531217785703672605851654) (lf 15101272273)) (node (node (lf 10805829787) (lf 3383707) (lf 10805829787) (lf 10805829787)) (node (lf 4362543145) (lf 11274616849) (lf 4362543145) (lf 4362543145)) (lf 5167996997) (lf 62129454243913))) (node (node (node (lf 79791760533807327459983364) (lf 110016824868412175078228012) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 6912548903) (lf 3440955) (lf 6912548903) (lf 6912548903)) (node (lf 139101174472885) (lf 136351925076026) (lf 139101174472885) (lf 139101174472885)) (lf 14564368533)) (node (node (lf 86321931657363) (lf 141303419363537) (lf 86321931657363) (lf 86321931657363)) (node (lf 3020251173) (lf 3514795) (lf 3020251173) (lf 3020251173)) (node (lf 4765294659) (lf 138553766936676) (lf 4765294659) (lf 4765294659)) (lf 16980287693)) (node (node (lf 50029725442067) (lf 17249067247) (lf 50029725442067) (lf 50029725442067)) (node (lf 8855301943827497320592) (lf 15301640197) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 12101532530700077023300) (lf 7181459491)) (node (node (lf 35736342732825) (lf 3326223) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115288703145) (lf 15436226662) (lf 106115288703145) (lf 106115288703145)) (lf 1695823) (lf 108807751488355205353373736))) (node (node (node (lf 385055) (lf 139104127590573) (lf 385055) (lf 385055)) (node (lf 89464347826474012186542088) (lf 3195205) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 4362592287) (lf 117661166649416) (lf 4362592287) (lf 4362592287)) (lf 999917878962077846)) (node (node (lf 47830836387863) (lf 1007699) (lf 47830836387863) (lf 47830836387863)) (node (lf 15906218149) (lf 3391851) (lf 15906218149) (lf 15906218149)) (node (lf 46734412128323) (lf 17047715964) (lf 46734412128323) (lf 46734412128323)) (lf 12913153249393756454942)) (node (node (lf 120409073868947) (lf 141304358904001) (lf 120409073868947) (lf 120409073868947)) (node (lf 31339638464533) (lf 11275395112) (lf 31339638464533) (lf 31339638464533)) (lf 128106595131529) (lf 130307497435301)) (node (node (lf 8264866511433774596240) (lf 3195163) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 34638710399003) (lf 119856968712216) (lf 34638710399003) (lf 34638710399003)) (lf 14966972619) (lf 128108474212521)))) (node (node (node (node (lf 1335429) (lf 109412288167125515646877738) (lf 1335429) (lf 1335429)) (node (lf 55528357404707) (lf 3506473) (lf 55528357404707) (lf 55528357404707)) (node (lf 35738222026797) (lf 131952670539816) (lf 35738222026797) (lf 35738222026797)) (lf 123709085573321)) (node (node (lf 1450129) (lf 132507192058063) (lf 1450129) (lf 1450129)) (node (lf 8560118005452542083208) (lf 3244369) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 35738222010401) (lf 119861129461846) (lf 35738222010401) (lf 35738222010401)) (lf 9150593986187843240136)) (node (node (lf 10330428900450345598996) (lf 17249018073) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12819226795) (lf 3252619) (lf 12819226795) (lf 12819226795)) (lf 8412670172895966150788) (lf 193520556818464)) (node (node (lf 1548445) (lf 3195139) (lf 1548445) (lf 1548445)) (node (lf 3422871575) (lf 15704342535) (lf 3422871575) (lf 3422871575)) (lf 129206509478091) (lf 16040927463))) (node (node (node (lf 1613957) (lf 59930565189677) (lf 1613957) (lf 1613957)) (node (lf 125906229469349) (lf 3424565) (lf 125906229469349) (lf 125906229469349)) (node (lf 95509714830349899919622172) (lf 138550545711156) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 5839151171)) (node (node (lf 1220629) (lf 62129856946225) (lf 1220629) (lf 1220629)) (node (lf 129205167038635) (lf 3440987) (lf 129205167038635) (lf 129205167038635)) (node (lf 106115557105825) (lf 17047437402) (lf 106115557105825) (lf 106115557105825)) (lf 16980386011)) (node (node (lf 101715631349897) (lf 13946297033705294348346) (lf 101715631349897) (lf 101715631349897)) (node (lf 97318524526761) (lf 11275378728) (lf 97318524526761) (lf 97318524526761)) (lf 118211393167559) (lf 123709622460577)) (node (node (lf 10671579287) (lf 3293449) (lf 10671579287) (lf 10671579287)) (node (lf 8120639529) (lf 12885426193) (lf 8120639529) (lf 8120639529)) (lf 7315497029) (lf 57731273269289))) (node (node (node (lf 7379382255801213173892) (lf 132507057873069) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 96218610196643) (lf 3277119) (lf 96218610196643) (lf 96218610196643)) (node (lf 139100905971869) (lf 116561118134336) (lf 139100905971869) (lf 139100905971869)) (lf 1761367)) (node (node (lf 117110136283283) (lf 132507057660081) (lf 117110136283283) (lf 117110136283283)) (node (lf 4094009381) (lf 3424613) (lf 4094009381) (lf 4094009381)) (node (lf 5033746499) (lf 136354877866086) (lf 5033746499) (lf 5033746499)) (lf 1135030266031145116)) (node (node (lf 10404224882845128286226) (lf 141304358756543) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 3557187619) (lf 15704563818) (lf 3557187619) (lf 3557187619)) (lf 12101532530700077006856) (lf 59930430971973)) (node (node (lf 87045020344130017658339344) (lf 3178773) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 136901614280873) (lf 16643981329) (lf 136901614280873) (lf 136901614280873)) (lf 7449747535) (lf 128108608659625))) (node (node (node (lf 1302673) (lf 9298240007368015970476) (lf 1302673) (lf 1302673)) (node (lf 101716168335525) (lf 3211591) (lf 101716168335525) (lf 101716168335525)) (node (lf 106115691405487) (lf 126457259802696) (lf 106115691405487) (lf 106115691405487)) (lf 119311441764505)) (node (node (lf 5838659603) (lf 679987) (lf 5838659603) (lf 5838659603)) (node (lf 3288719403) (lf 3309933) (lf 3288719403) (lf 3288719403)) (lf 55531042054213) (lf 123710025195679)) (node (node (lf 1286173) (lf 141304224751809) (lf 1286173) (lf 1286173)) (node (lf 11363446580124630417428) (lf 12483354682) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 7969930299079227113608) (lf 127558718357668)) (node (node (lf 1335331) (lf 3522847) (lf 1335331) (lf 1335331)) (node (lf 94902964506261946789871642) (lf 128653061865496) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 16040845519) (lf 136904835670185)))) (node (node (node (node (lf 1597575) (lf 130857723322570) (lf 1597575) (lf 1597575)) (node (lf 55528894308389) (lf 3244331) (lf 55528894308389) (lf 55528894308389)) (node (lf 33539064504349) (lf 102266661453876) (lf 33539064504349) (lf 33539064504349)) (lf 132505178579145)) (node (node (lf 1812111379) (lf 140203773485287) (lf 1812111379) (lf 1812111379)) (node (lf 32438747504683) (lf 3424597) (lf 32438747504683) (lf 32438747504683)) (node (lf 11806208975238511067168) (lf 128657222615126) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 1794139)) (node (node (lf 88520954929301) (lf 16711884985) (lf 88520954929301) (lf 88520954929301)) (node (lf 16040583343) (lf 3195259) (lf 16040583343) (lf 16040583343)) (lf 56629748359235) (lf 15101321433)) (node (node (lf 6375612447) (lf 3293443) (lf 6375612447) (lf 6375612447)) (node (lf 1396146674166186006) (lf 16643981319) (lf 1396146674166186006) (lf 1396146674166186006)) (lf 120410416439491) (lf 15503777959))) (node (node (node (lf 581639) (lf 62129722662989) (lf 581639) (lf 581639)) (node (lf 8412526037914533249156) (lf 3359031) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 139101174472891) (lf 116560715481146) (lf 139101174472891) (lf 139101174472891)) (lf 1744981)) (node (node (lf 46731190509587) (lf 111225344864161882050265136) (lf 46731190509587) (lf 46731190509587)) (node (lf 129205167022243) (lf 3277151) (lf 129205167022243) (lf 129205167022243)) (node (lf 141300197630113) (lf 131956428636256) (lf 141300197630113) (lf 141300197630113)) (lf 14698586269)) (node (node (lf 7969822190145161576596) (lf 208915598884924) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 132503030849705) (lf 12885991488) (lf 132503030849705) (lf 132503030849705)) (lf 8486466154191170060422) (lf 6913040483)) (node (node (lf 14966579351) (lf 3260685) (lf 14966579351) (lf 14966579351)) (node (lf 66524816023605) (lf 14228267092) (lf 66524816023605) (lf 66524816023605)) (lf 1679563) (lf 66527500738633))) (node (node (node (lf 630829) (lf 139104127639757) (lf 630829) (lf 630829)) (node (lf 1035920284480454790) (lf 3440961) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 9298023808194401632412) (lf 125357211287616) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 52232641372183)) (node (node (lf 117110136348821) (lf 141303419117745) (lf 117110136348821) (lf 117110136348821)) (node (lf 11879686315) (lf 3359079) (lf 11879686315) (lf 11879686315)) (node (lf 13356277955) (lf 136355146301546) (lf 13356277955) (lf 13356277955)) (lf 1826911)) (node (node (lf 102815008792731) (lf 1153061708313116862) (lf 102815008792731) (lf 102815008792731)) (node (lf 417811) (lf 16644087928) (lf 417811) (lf 417811)) (lf 128107132035271) (lf 13134568226422340206660)) (node (node (lf 106113677910169) (lf 3211543) (lf 106113677910169) (lf 106113677910169)) (node (lf 136902151184537) (lf 2080913) (lf 136902151184537) (lf 136902151184537)) (lf 6375989319) (lf 136904835915977))) (node (node (node (lf 1433735) (lf 62129856929895) (lf 1433735) (lf 1433735)) (node (lf 128105521160359) (lf 3424585) (lf 128105521160359) (lf 128105521160359)) (node (lf 140200686117023) (lf 138551887888456) (lf 140200686117023) (lf 140200686117023)) (lf 119311441666201)) (node (node (lf 118207768879251) (lf 2040023) (lf 118207768879251) (lf 118207768879251)) (node (lf 3154468903) (lf 3408241) (lf 3154468903) (lf 3154468903)) (lf 112713432342723) (lf 122610245099727)) (node (node (lf 4093911069) (lf 141303956250849) (lf 4093911069) (lf 4093911069)) (node (lf 103916265447573) (lf 13422878792) (lf 103916265447573) (lf 103916265447573)) (lf 8560262142083443753096) (lf 57731273482311)) (node (node (lf 6644080675) (lf 3326241) (lf 6644080675) (lf 6644080675)) (node (lf 105016045559979) (lf 17046896664) (lf 105016045559979) (lf 105016045559979)) (lf 62127843434569) (lf 9150634525732254580904)))) (node (node (node (node (lf 873787397950718084) (lf 130857655943338) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 95119098552483) (lf 3440943) (lf 95119098552483) (lf 95119098552483)) (node (lf 35738221977645) (lf 117659824472116) (lf 35738221977645) (lf 35738221977645)) (lf 8855378520966094717072)) (node (node (lf 3422740499) (lf 140203773452495) (lf 3422740499) (lf 3422740499)) (node (lf 10994520702001000833058) (lf 3359063) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 106115691421857) (lf 17047404630) (lf 106115691421857) (lf 106115691421857)) (lf 12765696388194831515674)) (node (node (lf 119307817394327) (lf 136904835801273) (lf 119307817394327) (lf 119307817394327)) (node (lf 62125695688745) (lf 3416479) (lf 62125695688745) (lf 62125695688745)) (lf 56630151012419) (lf 123710025179345)) (node (node (lf 4228112407) (lf 3449251) (lf 4228112407) (lf 4228112407)) (node (lf 4362543157) (lf 2080775) (lf 4362543157) (lf 4362543157)) (lf 981897982156300482) (lf 66527500755045))) (node (node (node (lf 1630343) (lf 68726792429645) (lf 1630343) (lf 1630343)) (node (lf 2751782947) (lf 3506487) (lf 2751782947) (lf 2751782947)) (node (lf 139100906021037) (lf 125356808634426) (lf 139100906021037) (lf 139100906021037)) (lf 1531270608053633044)) (node (node (lf 46732801155093) (lf 132507192107241) (lf 46732801155093) (lf 46732801155093)) (node (lf 1053944578930204834) (lf 3408225) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 9445602264933595480224) (lf 126459138850916) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 16980386005)) (node (node (lf 1269787) (lf 17249050861) (lf 1269787) (lf 1269787)) (node (lf 132504104607917) (lf 14228168788) (lf 132504104607917) (lf 132504104607917)) (lf 44535120453701) (lf 7181492323)) (node (node (lf 35736342749213) (lf 3211535) (lf 35736342749213) (lf 35736342749213)) (node (lf 35737953443865) (lf 15033573472) (lf 35737953443865) (lf 35737953443865)) (lf 15906513101) (lf 66528037642281))) (node (node (node (lf 1417373) (lf 132507057823917) (lf 1417373) (lf 1417373)) (node (lf 57727112241189) (lf 3424579) (lf 57727112241189) (lf 57727112241189)) (node (lf 4362592315) (lf 136352327729216) (lf 4362592315) (lf 4362592315)) (lf 1540282755446259734)) (node (node (lf 7822230220957885309060) (lf 9445818464107209818288) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11879686309) (lf 3506535) (lf 11879686309) (lf 11879686309)) (node (lf 1613893) (lf 138554572243056) (lf 1613893) (lf 1613893)) (lf 53332690001999)) (node (node (lf 120409073885339) (lf 141304359002305) (lf 120409073885339) (lf 120409073885339)) (node (lf 33538661834773) (lf 1187975) (lf 33538661834773) (lf 33538661834773)) (lf 119311039013061) (lf 13134568226422339960868)) (node (node (lf 123705863938201) (lf 3424537) (lf 123705863938201) (lf 123705863938201)) (node (lf 1116998273120764056) (lf 105563317338136) (lf 1116998273120764056) (lf 1116998273120764056)) (lf 14027448519) (lf 132506789388489))) (node (node (node (lf 1695919) (lf 62129856897071) (lf 1695919) (lf 1695919)) (node (lf 128104447385737) (lf 3195211) (lf 128104447385737) (lf 128104447385737)) (node (lf 1144019871287689390) (lf 123159530176596) (lf 1144019871287689390) (lf 1144019871287689390)) (lf 123709622493337)) (node (node (lf 963853893275631750) (lf 139654621610198) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 7449468967) (lf 3506545) (lf 7449468967) (lf 7449468967)) (lf 125907840311491) (lf 140202699612319)) (node (node (lf 10537361557) (lf 9482770506747171700960) (lf 10537361557) (lf 10537361557)) (node (lf 101167217803412) (lf 14362402902) (lf 101167217803412) (lf 101167217803412)) (lf 58829979623499) (lf 61029808365607)) (node (node (lf 11208532131) (lf 3195173) (lf 11208532131) (lf 11208532131)) (node (lf 855787295844155546) (lf 109962437656616) (lf 855787295844155546) (lf 855787295844155546)) (lf 62128917192781) (lf 61030211084363))))) (node (node (node (node (node (lf 548899) (lf 109412288176133265261609002) (lf 548899) (lf 548899)) (node (lf 29139809902627) (lf 3408169) (lf 29139809902627) (lf 29139809902627)) (node (lf 104466155389082) (lf 125355600674856) (lf 104466155389082) (lf 104466155389082)) (lf 114912858317001)) (node (node (lf 663569) (lf 132507192090831) (lf 663569) (lf 663569)) (node (lf 6789194545579406164104) (lf 3457357) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 35738356260913) (lf 136353669906516) (lf 35738356260913) (lf 35738356260913)) (lf 123709622395033)) (node (node (lf 31338296188951) (lf 8121024568) (lf 31338296188951) (lf 31338296188951)) (node (lf 12819243183) (lf 3473779) (lf 12819243183) (lf 12819243183)) (lf 125908377247941) (lf 53332689952801)) (node (node (lf 1319069) (lf 9482761497348356702400) (lf 1319069) (lf 1319069)) (node (lf 4228325399) (lf 15301927012) (lf 4228325399) (lf 4228325399)) (lf 12175328519692063703115) (lf 13208337187768711561254))) (node (node (node (lf 1122437) (lf 62129722712109) (lf 1122437) (lf 1122437)) (node (lf 125906229436579) (lf 3309873) (lf 125906229436579) (lf 125906229436579)) (node (lf 68723570810925) (lf 128654940913716) (lf 68723570810925) (lf 68723570810925)) (lf 5704933443)) (node (node (lf 10403094675) (lf 9372022478413690945710) (lf 10403094675) (lf 10403094675)) (node (lf 129204361732267) (lf 3539287) (lf 129204361732267) (lf 129204361732267)) (node (lf 141300197744817) (lf 131956025983066) (lf 141300197744817) (lf 141300197744817)) (lf 122060489179290)) (node (node (lf 101715094446217) (lf 8255266907) (lf 101715094446217) (lf 101715094446217)) (node (lf 62126769446953) (lf 3383707) (lf 62126769446953) (lf 62126769446953)) (lf 113812943986883) (lf 17248821465)) (node (node (lf 10805829783) (lf 3178761) (lf 10805829783) (lf 10805829783)) (node (lf 4362543129) (lf 11275477032) (lf 4362543129) (lf 4362543129)) (lf 7315497035) (lf 62129454243881))) (node (node (node (lf 79791760605864921497911300) (lf 132507057873125) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 56628003266595) (lf 3522875) (lf 56628003266595) (lf 56628003266595)) (node (lf 139101174472877) (lf 138550948364346) (lf 139101174472877) (lf 139101174472877)) (lf 119311307415701)) (node (node (lf 99516071190675) (lf 141303419347177) (lf 99516071190675) (lf 99516071190675)) (node (lf 3288703013) (lf 3539297) (lf 3288703013) (lf 3288703013)) (node (lf 5033730115) (lf 17047519332) (lf 5033730115) (lf 5033730115)) (lf 16980287645)) (node (node (lf 50031738724379) (lf 17249067231) (lf 50031738724379) (lf 50031738724379)) (node (lf 8855301943827497287824) (lf 15301910628) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 99135754491495030974873608) (lf 1876069)) (node (node (lf 53328528777241) (lf 3391763) (lf 53328528777241) (lf 53328528777241)) (node (lf 106115288703129) (lf 15704342545) (lf 106115288703129) (lf 106115288703129)) (lf 5436465227) (lf 132506789404901))) (node (node (node (lf 647199) (lf 9298240007368016167116) (lf 647199) (lf 647199)) (node (lf 89464347826477860678582280) (lf 3227973) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 4228341807) (lf 119860189937736) (lf 4228341807) (lf 4228341807)) (lf 123709622509781)) (node (node (lf 5838675991) (lf 1007667) (lf 5838675991) (lf 5838675991)) (node (lf 15906349229) (lf 3441003) (lf 15906349229) (lf 15906349229)) (lf 55531042021443) (lf 123710025195735)) (node (node (lf 837756402579759250) (lf 141304358772929) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 33538661720085) (lf 12080021511) (lf 33538661720085) (lf 33538661720085)) (lf 128107668971721) (lf 129757943210180)) (node (node (lf 8265006124671624773776) (lf 3244315) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 33539064487979) (lf 123155503644696) (lf 33539064487979) (lf 33539064487979)) (lf 16040714443) (lf 136905372803273)))) (node (node (node (node (lf 1597573) (lf 131407546245323) (lf 1597573) (lf 1597573)) (node (lf 55528894275619) (lf 3522857) (lf 55528894275619) (lf 55528894275619)) (node (lf 35738222026781) (lf 136350717116456) (lf 35738222026781) (lf 35738222026781)) (lf 132505178595529)) (node (node (lf 1712273) (lf 132507192058031) (lf 1712273) (lf 1712273)) (node (lf 8560118009301034123400) (lf 3342673) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 96716463925156082222497824) (lf 123159664394326) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 8265118743802991411352)) (node (node (lf 10330428896601853558792) (lf 17249018041) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 16040452267) (lf 3449251) (lf 16040452267) (lf 16040452267)) (lf 8412670172896167501956) (lf 1585320401457250336)) (node (node (lf 1302559) (lf 3219847) (lf 1302559) (lf 1302559)) (node (lf 4228177943) (lf 15704580202) (lf 4228177943) (lf 4228177943)) (lf 120410282221763) (lf 16040911047))) (node (node (node (lf 73735) (lf 68726792478797) (lf 73735) (lf 73735)) (node (lf 125906229502117) (lf 3473717) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115557187765) (lf 17047126068) (lf 106115557187765) (lf 106115557187765)) (lf 5839151123)) (node (node (lf 29138736029715) (lf 62129722499121) (lf 29138736029715) (lf 29138736029715)) (node (lf 102816082649251) (lf 3490139) (lf 102816082649251) (lf 102816082649251)) (node (lf 141300197728433) (lf 125359358771296) (lf 141300197728433) (lf 141300197728433)) (lf 15101288605)) (node (node (lf 119309428072601) (lf 2072701) (lf 119309428072601) (lf 119309428072601)) (node (lf 106114751783085) (lf 12080685108) (lf 106114751783085) (lf 106114751783085)) (lf 127007486189767) (lf 141302345441441)) (node (node (lf 12819095707) (lf 3178765) (lf 12819095707) (lf 12819095707)) (node (lf 8120639513) (lf 12886089792) (lf 8120639513) (lf 8120639513)) (lf 12249124497688531386436) (lf 66528037642341))) (node (node (node (lf 7379454313395251101828) (lf 139104127639781) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 127004935774371) (lf 3350935) (lf 127004935774371) (lf 127004935774371)) (node (lf 7084401006900703232156) (lf 117660629778496) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 52232641470535)) (node (node (lf 99516339658901) (lf 141303419314385) (lf 99516339658901) (lf 99516339658901)) (node (lf 7315234853) (lf 3457381) (lf 7315234853) (lf 7315234853)) (node (lf 6644359235) (lf 138553901154406) (lf 6644359235) (lf 6644359235)) (lf 1135030266031079580)) (node (node (lf 10404368998033204142098) (lf 17114718399) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 3557187603) (lf 16107044869) (lf 3557187603) (lf 3557187603)) (lf 128106595147973) (lf 59930430971941)) (node (node (lf 87046200935750735069642768) (lf 3195157) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 136901614280857) (lf 16644186232) (lf 136901614280857) (lf 136901614280857)) (lf 5302214727) (lf 136905372803303))) (node (node (node (lf 1433745) (lf 9298226494919463764140) (lf 1433745) (lf 1433745)) (node (lf 128104447402149) (lf 3342663) (lf 128104447402149) (lf 128104447402149)) (node (lf 106115691405471) (lf 128656283091016) (lf 106115691405471) (lf 106115691405471)) (lf 136904298930391)) (node (node (lf 5838725143) (lf 1666398938913718322) (lf 5838725143) (lf 5838725143)) (node (lf 3288719399) (lf 3342701) (lf 3288719399) (lf 3288719399)) (lf 55531042086981) (lf 140202833862871)) (node (node (lf 2214830107) (lf 141304224686305) (lf 2214830107) (lf 2214830107)) (node (lf 11363464594523139899412) (lf 12885426183) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 8560226109437932765320) (lf 129757741613220)) (node (node (lf 2617548835) (lf 3178785) (lf 2617548835) (lf 2617548835)) (node (lf 94905178124558541550665770) (lf 131951596797976) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 8781650092566125297862) (lf 9150666052579048063176)))) (node (node (node (node (lf 1335443) (lf 130857723322538) (lf 1335443) (lf 1335443)) (node (lf 55528894341157) (lf 3260715) (lf 55528894341157) (lf 55528894341157)) (node (lf 68723570860085) (lf 105565196386356) (lf 68723570860085) (lf 68723570860085)) (lf 132506252353741)) (node (node (lf 3422724115) (lf 131407411994831) (lf 3422724115) (lf 3422724115)) (node (lf 58827831877675) (lf 3473749) (lf 58827831877675) (lf 58827831877675)) (node (lf 11806208974138999439392) (lf 131955757547606) (lf 11806208974138999439392) (lf 11806208974138999439392)) (lf 12765696389844703002698)) (node (node (lf 101715094462613) (lf 141303956185305) (lf 101715094462613) (lf 101715094462613)) (node (lf 8781505959783715651750) (lf 3219847) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 56630151028807) (lf 15101321425)) (node (node (lf 2080595991) (lf 3326211) (lf 2080595991) (lf 2080595991)) (node (lf 1396149973103722518) (lf 16644104312) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 129206509461699) (lf 1071984270166769830))) (node (node (node (lf 1122439) (lf 62129722662957) (lf 1122439) (lf 1122439)) (node (lf 8412526040113556504708) (lf 3408183) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 103916399665325) (lf 117660227125306) (lf 103916399665325) (lf 103916399665325)) (lf 46734814781461)) (node (node (lf 46732801122323) (lf 13577312605488510795824) (lf 46732801122323) (lf 46732801122323)) (node (lf 837765199746654370) (lf 3318163) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 7121298999747529801888) (lf 136354475212896) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 16980336845)) (node (node (lf 7969822186296669536392) (lf 1711436586065690684) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 132504104607919) (lf 13422362629) (lf 132504104607919) (lf 132504104607919)) (lf 8486466157489772093574) (lf 7181475939)) (node (node (lf 14966841503) (lf 3293453) (lf 14966841503) (lf 14966841503)) (node (lf 31339638497305) (lf 14362001425) (lf 31339638497305) (lf 31339638497305)) (lf 15906480331) (lf 66527500738601))) (node (node (node (lf 9887797121271134814212) (lf 139104127639725) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1035923583082487942) (lf 3506497) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 9298010295745849426076) (lf 126456722931776) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 1540282755446358086)) (node (node (lf 6641530511650192507012) (lf 9445818464107210014928) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11611234469) (lf 3408231) (lf 11611234469) (lf 11611234469)) (node (lf 13624713411) (lf 138554169589866) (lf 13624713411) (lf 13624713411)) (lf 53332690034775)) (node (node (lf 120407194837147) (lf 141304359002361) (lf 120407194837147) (lf 120407194837147)) (node (lf 3959840803) (lf 16912523388) (lf 3959840803) (lf 3959840803)) (lf 114912455614601) (lf 13134568226422340206628)) (node (node (lf 123705863954585) (lf 3227927) (lf 123705863954585) (lf 123705863954585)) (node (lf 136901614182553) (lf 92369177608216) (lf 136901614182553) (lf 136901614182553)) (lf 7449731143) (lf 136904835915945))) (node (node (node (lf 1695879) (lf 62129856929871) (lf 1695879) (lf 1695879)) (node (lf 101716705222821) (lf 3457353) (lf 101716705222821) (lf 101716705222821)) (node (lf 140200551866543) (lf 17047289928) (lf 140200551866543) (lf 140200551866543)) (lf 136903762043033)) (node (node (lf 118208171548823) (lf 2089191) (lf 118208171548823) (lf 118208171548823)) (node (lf 4228243499) (lf 3441009) (lf 4228243499) (lf 4228243499)) (lf 117111478853827) (lf 140202699612375)) (node (node (lf 4093878293) (lf 141303956250817) (lf 4093878293) (lf 4093878293)) (node (lf 103915996881045) (lf 14227767303) (lf 103915996881045) (lf 103915996881045)) (lf 1663051) (lf 57731273482279)) (node (node (lf 2886000675) (lf 3391779) (lf 2886000675) (lf 2886000675)) (node (lf 105016045559963) (lf 98967321215016) (lf 105016045559963) (lf 105016045559963)) (lf 62128917192783) (lf 9150666052579047833768)))) (node (node (node (node (lf 73733) (lf 1941613) (lf 73733) (lf 73733)) (node (lf 99517145063587) (lf 3457327) (lf 99517145063587) (lf 99517145063587)) (node (lf 35738221977629) (lf 119858847760436) (lf 35738221977629) (lf 35738221977629)) (lf 8855446076609906966672)) (node (node (lf 3422773267) (lf 9372026984762366017742) (lf 3422773267) (lf 3422773267)) (node (lf 10994736874783114616866) (lf 3408215) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 106115691389105) (lf 123159932829786) (lf 106115691389105) (lf 106115691389105)) (lf 104576584825607806998102042)) (node (node (lf 101715094462601) (lf 1153058409375531192) (lf 101715094462601) (lf 101715094462601)) (node (lf 62126769446959) (lf 3441021) (lf 62126769446959) (lf 62126769446959)) (lf 56630687883331) (lf 123710025179297)) (node (node (lf 6375596055) (lf 3482023) (lf 6375596055) (lf 6375596055)) (node (lf 3825639465) (lf 2080903) (lf 3825639465) (lf 3825639465)) (lf 1053955576194228418) (lf 57731273498697))) (node (node (node (lf 1122313) (lf 68726792429613) (lf 1122313) (lf 1122313)) (node (lf 56627600613411) (lf 3522871) (lf 56627600613411) (lf 56627600613411)) (node (lf 139100906021021) (lf 126456320278586) (lf 139100906021021) (lf 139100906021021)) (lf 1531270608053633044)) (node (node (lf 46732801187861) (lf 141303419363561) (lf 46732801187861) (lf 46732801187861)) (node (lf 1053944579064422562) (lf 3440993) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 9445602264933327044768) (lf 128658162139236) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 15101239453)) (node (node (lf 17044376608787) (lf 17249050813) (lf 17044376608787) (lf 17044376608787)) (node (lf 132504104607913) (lf 14362001413) (lf 132504104607913) (lf 132504104607913)) (lf 57729259987013) (lf 6913024067)) (node (node (lf 53328528793629) (lf 3244303) (lf 53328528793629) (lf 53328528793629)) (node (lf 66524816023593) (lf 15301640209) (lf 66524816023593) (lf 66524816023593)) (lf 1679557) (lf 62129453998121))) (node (node (node (lf 1679517) (lf 139104396091597) (lf 1679517) (lf 1679517)) (node (lf 26940786647049) (lf 3457347) (lf 26940786647049) (lf 26940786647049)) (node (lf 35738356244527) (lf 138551351017536) (lf 35738356244527) (lf 35738356244527)) (lf 12617996332616565440534)) (node (node (lf 1237015) (lf 9445818464106941382832) (lf 1237015) (lf 1237015)) (node (lf 12685025453) (lf 3539303) (lf 12685025453) (lf 12685025453)) (node (lf 42336097181763) (lf 17047617648) (lf 42336097181763) (lf 42336097181763)) (lf 53332690001951)) (node (node (lf 102815008776339) (lf 141304358969569) (lf 102815008776339) (lf 102815008776339)) (node (lf 29140480991253) (lf 10200743943) (lf 29140480991253) (lf 29140480991253)) (lf 128107132035269) (lf 130307766132933)) (node (node (lf 123708011454621) (lf 3490073) (lf 123708011454621) (lf 123708011454621)) (node (lf 1116994424494424216) (lf 109961363914776) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 14966989007) (lf 132506789388457))) (node (node (node (lf 927837191354318982) (lf 61030076833871) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 101716705222793) (lf 3244363) (lf 101716705222793) (lf 101716705222793)) (node (lf 1144019871287689374) (lf 125358553464916) (lf 1144019871287689374) (lf 1144019871287689374)) (lf 136903762026697)) (node (node (lf 963857191877664902) (lf 2039929) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 7449600047) (lf 3539313) (lf 7449600047) (lf 7449600047)) (lf 125908377182403) (lf 8265145767599913156766)) (node (node (lf 12684861595) (lf 9482770506747171700928) (lf 12684861595) (lf 12684861595)) (node (lf 103366241058964) (lf 14630469639) (lf 103366241058964) (lf 103366241058964)) (lf 58829979639883) (lf 56631493189671)) (node (node (lf 11476967587) (lf 3227941) (lf 11476967587) (lf 11476967587)) (node (lf 104466222637226) (lf 116559507521576) (lf 104466222637226) (lf 104466222637226)) (lf 62128917192777) (lf 61030211084331))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 109411845445267746617638954) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528088969251) (lf 3424553) (lf 55528088969251) (lf 55528088969251)) (node (lf 1548349) (lf 126455112319016) (lf 1548349) (lf 1548349)) (lf 123709085573325)) (node (node (lf 1187977) (lf 132507192090799) (lf 1187977) (lf 1187977)) (node (lf 8560118009301034123428) (lf 3178833) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 35738356260897) (lf 138552693194836) (lf 35738356260897) (lf 35738356260897)) (lf 136904298930329)) (node (node (lf 18143619751945) (lf 8121024568) (lf 18143619751945) (lf 18143619751945)) (node (lf 16040468655) (lf 3506547) (lf 16040468655) (lf 16040468655)) (lf 7822338331541218279556) (lf 193520556818512)) (node (node (lf 12684861589) (lf 3162371) (lf 12684861589) (lf 12684861589)) (node (lf 3825524759) (lf 15435874311) (lf 3825524759) (lf 3825524759)) (lf 113813212455107) (lf 13208364209916567142438))) (node (node (node (lf 1220741) (lf 68726792478821) (lf 1220741) (lf 1220741)) (node (lf 99517413531813) (lf 3375413) (lf 99517413531813) (lf 99517413531813)) (node (lf 68723570810909) (lf 131953475846196) (lf 68723570810909) (lf 68723570810909)) (lf 5704933395)) (node (node (lf 10403111059) (lf 1974385) (lf 10403111059) (lf 10403111059)) (node (lf 102815948431523) (lf 3359067) (lf 102815948431523) (lf 102815948431523)) (node (lf 106115557171377) (lf 136354072559706) (lf 106115557171377) (lf 106115557171377)) (lf 15101288661)) (node (node (lf 119307280490633) (lf 8255266875) (lf 119307280490633) (lf 119307280490633)) (node (lf 91880723694654925561987088) (lf 1187973) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 118210990497987) (lf 17248821457)) (node (node (lf 12819112095) (lf 3211529) (lf 12819112095) (lf 12819112095)) (node (lf 8120705081) (lf 12080021521) (lf 8120705081) (lf 8120705081)) (lf 5436448837) (lf 66527500755017))) (node (node (node (lf 110512261243017) (lf 139104396091627) (lf 110512261243017) (lf 110512261243017)) (node (lf 6912532515) (lf 3178813) (lf 6912532515) (lf 6912532515)) (node (lf 139101174472861) (lf 17047175226) (lf 139101174472861) (lf 139101174472861)) (lf 14295802005)) (node (node (lf 117108257235091) (lf 132507057856689) (lf 117108257235091) (lf 117108257235091)) (node (lf 4094042157) (lf 3375461) (lf 4094042157) (lf 4094042157)) (node (lf 5570601027) (lf 128658296356966) (lf 5570601027) (lf 5570601027)) (lf 1135030266031145164)) (node (node (lf 50031738740763) (lf 17249067199) (lf 50031738740763) (lf 50031738740763)) (node (lf 434227) (lf 15435874309) (lf 434227) (lf 434227)) (lf 12101532526851584983048) (lf 59930162520133)) (node (node (lf 53330676293661) (lf 3490067) (lf 53330676293661) (lf 53330676293661)) (node (lf 136902151184565) (lf 16107044881) (lf 136902151184565) (lf 136902151184565)) (lf 5436465223) (lf 136904835916005))) (node (node (node (lf 647215) (lf 9298240007368016167084) (lf 647215) (lf 647215)) (node (lf 89464347826477860678565896) (lf 3342661) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 4228341791) (lf 123158724870216) (lf 4228341791) (lf 4228341791)) (lf 119311441764553)) (node (node (lf 2080563219) (lf 811091) (lf 2080563219) (lf 2080563219)) (node (lf 8707709976289488486564) (lf 3457387) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 46734412161093) (lf 123710025195727)) (node (node (lf 981871590655615122) (lf 141304224751857) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11363464596172608782372) (lf 12080701492) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 119311039013001) (lf 129757943210148)) (node (node (lf 8265006124671624741008) (lf 3277083) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 33539064487963) (lf 125354526933016) (lf 33539064487963) (lf 33539064487963)) (lf 14966972615) (lf 136905372803241)))) (node (node (node (node (lf 1204359) (lf 130307900137643) (lf 1204359) (lf 1204359)) (node (lf 29140078370853) (lf 3162411) (lf 29140078370853) (lf 29140078370853)) (node (lf 68723839311931) (lf 138549740404776) (lf 68723839311931) (lf 68723839311931)) (lf 132506252353743)) (node (node (lf 1204243) (lf 140203907735759) (lf 1204243) (lf 1204243)) (node (lf 8560118009301034107016) (lf 3375445) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 11806208975238779568176) (lf 125358687682646) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 9150593986187843240088)) (node (node (lf 10330428900450345598984) (lf 16712016089) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12819226791) (lf 3162491) (lf 12819226791) (lf 12819226791)) (lf 1630279) (lf 1585320401457250336)) (node (node (lf 2214846491) (lf 3227907) (lf 2214846491) (lf 2214846491)) (node (lf 1396149973103820838) (lf 16107044871) (lf 1396149973103820838) (lf 1396149973103820838)) (lf 129206375243971) (lf 16040911015))) (node (node (node (lf 188423) (lf 68726792478765) (lf 188423) (lf 188423)) (node (lf 6641602578041397330052) (lf 3506485) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 106115557187757) (lf 105565599039546) (lf 106115557187757) (lf 106115557187757)) (lf 6107586627)) (node (node (lf 46730922074131) (lf 13577312605488510992464) (lf 46730922074131) (lf 46730922074131)) (node (lf 129204361715875) (lf 3539291) (lf 129204361715875) (lf 129204361715875)) (node (lf 141300197728417) (lf 126458870415456) (lf 141300197728417) (lf 141300197728417)) (lf 14698586317)) (node (node (lf 6789122479188201341064) (lf 208915598884972) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 132503030849709) (lf 12483338298) (lf 132503030849709) (lf 132503030849709)) (lf 127008023060679) (lf 141302345375905)) (node (node (lf 14966579355) (lf 3195149) (lf 14966579355) (lf 14966579355)) (node (lf 35737953542185) (lf 13422362641) (lf 35737953542185) (lf 35737953542185)) (lf 14027432139) (lf 62129454227529))) (node (node (node (lf 630801) (lf 130307900350669) (lf 630801) (lf 630801)) (node (lf 127005338443943) (lf 3375425) (lf 127005338443943) (lf 127005338443943)) (node (lf 9298023808194401697964) (lf 119859653066816) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 52232641470487)) (node (node (lf 117108525703317) (lf 141303419314353) (lf 117108525703317) (lf 117108525703317)) (node (lf 7315365933) (lf 3506533) (lf 7315365933) (lf 7315365933)) (node (lf 6644392003) (lf 17047535718) (lf 6644392003) (lf 6644392003)) (lf 1135026967093543068)) (node (node (lf 10404369013426501156891) (lf 17114587327) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 483379) (lf 16107217008) (lf 483379) (lf 483379)) (lf 110514274869385) (lf 57731139018789)) (node (node (lf 106113677910173) (lf 3227925) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115288604825) (lf 16912449553) (lf 106115288604825) (lf 106115288604825)) (lf 6375989323) (lf 132506789404873))) (node (node (node (lf 1695889) (lf 9298240007367613317292) (lf 1695889) (lf 1695889)) (node (lf 101716705222823) (lf 3375433) (lf 101716705222823) (lf 101716705222823)) (node (lf 140200686117051) (lf 131954818023496) (lf 140200686117051) (lf 140200686117051)) (lf 123709622509721)) (node (node (lf 84023517438318590189256710) (lf 2089209) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4228259887) (lf 3285391) (lf 4228259887) (lf 4228259887)) (lf 97926090784102505085681668) (lf 140202833862863)) (node (node (lf 1946378261) (lf 141304224686273) (lf 1946378261) (lf 1946378261)) (node (lf 11363464596172608667668) (lf 12886007872) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 8560262138234951729288) (lf 1892455)) (node (node (lf 2885984291) (lf 3244321) (lf 2885984291) (lf 2885984291)) (node (lf 94905178124558541550665754) (lf 136349643374616) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1712209) (lf 9150666052579048063144)))) (node (node (node (node (lf 1597587) (lf 1071986469458493610) (lf 1597587) (lf 1597587)) (node (lf 88253503491431971867082756) (lf 3309867) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 68723570860077) (lf 109963242962996) (lf 68723570860077) (lf 68723570860077)) (lf 132506252353737)) (node (node (lf 5570207763) (lf 140203773485263) (lf 5570207763) (lf 5570207763)) (node (lf 58827831894059) (lf 3490133) (lf 58827831894059) (lf 58827831894059)) (node (lf 106115691421881) (lf 136353804124246) (lf 106115691421881) (lf 106115691421881)) (lf 12765570287405265141786)) (node (node (lf 119307280507029) (lf 141303956185273) (lf 119307280507029) (lf 119307280507029)) (node (lf 1450033) (lf 3375485) (lf 1450033) (lf 1450033)) (lf 56630687899719) (lf 17248821471)) (node (node (lf 4228112411) (lf 3350935) (lf 4228112411) (lf 4228112411)) (node (lf 1396149972701069334) (lf 16912449543) (lf 1396149972701069334) (lf 1396149972701069334)) (lf 129207314800843) (lf 1908841))) (node (node (node (lf 1237127) (lf 68727060930637) (lf 1237127) (lf 1237127)) (node (lf 1368103) (lf 3424567) (lf 1368103) (lf 1368103)) (node (lf 103916399665309) (lf 119859250413626) (lf 103916399665309) (lf 103916399665309)) (lf 186922681647172)) (node (node (lf 29139004497941) (lf 13577312605488242360368) (lf 29139004497941) (lf 29139004497941)) (node (lf 1053937981860438178) (lf 3342687) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 9445602264933595545776) (lf 138553498501216) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 16980336797)) (node (node (lf 7969822190145161576584) (lf 1711436586065690684) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 106114751766697) (lf 13422862408) (lf 106114751766697) (lf 106114751766697)) (lf 8486466157489704943750) (lf 6778806339)) (node (node (lf 8191210140627843104918) (lf 3326221) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 66524279119913) (lf 14362484822) (lf 66524279119913) (lf 66524279119913)) (lf 14027432133) (lf 57731139051561))) (node (node (node (lf 1286289) (lf 139104396091621) (lf 1286289) (lf 1286289)) (node (lf 1035923583015338118) (lf 3522881) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 9298023808193998979228) (lf 128655746220096) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 1540282755446358038)) (node (node (lf 7822122132367603810436) (lf 9445818464107210014896) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12684992683) (lf 3424615) (lf 12684992683) (lf 12684992683)) (node (lf 13624729795) (lf 17047568490) (lf 13624729795) (lf 13624729795)) (lf 53332690034767)) (node (node (lf 102814874558611) (lf 141304359002353) (lf 102814874558611) (lf 102814874558611)) (node (lf 3959840787) (lf 2080773) (lf 3959840787) (lf 3959840787)) (lf 128107668906183) (lf 13134550210374361710628)) (node (node (lf 123708011454623) (lf 3375385) (lf 123708011454623) (lf 123708011454623)) (node (lf 864792845361676440) (lf 98966247473176) (lf 864792845361676440) (lf 864792845361676440)) (lf 7449862223) (lf 128108608430249))) (node (node (node (lf 1433759) (lf 62129856929839) (lf 1433759) (lf 1433759)) (node (lf 128104984289445) (lf 3490121) (lf 128104984289445) (lf 128104984289445)) (node (lf 140200551866527) (lf 117661971955796) (lf 140200551866527) (lf 140200551866527)) (lf 123709622493385)) (node (node (lf 118208171532435) (lf 2089175) (lf 118208171532435) (lf 118208171532435)) (node (lf 7449468971) (lf 3457393) (lf 7449468971) (lf 7449468971)) (lf 125907571876035) (lf 122610245099679)) (node (node (lf 10478020867438799962132) (lf 141303956119745) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 103366442524836) (lf 14228185172) (lf 103366442524836) (lf 103366442524836)) (lf 50032947060803) (lf 57731273252903)) (node (node (lf 6644129827) (lf 3457315) (lf 6644129827) (lf 6644129827)) (node (lf 103916399583387) (lf 102265856147496) (lf 103916399583387) (lf 103916399583387)) (lf 53331750395977) (lf 1925227)))) (node (node (node (node (lf 172037) (lf 62129722712165) (lf 172037) (lf 172037)) (node (lf 125905424130211) (lf 3178801) (lf 125905424130211) (lf 125905424130211)) (node (lf 68723839311925) (lf 123157382692916) (lf 68723839311925) (lf 68723839311925)) (lf 8855446076609772716176)) (node (node (lf 5570256915) (lf 9372026984762366017710) (lf 5570256915) (lf 5570256915)) (node (lf 10994736881380318609451) (lf 3424599) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 106115691389089) (lf 125358956118106) (lf 106115691389089) (lf 106115691389089)) (lf 14967070923)) (node (node (lf 119309428007063) (lf 8389615723) (lf 119309428007063) (lf 119309428007063)) (node (lf 35737416605737) (lf 3473789) (lf 35737416605737) (lf 35737416605737)) (lf 56630687948871) (lf 123710025113761)) (node (node (lf 6375858207) (lf 3514795) (lf 6375858207) (lf 6375858207)) (node (lf 3825639449) (lf 10200743953) (lf 3825639449) (lf 3825639449)) (lf 1679437) (lf 57731273498665))) (node (node (node (lf 40134926082057) (lf 110016382146554406048989228) (lf 40134926082057) (lf 40134926082057)) (node (lf 3154452519) (lf 3359035) (lf 3154452519) (lf 3154452519)) (node (lf 106115557138605) (lf 128655343566906) (lf 106115557138605) (lf 106115557138605)) (lf 186922681532436)) (node (node (lf 83417800140907063963435012) (lf 132507192074449) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1417261) (lf 3473761) (lf 1417261) (lf 1417261)) (node (lf 9445602263833815416992) (lf 131956697071716) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 16980385997)) (node (node (lf 32437673631771) (lf 16980484285) (lf 32437673631771) (lf 32437673631771)) (node (lf 7084346957107568115856) (lf 14362386518) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 40136939708425) (lf 6913024035)) (node (node (lf 35736342749209) (lf 3260687) (lf 35736342749209) (lf 35736342749209)) (node (lf 66524816023577) (lf 15302008932) (lf 66524816023577) (lf 66524816023577)) (lf 15906480325) (lf 66527500509225))) (node (node (node (lf 1679533) (lf 139104396091565) (lf 1679533) (lf 1679533)) (node (lf 57727649128485) (lf 3490115) (lf 57727649128485) (lf 57727649128485)) (node (lf 35738356244511) (lf 17047224384) (lf 35738356244511) (lf 35738356244511)) (lf 14564384919)) (node (node (lf 1677910035) (lf 9445818463007429755056) (lf 1677910035) (lf 1677910035)) (node (lf 15906250925) (lf 3211625) (lf 15906250925) (lf 15906250925)) (node (lf 46734143692867) (lf 138555109113976) (lf 46734143692867) (lf 46734143692867)) (lf 52232909938767)) (node (node (lf 120407194820755) (lf 141304358969537) (lf 120407194820755) (lf 120407194820755)) (node (lf 33538930286629) (lf 10201653272) (lf 33538930286629) (lf 33538930286629)) (lf 114912455598217) (lf 130307766132901)) (node (node (lf 123708011454617) (lf 3522841) (lf 123708011454617) (lf 123708011454617)) (node (lf 1116998273120665752) (lf 116558433779736) (lf 1116998273120665752) (lf 1116998273120665752)) (lf 16040730831) (lf 136904835899593))) (node (node (node (lf 139273) (lf 61030076833839) (lf 139273) (lf 139273)) (node (lf 128105521225897) (lf 3260747) (lf 128105521225897) (lf 128105521225897)) (node (lf 1144019871287591070) (lf 126458065109076) (lf 1144019871287591070) (lf 1144019871287591070)) (lf 119311307448473)) (node (node (lf 963857191810515078) (lf 991336) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 91277957943850287122169894) (lf 3359091) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 117111747322053) (lf 9371954918370892693662)) (node (node (lf 1286299) (lf 9482770506747171569856) (lf 1286299) (lf 1286299)) (node (lf 846777897163456660) (lf 15033171975) (lf 846777897163456660) (lf 846777897163456660)) (lf 58829979607107) (lf 61029808136231)) (node (node (lf 11476983971) (lf 3309861) (lf 11476983971) (lf 11476983971)) (node (lf 104466222637210) (lf 117659019165736) (lf 104466222637210) (lf 104466222637210)) (lf 101553310987325458780586000) (lf 59930565173323))))))
set_option maxRecDepth 524288 in
private def p2467552 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0xa2a53acaf914e9390e40e87649c830b840304e2b8f2e1f7c3e98e2a9c6b38d45a84e3f9636281271ecb25158d38ee5868a9e9c7334bc32a4e37964a2a6a71ac8ef16ad38ce170837a9c630c941334e2f9b122b1a716c7970f9a1f64715cb471b3e2d0a714c9bf15de292a713c22b1c4b1f743b34e2390be11244a04e218a2e1e0270fc3b912053876323837c9c370f0c6f24dc18786370270cc023003e18fa70bc42d06ed37466e88b5113870eb4481499780d2265c4e14dd181ca374270ac41507dd384e2fe870e9c232b4c5928a6e9c1f18a436a869895232a4458d8aba9c1b058c2024e0b90b20182506c9a11419281e5868a069c1337f44994e079b6a36126cfc0230042367a702c5030ec9380e42e88de9c03216446f4dff90ae25026f5c85d1bd537f64cd8a2a9bf7266c5494df98e661e026fbc7330f0937d65648a049be70c3c03e4df1952e24cc4cf8b20948f37bc528442b948e10aa6f7cb1b145137b63d3890495932c6c5644deb90be01826f4cd1f1405277656189dc9bcf28cc5928a4e93c32c444f049e3962a278a6f2c33d0979378e21c83fe9bc3008c00f8dd69bbf223c6eec60f11b5376e11587e30ecd376628280609baf188431d4a09881e24ca4cec99d141137564768a27164a2bfa6e9c86300c137464798b3c9b9f2c6c58c499993322c644994d938046007c6c94dcd9a3e289a6e5c46f1a29372656487831b8f266456a4dc58f5224126e1c79b1209370619e84be9b7f0f0c1bb4a31934228c26dec3d11b770cf41464db9888a01826dbc99f152d36d631d8acd959a2be454a4db386d636c654b8daf958628ba6d6ca711b572c6c5484da99aa628b26d3c3c31b4b08ac1434da384560dda6d0c5030ed5367e3998756947f268c51f4d9d933e29da6cdc84d1281366628f86550bae1e026cbc6290dbe365628f86549b27188c31d4d9192b6110c4a04d8f8a3e1cec43e8780942b279c5778a149b1b0d2420a83669b170d1c1ce824306d61e145138d89964a2b4a6c3c5bd00c1361627587569b071ccc3aa4d81887e01826bfc9250c4623b26bec2eb053535ee26285a30b0213c46bcca79162229826bbc76b0ece16fc42d80609aeb1dac3b385bf0a0d35ce159881a9ae31cd440f88049adf222c03e4d6d8e6a209c4014d6b962e2b865928ae09ad316d416c80609acf0e6c3cc88e1064a090c1098d658f0609845698d61964a280a68ec2a3080132de68e8cb1123e32dc4928c9d0d6a2eec5a086b700c210ec65c8d6107fa0b644a0895b12aa255c65a8d6391ea33f26b0cd1d1962247c65b8925193a1ad45dd8b410d6e018421d8cb908de314447788f5128e32d44a083a710c6217c67389049abf03b40758d569abb0e3c3c18d5b9472356657c8ad89aaf091c1248d0d9a1a001a6aac3f90d4934b605586389a3b32e46ab8cb71a5a34741558bbb1682355421e85b300c135566ab8cb71a5a347440782ab17762d042d9806102fe35526abcd1d1a5a0ac415982ab17762e045a08921197232742cc85970b22006c03e806102c611dc0c583fe9aab25044a383fe9aa726745664d5181ca0e426a7c8e31a9b13ac31b4d4184860e3a69ac6570c7234be6a08a9a9a3b32e469a8d2d05562eec5c08b411a3a32dc4908c9d02c2056c69780611a9717044094d45874e340a68ecd351a3a2eec5a0817f10a635146a3c943128135165dd8b4102fe214c4094d359a8a34d43528c9d1972248465b8d47109a24ec423895308de23bc47a8c51196a339c6a4c3a71201351e4098d4597022eec68e8cb91a5e11dc1ff4d359a3a32e44a783fe9a3b34b41588bbb17020fdc65c8d1d196e248464e86a50df61be403e4d1d99722eec5a08433087234d46288d1d183d350e4cc8a2906d134766a18cb311ea34726a1c883102535064d18a8e9a7f1db43b287e1045d348600382151a4134de35a80609a5b34b42018b81177632e469b8d2f103620546968b411a6a32dc4908c9d0b2e01f469ec475080934de65c8d2d08ee101269ac43d10a534b65dd8b81168234d40be8d2d02c234cc6978cb89a67205440d82e50b6a0182696cd3502fa2eec5a08c9d1a6624846964d3597762d0469b816302ae32741fe89211a6a32dc42988149a6f2d045c08bbb07fa06b469a8815103616d469b801b1a72056c2cb806100fa0b8c69dc30f040134e60bf81669a6f2eec5c0859500fa11d465c4d35835a2eec5c0831300fa225c65c4d33993a248465b8cb9086610e46288c1f102a220c4498cb31a3b32bc68e83b31a0534c644c88149a5f226444b807c937726ec4d7c055131b26344d74d2d90a632da695c8730f0534a64c380069a4f166440c4d25817a348e0038d2180aa261c58889ac9a3f2c945194d1b9a3626e268ec8ef1969346e5888a869a330b641fe4d1795a61e02429c85510a6018268ac42d07fd344e4188d11883e24c2687c5250b261362686c06913162c544dd4d0b937601a24cdc99b1639342626a88129a0f23fc48187a11a0b0e9c62c4d038f422402680c7ad120133fe068864899fb33dc67dcc5519f333d462c4cf7874e240a67ac7a111fd33ce2818cf184561daa677cc230f42309a675cceb19d133b663f87a1190533ae67583ab074e08ac5fc4ceb87320ddc674c3a1074e3052673cce51982332c3cc8cd899cb339465d87a1197d33963cd87ad1991) (ReplayFast.packedGroup 6 0x16727c2c7811c5e1d4a7c1c8ed134619527c0c34906cd3dfe31b8acd0ead3df67ad86549ef7356c1c74dad8f3213ac2a18dad0c6d3de60818ed29eef247c413892e9eeb08dc3c24f73864a22e27b8c7990ea53dbe41884eb1edb24bc565cdfb0c6d2a4e5868a9295372c3456549db961a276a53bca9b14ed3dae1a38e7d07363da277fc7330f3e3bfa539cb0d14e53da658e8a37072128f652c8a3c9ecf005c0538ed09ecb1ccc4188e849ec72b544188b1996362c627b0c1c90e213d7e28b8f5d8caa1e047adcd5915413d663d688fe9eaf2c6c40e8b19963224ba7aacaf915ed3d4e28b8f518bfa150a7a7c90912813d3647888a29e9718a436a8f498a2e3bbc78986549e8f1f6c7024f45845636be3e5876a952f2a5c6d783689e870eb44824f418f66241279fc81f1e6d3cf65db83909e77347c5474f39880e250279bc7350ea93cd63e587649e670e446af838e937b26f40344f3181ca145c32c4f2f8f4e23fa796c7c50ec93cae7648bcc953f2af45868a9f1d953ca642b8ece9e4f33a44824f258e222b065618ac09e47247c410892e9e43005c0b18ed09e3f35ac4024f1d90621d4a78dc6291d953c660e48ecb1e2f3c4c3854f15903a1d9a773c923082a24ca02bcee700ad28264918a089e2738dc55c4eed91ca0e3a6b0c2430725266648f89988e0323b41318d6115fd015e776805700de01ac37f86a70e013c463cb89009d5f1ccc7574f0f9b122c5a786c93304263c265918a3106cd3bb67848eec9e172c945784f0980ae240c044808707320e841d68ba9174219ac783c0d102713c1650682669e071c2c4998f019b9e2aea77cc8731dd31cec3c04ed9868e0d9a71ec50f1db11c4e05587129793281c55e4bad81960df2519c3d901a20f7a389c4db0c9114be1098d8280b338f4519405780b2015c389852f0dda1bd4364452f9dd21c4c77c8bc9175a14ba77fc2130ead2eb65d6879711fe3bb25d6c847011a022c0438eff1102237c5e1896712de2f345d688ff12063afc3d4839907662efc5d28ba904560a3a77fc08d0116237449d88d88a5f3bb447f87971dfe2efc3d9879b0a5e2ec277fc08d011601bc036885711b223e44524ef98e263be47764efd8c6e3bee6c48a8e9df33bdc5d88cf50a5f3be42978bc29df3023404388ff12061e5c1d685710ce62e8277bc7b911fd3bd60e4870a9de702ec1b54ef184861e0a777c5fd0e0d3bb64798bcc9b8f090c47687831b8e2c0251bcb0d146d2b5e5868ad69dd7084c1b38da91b093ba6389805900ae1b4437286ce8e2701bc0358ee70e261bfa773c8ef128a253c5e6808b01123a7c25e8cf717593b7e1d08902976f2a8c54dcac31475268e54e8b1b1601267e310851709d6195469786368e271c4c4cf8ec913462f347738bac93472ecc5db8ec9179a267c36989a313862e824d1c621011a0224043813702620f3c1cc80ab174a3b4c54789a315361954482850f0f2e1efc76f4ee78112021c1df8ba11d3e04da772c407126538e671c8ed29dc71884766c0bb1d9a3b4a754c2431a6b0c94132499f81ba2ecc5db86d30112021c7718ba9133e2f3469a80ab01762e8474f8138933f2ecc3698ee300d62d6c07e8ba901ba2ecc5db86210112021c0358b5b01fe0d1c051813907320f545d28ea91476267c55186569d530e4c1218ea89dc70224043806b16b63b8c7728bcd01fa0f3409c4ee581ba2edc310808d0112021c0358b5b0cae2a6c4d18a8f0c6e136c07e813907320f244828ba50f2e1efc2b98bb09dc703745db80ab1a6b188469a4ee18f7e241276fc57117613b367668a8e9daf3b5c1b44edd864a22c276dc6210c6d3b6643887809daf38dc5134ed58f6623fa769c6210c710efe1df89029da316743524ecf92ae250252bc3bf120926864d08a569d9b268c54d8ecb81ca195a764c8ef17a53b1e6fd89369d8b0d3c1c8499b93362b2a761c5fd115d3b062fe88b89d7f1e6c47f4ebd8a2e1e1275dc79711fd3ae63da88fe9d6f03441be44e989d21d4a75ac0e51d67116c1c84eb1877a2412757c2430f093ab631286271a453aae39a882909da1d4a754c8f117853a9e0878ea594662c944eb4ea3923e209c4984ea1924e0d3c4764e9f8732240a74ec6590a7e043274dc1c3016e042a4c5cb15131526ee4dd80689d33039432c4e9785960b1424a4e9581ca0e4a749c8f517a5345e28b85fd115e2bc45928d169d23070423184929d1f02dc1b44dd78176375a746c64306f93a2e3118636935b26b402a4e898c423a1e05d86389d0b13ac3a94e83869a2622694cdb50ea526264c48d289d03145c32a4e7f964236dc31c4e7d883e24ca73dc0bb06d139e627587531cef2b3431b4e75852a0a6434c8695028a05242bf857b1a4529e65888a7888a313542d8850a889f114402d844e9ce725bc73886c31b7139c64a086c51bd5380630a8e009b73111c6dc4e6f8b7616dc3b24e6d8d7e374c4a086c11b7139ae2d9859a9cd3170403086c110d9399e2de85069ccb16f42854e639cba39864318d369cbf397442f8d369cbb25042228d369cb7326c3348c889cb3395c63587b7180d395e3ce879f17f539560d281b1097534de35b8d369ca7223c30688dc9ca30f3c0ef81369c9f1a143984e3f88860de2514ce3f145135be4468d6e9c9b06146f54e4b8766240a724c8df1c8f0c1c46a4e458496)) (q (ReplayFast.packedGroup 6 0x22c81c4f9787863eda046c08d1f2d399e0158e669ccb00ac7324537807614da299c03b0a6514d601d85348a6300ec298404d806a013230fc08d0c3d186604686188c3b023430e461b811a186a06ac02701a9035e01380d681b3009c06c434181160d0219fc08b067d0d16045834483c302240f041e78112079a024c035009107a604481e8809700d40254d7d858235f20f1c08903c503e601b80f881fb00dc07e40fb806e03ea12ac03904a9094601c825081ff00dc07f45078056141a06dc02701b50d0e045834283cb02240f242538072094a12bc03904ad142e015850a8a1300ac284450d8056143211ac029046908c60148230846700a4119422f805208ba7e8c0891fa13fd60138ff49f0f16c47c344518056114281ec21d044e0ada4c3c7330e7a1cfc0038219130e2c444fc503b91d20d4410b8754a0730b4c1a15037909e1d9a80ac1c907621242804c18b0da2017c22b4fd792de3f5a7fec047026d3f6e2cb881884df09bc2378c889faf10cc72684be9fa7211c4a04fc58b2e204a7dcc1d9097d35be2f585dd11b92ece46b85df11bd2b9e2cb85ec92bf0e7c6a8426f84de31845738c7f12be3f12573cfc50f2e2ecc59d87a30f4e1e746418c8518fa0cf41e88975096e10c4217806110ce39bc46f455595f22b9a137c55511e209bc2169037183109be7e98c851f723a7c6428bb316ee15541378d6f067a12d40e98bdf075a40e27dccfd3190a3f1464187ad1f713f4e47885549f77011c09c45559f8a1e5c5d98b3b18fe40542aa8431085e01847f78c8519da1e6c19e86131f7631f22aad01518fe3f143cb8bb3167615546428ced0f360cf463e84bb1fa63f6a2aac3d1096e0cf47eb426f9f8a15541378c611ffa31fc4afc8f1190a1ecc4af4ffd9f8a1e5c5d98b3b0f461e9c3ce8c83190a31f419e88d707a2219c21884b684df09bc2168c1920120cf47fe88f1206f32141d09038a01309bc2178bb3167610c403085551f8a1e5c806903d1ffb3f146768fcb9fde3212137c5551f8a1e5c5bb8bb316763f2c19e8331066e320c7eb83ff07fa23c464287ad18fa09bc15b824d043e1e543b5852d0a0201f40a980609faf3f143cb8bb319da32141e88ff9123a1a0c7fe4fcb8aaa40ea7d6ce9f096d257e63e8fad207115562aa833d12be320a2aacfc5201232142aa8c610f663ee663e89031f5b0e641d08fb88aab40246428555095e3eb481c4a2b961a28aa2aad009190a405481b89791f8a1e5c5bb8bb316763f2c1fe83ff096a3f5c2aa8179049e093446c9029204540de81b8399201240e281bd009190a3f1464187ad206d40ce1148766a02b40246428e9f1f8a31fc3cd903695c72c6c571426f9f5e0acc19b8331202a0ffc8198795109e09bc030903f82f212e281ec8f5191140ee25b83d11d3e321281cc903190940de63e8fb7205b3b7c60c4fd7851a011c7eb4555867a183425a902d049e1e542aa828ca06b0a8c18a503387fa1d9c15982690f2a40562968529202940c642788130b621d924afc95f191140be0bf83fea05b01f40d183fe92bf229c7e2895f190a23d467641af835e0ffa815c62918ed39367268940a05321244258060a04f214c4a0502585560ff24dcc9b900d13f6e25b83cf1fb5408e16c82b6a043145c7e04ee98a2e3ba280fc88310921644409501d884e24ca17ec2fd05f60e3a7e5c3cf07863f2a80dc0b7084e0da280ac07d202a0ffa4dac055156a26d280cc6290ca9405e4738752a02b057400d5013923e40464108930a01f1cac46f500d91ae16ec46e4af795ee2be455f500b835212f2804c95f1911401e49990059b9e2a72801c1dd0975262e4c580069fb73f6c25d498d864e01544c68a2094cb2c2c532500185de0bb41c74fff9512298e58a8a629ffb3f6c25c4ffb886625027fcc7eb1fef1a2448e4fc59fde3f127fac0a502f603627f9c1fd04693fc6023812e9fdf23bc6444fed8a1e15c27f5c1ff07f93fa60238689026d3f9e490892e9fcb03945ef4fe38726080c11b82869fc30b541fe4fdf848e1cfc3c14fdd8a021da2714c87910f601a471484689fb73f441ff4d1b8c02346c0344fd985660ff27ebc3ff1fa212d27eac8f318ed3f4e30b81dd1f753f460d1817903c53f3e0dc870e9f9b075c0b081b69f97306470f8bde9f933cbc6304fc782f20ffa7e0cfc10f013f1647f8c849e1722bc569cf0b15a52b6657c887115b21e1a7e1c62918f13f0647386589f7f25e47dec61711b93eee43388de9f7330647dbc22b1c2d3ed645889311f67373c5794fb18a021d927d7c40507fa05f46994fad87320e8460c842d0969382e03489b91349219e42d8e0a90cb219402f88669f57247c6b84a69962229a27d4c7b11db93cf602e805b10d111f60728f3d1d3111ee23e807708f53e9e58e8abd126605cc3854fa5861a0ada7d1c6c50d8601827d0c6bf0d8201827cfc05d00be11327cec5fd10e61e8c41088ae9f370dec1bb818701ad3e6661f840f18ad35d66ba802b0ed53e5e2dd86189cf31ccc73c4f9587460d3c22d838e96032c044764d5d8e7635727c9c21f0ecd3dee1218f7b0f0137ce01c8df29f230ccc44888dc9a9b188c6a64d7f89d635fc3a98d5316093e261098f890a5d3e3e5ca807c9f1b23bc7c5c8f7192d3a863998735198d268e75089a31d9526e658889b89f1336a41b34f8789aa) (ReplayFast.packedGroup 6 0x41bc60f508f864a2c5283fc4f1000e299a266c4cd0b8e18e431b80b50a76169c847507d988e41f483f5093998241e6602907912050b4641582d0a0fb424483e8c2ca1131ccc39c9088a12324a4655507d991241f4662508f89e2298453489890e7e148a83eccab20fa3042843c73311e2301a83ed06d11fa326c65c8d938c46364c54e8abb0caa195c383870b1c6a06441ce80850b8e00cc1098623211e1cdc39c9087151e2a6452c8a310d321a547c081450292168483e50878e721cdc39980330c6e3b4c27580b5210d423e04282130c460d244fa89f711da2aac6db8a310d321a547698b2f1f0205142d080bb082242360e5908b932a27c26c9c623069236ac6f78a5b14ba364c31b8ed3165e1a6434a87330e6e1ce439a84eb09da02f405d80b5028e422432a8e3715721c1c38585c50396160c53d89f0a11300cc2e690878a46001c536508589da18da841c98f14f9420660f8c1d0daa306a83fcce120aa23fa83ec4111a4541ee4f18d0aa0f30edc75c8c20a0ef18a432b5075920641ce83983bd07662fd2839cbf9076e3052838c3ab07422fd2837c3b712052cbe2048b2ea0db32e464d86d5195541ae1a7838ea0d30a9440b50678bba179c2b8506588b6103c247506385663eba830c5fb0bea26ea82fc55b0ac2236282ecaef19ee2c0282dc0d308820de282cc0e50cb5415e1d683ab17a9415666287b51821414e0d481e2a0a3219c03085050ed9413e8148812a09b01ec2f1881b164e0ad2825c923123e30fa824c7b5120d411e0d980fca08b179c29b50439242247c651503b9d5e3fce66b882719893ede66b8cdd199e3e2643988029d5f335c5ce8cc49cdb3a844138752973b1cd43a94b6b96d633444138cbe973333146088eaf199d2e562f588a3172301dc37f40278052009c1bd4b8d80ea01c437f4b89917a23144094b859246311a5c0c8e311ca195c5db839296f713fc2b54b77836603fa5b9c7b10f763302026c08700992dbe1d183a517a92dae410883119792cee0c4864880af015c3578b3a96cf24844918c3696c70d0416f8b5f85a620525adc0d102652cde00a8b3696ab10544918831167e37f449846518ca20e4a5a7c813164e21ba5a2c76d163707f458d4b418f76240259fc2131b192cee34f86b3164e018259bc0cb16670dec1bc82e104612cbe1a483af04260d9a595c45b0746123a594c59909b12c9e40982d910352c960e483bb09292c6e16a822e962b0d3c22d83a304860e3c589cde7091d2c461d1824304ca3b2c0214b0f8422360a57bcaf711712c361a3903a96171e7c7c44b0792e239b200dcb4f00352c1659f8b0696072cec5824b0196662c0a57fcb5516012be65a08afe95df2d4c57c4ac396b22bba55acb4b15852ab659b8ab495532cb45564aa796522aa2551cb49154d2a165a28aa295032cac5424a4d965e2a0201acb27149900960128034961300a47f9407d86023eda026c02500990126012804880970094025404380fe010a020c07f0081011603f8044808700b40214041805a0102022c02d0089004e009807c8023004403e400f801e01f200dcb9100352c1e5bd801a960b2ddc00d4b0396de006a580cb9900352bfe5c0801a95f32e5400d4aef973a006a561cb8d00352ad65b9801a955b2d9c00d4aa996be006a553cb8900352a8e5c2801a950b2d8c00d4a8196d6006a526cb5b003501ce039801a80e301c400d403b8076006a01cc039003500d601a801a80eb01d400d4037806e006a02aca4d00a9001e526800693e729344f94a01949a2802034cab500d1264e55a899294ff2ad454049ab956a26aa4d9caef13652656577899493232bbc4c84a7b95de29fa4c7cb0b131d27f658589fc93ab2c2c4ea49cf9616273a4d4cb0b135124ae58a892a94bf2c5453d4a11962a28424fdcb1513f5273658a89cc94332c4450c4a0f9622283a4facb0d13e9272658689c894bb2c6c58049c196362702050cb1b0141296e58d8aa894832c6c52049eb964a27aa52ccb25154d068652c81a0937f29644df4a4594b229124efca5913bd271e56189c682ef2b0c0bb49b7958626da50ecac31559286e5618aa28b5b2be42d644d195f2134217fcaf905fd0b4657c82d083f32be40fc492b962624aa50ccb0f125523b658488ec93ef2c1c47649f5960623b24f5caff11d927a658288ec8b5b2a142d644d194ba13424e4ca5b09a1271e52f84d085ff287417f49c594360bfa168ca1905a107e64fb81f8938327d40fc41a193d606820bbc9e902ed02864e280a0937f272405049b7938e0282034c9c100d126ce4df806880ab26dc02a49b1936201524cac9b300a9001e4ca80069327264c00349919322001a4c7c98f000d41062e080609f0b18847654e75924e39d26bfc7351afd3bae3db8eea9cf31ccc7c24e4d8f3a39e26afc02f1abd355e0188d56811302247264f658f463d9272fc96f1cbd261e01089869d370ec474d4ff987aa3fe27f4c3d51fd114be3cf852e81df00bc077432981060ca20e5c0810395073604081cc8183007c060432781060c9a10bc021042d086601082188a4300cc29045238066148a278c02309e135ee0118d7a89df008c27745ff810a17fa021c01d0085010600e80408c0702143014601810a1802022c01d008902fe00f80be9adb247c6b64ff385aa3fca7fdc96b1ff540e61e38e169f6f))) (q (q (ReplayFast.packedGroup 6 0x7e60fc8cb8a26b1f6c46b41f983f2338a88fce870c4b1894313898a89c726e44de898f09c626b2866c1ff0569428e07589889693281413041f9a19a0d240fc8b4911c6249c6088cd721462fcc1da80bb223e28bc6db8e86a23f0da41b584070426366c66250a3924e335c6088bd316b2238c47090a319c241f462f83af16b22f4c83e8c5f081204045e88b9b16ae0d241f0911f0a7223c4667912d198a084c597879f145a28bc6a9899d1b6e1d5c69b84ed09ca0afc31c9133817a02d44d689b1131244c64d4823d0086098a896cd9b109a1f7c3b382e11a6d447e5ac8bd320fa18cc63a8eeb198a366c4268f9f1a6e0b5c1708d270a0e1db25a4c349182241bc670911f075e2d2462f51278812291a88fd127182241bc6708bd117362d5c1a486931692317c20488f319361884896910908223e041b48203040a02d488f9131165e3312898d12f0ece213466b873b099544be3ec87c719ba423c667511f88120d244fa89eb1486294c54783ef221a447a896c4090692289c5178def1a3e28fc6db8a5107220e3c1f7910d0922123c075823b02da0c7c88fd11f02992d264798b492257188464d512991e6326a893cc1120de33844798c9b0c420d245a49096a24b2a5c7694b4998222f4c5ac8e630d6e3974662881d10a6084c5a48cd70e6a448e4f58ac70ea944866a98754a23f27944f3898f09c6265288ec07f0106099a88dc2f105f6098288cc9b9135a13b431f44e38c4a138c31b4a15829a285414e51178e6a324a88ac19507212d263d8879f222a397c4788b48a22b23c466451138c4a1d044fa4a47817640545238368a2230aa440a510f8c42195a886c40903821242885c62113e944261a48413220f02f41b45105835212ea881c013001e00e2880c36902de0fba87fc8510ed943f601f854aa1f71f143b350f9906617ec45750f584261d6a866c1f919c61ac4644507d8d6a1adc83e41f983f243d447990cca1ef1cf439f8d0ca1eb07e460888f320de3382208c349082118d61b588e70c6a1d5a756c205041e3ab2879c3b51b6702ec6d98e86a1e317142c150ef89b643b63e3876aa1d718943138988a1d31ed475850e78c62263a872c3b720912106420805515d9438e1098712a1c314ec3834713959237bc3ab871306d5437e120823d1a1943763cb90dba0e2240286cc5f70e0d435e1018766a1ab1dac3b282e3045d434e737861888231044868c20f06cd29a65348a609cd739ac7d150cf8c6218bc0a38d0ca16b33442fe8c6c9cd7218c4a082e105ae1db440a881909fa1794735509d803e00841b541f983f2427467190b519c230448378c2ca19b2fd461490cb8756240a864ca910c6d431e47f8c28a18b23fc65350c391fe334a860c8ff199542d683690911972326c6448c2d0c420d2485a90bb19ae132c39d8f8314ba27ac2878517153a2aec5478c750cae1c1c38586390c6e17bc08184db0ad21a245f950bf94862aac73a83eca17b136c101876aa17721344a087650b7a429e0c586c8a13b07e48538ce320da424465c8c11193632ac61683490c522f4c5ac90b5213a317c20483af11e2333c85b8cd70e763e0c4f58517144e31d41b4867d0a0642e60558648a16f21343b3894105c23e8a84ec629090642744788ccf0e76268c5f98681215d42d63ec87c70fbe33746678f4918e942ce19283af091d42c63e387df18d542be1e9891ca1571f643b350a7a14e42945fa8c2920ea42ac61390ad8f7623fa855cb2d175239ca854c3251d81426e27e84d89b2720944d741f9998a0f846c981f92135429e6158cdf20de303a84dd09b214b3384851d06f18212d4e5a98bcd2102334a0fcd06d03f2326a843c1030e1507e60fc8caa938b03044c889d0899723c466742d191e231520fcd0911972271467181f9185908e6108840b063e0a5416841f98c5223f41a4908713d627dc4f48f831572289c50d8a1d0066425432b8e3516b22f4c6088213165e42747d186950e161a6473a82bf0afa132c2bd8191028a05244d789b1131e342c11c81f8a10f421c39a87390e6e0d2422c8b571736427459783af0812289c6f78a3f14a20fbc1f6848f02920c6418f898f14260a724e2c9c5185942861a789f4a133052469149c59822424484c8ce3069218a447e90a113d627dc52e89f51f062ae45138a1b143a28d45218033212a1c1c3858b2f0cae1a6434a85c70b4206e40c88c5f1c6a05140a484cb213a39d41f68407082212e425d89ad07320c5c4dc898905fa08e44e250a18c521cd43628ec916b2427466b8fa3165e214c513894114b20b5c84fc6950aea206284cc3490c52424484c89eb13ee289c50e82130c521a641f1839d1f014266399909911e2333284cc735213237bc597909d96b22f4c66b908118bd426639a87390e6e18a447e9091153a2aec32a8657006638d40cd90950e0e171c5ac8bd319ae420462f8b2f08ba289c6858a591316026434c509788b6317a84ac08501021c3a840c6c50d8641f64298db91281364e83e8d9317ee304c477906f1885364e6c988ef2102426484a86d5192e41bc5ff5093995a323c36a8c9e9b27364c4948c01183a23bc84b4d9391de424c6c98bfd183241bc6424d939b26325c5ff906f1835364e84a8d9321372fd475c8c289b27364c84ccc01212f41bc6534d939b263b7c6064d93a0de364a84acc03196a) (ReplayFast.packedGroup 6 0x1f7c8a0425d863230448378ce11b1a080c20a834914aa31d4026863307c22e145e88b9b16ae32e42088c5f04ba1a0472d8bf30daa1b7436d901b0392097c2fb8ee70a973c04388425fa316451c685845d22d509766c68203082a0d241b480ab14aa31d46088cb90c923b9c26d8b1d164629cc4d091bb04be09742a5870508b61242208d06f19c23634101841506920da40558a5518ea18cc65c897519ba17f43de84110d02396c5f9803f1dce2c7453990fd21d9104665c86491dce2c745908a73158243f43888bf303720f4c09c431998222bdc62f8c1120de33846c6820314aa31d4208841518222f445cd8b5719723b9c8ca8b21164617dc2f88ac1134246a438591bb135e070418c8d0a95ef41bc670897519ba41bc6708d8d0406295463a8cb90bfa465252ac7df1b411696608819719c642944b5896718be3374204832514aa30444b58c5f12ce33741928409237230444b58c5f075e10247c08203197216944b38cdd17a22e6c5ab8af719123ab45298a4f1f9e42c466b884d225e1d9a858ca9306920da405a91091f02080c493911313d6453431b873b09b6139c858876a9f9f18848944ead98220c948dd4af78d62459a2d2cc1112d6317c4b38cdd064a10242d28a55998a46e45974915935226c22d2cc1112d6317c4b38cdd064a10248dc8c1112d6317c1d784091f02080c1a4836901561694644919d17e6259c66e832515ee335c4268767122a245c3ef91bb009a31d452a81390bfa2b047e74af798220ebc884840906920da47c08af7040a080c05a8411064a249c7568bd117362d5c87589eb157a1cec5498ccf21de18da756ca4f23752bde608832508122f445cd8b571d5a17ec3838af723772cac60845a5982225ac62f896719ba0c9420485a5237337bc5288b2a8b4b18cc608896b18be259c66e8325075e10245e88b9b16ae24ec3589091195616940e391a9092a2bde4d08ac48b4b0ebc2088325081246e42d28ab9149e1c1c385848f0bea17ec0e0845d137516967c082030692296434a89eb0d32133c0a4914d0ece17ec2d2879715ee1c1a8dcc3af08123e04102834906d20c94318862f229a26442fd89d10e0e030456289a1164946de8c98542a36b1c1c0c98710a36717ec2d588aea363342428351af852204ec1f850eb8e0e17ec4d690eb13121d044f551ad8e82263a8d5c511233146a60e3870aa34f024407750fd89b6140c87e8c74a34b1ccc66751a3906e22ba8d0cdcf1469467e3b3876d0fbe141a8cec3b51cf537f66fe8368a33714543c351998c5619528cbc321107222c28cacee71e021c1a830c08520c1464e71b8a6ea24f0ec489351918c4219528c7c93b1025463652c8ab8a3170ed42098411135d42ce20490b2a1fb17f487e51898a061f6c8c3c8450ec9461616b8814a3071db48c0cb1b103145fe58d8766a2fb17ec383517b8f8a215c3b3517999a61cd466051778e161c1c0c881cb0bf6422a8bac409202917e62fc8823115d45ce0a28698a2e300fc2a349f1839626cc4f84b41876e2d028b7c575102545b60bd80a501a945ae1a48409202a0fbc5208a509d1f21343b644138692104c74751278692449a8b4c0410a91450e1488814832f065c6164f1b907a2c3a1e0c3c1120535863ed8766975316bc30c4577881e072424841f99752003c00980111551065e0fc819718220e7460884151dce2c5c51f83e1170a0d246b08cab07de05140a4914316422b0452c8b1d146e28ac65c8f8108220da4102890319c2459c2bb9087072115de5e88b9b16ae030447989cb13a2326c4c489950c5215dc34a4d6198220e74608914319123b9c58e8e3b146e28ac6558349082a0da459f80ab198a240c67091671ac22fcc4798f1b1935459e479906ca2c7140c3245145830a04e212dc903194d065e608839d228a304465c869303f2065c12d915b946244565918ee6a203065404c814c84b7240c67083e1170a44045e88b57069210547c08369167e33147738b1d162e2c8451b8a73147e2b041f7915b04b644548a3515b812603044e589e1072206540a64197a28a32246088cb90d260d240fc841507c22e144818ce11dce2c7458b8b21145628dc5398a3f15823e041b48b3f015633146b08bf304b6456c1a48a2b06d22fcc0568c111f0208142088bd117362d5c0cb89b5229a0fc450b82f5053a1d044fa862b2251096e05582031912458c72d867d18ea00fc2fb8711020643b426d854b04b60e4a876d1670a92145c8768ccea2cf1e5c3b551638c92136c2818c75007e17dc8b14d6198221a043248503009a116c62f83d311e204d466780dd1ac145960cf86db1a15458e2a587ab09954586399879f0ead065e0cb9146a2bf0044540515d80222bba880c349082a407458e8b17145628fc880515ba03a37f480d515996422b0438551578be21c3a6e8c01f003a374408651558b2218628a9c5030ed1454651789dd0219453e4818b92a29b3e04208914b840a348a8a4c62d0132195a8a3c34908220da44ca809313ce05328a2c1f91822450e1ce8ee7163a28ac5498bd117362d5c1a4841507c22e144818f81221210441b48b3f19c2080c10280b5198a23cc64d86211db627d426d84c90ed626243ef89ad2283139c63a513f93c226b289ec8f316f144ee31380b50c7144e66ac89e8a26f1ccc77541f983f230b2730ce611281)) (q (ReplayFast.packedGroup 6 0x2a6c51b875307260e443bb8463243e488c65c86a719562484912c62913e9488e36d9058a43f286c0728d570c5619623acca1b0e66209c41d8055136226b4541898f0c56147432e89c70b9e48242c28a3512422972084cc9b01ca338c62f841f04b2333c39984db068e0e645e88b9b16ae0d9c5168a27145e37bc6a98d1f1c6e277452887590eae0e4c8f98391106220f441d879d0eee091c231916b008a04244d789ad1a16487c05689890c5613442e7865ca43f0e640864109816e070c084516b883e269c4d489af1446070c1948494a267333c3998745068e2f445cd8c110486084c3cf9161158e2b446c48d1f141a2e643c1839304c6145c28f82fd01da03948b54d4f868e0d644788ccf122224341cc8d4f19c648b41ea83d31822317c1219223083e0d9c5168a27133a356468f838f08b2116c6239133198a1ccc585879f103a20c4130878319ba0c5c43888d6a2671dac86a822316360ff4202909782fa115a6a7c34711e2333c4798c9b122224344898399243e304412192231a9e311c899881d212e48946628b0b0a5e10245638c5f1a3e0f4c1c980e517e548965e98b5910c6366c73088571f46335c655909119ba322439d862314ba1e944398ad50f05425e40e8243068e2f4c5ac840706ce2c2c5138cc51a3e374c1c78447212d44ce6089223199e090c1a389410eca101c66283670f3e28b44ce8d5904c648a45cc4dc98a1e145c9124d4f9222487c608922311e2333c121834706b223cc64d890d07322f4c5e88b9b16b22d5c6a789411ff61d94203843b087a317c1eb8cc506ce34dc7d08fa300c204043cf8a2d145e41b4644859f133a36dc76d899f04c23b4c272831f2265353e90f8c11068e23c4667839917a62d6440e8d4f080e10f45858dd31989353e90f891312220d644788ccf11e6326c486839917a62d646a792331912331459d8e712472409c66e8dc919ad487e4788ccf11e6326c488890d12260e641e883d5243e317a6a7c81d0c420d1c1ac8ccf17a62d646088243244648cc66287330f3e14bc5638acf15a236244f58db7141a2e646a782630a1e489a919c76b1ba62c6c915c17f0805488e10182132465487e1a3835917a62d645f980e5243e48dc623923b13b228d41c8845924463224915810b090e0da291dcbf3243e0d645e98b591b5637bc1b48407128248e47448c88a47319247d1916d05b2100a91bc34708b6102491ac3911a87350c51a52338ed63312916c91317e6487c4798c9b01ca0d1c1ac88f1199e24441cc8ce3245a289c9158d1f19120e4c1c886491676090c22c916d18220f44917923198be116c623522f87fe101416b8456a45b0d1c488839906d60da4101841f0ed6317c66283d104263042915c621144e28bc71b89dd0cb20434914c50f0a2e489e01e92258ade31d2911c64922da3e8c90dc3ff05ae101279fc34711e2333c3cc873312260e645e88b9b1e7e486460883d107aa317c5f9841f24361d4c26d921f24430da45158b1d2439487e05580bb0c92322290ec41f1271486e6a98b1f127148661a387990e6614bc5858243158e107c6c48d1f0f060e4c714c38f033638a279fc8f1199e3cfc61683c70796485e62f8c111ed3103c8474f3f869e248c4788ccf11e6326c1cc8415161630441e883d518be2fcc22d8d1301ca3da26e4c8730f321cd41e683d5185a304479f82f3848637220fac2f303ea0a6a90ac3ff08060c2c811521384561d9a908c41f075e084c903520f9f5248365648af2a417108c0e18494a4130e448f984631371481e54d8a2b0eaa48164748366a407168c277520189d6188c8ffd1bd0ea532de1158851109e0ddc1bd818700c12eee4918cb718712be65dd8011001e2be2690c20d1a4147f639c834b14b947ee20a91f986d247de6d88638a3eb0f1470b40f9835603e20cfc19f1a1547ce1c882f9072547c631585110cb147be056834d06d13766324818b1bb1360682d8d80a3db1f8c8f5c0470add47a666b8ccf1a571cec69551e78022004c01b51e583be04e28f1c5051e5947863118698a3bf0cec46d51dd83be12e28edc1ef05860a728ecc7ad180907ce0f98218a3af38ec32c4f1584063c528eac9df1549474e39e89f4a3a3278488051cf962e296434a51cd948a2c8a8e5c149028a03028e4cdb713ed471e18e848e9cf70ec473d51c58c422ff28e1c54d09a614228e0c7b11e7f084c79f51bf9b6218ea8dcc6c1237146f66a989e8a23b084c1315113810a020c45b4dd390c2374a5a5d11d04262ef2014c02919462d2c731402b89ce150a014d113109a00a4015876ca3770edc77051b9a04e11147d0517f806600bc32c516b93722694021514d8e7629728a3c60b0e61450602a8a8ca25f13b441990f4a227366c2238b06a1fb1cd440f8752a1df2cbc64f50ed817618ea0cbc197185943ae3c088e70ca942c67e79087135a429641b892ea10f1064499501b957a3e9c86c89ac9f9f105c7bcc83912613ab671d8a931ef2443a6d0c4db1db52bde5498e3b15823b4c843910e8bef0eec0e484928b4b090c83544118e7e08f43c14319a2fe205212ec4d50b6214220cbc197182216941ce8c1104ba33148ad8b3e84bf116c2bb425da2b630448378ce104ba32247738b1d082a30446c6820307c22e147e78a9306920da405a910917a22e6c5ab863713ea136c264876b229a) (ReplayFast.packedGroup 6 0x2e311800a885303b432b4027932a2924214400d924642c2005c0bb23f50026006800b001223bc577802712052cb647b8536804f0e641d080271659498621683fca4bf21cc39d8dc6a4bb0c1c1a0510d88be443292dc5a71db5496692b849102e23b4a92bc1751da5495618e82fd1161494e36a8eeea4a30ac440a524f9b9e24bc3a3cdab14ba1d1c31b524d8e6e1ce44c451bf89d636141b588e7237d18fe54b863ea4971cdc39c8d22a3ef02ec31091f696570c94595524993ee286c74c52478a2e3be276bc62101763b5c7655245827204d40d281e49e9318847a45243908e204a920ca910e1548fe27582131efd48f67778abd157638ec6e786552477238c4975239817a48de27684e51a4548ce4f58b16a45b06e43855227825e47a60d481e4a0830de41bb8941019a0b8c82051bd907a108449c4f37842a3cda8d8c851109e01828c9c2430e7a0e4c075898ea2d70f34899c0d106f144b602e805b10d942de32c90979eb61e12708c5170f5600fc3c284899c221522132c24301ca145c3d5803f1d322a84552899d13be28f4132810f09120e5279dc7e50ae5361e28b803f1d32464c2a44d4f8a3a147c6864b158892112c0304319928211242258d86821323c466788f319362444486839917a62d641a38d4f09b6042418c8bf307aa30441218b15191218848998cc51e7631d4280909719ae1cec7208dd310ae33743d291e915aa29744928cab1cc2249c21e8c469c8325043b3818b1c81425e896884d1b3642ec3b382e11f413cee64484db0a72145c3d58f3b0f0a1e1c39d887119ae40c442691b09e772b54757cdab1db52c566678c110486136c1a38bd316b21ac465586292266331485b850319ae31d439d89250a2e1eac52e84c195aa1e1218cc1091a9e23c466788f31936244448683990632317c07284db068e130458a8c890c4202ec2e8863b151e2a6468f89df0722121c0854b15998a1ccc26d8bd316b21ac46558629162a311c79d89411ce220747d18cdd10aa1e6466b8eaf124a46f279dc43b1f452c5622d9091072229de51e88ec8983039426d834717a62d642608c89216e140c66b8c750e76145c58a862914ed2c5632c8a9d14ba249453bc6b119551306072834717a62d6431080bb0ba218ec2038409151e25046238d1f1ba605fc1c8845907fd0c664798c9b01ca04246a784db068e23c4667890d07322f4c5ac83d114ee304463a8243072628d46d59133198a398c2818cab191208163118e868213353c26d834711e2333c4798c9b12220e646718109198a081440e876706322fcc07284c107a229dc6088c750486140c1c98c89146a188405d8dab0c7513065f9820309b60d1c1ac839917a62d6462f83d7083e08a42e883671912289c28185051c6e31d403085171d3218a43598caa863304246628911040a20743b3820319c60d1c1ac88f1199e0e641ea83d318222c6c62f8243083e0d9c5138d1f071e116422d8c47080a0ff41709096840b04246628ce3068e23c466788f319362444489839917a62f445cd8b5916ae0c6466e8f3b140a28d45288ad515e645ac1ea83d31822317c12187a5083e0c941c9838f23d22c5413088b104ca125406e80eb01da11642308c47040608144388879007a06e47d78767206e418c685813105b2262c03084c101862b0a8b5cf3b146a04246628ce31a9e136c1a388f1199e23cc64d839917e603941c9824318220f4462f841f244e174463a850319113cee0848cc519c6353c26d88f3193636ac79d8bf322d6317c53b8c750a06375c6444f3b9b9e338c1e9921d18bd0c660848cc519c6353c26d835911e2333c4798c9b12220e6479d8c750a2e29dc62f922707aa304412187ab063245ac56a52299db6322218cc7870f0a21c439d8cd7108a0c62913c41f0a2e0d1c5e88b9b16ae2fcc07285d1191245ac51a8a9d072647cc1c8865923e2416412386290c5a262c65591650d4e32e28b5c41f1b9e24e253bc8f3193623c466785171a9e136c1a3839907a60f445f98c1101ca090c3d5803f072629dc2a34f3b821233146a784db068e23c466788f319360e642818c890c4245ac62f83d307a22fcc60880e50176090c1c98f3b0c7545ae4798c9b1a9e042466285031912188467184db068e23c466789110732107c8b582031e7f3cfc1b3516b8ece211466b891f0e7645464fa8b1d12613cfe3108a2f1b6e18da3acc84511a9174631080bb152e18ea084cce31a9e136c1a388f1199e23cc64d891112260e645e88b9b0e6644cc1e883d518be2fcc20f80e5021217441b48a2d144e354c68f8e3707263cfc66e87590ea61e743bb8c7522a2489c01e89a52412170c911921f19723a6e30b85708eb3338c79f839911e223cc64d8d4f09b644cc1e88c5f07aa2fcc0728347083e333c08485d106d2289c68f91f31bde294451789dd1c6e0854106825917a22e6c5ab883b22d6489c63a85171d323a6c3168758a44f0e6447888f31936353c26d913304b214e402291509e7f20c479f521f89a614da8a8c39911e223cc64d8d4f09b644cc1e88c5f07aa2fcc0728347083e45441b445d1842a0834072841f0e660d1c5e88b9b16ae02ec05b80ad1912487c5908a3b15b624e48f9839110761d3423189b1135e263c685862b0a3a1e042e885d709a22a8432e521f81ca1ccc5e88b9b16ae286c3ac8939163a)))) (q (q (q (ReplayFast.packedGroup 6 0x3afc5e1536785920b3c24a5365934e010a9b1c7330f054d8641387351d461d54203935f84060dda9aec83513594d6e147828d03f608d29acc25705094d5e20f834706d10bee17d8d0aa6ab022c043806d00d601bc47f89030f2e1ecc3df8399177e2e94147822b26a70e840fc5351884624ca9a7c4e70c6d4d3626d863c89870c74261534b90720c8c45853498eca1db413c87f4a68f1a5449793458aea2074409524fa49e13c29a1c90d06f138c6112837c87771ef401f83bb1c61390e26d8e42a683248c2078930a67f035c1be533d8406360a99dcec912062f3299cc16308054cde413875482e305c48a0d1410c014cd65448600a66720c499487529edb20847b6533195ae1e02997c6211ebd3a163d78e84a65b3e745798dcf1e454cae2758e4d0ea6238c994cd53163e24ba993cac915394c9652e8a351aa14c8e26d8764a643136c721892ea63f04dc09c80a301fd4c762b8921f0ae54c6e29b84d710254c6642784fb102617a426c5317867a235a98ac44710a54c4e21c83fca623207c401465191d61942976c91f1b9e36ac4718637227602f49768938a61f005c06b530d85662062982c37b06ee061c982530b86ee4c2621a843700c14c1e1bd83770ece1dac0c385bf260b0b940304d3b8f2e2f0c65b8766901b20341718d3b1f5d34c61588d30a6070ac41fe831310294c061ff840503160b5c03050eb9b1238dc87552ff87960f3402452fd8d1a01242b64e85903e3a1297dc5c103160182873c62f21cd4be60bc8166a5ef1b047d08deb25eb10ec4a05205953628ac902875689d320ec27441cf92ea4bd425c81cf00c14bd64ba833b096d4bce86c87070e1617c40b989baa5e325bc19e88dea5df008c010875aa5db0b3469085ab25d70154576883ea5d3032c0698166a5cf02f48d48a911da529ee2c18a7b13cd2e865d080110026003c5535265868e4992972c34707360e3a971cbf51846309c60a908f18254af664885a5186946662b08e6689870c8c4dd431989864662004c009063136060048d80962b002458a51e78012479a6e9c0091ba546c600491b0a04f002481350818012420265bc009196d39060048e409bb300246ec4e618012398283ec00920f939760048e5ca2070024881505180124142735c0091cd5418e004906280e700240394b8d80122e32827c009209d015e004805680e300240384037801200da03ac00900e900e600480388077002401d4089801202227ebc0091fad3e8e0048fa290cf00244334fa180123e827d7c0091f5d40a600490289f3700247cd4e71801239c2734c0091cd137ae0048dea9ce700247394e638012398a583c009160d36e60048db89cbf002472f4d37801234da6b4c0091ad135de0048d769a7f002469f406180120182699c0091a65214e0048852a23f02ec0e492bd0222447c4d38044a5c3062c0bf8400a4330e7490c52df8cfe04c296ec5b10b354b6e16e8342a5b305f40b252d79062360a968c7bb0f5a2a041158a84806b00d44ad8ac2a59b0b5415a504185aa0df201ac00925a2110c03992cd006a0f0c1a082df128100d69668443001200d41bb837905b606247d1904101ad4b360048443259a00d496b902725a225046e985c110d20b8c1bb52cd8012110c01a92d725a2006c1cc83c715de25046e992cca5af4b4400d8443030a12fc1e383c315de42b454052d5a59e2a12968c44312de4b4442f8940a5a3002496883c3006a25bc22189411bd6215c0c4823106f94b4e0c281e2a5a325bc22192d1067a0cec4a0885704620dda968c00912de110c04484be833f17240cf52cf9eb2006a966cd0115094b2e0c492c986f20df41e58230a58f06241bc51b9801246e2690c4ed09ca348286fc73325862c3c88d90dea58319642e98656961f360c58792c0a1bf437c6858261059226ba88dc24122361e0a962c0e30cae064c08551b992e246e2961c2112583081c69152bf8c4218ec10992bd09ca0dac1b788e9069a495c3aa898f059e26c295ec20d06960daa95dc0e502154ae605d8db4a37f1f9c48e515ba2b636326dac7b709d636d48df52b78a2e4ad631486d50ca94ace0838492a563038c95841a1828e117c0d052b18dc2443a18fc31f04220982957c40906922c2a8dfc213237e23a46c2473789c21cdc3ab52ad8c1e2352955c1c902154aa631486d50cad4a9e2f48952a54b188432c52a38bd6204a950c48f13422a6294fc325083e3ed294ecdcf14a14a6e4918930a533247c499529790e622c217cc2f905da123a94ac711115a1252949c43906f94a4648f914ca51f2484499528d8c4618e2945c325251317f445b50d188364342943c41b06ce0b142475285816a26fa335c66b0c914a0e48a8040a50327f410c527f94a249f66e78e7ca4f70c4c23f4d3d856234f293cc3470736118c0768390a297083c8a55107883a441a93bc1a501fd49d6272898ea4e7387c57752718daa3b2a8abc41f01760da45178a2b1b6e2c7431c88e31cf93a7636d915696b302ec31085d106d2289c5178e3713ba3a7254bc0bb152e3a22004c00916b149be0868ea5072549b64ba87e5123946fe10987b7237d49ae6fe8930a4d3024c0a54f79884a3de2933c3a11e811d3e4fb88ed1b6e28c431d836b0e9e2412932c7331f05479634391e4a4c70dec24b837ca3f713142c050b19dca0ffa524ca3d0725) (ReplayFast.packedGroup 6 0x1ac7d1886aa87301ac11592130ed616fc98254379b12347c8df88e90725186e39885b90c3550d677c8d5b07214c2603593089b0301ac899837b1b0250ce170818b08a550c617282e306fd50be94e9340a85b0334a15c3c506f1450638391a9228150a603588531029509e035843b1a6d457e035801322bd509667a942399ee3152242cfb3115d10ae0bf93ba835f06d40d742c78a2a17c42a4419b873a090c3cf873304261d5c5638ad11b12347c5068a3126c61e141c78393223609841b3836b0baa066c163848502ea26e421551b7a36e1962a0bc017002a142c02f8234a82701ac35c86bd00c1503e67189211955295e0359413109a211c49f885310aa05fc0c49417281e0ffc201837d07320acc101823125920f0c1e48a57284633846808cdca847330462983bf17cd295e22c8847109a207452b88f519cd295e47088f728461d546608c5314ae2f9aa11cac71a3e23944828c971aa22fbaa0bd413108e2134a0b8c4711de23d4621942199ce23faa0ec81910260c3415a541380d6505c4a084392822311c58a85b31026220ca0988f5187a33d4a0dc8ef188529360358011001e004c526541780d650444949417162a24fc2d9941b283a329aa0fc94d102550764098929212223d465083e1110633d4a09541ba82223bc848541986160ad2a0bc92928220f844a088472826366c64f90911eb223bc653541591ea3152a09cc4112523292a08c06b0d6a1adc58a9026a81f01ac21c92c7204d5036035896b20f9502e03588571f623902a04c06b0a061d943b58b3b0b820b8c03051bf84861eac3c24f5b87a225d48df49bf8a2e3a147ad865a828300642ca82b6816726bc4c580b3028226fa9ddc1ab2775501e0ad8402a80b1e6c61154038fd24b0aa00cd991e654ffe1218247042d4ff62108323091d49564d689b1137227f45869254a7f7264c4ff53f983be1cc29fbc0470d1d49a634d8695033249a29fac7e911bd4fce19788daa7e311cc23881f8a7df0cec25f53ed963a2a4c76d53eb836202a29b4c81d0bde235213ed36900d609f402453e987aa3eea9f3c5d917514f963108f6ea7c7235c9f0c2d3067d4f7e035871f03ba40a446d53dd849a0a2a9edcf77163e15547d58d6d162e29647aa8b1d15362c844138735123e4ccc7558755115e22c427281ef058617d417590611a16284452f8625131635f42c081490166413420c870502ed203603585990b22056c0b18061101a01ca9ecc06b0fca185c341926d07a60f440248f3b0ae24f5e2698e64a7ab13ac28b879d1cf14f4e3108e4ca7a30d3c9e353cf869e304a9e6c5b30b394f2e36a87069d670e6c75953c98c424f1e919892ea78b30ec1098bf6a78706c423c53c18d4a05fc0b253bf80b61b429decc41106230ea9ddc0a702c94ee660a8bd71826097e1d2825e9ea31ebc2758f50a76f1e743cc8c6ea3cf01ac00791e6a76b1ccc7b840f381e6036409c53b3a75e1a940bf93b18b721b429d7c5d90b5e18729d6c4510d4a05fc2de86d0a757139479953a9924a4e9e89c8ef8a74b07249208e86a55702ec1d892aa83cf07940f38181008e04d29c6c6211f0623b428f851d147a3cca9c4c6210f32145c27585fd236e3a0299dc39b068e039405d81c91aa23a94085532b868e188405d839f1aa228d46d586389a87350c6a84aff80d60044009800f15fd4c6629b93118ade15c42db850aa5db084c6d952d789b615ba966c047051d4b0e023828ca55f0c44037c06b00dd480e1b29202899b239c26652199062486292fc7a524bd491e3ce932a9daf0d1c76b4e6d8fee39b279bc79925ad227e4158f36913b01ac0bd80608d97227403d889e8d8f1b1c02e86caa407007c9765177a12a45da8f1c8311f693db648f8f6ca2e700849614d2180423482132c3a304c9353e0198d4e8b0f161c98c400b8692002a76bc39f1dad27c604089f0a2af1cd4988512f875e4aba881c3b122ad43461d790d0a10f248c84350cd90b2478a844c7b1225d3f3e4918fcea09b24a48b944cf899e4222795c5eb20993c6e491938c9d931e7c78d4e858f46491a6f9c7351d09067e042819e97a71314901410991de04225e6c30921992f0e0fe92cc81f3029c07c4bbf80d60044007801315452ec60358011001e004c5804ba5818e02a2043c06b1be501be008910280db042c4ef8a9880d73cac037806d00d6021c9c4408b8db61952043cec9179a4cec5d2933b07322f4c5d88bc3177e022c043822b0fc60a3a9d1c34f07254e869918edaa73f00541128f9aa6ab107c76cc39b1db12f4e5e988ef26aa2f329cec82d13754e6e58d83fca73317f43d188731e16491a57bcb1d15ee2c825d2c3ab17494e5e491841524d54e5605d839f06d12cae2078b2aa72703449c8c3c906f54e3e20389389e13107c784538d882a24c29c5c22b1b7d4e2676f81f8a70f387c0fc42cb85960b1c13053858ca23b2a9c1c3472703292456e537f92ea42ba995c73326554df61ce821321ea4dee6d48f80a6f307f411853779c1601029bac2b31029405e6d58ac9202d3b1622d8ec4a6e70f2433f80d11f754dc628f922285df124424a82ef06513a4e3f5857297873cac7498bc2a02f405c31b536f868e0e4a9b6c347163a28dc1c947398e7207b43aa536b878a44ca6f4c3931bd2098a7bacad71ee9257e1a3895ea6d33cec90f85709787)) (q (ReplayFast.packedGroup 6 0x31144938cd4aafb0d3cabdc62124bd544e6428cdf192e1884a89557993364d02abbccc5191231d46718ccf1fe6491a81dd03b19c555d66228c2b18ba2cbc60755738aba16dc286557180ba017c229556f9a923172ab6cce12ad733a448149bf98e633546668c9919b62fc407289beaad331cc7978cccaac3208478d4b6b96d655846615567861e55961568200aac711d423b8010aac3335440f8cdaaabf5204480555d9822338c6678cd719ba40ec1218ac71b1234aaaadd51919c555660cb90db188543b6a818dab2a5632148768beeaaaf310c70f8bd8aaab0c4c1858814aaa730446708c2d076e30446678dc519c15546aa78c1119c633146678c4719ae317c66e832510e6103c8f1554f970a338aaa6ccc51822317c8748ce0aa97065c622554982f60592aa3c7e12a8b065c6234ebd9936333c75e8c749c2b0d2470a554395a63e72aa0cc23183630947428c16aa7f04d409b818101b154f639d8782aa77310462c8c271966449c5f655398c42325c76f8c1aaa6f320c3108c94aa6b320439d8c7eaa3b547464d5533986a1884619553198ea304466b8ce3198a326c6678bf30a2e39b412180e5075250dc563552f8f9e23eaa96d057120d54ae8398906aa531d5ca87552791fe334c7368cc0aa4b01ec03c837d01ae47d423f520da41a338aa39c3cb28e548369068cdcaa470f2c1bb520d997231d466b8ccf207648347ce5521a43233725e7ccc3172e2f3c6668c0f1856066e1a3819aaa3f3374671921997a22e6c6088cc5199e4864616551d997231d46448f49199d3a86664851718dd32f67508cbd0e7632eaa8dc255040148a69148c9aaa33247c66b5517866e1fd2a89d51319b1545647f8cdeaa27334c7b68c84aa2308043f18254aa1f23fc660550d8f2e542e47f8ce0aa130ddc1be83c901ad541e47f8f6d19a554162fb89a115a1540e51a88ff17de257c64b55019852309c61094ff99d23402a7ec15b030e100aa7dc2431d2953e66ab838ea9ef387c5d05387a70e2e82a7ac815109240a4a79d309280d53c6187847e835706ac05380fea9df207c39a91fea9db145c31085431b3a27daa75c517099553a610983af04c5539e4bc93f8a9cb11942338d0aa9c708ac1e1837e960f1b0458354e1877237b2120c24110fe1e0aa5ac01129694e9e39d93a6a9bf0cf43e8828ca70b2a7451a9384a9bb236c46a830105a61f7419f54db9db618dc3118c8aa9b313cc2b685af09b1535e030948929194f7610e93dc9c9f185c72754d58fba50e2a69c0470d0a04e2a61c677298553467aa8a75115e390c2a154cf844e0dfa941c1c703924a0aa66c9a700810a162a4803d0509532e50f8326a133051484c54c981a219aa128c30f04a1531e228856ca98b255ca3854c38f925022a60c4151e3652fe8e683ee81ab192459d80d4a97b0cc414254bb8b32204aa5cc41f092152de18288daa96b003c0098ac2a967237446a82df067d52c62f788dca95f27f44d854ad9112258c4a954ab8b325072a54c3251f69529e2038378960b004c0078011160952963dd8c06a94726e44d2804486870a3414582db068552866e78fe6a93f277c591549d85b60d02a4dc22d260a1db2a4cc52b0cc51cb60268135025e1cb43455497999e30446168f45198952563108f82a9270c0c1a054918b8225aca4884bb030a346403054918b820b7c8178060a91f0f4425b84b9066e0614030402ba4b600aaa45c93f291552360668378a9170de40668dea919f233c46282e6a913110421f8060a90f2c7473e5485946e27d439e8f32a90710ec8125481875a0e9c5ed547f924e249461b54719ce251c4a3ec9410d862c52864c4eb21924f2a15cc2d7057151ee221837712820b8c2e08868a8f33a44830547792d64202a3ac6bd205117de19285f6a8e708741bb547190ba2c52a37cb2f0e663752a36c88f002151ae024856aa8d30abc0085467880606b40b35465886210bc0305463868e4a4221ec43d08760182a30c57b1375517e4ab945d9ce2516e21d8fa294670ddc519837ca5ef25b497b54598e6a3a8c4138f1ea8af145c7c1545587320dec8385453910a221c00754518d262d9c499544fa62a30143d48cbaa62b1e6c3da8c0680d701ac98a41cf80d6073a97dc06b25f54bfe03592fea60301ac980530580d64c12985c06b26154bf603592fca5ef01ac97b530780d64c1a8dcc06b237100260358008962b01ac58a4dd380d6374a014c06b005146c603591b0a04f01ac813508180d6420265bc06b196d39060358e409bb301ac6ec4e6180d6398283ec06b20f939760358e5ca0a301ac8284e6b80d639aa831c06b20c5413e035904e802301ac008400f80d6003a009c06b00253f5e0358fd69f4701ac7d1486780d6219a7d0c06b1f413ebe0358faea05301ac8144e7180d639c2734c06b1cd137ae0358dea9ce701ac7394e6380d6398a583c06b160d36e60358db89cbf01ac72f4d3780d634da6b4c06b1ad135de0358d76809301ac024404b80d6012a030c06b00c134ce0358d3290a701ac4294d3988060ff40d68d38a89b14b43ca544b80d601bc0078013002200ec3ca544980d61acc3578060a88f060c8994d8181a2360299bc735266d51161708234a88701ac58a894128830b8c1be515d80d6004c8ae4f8f80d61be437d8f8ea87f1b547c6543d931626bc1a590d0a877) (ReplayFast.packedGroup 6 0x573c47d55fb99ee317aae7c6e51c221b4224bd605092d551e6718c8919ae326c66e86211ed946ee6138f23184943b66218c29082a18fa7d9cc851886334c64b8ccb1852188476d873b0692472231fcc85188630345f78c2901760ed41a4863e9c230624ae74497aa5e1d8487686a70c8e125c7088fb308f6498caa34fb38d621a9c32385030b7a1e5c8dd87f51f6611eaaf7c0792bdd46ee35386470ec21e5c3e5847b24c65562708c49721da191ca9785030d4e1d843ee87d91c22498c23d4e11832e310c5fb8c13237630c224bd0ed092e23dc47788f528921ac4323952f0a061a9c3b085bd0f2e1fd47088fb3a86a23fc6698cdf196a31c46658cd92ac23ecc7ce5541aa82309aab6ccd518e632646668e8519b550d6a4494e29c2357e422c847906160c14173844f06f60e641e488ff1886334c64b8c71199633645f78517069e0394a1a4497aa5e43b4afc86b12afe512432386b30a061a9c3b084590f2e1f743e287d9009a23dcab685ef2b1e234403d85d908f21a940b293bb24c6005415e82e7080e126c24b812f1c2241c4aeed5dd2c3155b6a24956d08e257fcafd556dabf211e41898305128e236aaa9c8f70a6543b6a9787610b7a1e5c7339199233e158c2ae87c90fc61f6c87695530d5655b47318db9094257de1bb95b8aadb260c004956cabd3316c8598c28aaa716f423d95e903121b4424f95532beb52241bb449f893e128439855e988f6498caa955cf83160df2876c5bd233e23dcae78d370d561adc97190ed2bf211e4aa4807b2bed4b8e4ad8e62a1db57e422c84db03ca11e403d830b060a3e1c17386a5080e2c5409d93bb25c604c41a3955721da238c1f78a412a05573e2de919f2b9d4fe64b293f8ab9f23dcae755e7869e497aaeec9330b4a2c72ae7c4db2b5d56662f58012aa5f5664a97869f2b9e06d4aee848112a2015aaeece6500323cac009552fabea5664af395e90c8e13d4b0f952f2892582403c80772c3a5774888562b85ae20627edc2a91fb60042a97c7e52a5d58760d8961cac3f5664af395e909ea5124323855d0b7a470cb0f962b08e611c44779631112e0044b17563195ce4444b17c00f25ab4b54577562da39a0fb2b15d4492c372534b0d5629ac52317466f83bf17e158a6b148c2f17b20efc62156299246589c49988ff1b9e540c6145627882a103c60a561ba222507caaa86a308f24f0cb0d56259246588e3999332ac3f5664af3855d0b7a220c684850b0c8e5124888961f2c43258c8ef561faaaa11e49e1961d835a586e0548070a0e741cc5b78c5aac2f169458e89012c2d58666668cdf1b8a303ab0bcc432c2b282462d56139876282462945a5946e24046218c0d0b4a332aafac8f72b3257d40da869f2b9e1202afad5990b7a470cafa85610cc606c4b04d555090157d62de850d04ba1acc3209606ab33566435395f52c1206d4af888f32bea5432b08d5e319c552de18994b6ac1f52241bc5609abea5824afc8480abcf16f412e95e70a11583647f8c42ac1301ec7c395e72c11582e4ba91deac135664353807b1f0e01dc2de86b32bea1424a8687eb12221a940b28b372a89581e33193bb0d4957d64a795f52c0b005c26a95e4abeb5664afc94490d6216f426d85090aba57d4afd88ef2afe1e5c23c95ff2c02580e47a8cbcac0323fcaf055ff92c6223c8ef55fd91fe33046218cd319be209caca8d531cd957eeafc8f87001e5792afcc079035a57de7c386a4abeb5664320855d0ac61ac432386b30d4e136c03d807706260c142388f8703ca1a940b280a7026255fc3cb894711ea23bc46d8cbd2abe57866608cdf26663362accc4511cca005caef95e10d561a940da894f2b3157ce47995f18dfe57be03d8480ab070cecac155ed8c423dfaaf5cacf1b6e23fc6428edb192d57862de850d1cca114426d87972afe5784a8587e519c62dacaf155e988a23994af3c0172bcb577c35255e3925e2c7454d903aabc3005caef894f0d49577e0bf81ad02c957763c588a2abb74c241be55d98556253440a55d7801e575647f915caba70eb45f355d1998230a43ab8ac92a05573e1898812ab9b003cae5c8ff15dd572647f8f8eaac3310c6698cdf19b2558461455c799c25716acb8900ab8731d47978cceab8352245d654e198ea30b466794e117e545c66368c09198e324c8b88beaab7f1ff41f655bd99ae338c63a8cdd199e4cb465c4f7b873a3deaabdcc4719ae322466e8c11185a333c64d83492af556ee1a494c0ab73436c67055b78fba1f14aa94e1199a631c46658c0d192e2fbc39d8e10ab6b338463a8ef719b956ce2d884d50a0d56c61dc8d02ab5f23fca8952bda57a2ffaad6d48906f956ae8e48edaab53310c614834907dd569e66b8c7519ba326c66785170c421cec4398f5cab4b032405451718a2e45c2ad1ccd710423372ad0cc4d189231547428c58ab3f0d2420483eeab3b01ec23c559b8dce52d25c6c4db0f2e1bfc5c685eb0bba13d427c806111e224248ef920c9c23090c7085599890201ec37f88f32a194f169e28c12ab2f0e846165595963e23fc9a08c5aab273404620559187920de2ac7c55d2b1b16dc30c558b801e006aac4c2431a55561e674839b18b555363f4954cab0b335c66e903b1936333c63a8ac71b123a12a4ac5172929560e4b788daab03311c4938cd6aa930294aa4557fa096))) (q (q (ReplayFast.packedGroup 6 0x5c3cb847508de574400986a507f20fd417388f5068a0a044a688f72a1217b407f80d90e461ca4098955f133158264108c58abe71b440ad86a52ba2542aa81c89b0ec211ec13c959921ba134c26a85bd2a061ab4030962f2b9f1a941fc83f505ce2344ae75503913616f423d827909aa134cacc90dd09fa540c3ee87610f2e1b440c495db2b71540e23a950300261774307952f8d4a05fc368489b88f609e4acc90dd09a613542de84db0f2e54bcaf986a70d6213d430f87ed11365872accc4d51032555468483f90d4a06d4acc55f3aae654bc13c84d309aa11ec26d879721ba57cc69b843b2c5258b436590fd2c1211ac00986f30bd9582669b843b0d565822b16c47500261be42f68949128158a63cb88f921fb57aca8788ff19a643f466c56099306250244dc47500261be444d85ecabe711ec13c90dd2ae654bc26984d509b657cc3cb96092c3b556cb0dc8ff2bc3330466987352bc1582623a80132bf325342f655f3aa1a574623a86f9002554be13c84d508f654bca2495d92ba157961d08c20aba354bc26d847b04f2135426986a70d66191c320944909ea4374a86801708b21e5c23a846f11ee540c00981e501fe23442ee88f50d4a1fcc65e83f907ea0b9c101827b044e04c447f95d0abb30aac40c55cf919e0b9ca5b88c12a8f17b4009552f88f609e426a84d32ae65434a81c47508ee004c37c888f0bd93c766628cdd1e3a338a939c7dd0fd2142288bc47f21bb06d4afc427984f25432298d117191d125e03d958f296d09e624b94490d62191c35986a7218e11ec2de847508de11dc0f282790a0614c43e587dd0c3e23dc29990dd1fb62b9c0078bb123ce2bbc01295cea1bb1e5c6e2c8ff1333334c6388ccb19b2325c66f8f231e1e3a12298c49704f2140c29888f50fe914c624b847b289254bc23d90c7092e11dc13c8503009a1a9c23786b303ca191c2de87612bb60f6409c88f70d6211643cb90dd19a6316c6148cdf2a06107c4cc4279892e1a9c23d846f0d6611dc0f2847528921ac432390c70b7a116426d8797238614242b1855d11ee371417082d50a62551cae687d7043609e4a80813915ce2e84007927303f1551e16a82e1044e551a298c7e90a62551e1bc840307be06ac96f4dc591ee576caa34ae78df2225c573453187c21e5c3e787e9179e0f6409c90730a620aac7ed8883102e165c0078bbf22be3714577554788ee11bc23a84590f2e551cae687d72a020aac7ed8815112e003c5d891e715de573e09895e4aa035404ac38cbd2c022404669891f19bd573647a87eeaa8f0f843cb87cf0fd22f3c1ec81390a6254be155942791062052298c8ff19a6325c62d8c2909432fbc48f80e51ed5125e863847b0b7a1e5c7328e670ec215743e487e30fb6125c29884a0a4c755541558815103225f62cb88a28a6356e435593092616573c1be849f12fa14c41ef44a1ab7216f4708930b0da20024250898292a334dc21d8e60892f399473387db0fc61d8423d85bd0f2e23dc24b89510d5a5764030495188ea11bc1a2895124c634dca1382ab05cd498e23b84750da2056c35285972bad169686d8cd3181a332c66c8c5b1852247c4108873253d14c60908730892f399426d95af1a6e10ec4a38e6088f716f4a978761092e55542d295470a621f848cf86a70c8e11ec9319544aa8f0064aa38f2b036a004a298c5a5092e5554ae686a70a6206d424055cd8b4a125ca9795551cce1f243ed95cd23331a7c40985eb1145431e32091988a63169424b952f2aaa1d8422c87972b9a140c32386410d62512423d95ef090206c40d392632ab21f2c3ee83370a62228c4bd8663102a431c16b84bf079e540c6e788ff2bd2337aae6ce67233215343e4848103624f0e33188fa8b4b125c4a888ef0b494cae49196272c5a3b9a4a8c69f12a2204a2d2c4972a5e1d842de84db0f2e23dcaa385a50d5a1a9c3558e672332158c2ae87c90fc60184aaa93c3265606c40d3847307b204dc83995cd2c3157a66218ee71851573686d90eca657555422c84791fb64fe4a0f859727e22c140078ba126562c0a9e1d3c308f25224a9dc49f06ed4f0e0d389470e61169624b954711ee54bcaaa87970b4a140c32386410d625124a9d88f52bd24f0c2398fdb283e165cae653c388b21e5c23c93c32c52069c0988283026557a624b955508b21e5c3fa804d1106204c40a859705a6563c46d89632c520f649e18134abcb0efc5d0553b892e551c2d294490c8e54bc28185bd11ea54ec3fa94352c3554eea9784970ec2220c40a90b385ae0df22d2c4972a5e1d842de87971cce46642b187c90fc61f6caf295550b7a169423992e30da205fc3528597001e07e476f915c8b4b11641ec84792786069c09b90730b4a294ca9d8c3317fa320c62590b3183154ee83985a514a654ec86d8c432bd23032af8c3ab1b8957964a38e1128221b42aa3c0170b32579224bd52f09b6125caf984fd2c1258743ec88f32be21aacaa355f1836a57c2b19c96b1cc546766088c2d233a2fcab18ccb9191230b462f93a517e558be37387170e2a52dc009561f8d5a0182b02cc63191a324c648932d192957ce24b81b52c0a1a9cb0495f32c3b5434b04c94f092d581624b81b52a5e1d842de87971cce467c3e487e30fb6253cb028d370d5656e458a800913061294240830b05cd58163cb95b92b9f) (ReplayFast.packedGroup 6 0x1b4447b88ff19be321464b8edb15262c7470895e8a18f431c2de878b0ec2136c3cb86a71cce23dc2a6855d0fc61f6c47f86a7190a325c3108cd919be1ab403086e92cb625949fc873103ae43b4a83948906fa5564573800f01ad596eb1b8cde9f3324cc4978f99104231045048c58acb3250c40a5653988e335c6678c1122560d3c121873b2ca627a2468c8d10979595eacb8902acab208445844a786f6129c1be4dbfa91236fab29cd591d7959466238ce318be568c9a0564f98b620849a055c3ab863382895d12b1911593638f84baac97537440a5649865a0b9a551caa315de57c454052a38b2e4a8a164c8b7059222ba1f8c3f107de0bd414e560d92465832b23d55900c159164418952ac8735245d8503f82fa40fab20cc4319a631c46068ccb192e316c1a7873b0a2e116c8df83ef148a2b72b1fc517237d4af661a8c4d08b64af2b1ec34f1f0558ee63f8c771d023182b1cc0c92b5958de6218c0d199633647b48c5aac6b33dc625562f896e12ec1e78fd0ac5b3e1cae686f912a5555eaab8c12a95f52bc10b562988b631623c5d5170f15028e0518036ac4b0f0c1bd478baa0a1e2a8d2c813061a206278eccc5234a3c72b0ec2a52c3a01cab10c89920d158761258200993332646438c2b1bae2fc25a0c21b0401204696f8135079e07923c5c8110f162d0426d87972c2323fc82053bd927224cc49193bcaab322641528814a083310c6608cdf1996589466c4b418fae2e323c5d55910221fbc7328647289223d43f78b410f16205416b90409683065c6708bf718262d0462055f393363c6aaacc8112be65562b00c22706ed57ceabf84db0f2e16f428487d7197a5802aacd5592a1957362f28f86aab35734408d51710214ee62268e5585ae50a2408d3b904f21e5caf988110b7a431c73294492a0a470c284927306761f3caac94892c22587445e84bb1caa06a49e1561daab2444403895c12c2f0b5440a56118b7a52247329449067654149dc82792c2222f425d84b7078a4b4ab08c5bd1cca5124323881505aa56b2b06c41507e1514ea348814902357cc9dc87970b7a399432394492a0a1424939855d0f9e514c03b96112c2e1a8c408960d2c3201c40548b3301e20f7ab0cc2212a35585eb09807102be1a940d980a8ac270aa440c561192fe5842a29c97f2c222214a29561196be236aaf1c15502be578c030560d832e54ac6215453910e514c8af915d1d622ec2af9d3b9110616f473294490a121574b1093b90b7a23d44418e6524e6515402b93b90b7a470c284855d15ce09e447a88831cca512488892730c8e1e5c4a98b89102a1a8c15282d505ae0df4af98071015203c486d90732c2e310c22d8c5aabe7003c8af915d03f2439454255e3a22201c2ae8d54906f94f3e1a393ceab9f147432a52778ca21e1259bc139166e49dc09a503b998a335c671903b13363dda9dcd50d2772545e3588e64a7732e342ae95050fd209e43cb93b912c6545cae488912b2b0cd446d551792c623dc3f48563275a254c27f8891111e23047c386b30c8e1a940d595172a4a068c25e92df07b954960078164aa2f52249b58fd1097554163538e64a77323d43cb945509b6399432393b8a8ab337c60783ab2c314ee6abf8cbd08f62c7454d950f1cda1d5c6698c09040651548244f7b95363c3e73690c29b0f209c7368d532b2a58325c6c5bd0a112be64a288da913752046e1449788b6314a23dd61312663ddc7cc43f5a772307a13cc79708b216f423d82791136005c26a959921ba125c3b084f709fa1f643e387e111de2be41fa847f20723dea4dfccc918de302c64a95371b0e2fb24a4d5411e1e46ea1fac04d08b21e5c235961d080e0fd4984843b0d4a4024aad890f11e62444369871901fe04dc4df8933163a2b5c4a4954095f334dc03086ad2b79125e23d889b2b3209e426d8af90d62125c477955b16d61e5cb08449788f609e444d8af92892191c353959921ba00643f388ef092e11fc2178b8d0466540e1e38378971b2be4a24847b04f2226cacc90dd09aa134c47786a7092e11fc47986b10d66006400b8b8d2b9d125e484849695f311ec44d959904f216f426d850d0fca1fac3e9879711de2be47a7955c9fb71b9c2f64f4f88763d3a57ccd372ab9226e13c847b0b7a0fe444d8af90ec21f1c8cf944911de498a57cc89b0b7a09e41fc847b09b61e5c8e1850b0a121a9c35986470d6251242b1855d0fd61f4c931845908ea11bc23b8ae703ca3f6c5df800f15f2479c57f8bb122be006c54292df10621ccc3a995051741226e2de827907f211ec44d8761233e191caed88ef0f2e11643e387e10fbe3dee4798999985a25266678c7519ba326c66b8c110e76145c43983471ef5226e2de827907f211ec26d87970a16142432386b10fd61f4c4a488ef11352526984891106f1226e5b583e12ab6578c5e743f98fb21f94284427988f616f43cb827909aa134cacc90dd11361d8427b83f91a6e1aac21d8e612c3a004c4cc861f2a1657444a485ec933309e423d959921ba226c3b083f91a6e10ecb0e8e5f1d9e11fa1fcc279113613f427b876108f6566486e84d309aa16f426d87972a0657cc356806113320fe4a8988fb002e1ab403087970f96545cb0e80132a4a436ab0ec30b060a0b9aa8bd30921b50fe637286a507f20fd4173830511f2545c23f49998d5a)) (q (ReplayFast.packedGroup 6 0x2257cc96b1cb908ce37286ab17221ac411982bb0da61e5c3e387df2332569a372c233057616f43728d8717222be428687eb0fa64664aae4af9857623c457c4e638976245c25a4af99b0e512457c84f50dca08cc26d8797172a398c9064af98d4209e457c4e638d3e342440b82ab07b9361e372869f09b61e5ca8296cb234a40ea372c23305761a7c3e387e10dca2e54409955c95f3486c1ee46e585761f7c3e382330d3e1b4c3cb86a70dce59dcad34233857623bc47982bb0fb216f43f2850d0d4e1ac4a24864707f200643f387cd0d4209e426d879717221b9498082bd2cf65a74119819706760b9caa584072ba11b9615d87d90b7a1f9428686a72892191c3f383f91a4e0aac16a9672896330c45fd8c6b1f2a312215dc2bb0dea543215dcaf90dca5b4c26d879721fa1b9415d86ab15f25b3c369879709ee12c447a88ff196a321464b8ccb19b23d2463844b1ad9e13dc15d86ab15f21b94b6986d30f2e12c44c180092b721f2cad344b1ada60aec3558b9104f216f4b6780191a3a0af43b08d370f2e36e473182e7066e12c4afb4d1d8d424c0238bc1c11a151bce21d8d1c8dcb543415d86ab1a6e5b3c37c86fb12ae563c009889127e50aee57c96d32d9e136c3cb82bb2b5e1bd4aad95b52c350aeeb6984db0f2e1c5c37a903b0dca1c5cb6986f52d9e1bcc2de8af90da2062c0c2805b00321a8413c87970fba0ffc15d96b51d611c5e2de8af90dca1b440c5818503125b4cb6786a104f2136c3cb87170df21becac780132b2a3c3c28687cf0fd25454a8783ff1b0d3c3e00b84db0f2e1d8427b87dd0f8a1a2c0268f0f2afe570c1bf8b7702620f7aae1c8ff1f653c3e026868b0da6576c5bb83d9026a23fc6148c85192e3b8c5f7471789b61e5ca8a95c30a1a543caf587cf1e1d1b963cb84db0dca2be438b96d32b5d1c5eb6984db0f2e1c5c374903a8e2f5b3cb6587170e2a16f43568061065e236c446830d2da61ba4aad86e515f21b4c3cb876109ee0b9ca8a967f162e3b9257cd6cf0f2e13f427a8af92d0a1fb2b6cc8f72a192be635394490f2e543437c95c92b1e2be2b6bcc2919be310c20a969aa423484458e56d597122502b69d6cf0d3e469495180130df65432b68d5fb19c15b3e35085bd04f24c041ee56cd854e10127ccd57f1f311bde06b8b328de71bcc37b8012ad971b9c3758012ab43568462b555d89b61e5c47895bd0fbe5572b64c42d078e5b0ab63c2a3062a5b1616e83fcad870ff418084b6ac935194b248060ad830cd425d55d1987e5a0461d549598d231f4647949519754b661a38b0a82ab522496c837d06ee05541e280d6a5b34b64ae8567f9c6e31d464d8ccf22563a026c3cd872cfd125e24b8c3aad3b311c671969d081e317a139c331096a09cc18a4eb199c2317c7588c10ad6b1f743e28335097622f4b5a56bf9832084c5fe56bda8ca0ff2b5dc41f1dd52be64488af8ab6b13dcada56b9885e59261519648ad6f3e145ed56b584a60c52b59c6211d0109b6151826d05cd5ac648096af874e0eac5fc56ad86020ff2b55c2a307f95aa62ee85eb11b5570e27b87c52b855a9e19896a0ad4b54ac57756a3867e236ab50c24b06295a7e20388ff2d355a766628cd72d02338ab3ed67d2a56334cb408cde95f30cbc57c55959122258caca569b99a6337cb408cc0ad33056c0305697873a00fc0728de8ad2b0a9c100556d97a22e6c6628c11033630b277dcccf182231d464d8c5f04ca2fca64cd56d1df63262b49ccdd18220d1c92f4f1f923e208478f9010ad230d1c9d3426d84da0c528d6d1ad137901b6072806cad1f107c808568d85661012b35c3dd04f259ac2de864728923f869848fe12bb55a2e216936aad13314c4138c56ad0f1e5cb42c8f52a1559ae1ee82790b7a399473393090fbe1f6c1ff81632cd55a0e1be812906ed5a06736899b1d4559fe6698c571d623022b3eccc1180a3ac462954a9aab6338c6678cdd1822317c66b95a310e652a2ab2d56500214cfe21691f5267d59e698680752cef204c8d288a2acd71d843f185012612576c1fe83ff113a0a9c5778a81215a006a5c8c07b17210f76b368b8d07ba1facb3596792a8a0f74b3b8647289259ee488967105c20de2b3cd66d2a09598e6088c2d2cc6317ab3bd66d1cc959d66238ccf19ba30448478c5eab4f569c644566d87ba1f843b0966b2cda191c3539673aa8a59c6488837aacdf338c90bcc47199e485c66e566d87ba1f7c733566b91de0f72b34ccbb180e31545978c22accf30147b48c52accb116c62a5663906244ba3c5c37d06ee0f3406b43dd8f2e542c3c583dd0d62399c3f187c909b61e5c97188f711fe310c6658c0d190a316c64b8f951d5e28d21eec3dd2a19597e77b8c4087bb23d41ee565b970a24ca1eec3dd2a1943b666d8ef718e5431e5c289332c4e311a1eec2790f16431c876850311ee512432385bd0ec2136c3cb8ebb188631c466f8ccb192e145cb2d87dd181a090cb2f8c5b2cba21c41ee878729122b54b30cdcf2bd1597e491840f0746116caee4f9584863e52b2dcccb18e2145c65a8cdf0f2e1fd466c85fd0a8629c453a8dcf157e57a4388943518b607249c88bee87bb0cec4b184bb096e0b9cad6965b03a60f72b2ec96323be254c2ee958eacb72244441888f00220af2a83c9332c4e304c73e8c2ea1db16f43b084db0f2e) (ReplayFast.packedGroup 6 0x4542858233275a1ab422886a5002e14342b0957309b603e40b2807903461cc41a28b892ced0d163cb903a81f303e42de825d022a114411993ad0d5a0184aec84db0f2e5454af595268253316c20f8c2881f316f412e811508a2142c11993ad0d5a0184aec86a502c214342b09573238609e43cb866301f233843f786cb0bda004c480832b04da10d4a328ce881f31a9407c94e72a99045609488ef1b8a1aac12e81152cda08cc09486b709aa1a942de82bb15f21f8400b816500ee0d1400c80791a6e1d84b3b82bd05ce2c54aa24dc5825223bc2de823304ba1d8408a966d09aa13dc09482bb0fc2006400b82790d4a05fc0b280610da201e403b81a32cee0af46e289770c36246c25c82dd097937161a282e71927101cb3a49bf921e242430d42818db6357a094d50d025234dc08a966d050218fe6848d2705ae351a140d50d022a59b427b82790466097409486b70d56135435293bb002e05940d188f725c618fc3fa868b00ee01e469b80190ec20af44508953127a542417380d9050204c467e8c851f1a310c62d8bef185232d422d933a8c7f13dc345801709b61e5c3ee89571d9e0134004840701b204c486d863e8a9b2c54b414129822a59b427b84d5002e097411985bd04f21e5c352817f02ca018436881a32a1a23dc0948dc51a4e0b5c169854d12ca12ea2a6c4db0f2e545447f8155990a310c62d8c9727da2822094c1152cda1354119950d11ee1a9400b817f02ca068c03b825d0b7a1b44030813b09ee00643b0827909b61e5c3ee950f12c255fc15e895311820b9c203854d097a05541cc81288abb2ffc6488c93048654f22a6d57f11fe5902094c9051f65045608a88ef04f226fc69b948304f226fc69b921b0d46045409489bf0aba153469b843b046616f413c8d4707fa17b415191ba825326fc69b81150d5604a412e82330b7a09e4ad985070c3e134c35281610876351c81ad54707f926fe08a812904ba16f413c84db0f2e23dcad789bf0b4a1b424dfc6ad2b72018208ac1290ec2097411985bd04f2136c08a87e10fbe467cad9801709a61a940bf816100c2576490689bf087624247304c99a2563bea4dfc17f002e03643658061009a1e5c36888f3035640d4a329649002617b42f787230e5204c473189bf062e32648b895a3117145c657a8af314e6373c7919170a41b4c243c550358d960064129801701b240d42f696c7002540d602687230e5204c464c955b129240d458e8ad72b42107ca54411582521d8412e82330b7a09e408a8d370d6e1aac21d8e6113065924a80854d0aba56e4365920d237713dc3cb8f2123755406ad985070c3e576426986cb0d4a17b40b08012822b16f413c811500c216960ad9300822b04a41198279022a15342ae95b90d961694906d20d0bd9169613c8129022a13dcadc966b0fc6016c3b082330b7a1e5c79095150b4a59248ddd5d502c25b340384115846609742de805b0a0e005c269811523754f0e39484baa3771e5cae35035926624bc8dd8cd7083e5822094c25d046616f413c87d90fba1f6c09495b30a0e00642699301119a094c0bf816100260184448832f206904a612e82330b7a1f6cad98507002e134c352817f2b6e04563b095db2616035c094811527854fce1218bfc955354f43c3851718d90fe63078fda84bb2aa4477825c87bb089c1bd425d84660fe412e86b10d66136c3cb93f307ba005c26a86a5286f059403c9677197a556c6718cdd266633129f9c3f90d6209e426d879727e640ea939c2dd06290fe655486a704ba1ac4a2486b3046616f413c87970ec21f843ef84fd0c3e0f74adc921b0d46058447983f92c920a8c1fe840729510fe636585330bda52d212ecaa9046616f43ec88f307f2005c3f287e704ba1a9c35894490c8e1acc320827909b61e5c3529273286e059403c80772b1e2294b05969ca86f01340b081ab286e07940989530a86f25d419d9465097612dc1e98fd0a4e72aa43ec87e504ba16f43f383f90d4e51243238d272bb20b5c16a837d2a8941be3998e2095531ac4a2485bd04f2136c3cb8aa924e61fb427a83dd2cd641bc90d81632b960a9c1fe94652a0149cea868aa90d62512432384db0f2e49cc27a87f3286e543caa582272c4a57f2aa5c4db0f2e23fcb6b550f91063422a1bc279046654342de8aa9238649cc26a88cd289213d43f983390d4a1ac426d87972bb2058400988912d3e09b2466c88f12a623342f65273aa1a09e42de8aa90d62512426d879707ba59ac2849273260215740b186a302c25764a8795952bfe5752554d50d0d6216f413c87970a0613f447b83dd15523714837d4492a965762554c6b109fa59ac28186a704f2543432088f707ba1d84a2486470d6616f43cb87dd260201340d581630d460584aec95d103ca04c48398aa9054e08041fe8237080e436c6658cdf192e31c46068cd317de145c94c80e5286e2c5a554ca8115de41bc55455d18f2e5974b24888f21b645725a0c24b168156e690695d8aa8f0a8caa355b5abb240eaaaec03b006e198aaa5c6a32601543eb5282a707fa101cb3e53f3a8920aaca248819241b1a8c90d4f0f8676519417342bb8fb21f942864233857623cc1194eb1999e304466b8c5f188e56246ad8f948dcb51942004233857623bc15d86a10b7a09e43728d370d561ac4119850d0fd6486c6c3d5451212))))) (q (q (q (q (ReplayFast.packedGroup 6 0x360c743913b1a4223ac883571d8e665c72b8fc6b710a55c766c18d210ea5177e9d7861d0bbe204ab8dc2ab26715c6635a843d12815c5e69b893b066e12da0ffc30903fe095ab8ac16300e95c4e62a83b318450cae42a807d065650a440c85e511455c46b008d36ae1f1164989570d8c3a15aab85c22700c15c265939448ae0f580403054bd849652f2b82c2b304015c0e0c0818306f153f6a8494fd06f95c06b1783feadff3b5467056fd998a333c75f8ce0ab57322464d912b2b555bee42496c6adf308c40fe96a2adef3b5463a56d5adaa52d456182b126711d5e3ab8da91db144160da9104acdb59b41ff56f58c6a2b52b79c30b07fd5bc61a489eaaddf0b5c69953df866a221c9ef56ed91820cd419d928900c216242f656eb81563b4ab74cacd0a5d5b9e51a838eadcb519423584ba8c6b2b246f7863514b95b8e1bf8257002a035ab70ced518d52ed66348f2f197501fe042807f176a5b7e28b8548adbb0f245f756db84924d8ab4fc84b2d3d5b5e21a9600adab46ecb6a8010a9570064a5556d5910e514a61ccc391dce307ab69c21b05520b9ab67c3cf03be12fab65c599164d5b1e2c8930ca7d750dc9f5800ead6b16648dd925104655a969638060ad4753cc2c88818a9e753cc030569f886a0ce4155822705cd1c36544870cad3b57cc2975687a5222b52b42c34713e959fe94481611e9d52ee83194bb15dd59f69868fd90b225192b39c6010e0d59b6235846d25111c36685860103821c32b35ca351f295976a329608ac930d5c6a740838102020c249515f801e457ab20c5c70f0105c669b86390e161c1c15f8170ac37221c19a846b27be12eab08d3092c130ffc1fe815b05560182b03c03300621e129bcc2d526f1495e92b8932abff13b441d8752abfb071c38855f78b9e47ea9b0cac91b9e4d82aeac9792ba3077c72755c7834605e40f055c39b9e3ddaadcc5270075526e02f949aab6f1664a8095b58d4a05fc8d8558f878632daab9c67f19fd32de1158cb70ed955363af884f260951b6066837ea3271cf43c051698756302c4108c08a2bb05fc352509b935245a2804c3a1182d2c061d08c18954f2c04a6b8aa6956726445594193833a064a6efc41506920fb25c4c73f2325064e0c9810e8e5b0eac5fb40f98eba03e2304c42f1a3115768028e7c87ef11d423b8bbf22ba57c48af43718fb61f74a86825d0f2e1db42ae89630c1208b4112944917120dd41b883f7128e101447b81ab0e5a23fc6658c0d18e2316c6428f8d17de18fe310826487ef0fdc4a2863e971315840b186a311ee251c1fe82b700f601cc29a84d88c13258c4b087dd16361824a249009128e0ff2304c7dd05c2251c9cd455d84ba1db43ee950d1d76337c6698609045a089484d8407261210b42dc8b8925322c7456b855d08ea11dc19f92891547223c46d455d8aba5432304c7dd2a1a2c6c551822f2892470c3044aa38fba2c6ca8682db05c22a8c6ef939b267211d423b915c8abb1f6c3ee8797080a058c350816112a623dc4388891111e15748af8bbf04862aa284dc56102b61a8403085b9213611d4237894d2d45426e1fe895311220ada304c60903164024030846f0b721014aca86a102c251b44a9460988060ff40ad847508de558c030833f111e182446d4aa38fba2c6ca8682db05c2088c6c39339273611d423b8aa30026223c2c988db0bb6426aaa5d2632b71551e3ee88bd2a632c6c40a5529845a34daa93c6a30805543e98483feaa03166426c88130bd259daa54d30d056608042cb88150622228aa1bc16324360ffc35294492386062c2d986d09a1f343c03a53ed84ba1db29dfc42f1fd65a5215dcb1b057608ba99dc3c529ad4a26007915ca4a3221c92851c38d52587a8ddc597110a204a8b8c46b2d8140ee11695daa06b08b43b64f4fa436512277fc2e1289137162c980129b0f017c9df4b899f4a537231fc6a50b664c242b0c3ff08060c2c15b4345931e284a15ec2e108ad0aee170840084f32404665425d81f223c412e426d878e2cca12ed68701f108ce00981610d49045663a8cb92512337207cc23311de03e4119825d0b7a045428687eb0d56361c11980f91e9e34da119c25d022a16f428580f91a6e136c3cb823311ee09b431f90fc84db143426d879712ae1fa400483448467097408a84510b7a142c11980f90d4a1adc00b850d0ac2470c26d879704da581c0b2807904f259dc87e427984ba045422885bd0a1608cc07c86a5002e1adc136816500ee470c28685612c0e34dc13c8d2705ae5b5213cc50b0032136c3cb8cbd057a57ac13c8009162a233c101952884f35604ae1426d84ba045422885bd0a1608cc07c86a51a6e55cc8e18279087657640b082bb0fde1b2c2f68013065609b215dc25d022a11442de850b046603e435281611a6e10ecab991c304f20aec4a04345abd623fc6658c0d19823bfc61442bb917a40d207cc0f911de0d1412e85bd022a03e415d850b002e114411984db0f2e4eb435286ad286d0d1612e85bd022a114411984db0f2e4eb435695b500c103e612e81150b7a142c00b850d0ac255cc228823309b61e5c9d686a50d5a03e41a2816503461cc44b09610868b09e42de825d022a142c11993ad238603e447b86ad00c2114435284db0f2e0584aec834521f923361139508868b23344b080131122254a07cc5bd04ba) (ReplayFast.packedGroup 6 0x3aec6698c5b19be05c466097091d76334c66f81711982332c3998797058e3ddc28f887d24ef4cc458e42c7904e247c62d8ccb0e662f2c5a88797058e5bb47bb93c708c630a458e862b0c5a355cac38a3715ae49da9d5cebb18b654340b88cdf19963304399845908ea11dc944888f11ee325c9d58c850c424574669973706a639b64138ccb0e662f2c5c987971eee4f4c58e8b2318e22a6c54989a10fd257fc99b8e6d181a13941d1925922e55cde6698827123e4f1a8aec59722ba53329d5cc972a1a11d423b928918b6337c6608f3319a64eacb84c34718525bb664b87970d4e51247bb8cb5086a2c7454d89db266e080c1be8377015603441cc973d17dd4eae669950d08ea11dc94485c308b2337c6608ccb0f2e0b1a799c5972e110b1e413891f0e662f2c5c98b510d5e3ddc9e38b1d164618ac54d8a2b146e268479982c7266e0e64101930a858f316c5e58b51185204a4ac38f6b25ca12441b480910322355a0b8c2c71cbe3aeca8682c711ee325c3588c850c42310c6658cc10e662f2c5a888a70f2e4eacb7686d30dd232d41a7858902e15bb64ab86b1190a1884ba2858915aa334c493974ea7573aec16393ab198105c6669892713ea27ac7c18abd158e2a3c28b851f1d5605c29d5d50d12ae116447b86b10f2e162469b8e231852561c80dcccb0e66325c642862118860d3c669892714ba2b5454e8a3517962e4c5a88fb31b324eaa2c4c8472e6d0b1e75d8c4319963304399950d19be248c163848312c623dc64b8589190a188480d88cf0da63e3c174834f0dd232143108a5d153a27d455e8b93196a3e0c7d3851f0e16443c765819113e1406e621847308e24a241a7888f1886337c49189f5163a3ddc9e38cd3103a3f122c4cebb2a1a0b1c4b188f7192e337c6608ccb0b12233c3748ebb188654341638ccb1982337c4b188f7192e16244678f8f069e0cd436989230e661e5cb768cd3104e5d4c51a8ad520361fa460682432d3a1e146149759080e12dc9b58399270a2fbabaccccb0486334c66f8cc10e665a6c75184db163a55cc4fa8bef0752194280dccb5192e406c63857539d7633044138b18a0370d3c6658cc10e66337c49185171f0618b43158cd317962e4c5a88ee91bee21f412397591abe262420b865b1c76406ab76d50d1122015a467c7332ea516262c486a7119d162675d8cdf19820b1ca86847308e24a2435994cd19a6209c6218ccb0e661e5c60682432d3a30a42c4850f0f0a570c56a4589a5121fcc306950d12c653344478f8f0bda5bb46e2858911b621b46b482e32a36570403a48cf9d7632d466f8cc1058e5434239847125121acca668cd3104e170c621834f11ee325c4918ccb0e662f2c5a887970fd231c428b95c3153a2b549e38f771bee18ac3168b1d1aae3dec36e88ceaeb3332c28b8cd319be33043998bcb16a25a6c75184e1163a357c71d89f50cb65d5631686dd1aad533681491ba858f3aec66f8c4319963304399950d18b623dc64b82c7190a1884a66575392a65d144418ad52b86334aa66c923069e113e4fa8b1d14110b1e3538ebb1886337c62d840f1246332c66087332a1a0b1c6428933162e23dc64b8621069e27aa163cebb1886337c62d840f19963304399950d0f2e0b1cb408ea3163a2c5c51b8e3b15ae28fc22788f7192e5334ba286d3119e3e5460657458f2e254c4388e210f0631c412187e91819533651b8c431f2a303422c8c9715ae38ec66f8c43081e248c3998bcb16a21e5c3f48c710a2e3ba42708df710fa0d3c46789f507de0664ba2444f858e1e5c75d8cdf1982310c62d840f1d462c7454d9337162e28fc6658733089e5432467cc9717962d443cb87e918e2145c77484e11bee196c43e8d5e889f23dc64b8203146e310c66f8c5b081e248c5c98b5108b60d3c7ca89f507da18ac316829105860a644c99449119e27fc2278359042d0b1e75d8cb518b6337c6218cc119962f2c5c98b512a1a1e5c66988832ea623dc64b97550da6116c1a79757146a29c454e8ad51f2a30343f48c710a2e3a048d58df70cb6416431682471abe262ca6682c6aeaf103c4918dcf14824d041f6881d22855d564418c4319be316c207892312a61acc22c9029102a0a441a783ed148a2c8c4995753aa1a3aec6608cd32ea62b5451a88c51886337c62d840f1246332c3998bcb17262d443cb96d9192e509c1488f9508b60d3c60683ed0fd2290c5228c71153627d4591851709d218ac3169341210e37dc41e89ad048e2622ba9cc4319be316cba8cdcf14115bc649396f0ae9f0d3c52e4bc1978201fc5d7574d8022004c542574b9a6e217c21d8eceae875d0c6344f4f8d423d3aba4cd570f095d1e3c2838b13d55d163168d56ae8732ec63e96b3191d5d0603c807b111e11e44a94ed1aa4a004c768573f980a3e54629573d83924aeab9dc3cf0979507e23a906300e54a6eb13929aa2ab455437c8618a2ab220c4a9941f23764552b9cc61911b55cdeb9b8d369b1b36341fa4c398e0e30e2b9bc05b110650a416b8eceae6b016ca2457339a3e0e5213dc3c9027209ec1bf573188e61bec4a9572f8d1e15aab96c2311c215cae6a48c4a85db35647aa887b26c60bb44585729a2ee443a8dac87b115246d4685572785565c6cb92cd2715855c8e05a8d20ae4306440e64a7fa3f629fc512501787622b246d58def202e)) (q (ReplayFast.packedGroup 6 0x1e5c0b88cd918861fbc12c828318b604fc35884c7ab0e116c47b901a827f3304669881f199621cc493873317962e4c5a88cdf2682103c8f18b1d163e5a6c78f976106462a6c7aa855505323cdc4578f570b4e13142e291fb1506280402a8997000e085c22f813f069a5302141d50d098e5cbc141523581d602d491a51d1a24a02d48e8540194860fba8e8d12511c602f4690918fabd65c7272ac45b069e1ccc89288e3017a34844d691d1141e476a141c4c71a6e215488882bf0d6e3aec62d950d0d6232146658cc10e66310c0b88cd917962e4c5a887970d2639548c794290b320a4457788f7011e0a0c64b834f08b630a4ac386210812449405e91d11a4250028e8c40908b60d3caf58edb0ea62a3c4198d1f147e26b475991d107d50a0ea8686b10d561fb43f788f70505238e47288e30e66500676c95ed145a289c2728d591a3e38dca0054bf88e211cc9445041869e248c207934108b652fa263cebb198205c466c8cdf1062310c49187ef19961e5c4979041163a2c5c54d8a3f1e6e080ca9c84c7078622f4afa44c799be33046658cd915363cdc62189230fee1ccc3cb8c5b081e5d8404fcb9316a20d3c22d83ef07da27d40f791db098e027c1a2553999be3304665817119b2248c418892f163a1ccc61483492a721a9c64296d92217442c64b5761863a21ec8f1553999be3304665817119b2248c418892f163a2a6c79b8c29041a08541a48b1f1eaa1fdc39987ed0a721fbc12c8b9316a254343cb8693196a0bb44fa84c72ec2120c47b8c972a7218b44c780071446299c19384ef0bf622e2bb0cc29082a2c8c4d08b17147e248c62d958708b61244acf8ddf038e027c50a50359a6e24ec81a575f8bca1672badcc591f2a302ababc5c5052e29fe53f8326aea705e40f2574f92b60f0ca3d559d80f256722c9c079002e164c0b286a482fb0b840be8060ae73250ca084a15891e1244175818f14295cbe4ad907cad0f116c5d84283a822543469b86b50d6e24ec49e822704ba4444b4380790c3a4c6c594807106fa0ddc06282832e5d5a1e11395591a96003ca844e559a6e1adc72a9026ac9717a42f284d900e9585e03c80771141583e35691b0ab771db4adac22d2385554e44b95479a96470aa35c8371a453f1644b8fc49ecf1cecb7840a7814e5bb47b3468f8d1e51aa9a4cd870b3256d4a555165a892455611490fe9f131cf439f898b1a9e459432a4ae7971226c2139c7f5066203e445e86d1030a05fc0c58273096a1a9440793488c3f01ec2cb8d4b1036204c15a884f0032187caa98ae69eaf1cec7c44e6d8d6651248d8961721fd352e2cb8b269873165c5a744539a660b5c2294ba59a92314a58cc1a7036204da554c3c32c1d2316a9b974e917b16446a544c181e22e921fbc33709690dc649195ba82e354340b887db1d76332c63884c12c96337c1fb86d30dea3e3cba98c971cda3214b598cd306e22a7448f8f5687ef54340b884c12c963aec3ee88bd118a0fdcb258883108a30e2462c1710fb63aec6388ccb2a1a130447b8c970a2e592c66f87dd181a457466983710e76247c40e91bf16322b5245ed50d2c96231445e8aa92eb630e669896b5102a4a24159975895532314a86964b23765d6a260cebb02e21f6ca8684c10df21ba47c788911552215c4ab8ecf1a6e1ad416e9738955305c43ed8ebb18e2332ca8684c10dea325c28b8f8f0dd21bec37c86d318861f746068cdf1246251480f8cd30e765d748df8c5b15aa2b6c6e78ac108e2455461c44c19d76310c0b887db18e21f746068ccb2a1a13042c492e311ee334c62d8c970e765d7a260cebb2a8e321462181710fb631c43ee8c0d199603e4a86879719be5d8447b8c970a2e1884260834f04865d5c62d966125125cc4438888315525a1c6695757869e332cbae973708b61cec51a8cd311065d5a260cc43111e254c9d58cd3069e090c39d929109815d8675d8cdf188605c43ee8c0d2a1a258c62d8a09163a28dcb9bcf951995551e3589546acc322442388952aa8f3aec66f8ccb2a1a05c407c954719a61cec3ed8c710fba303447b8c970d66145c43391bf0eda2b54b9b9660aebf145cbaecf951ab646faaa3c883108a4eac3b689532e6e551aba9d50d2c965d4ca5d837087ef0dc442c88bb1e420fdc4a9575b918a0dc2bacc477286e01c2b25c95712a152ee42d9448a2ab0cd4499892f080e207425d84b72b2a0f1430c805d03c5407e4418845203e455440a94532c96477caca82b4987324cc4978c39297620742f79594aea7220c02b5745834605e4a925737845a5122b84c39906f15bb62d986a4a97707e420a8a4ca757220c42293309bbf248c6ef5331aaaa0b1e40a8bc30ed905c6a8681712e960b1a7bdc4751a6e1a8490d4f4f9a6e217c97a42c782e23aec6658cc12a1a337c16386d30dea1ba47c782e908ea39b466995c31e9e2aec54e8827123e32d464b873317962d443cb8c850c423ddc4cf910f0caa1c2c9e38b1d18e2026c0c88a9b0fd2353c99b8207181939b6928902902b634f2467c4751e9d0b1e75d8cdf02e23304665950d058e258c23788f7119e325a163cebb2a1a05c466f8ccb19821ccc5e58b9316a21e5c62d93ab11ee3e34a1b88cf118a22f4a5d8cd3123e209cae18a9d15aa0b1c64286211eee36649e38b1d06a20d4c7bd8e6d09ca11842318d0c858f) (ReplayFast.packedGroup 6 0x3e7465a86a719be249c642862120220f949d3442b88561a92164cebb181a05c43fa811f04e6027c07c950d0f2e23dc6698ccb1886336464b82c9048656241a78ad515ba373c51e95612ae61a3e5f7861f81ca17e61d4839285933364493957d190909ee2fe8ccb10e62f2c5a8827a84e73aeca868171023e1aac65a8cd9013e09cc3f18c710bfa09649718c5b1996334c4398bcb16a21e5cb6c827b992e3ba428b8adb15ae36745608af50a9217e416492830e2109ce75d8c0d02e2027ca8692e318b6047c6218cd319b21e5c0aacccb2e6e356cac4411f813e03e475d8c4302e23364665950d023e2134971876d18b654a4614840902aa423c6064155a2aa34da08fc1551d76337c04f80f9188605c4a868797023e09cc3fa8c0d11ee09ecb0795bb0eda30a410184c7873a456a13dcc4319be225c44c928908e6303413d8c8510e2336465a93b31b0e4d2492e85370d1e074c26383c5128612f2263cc971886248c6658bcb17262d4461495e906922c7458f8a9315ae442c7aa8edb22763b4c208873d232e46cc692427ba89243fc10182e105b608b4614915b07320ed425a81d317dd09ce0aa950d1d76047c44b8899251206344388c4319be248c04f80f902e233646658b9316a21e5c34987e322ca31c464296d9192e188428b958f185257a41398349163a2c5c2f985fd152627d487586e322761cfc39e8ab284e71884621892317962e4c5a88c292bd20d2458e8b1f152627d47aa8ed3269e44ec39f873d0592349208fc155013e03e475d81712a1a1e5c45e8e6d04e61fd4b6c827b098e4a245b184732e6225949d986d12692062c0c2817f0a6e12d40db868f023a047c2b544c7992e39b464288bd05d211c44a98965196a4ecc36893490316062429b868f2856310c1a78621181a337c4918ccb17962e4c5a88c292bd210541ce8b1d224a577471d89f5016a119c7c4427b8b2e554ca9742739d76027c07c8e6d190a22f40aa8cdf199605c4a8687e318e223dc64b86210a2e09ec139928908e65cc44b286d12b1e06140bf95e9036e2c7406e91d684e703e4736950d08e2254c4b2827284f7551c30f415582e23aec04f80f919be09ec263887119b2332cb6c9637192e310c62d840f124624cc58b8a3f163a2b5c3cb87e302aa31c442785911c421a9440c88e9235d131e8b2963684f7027c07c827b22ca3aec66f817119b2332c45e96d902a909ee75d8cdf02e258da0aacc85192e18846218c5b081e248c4998b1d1c762a4c5e58b9316a21a4c3f18c7102aa145c26f84e70cb21954769819d01560a0c614822b22aa1db48e180611d324bec345818504f62fba141c0910c42103c4918933162e0d2405e89eb0e7e263c4f289b1029a20e4820409f9d76332c0b887970fde027c26395391d7633040b88cd9098e334c40f8c43124e027c241828310e2332c39987ef04b254343cb86930d6223dc6428c97069e18844f589f5274e27a48ff8ac715e22b9428f82ed09da360c4588f57058a29fa263c09f2a1a5cbc75d8cc102e2336466f88311886248c141950d112e2264944818d013e21c466587330fde2f2c5a88797125e2c7458f8ad7098e30a43a38c8511ee325c88582ed0f020d54b244747999605c466c8831125e2c7454d8f3704061abc6df44c78f2e05c466c8831124624bc6658b1d15363cdca86818d0692083447b8831125e2c7456b8b1f19961ccc5e58b51192e4f1c17687810c5a353a09fc34f2215027ea868171013e1a4c3cb8ebb19b2310c3f7825918b604fc6608cd3103e249c141887119961ccc3588d37190a0afc263835911ee0d3c64b910b21fa188457284ed274e29744f48f570a3e2b546a991fb0f06360c5418a0127fd131e34987971d7605c466c8c430fde096462d809f027e1ac4a868cc1098e30a204fc09f05065434b9c8747013e3aec141950d1132225c944818d18b6332c660873302e21fbc12c8c4319b22f2c5c98b510f2e30a41a496d9192e1ac469b88e3190a0afc310910b13ee23b452e89eb23fe2bd450d8a31147a2b5456384ed2b0e44246cc925491c7325c6218c5b185210241a48cc117962e4c5a887970d623214ac3845b23a11d1e04f82832a1a5ce475d8c5b0506027c61496d9199605c466c88e3192e310c2048349198220d43fb88710e661e5c34986b1190a561c88586210e8e116c8928a4314a62b54acf83ed246a02f47ef8a1491c7325c6218c5b185210241a48cc1106620d43fb8bcb17262d443cb86930d623214ac3845b246a238c72a8751063a4a8476d4f1f9b563a2204fcebb0fee316c6658cc10e6605c46218cd90f2e337c49188312682103c58e8b172ec22a6c51f8f37013e1d4a141cebb1996330439981710fde310c66c950d0f2e0a0c6698927103e3c7caf0895b0d6223dc4a98c85192e11641a786212e9e27ac614901b158e2a3c6c183631da55786665953999be120c6608cd31886096434995c315e6336466988731982207c45888af19be249caf08f230b4e2c7458f8a9b0aaa3cdc7ab8d71058a5d5aa60c63923c702f4b914f1faa1a1a4c3cb8ebb02e2336462187ef04b20a0c62d813f1982334c40f8ccb10e6249c39986b11a6e3c7c64282bf06b223dc1a78c9721fa442c31084ed15ca2bd44f593a71eae35c44578ac70b8e47ec14c8d831506280410b4f1f9d763304614950d0d26))) (q (q (ReplayFast.packedGroup 6 0x317c662912b14121ccc9e2c34f246509b61368399078e0f441e988f3278909b60ac826d2c930cf4a55ca7f2cea1b4253fc5c12cc509b60ac88f3295609b4b248a7f1cb23312136c15929564b1c36885c10b6616e435288d511be0c1c45280792a92059400a826ca9570564a55833d07a2599cb3ac18b2cd7061425f5667a0521b44b31c5b911bd57b620a8eeaa78b4f3caf681972a66304c9e28db317b1592648e8689279e57b40cb953317ee304c9e290f317b157b60cb8c32a95755140ac8d87078e23cc48e93ad2bda1a2402492c720521b44a6694ab0c2614dc2b652c788824b1aaf6c8f3078e361c026868d29ae017442485b3117a53348d286a5085621c4ba2812f0156333c64495ed1cb231a4b0ec7ab180957b664d8ed3151e3624af68cc482b305643588082a24f30d463b8c8d189a449c5f05613984630646108c1b27a6305a04fc0172ebe1a92041c09f11de020aafac6b51a6e2c541718940810705643558159013e020caf5c7e12a8a24247305035a06a398673086b51629020e0ac86ab013e23cc0415543897e57bc0d380868107027c04187eb0fce48fe667954119b93ba68e486368107056435580832a891fc66168c75182244ac91f408382b2027c35587f101061fac7749541199d020e0418cce8fe3027c3f88158aa83331464d8c75225632246d68cb88fe34a8466e4083813e056495087f119ba51ec3558082a8f74a844b58e2b878e51ea3f8c09f02b24a84a08940d12d23374041cc4719721fc43cb8c5f1822331404185d5864a2d5c5cd96751f2a0e8c205840d147228dc7aa82ed14a651e47b94083998a1e5c399883510663e5484783a308b628d451c8a3b146e10345648d591582294c715960717323bc404189af0baa46d2950c96723ef388c69b4159813e23bc0ac8cce9627309c60f8c172a82550c6124159813e23bc0ac48e396264b920accee9013e238c3f0815923ee1a9caa251f799c6056404f88e30fc21f7c02692a12a8a47dc30d966ea3ef4f3c6168c47191247dc64d461b92ee1a1c0ef83d30c3601e498f51f7882a46748fb8bf2aa5f44e471048e3813e23cc0ac809f11c61faca9786a711de5512327c64f2909238e47195eb19c557b68378c74abd705649508c472a5e1e5c3538cc5279e2e143998cdd10622d5c5e88c2d193631d465c8f1b0a2e2c7471d8ad713ea388475e862b0c5a21e46af8d570dba196aaf0cdcd165d3e2622e8f88ab7b56f462355dd970a33143998831191231d489584eb23fd56f66628c11185a2d561ce8b54a6b333746718c472cc63312750cea1198901f658482a500fa4d62a18c977096d3da62e0886e9cab084c05d8d8a971b20c4b4e43dd9912326c54b8bf282b3027c477809f07ba1f84950815912fb0f1cb37415987ba03e40ac949b289113e611694310ed90f7604f88ef013e3da41e587eb02b24a843cb83dd11e632f46628cd719c6337463a8c9b2b1639521eec09f07961fac95083dd171a097427c886f0c8e50c21eec09f0fd623cc1e592a12e6a56f41ee8ac3043a51cc357944929124c14b0e961312fa114a1eec0cb07ba5122adecb290b2614d27b4c09f11de3da2adbd6671875554601d80752e193da60ac809f25421fc43cb8f6910ca0974b9a86a72ae61abca249551078e5224484837705b612dc25f81a703c5562e4398cd69ed34a843f8809f1ed2097427f886f05c624449824f69a5423ba404f87f10cfa1a9cab9864900921abca2480cb12223da41bb930505ae177ca8088190ad6165c29b4f6985c60884a808ac282b3027c47781589807300c7b48c50aa9b0044ac5490fa9121226b8184b8858f12243c0415982b2027ca9787df01f24a84ade89112936470a0acc09f2a5e4a84479809f0fc21f7c02680f91222243cadb949b2a9a1db4112941d0b2e1644163806100ee01ccb8180c902b24c7caddc0fd01510b1e45182c6aa5f027c479952eab0b13ac63a553785b60b741be4ea1991231d42759584918b310464a95371d422fb44918e99118a2a72ab0ccdd1062322463a956118bd1216242892e9b5b145c2fe8dacaa5f54bc04f957d91de338aabcc00f2e995586abc8f64a85750ac662552f813e54bcaa9c8ef188d54be04f952f2a8f23bc662553998162314b358c58aa5f027c95088ef28571ccc4918cdd1912326c418834f27914a8604f88ef199e027c47787e50fce01343ec879718ea311c95086a711e6326c28b95451936304459b8b99069e090c5f98add0752039452452a1813e23bc6448ce30fca31d43ec8cc509d61ccc5c28c4711e60d3cad54b3781a20f343408b36a4931c4c56a51d797fe313460d83af06923baa8e8c34f2491471650d89f6a35f2b548df519797fa4fcc60c96bf2d2e2f7a468c9730fca1f9c02683d303be1a1c09b8731263e06c44685165876a3baa8aac1df0d0e04dc98f81b10971381e275837906ee02ac1018e06a03707ec01c5011a38a2ffa774c8f3013d3956710936115a92ace3258a7faafe594a500c5e10855238e477809e8e8f0b6c17084ba87cb0d3c399862113d223b48ff8d5909da13943c087831fbe147c1248d5f0166342a164d6172e6109ce1ce8c28823f44e48df409faa1a1e5c0b88ebb013e047c66c8c4319a609cc16487e318e223dc66f8821199621cc493873b192e3ba428b8ad515ae373c5718af5100a) (ReplayFast.packedGroup 6 0x2cfe1e59438966305f459f88ef0c9e35d4644913917e60f345984d7591de311c0ac817d0c9e23bc6ba8c889baf21143b287672b6608b4112941c9aeb2e1462f8d7514122c746eb8a37108a3e549098bfe9aeb2e1462f8a09163a375c54988452741193e47790af167e311c0be81591912193c9a48d750406589c62f90c7163a28ac76c8c2ca15f2cfc477817d02b2311c0cb90af2ac32114aa3c7650ece56cc114821f28390a0e28b86211246541c5658b1d09ce137c5498e3b1da65acc32c819d0505174605d83b10ba2390c9cb4afd941a2bf270cc22b27212cc60ac8b31192a3134207908f28722ffa598c9231c3231645988bab16da312428b8f490bfa1e8c1a786db0dba422ea438abd163a1c4449790871f9e072c41b908aa90f18845498e3b15ae27d476986590e7a1cfc0488d5f13161e1c941c87b1a1538663108a09163a2c7c5908a93146e29cc7aa8ac11c323b6c26d876b0eca08ac40e84b12eb6145c2fe87a3269e15247b988b90e222f041919282a16b1cec9194bc590f627c2327c923279e58145898f990c422c745498e3b15ae27d46f0917f2b421cec6588bc5216a116c32753e5ab664da68d2935997862062327c39b0692248ca8391951ed62c7436d864e967f23bc623815902fa23bc59f93590d120f3448e898118be2e145048b1d1bae2a4c422876509b648a29acc8ef17e632e489ccc5f2eca28226ebc34f1bad2cfe4778c47032e44e44c08ff9167d44e6477817d02b2065c59f868907aa011c7fc90af108a4d248dd87670a6e08a42b888c311a620545e69402a15f4f3c5c295071baf2c748958cd70e7627d259fd70d19112b2e5659506942b4ff450a4b2b9bce3ad20bec17d2af925763108733227123164b98683123a5e0c13e417d91e605f223ec4eb2d0105f6aa3955302fa5daa136c9770d0e42ba0bec73304da05f44bb8dd702b211f49db976f123a0f1c1e993cf118a23bcaee447d8e66248c136817d12ee375c0ac8683123a0e641e383d1279e23bc8958c2d11da56f45188b3f181505f61368fef02fa32ec647862112ba1a1c5f38c5318760d3c24b83a508f925761368b2b12ba3312595cdd7197e32ec0ac891d0732314c61d89232b6e0d3c24b83d507962f9c6108d51146e521a0bed5531fde375c491817d1656332464893e518d52cae0be8dd704da2cac4ae9560965705f46eb826d02b22cac343935896571ccc491977a82fb375c136815902fa4da46648c5510624d0459189a10d062cac60383d5008e54cc48e536982fa09b43418dd702b24da44ae966f008e54ce39397810ae54da60be826d0d06375c0ac9359923a0f541e688ef26b105f64918dd702fa332462a8c9117d220c4207893123a32c7451b8eb5869e0e9475a417daf0e1ccc0be87331fde375c8e883cb11de59ba8e8c8ef23a105f613686831fde375c0ac891d12ba47440ac817d0d4a1c9c228856909ae178429b51d18c42248c9e789f5163a4a6c8c5c83119b9375e136815912e65dc41cc8fef1bae4f641e383d107a623cc9e7918b1876323c6108be718d2039420a8b58a3174f3c8e8918b2a66304c5fb8bd9257230c28c5c7332316318c60d95ed17fd462e39989231cb218844f58a5d2ed22b1c5138a6f153a2b54bbc95ff1b3e2f048bf8d9926d253945fd918b182d47466488c23180e2fa4bba8c6a9baf23cc13697711fde0e640ac91d1187a30eca998c2f0e66375c34383cd07aa5e0c60993cf17ee5aec6184dd7985e30d461e815917b2375c61886832f09375e275851704ca3a645fb8a9d079636ac6eb8c12a3a35dac8e8954688fb1a0c3438c6917ce145c23e51d184da5dc4bbe91d12f0f23bc64d578591de09f28e8c73312463fbc4b981590c4247441e683d5279e297451a8ad52f064da4258578392e6185c727812b1e765e062b884d32a094746399892302b223bc8e8827d92e6185c39881852386078403c807704fa5dfe46f88dd10962292bbec733124609b434186872ef55dbe49186872edd5dee47791d0aef31884bbbc73326495dc6136897302b22474341866d0d0e012cbb88c3d186630ec5ec8c352a6630c439985170f3a5ddc6178c3d2eda2fdc0728243216d5dde4b9891d0d0630c43368c350d0e2f64025879d0a2e1ccc0728e9904ca42dc54e8bf71b0b08dc5648d8505155dd631092b9876a4ae2bb8c9232ee15dce8b28bfea88b02ec20a8349124618844f58a8f162e289c6eb8f1b0ea20db2807c33d051a0a3c0fd9445046a12fc171900eaee323bc66788ef198a05641368973123a1a1c341866d2edf23bc39991d0aedb0cf4146828f03f6095c188830f11ba1cac25e576b91de333a8e8d12b18ea326c5f9851723a15da63998bdd17c2188489cd13926d15d9e1cd839f17b509b6477826c9b0b080c6c24915808a102c48a57659646268412f4c03980632cabb1cc6b0d122fa2ab8c34f14ee3e52136cccf11e6338c136942b188d05f6ba7837906f655c40be575f85c20182545ca8b0c014da6310873313d2354c275879d20de53b43a9887126d15d5eb4d8c74ae9f02940bd80d684db333c479826cae9b1e7c99b573991d634b41bc56759a9e1952136c26d12ea59d2b86cce318be2fcc616834922055a5e31092329cab1ccc3cf8e5484db09b44799696ad371ccc2758ee8ad2f311cb318cceaceb311cb31cce3170a)) (q (ReplayFast.packedGroup 6 0x4dde0928c032afe4ddc62e8c55182a315c62683490e7618849f2d2332a0d4ddeabf9259184630ac6128c1b0e761884a838b1d279e27d292cce4b216b0d246658c9719be334c31090b51dcd300e64289dd9896392c60c417daad630a2092c17d0d5623cc09243dd909a1d949f28766824b23bc1ee812502fa05646018f67247e05640be83dd18063d9ca0888ef0a7227741e68d37127a24ec1bc8377018a0b5411097249ecf2134a94876693bb23bc5f9817d07ba049466e912b1972322464d940d122b331462f81c917a22d5c62392311d6a0e940728a35147628dc6d589dd14a642140879259092217dc48a4c0391de05f41ee940d024a0564aa28c0300fa3d9c42695469ecf23bc092815902fa0f74a069545180648fc03ec07d109a2cc63b3832b845234da03ec3d50d12011c7fc940d0d6a1adc69b893d12760cacb6985df00fa15cc228881887bb23cc1ee42c79936333c5cd8bd119ae317c65c8cdd18ea21cc39d87a30a2e3a142fe95a7058e2b5c36d86dd15ea0454192831d26ed0f76477951702fa0f744b4896b024a05645988cdd2bda3d9c758cccf1d621e9460855f5a8723042af6cc47069e333c66b873b2256326cac08cc50ace1e6440f91ff2a824e9c26d8689008e3722598c17d07ba25a44b5812511de1a4c9e79581193632246678c4716ae2e6c5e88cd718be32e48958cdd246230b439d839b08124e34b7888ed0db61b745478a4f148a496459883eeaa2f23cc4778c4711de05f41ee896b2b02545aabdc22b2a45545e64d8ccf17e6335c62f912b0e76545aaa1d5812a73326c6238bf318be44aca8bc34f29af29dc75a5127845a1d9a601cc89188e153664d8bf3185a300c62f43dd82fa1aac0be81590d6a1adc1ee8dd31c810f760be86b5024a23bc0ac83dd224e0f34afa854d1239449eaa28ff911e648fa1eec17d0d6a049447783dd2bea2c54a91947b11e6333c6238cbd2b0254e42b3ccc50f323ac21eec8ef024a05f40ac83dd0ace23ccac0957a8acf34dc57c82df05c61ad46dc83d12e2e550c14343dd997a23bcac088f3279e322491891270c4227ac547863917e602ec616412591de05f40ac896729ae422c08ec84712ce250469b82d71a4e1aacb0288f305ba2ecc29b88d7110e0b84a8b83dd1ff21a2412a891d0ade0474092881904021a8c054802487bb259c42389411a6e4a849e786ab2c0a23cc16e82e1080e311c0cb88df07ba24742b3828ea9af05f4355817d2542259c477815929ae5814af68c46ac0b1ad435b8d371bd6250416e9560abdb3fe40cb54d791e6535aab0c8df17661862a6bc17d25424f3c4778159188e4a844b381970d6e34dc6f583391282235c5d9840705c22294188828707bb0e641ee8c2ca24f449c60d549b86d25bc4513508b8d6a215c7204fe59fca31da0bec8f302f917e62fc87ab0f46302a2fccc6f0f4a2fea0edcaa704560a3c145833104ad05f60be81db2ac20f1c2fc908b0d525222845d5b506ed17e64778ce311de17e464d4aa7844a4c1a2fcc15902fa076cab083c711de2e14af68483199e311c8958c8919ba0d3cadb85f917e6422c9a48aa7163a2a4c76d84db29361d9442794d6954f2e14b2d892f080e20741bc83770eca031411682250a022a9a845c34f191232e45e88b9b16ae333ca8e8c750db61b742fe87a30a2e422a2fcc34f17a22e6c5ab80e52bfe28d4a1c8c11048617e2affcdab1b9e2974769800d0e7a1cfc0578988abdb05640be81db2ac20f1c96388670da257762de8764894b129414655bd9dce37ec744557d999e5774adb556183b65584abe88ef19360564477826d2b79350e05d839f1a8556f69e78c47191230b45f98415073e2a5aab0d57d11de311c4778c9b11de333c0be956111de56f45c293cf03b60564aeec19704b232e48958b57173632246168cdd1dce2c745498a7313ea48a47448ed322761cf439f84db17e602ac4c48765134a46c402081d927d231d42fe87a32dbd4fa634493e8ab7b2e149e78c9b199e3224adbd5a319ae1cec9e455a192ea3d6c19e855b11bd55864778c4702b2076c4778197295725d419e923587a252aa7b3c3cd2871076e0ed957c96b3558473d464f8d0e2d620edc15902fa193c0ed88ef1ece2cfcb374f6791de05644b9907b142a2cfc64c4a158d0e0f3448e45d1869232242e88bf283b7076c477864f02fa3d9c6238c5f199e285464d51818ece431e1018ed8942b30b40ac93cf0d26322431096270fee2e1466e921724620e6c91a8a15103a1d9c11491c2942b0e6cb13929b272e410458e8b17164602f44fa8a3f13421cfc50a83ec9ecf23bc62381db11de326c6168ccf19121884b288cd71ece2c5a0edc64f03b605f273dc8450eca1d9cad9918083b70564477907b1936076c6674b5987aa24720edd3cf218e44e47fa81ab03b639ec6178c4b17b6312460a962701ca0e7c5ac41db92e61a1c48e83d5009a04c40ed81d510ce05943b280171ccd44e635291c32b66216c3b250c7908a558435487650ece141c58d8d26a15f5d9c1d28bd69cf74f3c6239627191218845f98eb5146a37bc9488e7b184941ee4b986830c2e2474398827d03b6470c6bb886705b6237a327c64f2af92cc6892848f016a2cc26bad0bd1db5300e204834901760ec48924b31829a0c7483d464faed623bc62381590c9e35d40be8b311806) (ReplayFast.packedGroup 6 0x172462d46e391721dc445a45c9824a332c39d8cd30e66310c491817d0e06325c642862117262f2c5a886931f6633640a680bd1cfe4d420a6c73f0e7a1cec4918621029a20e41918fcf163a2c7c58b8e3b1eaa28fc3b986590caa1b8c2eb85c911691b8e0ce86e315622adc4f1899722021174acf47738ee61de49a5414d924610241a486211cfa2c7458b8a931c7628fc89d898f13ca284c1f89101029a066432b4fb3824a33040be808319c236b642289611106254c46a88132662185cad945f1824a17c462d463b8ae24f5c2b945f1824a32146218cdf12460d2464b8621089d0cae22f959e82fb04946428c431996325c04183590d2636b4399873b1982334c0be848305064b8c0c7832b032d0a0e65a8b9317962d4466f84150e7e1cf439988e10c4224cc58e8b1716422a4c71d8a3f15823b6cac4913b1312263c4c589ed14c2279431d85a7099a13c432c85f12202539470a417d824a332c6d6873b19a61ccc6218b9317962d4464b8c8501060d64349817d18b631c4a16892d2a8e0a0c66c4dad824a32146218fb31b59380e3098e02a16b074c25e4fb3996a325c3108ccb17962d448c78cdf26ee2b1c5478fb3114e4b3456a8ce125c6339c66090b52ca74214a7c89af2b1302f431c52cd8692297449392cca16b18845c98bcb153a46cc6cc90b51a1553e641a82151b0542d643d82490f053ece64b8621231e337c72f8cd89b5b049464b8c850c42310c8c781251996325c621835902fa31c465a8c850106337c7d98cd9216a36b4a16ccdf07ba33027d9c1251886338462d8c850b123eca84ac01f2129502eac09652961f1e7c5874811808e20426d6c6211b594cae1ac932a9a870d1c6a1493f927e3fea9cbc7db28154bce220942ca0df1e7483752ef8f4a5622735c623272d189e1a686269c471ac4735496d92da388c7d052bf8d7e36e292ac39101da03aca7c5141a5de495286fc79f21bd447e1d8911ea233378495f40818102446284ad0952281189684a92f2816718940594b0fa5de2c3a85fc925217d2c467408b10a32f1e748cb569791e2546a807c979201d407eaf6901ea7d7058c9f548118cfe2042864c62121914ea639d93a8948f0ec452344cd80661332589c76f1625238e1cd88e2aaa30094aa8560580b6470a995c349265511ee825847a9a7708ac69d4b0da5de2c32a99c6ab2c091c963929532ad1f1e64bb042ed8f320bb2468c8d104d959d648f968ea92311acb61493f927e5242406c80f1019510e02f9442a7bf1c849ef515d8df24572b30c9572e81594623596c89e1f017c7874fe180be3f82b1cc05d2c71090639d8240a8b3247ca2c539792421a6a942c349272d3ace1a38eb28c4f189c94250bb9cd642eaa0fc899283d560e42f9582ac1b0d24b064e1592463852a1dc5c1287500a64b88028a15f120c85755f792c65982ac3c5a32bed545e1ac9586828301ec0a051fb8b4647ea97cc1a325f14b7626a92dca5f70b9497d5377ade24b36669972f19c109164d789ad1a1609144c451b3953a1b74076910ea31f0d2449192331dcd3e261e792cc8c77188474387070e221b740e54585a36613c20c7c84d0ecd05f629c817d031e04940ac869316a22e4c5e58ccb190a32d464b8c2918b618841a48409216a463c92c858511c21ccc39e873f198221343b387650406136c1b38a27145e37bc51f8e371b6e294431d910d016a26444f3814d1f1256a292cc0bd2249463eac38c28a233070438296749e7f1b744e4c1c10e15091643d82450f0516163fb84090692321464b869305f221343b387650406136c79f42f999b210241a48c85192e18846658bcb17262d446738cc10b0a02d41b48a2d144e28bc6f78d531ab238dc6db8a511b3218ec88689c91b0620d417c9118939308543a882ed2231161620486210b0a28b45138a2f1bde354c6ac8e371b6e2944b8e8d99210a443441a89ad13720be643d82f90f05161620483490c420da47c08215041a5c8c2c28833231d161620489ad135e29e44c4851d1392294c886858515b61e143c082f9221321e468545859436271c32a86db0b09272628e8e3b15ae27246cc8584a16b04946149587024a321464b862118520d246698ccb0e765bc45138ac718b610241b491091f0202d41018b31216a1adc6e950b582b21d9a598ccd919962f2c5c98ce71982207cb8e418f824a545c092869316621fdc0c78cfb1c9642d27ccccf5184d063e5a88b931996321465a8c971852337c094862106923b9c4918b1d162e2c845658a93221628fc56084c9227618e4399873f1326264400380bd142e279c53384f100a6169c1f88711031e0532598d57f1662277492c957f18ba315460a8c57189a3e641a4873b2d2d496692c90b599de23fa598cc85216a30a20bec1252a2e04949bb817d0b12211c0ac8ce1032e594462a8b312d033afc62956519c96308c75f8b31184105f6092817d2a2d589e43f82492a7905f69bb9651024a589c092817d1c963ece0928c2902b2561c6658cd30e7630a41a48927192e1884b788a2708120da47c09107016a3ecc1018bcb1726136c6908cc110ae1da2b28c12518054dde092951726ee551e0928c032a8e589eab58c5aabdb21148dd554782fa392c1a481591996325c66f86211dce248c5658b1d09b6442c399918719814dde09293772a2f310c6178e4b1825)))) (q (q (q (ReplayFast.packedGroup 6 0x49436985c90ee6475cb37501f97ce3b967658bb71d69382e6d58dcf14ba3b94b9c43578c42248c5048b1d16422a4c71d89f51582378476d8ed322fe0c641ab835523521c2c4c481c9139602fa565c7a5064a3e541d18a39147628dc4ce8d591436294c6cc8b111d22382a141c12511de0a0c9508c2c85071b4c3b987e519c62b2c1a78c9b0c42248c4fa89eb163a2a3c1419229103a4c8c6624acb8e8a598a3b9cce31246326c1a794448b93338c4918bf31936188417cc34f238a3b2a141c923125d05363cc8fa915a63bc2014c029023a05343748ce0829b04746218ccb192e32140148693029a1ccc39d8cc119a60be424185c917220a0c4268e5f233117266608cb50c42310c5a886d306b24b8c66f95e9232a4cc458e445f9132258c19a8845226a407a17cc11d1996053439d8cd30e6633046428c9700521b4c6708f8f08be32d46218acb19bd053608e8c43190a00a40a68ce10692325c3698f8f05f24b8c4ad8e5f0b92249c83e8cd28b93339c66c8cc105d218846658b9317962d444fb89eb1f0636dc50d8ac70a3e443cb2980ed1a150be664b8621231e337a0a6c11d190a325c3108c43005233848c78f8f19be053417c892719a6117e42695591a6d0be608e8c85192e310c0148ccb0da6316c1a48b9317962d44a8b845b2719053608e8c85196a325c6218c5b0052332c3498ce10c42463c66f814d19b21b4c9738f8f05d23304673845f124e545c17c445f988610241a48c970c42332c5c98bcb16a20d6488589f713d63e0c5218db714362b1c28f910f2ca6342c22f81952b51053662d834917262f2c5a886d32a2e116c9c689270b12334a08ec029023a1ba42e48c470dd21b4c0a68773199d46761e887eb12391dce644873f0e7a1ccc4bb88e719362e6c5ab8bd1198a2d6463a96b3153a36ac9a787729daf3b5c5f9518b83be1a1c98f4b598d061f7c94d414d8d5605322e8ccc5109a335a0a6c6e9199e1a4c36987030dd20d64399873b0ba22d6464488e119362e6c66e8b5717a2317c6718c752d66053454e8dcf26a12d666628cd70fb22d622e8c7330dd21b9c375918b0d06326c62f8ce3198a10243ef85d1242e04247fc80470e424c7a8c5c73b0e6637522a6c68312e61f9448e86170a9a237c3b3801105b609d41174dd5a96a331466b88450a991726014811d0dd2333c014811d0dd2311c08e86ab0b910f5e1eb891c8be33e5460845c9805204743748ce312461bac37386e90da6172464485f123163754a99919d193554ce3ef8cc49bab248c4bb86d304da37541e8891d0e3a1a0c025919d160a0cc425e8087051946761a494449bab248c20a834906b244ac6ea919ca317248c1a4912b13d62c5c8c58f1a8be3248c2e48c89069239242f88c9b0c4227dc50d96b32a661f643f28c68aa674f5ca22c621285b3e0c28b8c74a7af1a0c30b8f5b22cb012498e4e4984da077c1e98687259a4f5a2f8c415069217c43f387e51c922f845ff916518c5392649183490c423e0ca22851717b917c63a2841506920d642f88b0517c23924631804b201e5dca724c6830a9a3d6c936881d1c922ffa9ebc7e7009a4c7a807c3d1201e3d6a2e4cc890b92326a94dc109123939261cc8b0a8b9318841a4835919c6105449189f713d6286c58b8a272d664a6ca5a881d18ea153466e8c5f106233143ef91808a9b25cc3f286171c910f7619985c8823b00a408e976b11de0f749bb8c4711de326c47088ef07ba1ccca168359032e322447486d30a9a475c9eb87e12afa338a2a6c359032e15343f08ce306b255f2a16c3592a661f94a1655339cbe1b4c1ac93d70fb250b68058196a7af330cba18415200a596a805c97507a20cf46b786ff036a402a2a6ccc32b7a2f9a1eec8ef188e23bc64d88ef06b2065c644873b0e664f5c2a691d7198a1f841ee8cd6a7af32243698cb90e662b2c6715377ac66503465e4acb91ce23841ac95071596465458e802326632a4c71d84cd0ca9023646e808d11ad0476bb58029023a23bc64d88ef188e3fbc31088ef0da60d641a4937726625034ac08a5d153a5acc0cb91d718e94dde1a4862126625034ac08a5d153a3732998c5f119c54b361e9868924d944067448bf29b9b3b2c5f948b5801e004c880411d823a554a163cb2f1b9a3e5208ec029023a3fbc45a86d306b223bc67181970a9a475c64d854d020232e466e8c75058e4e2466295eb07b9475e34480470fd6419c37f81b303523fa22a6c3590a992ab6007801300222ab2880c011160527161cd8ed906d208344e2411d823a554a845c8452aa9047645a835911de065c3f3811d19c6259c7fc9532823b0d646718d25032e1f9c08e95429f67318c20491d69a4b259c3ec908a956f44ecb8e4ab18b76187245ad55311de322464d85f18c42463a2e4c7e711ad05f6315851d1f0500a60928083199605f42e485f10d261ccc660873b0052337c6698ce1188622d40ef89650d5a470c8d88fc5297e1d1c3b348b5992e3214ade8bee8ee7470c31c913b057e34922f8c5c902fa04942f88cc1160e049464b8c8519be310c1a48621124627ac58b83592bd117c62e4817d024a310c04186ab0be11dc62aa89e88be30d2464b8c850c42332c66f8923082a27ac58b85f119b220c449b45f1990a325c31089eb151e25e44ae8c712ba23a245f745c982fa1aac09285f119be) (ReplayFast.packedGroup 6 0xf14553448996a22f2c62184651a9e023c9a48aee881b36ac6e793211db5003636e86db1246194c075948713122c7400643e98486248c31083a901ca57fc51a839286070f0ca1c40b391d21d142418b9317962d447a48c7106062fbc05983c505fe3032059c8e906061cfc39e89230f4a090c1f48a9d154a38ec6e78a3d157a3e9c7e7892f0e0e45dc41b85f5072e02cca7243e99e921cfc39e86210cae19540758779131229840068b1d163e2a4c7aa85851db50c0e49186210acd0bfe3f194388507258c44195ed2e62117c94441cf990a32d4621815525c6337c491862119962e4c5e58b51069e29744f58ee9153a2aec56a8a8f162e136c31c80ab039e33649e489331f9e421c40e8837080e1d944d794e30f2e30346cc91b51de1073e62192e319be248c6428621069e297451a8ccb039e1b4c041876b0eca08ac1168859181a522499d824306f22fbc1cc8e94839f18841a78a5d153a0be4b598bef18e20f143ed84f90eca216499d4155999633043998c850c4232d45c98bcb16a20d3c0aa895b1cbe41f472e8cd919ce34dc669881d057e249c43983e514ba46ca0aac34f19821ccc642862119be248c52e89eb1dd228d456a8ac7151e13ac31c8c71015605544b181cf181a1e7c121878310e21a3c6068cc1078a4bcc1bd837904064de4ba68d3319a5073e1e187e92c91055666f8cd910624f2207cc1a901f2338209fc22b154e082a07cc1a9005230a46658c97027e1ccc39d8cc119a6055442695291ece03e43b6415599961ccc6608c5b196a310c6428cdf012228243698b1d01062a4c51b8edb2e6e136c6788c0c827f06a462d80291852321409f8cdf036a073c65a8cd902aa03e481a415598860d3c64b86211ece334c4938155181a0a0ca6b8bee82ab332c3d281548507332c12c822b07922a9c105804718e21e8c13d420b851e0a2c1818256839f06a40148c29190a310c09f8cdf036a32d464b8cc119ce073c4938cd314ae082c36d86dd18b633643108c4319962e4c5e58b5105063034b9b908f146a28e4206840b1b5635648428ef1135e4a0a141cc5b1886116c66c862119962e4c5e58b5105fe0e641e48bef03923ad40728283146a28e451d8a37015e02e46d58d591436294c842865909261474191824485ff34dc49e9600850707241d28eb51d4a4aea105c1a9190a330464b80291852310c09f8cdf036a336465a81cf124e334c52b8ce718b618841418c0d04163e3c34f8d3712765882105cc43190a188462d8ee517de0f24665808304150a0e22d8ccb17262f2c1929737211e2b2c1218a3907d221ec17f420b9886188462d8ee517de33649c48c7117262f2c5a88283008e02ac3108639151e36ac6c48e371576443c32a8d9923523cfc38380eb0a1e14742f785fb048a15b441a84db1a51073e0d480291852321409f8cdf036a339c6608cd918b632d464b81cf0dba18846218ccb17262f2c5a8834f13ee23b44f48db7147a1554b9b8eb5181a2fbc1e4820b19a634b4141d411127a0de2105c873103e35c414a83e4839f06a40148c29190a310c09f8cdf036a339c6608cd918b632d46658b9317962d4464b8621069e27dc4f4817d1f0636dc50d8ac11aa6356428f9085221e46a407680eb1abe09149b1883510f6360c1058d4e836b255c8fb413f835232146218c5b1246282409f8b1c83535dac141802909124ddc4778ce300520a0c24485c9039e23bc39d8733036a06a461d41b591de1ceca1581a9824a1b4c6b78b9517220f1c3ef8aa719ae50e45b18f2b20621bfca4481b5035212d20e7c029050612242e481cf11de1cec39988e7198a326c09286d3078e1f6472b92cd1bae335a72bd217080e0de40558e438c722ace5478e371b99073e4778733078e0494a9a8c7d108a57b43ec87650dfe375c28081b52912073a244d76b0b9223bc623913511de338c4778c9b11de049424486d32856322455987df1adf547466e4ab38c42248c1a793c7121f390c774448991de311c4778c9b226a23bc2448ce28bd71f644ba83c711aa21644878866891339fc09288ef1722120437f85eb0bba179c7f78975078e1b4c55987d9201624746b788d50676216499d848895673fbc491862111de04943698ab30fca0d3ca164ab39fde39fc09288ef1722120437f85eb0bba179c4ba9135078e1b4c805891d1ade235419d8489259a4bcca668ab31cae3312244d2fd242e16fc203848900c139fe7f7897511de44d41e38125036a06cc0d484b9097a101c64d8ce3067a04943698e7ea6630be45f94e7f8c42485c966804d025e596c0558e7ea42f1884b2d8b1d1c76373289ad633281a51ea48ac68917cd1dce1a794568b9323bc6164283aed6554c141873b0e6600a44778c2d0b923314af58f6719ad172609286d31912326c62f8cb90122338a2b3cecb2bfe2a72048c73f0e7a1ccc47388e1081e24cc58e8b21152638ec5608edb1bc23b4cb59917f221e1c1c048925b20fd0a0ebb5955311de326c4778cb90ee600a47f7828311de30b42e485672bd63d9c2eaceb119b9159e3b98029024a3fbc14188ef1722331466e8c5f1822159c2ea881d233117563cc85d48ee700a47f7828311de30b42e489150ee632e248ac3cb024a2e44af5822b154e095c14392db06ed1dce01481251fde0a0c4778cdd2a82188429c91d7122a2fca2e4c28311de)) (q (ReplayFast.packedGroup 6 0x37842c2804f0a2e5acc810807f05021e1a4edc51d232510464d289ad0086083c133404f8c4238ec8bf8a931bc22b5c31b913b172a375402784108b0b3fbc5498de115ae38ec53985850a2e5acc710902100fe1e1c36d873d1abd16160fa8fef14e223bc4ed8ad71fbe188471d917f152637843a2863722763b4c5ca8585015606e49f48c7493b7276c5f980bb07625cf2087c1c91c7628dc4ed8621215e039476586592582043c36e8777008a0e544d28461137116164c48a6120fe16142fd8f2515f537563a28fdf20fd2e5628e84c90f0129c64778c2d11de3fbc0fa8a71172a07d2538ca930c423b6c26d8a71125a556c66b873b2d092e563bf8ce294e3337450cc7d9230d10466088ad7082228dc12192790f0e4b942308d4e9257056c202477f9a4a337238bc7e10d123fe402389810ae623243b24345868a0a6a31dc81d2301152e2a5921c8be317ec3838f0124390fa64aa895083eb23bc61688ef198a23bc0fa8c5e838b071438541f591de07d464d42fb8fd6011c344863a83eb23bc66788ef1972395c7f788ef0be223f400683e905f614e439986210f322e5449683e10d262d5c5e88c11075e0c945388a53157a2bd40fa87f70e2e1b6c36e877f10f6342c4958a19106620d44548d3dabfa26ba50cc325075e1e6439986210a5e3dcc5638acf0e0a27ac6db849506b63b4a3bfc325075e1e646eb88b7103a1c1424a8493080e11647ec97271a6d1c5e1d7832514e22af410987330c421e645ca92e7143221ec43c877f0a5e4224a7c88a9135e1c5c387477f958e2b4471b8a0d0caa1dfc1304a19a5ce0ebc1928a7115ea084c39986210f322e546eb90f9116e3d7441a85f50a3a26bc4d689a7143234f45028a9d15aa446c133910f1a16038c0214d3d94ba47f47414a7184261ccc3108799172a2a6c5498a071456422488c965304ce02ec9b243e99fde395c47783e905f71ccc3108799172a2d5c5e88c75271234f436d86dd14e229bc5648dab1b12594c75e82fb20dd34f628b8f5087d33fbc72b83e911de17c447e800d07c21a4c29c8d3d14a62af457a81f500fa096439986210f322e545ab8bd117e602ec1d881c91cba1b6c36e8dd510f6342c4dc89a5008a04444ec8e7f959236acb294dd58db607241d887330c421e645ca90f91baa20d473f841d252939fe0e483b1017626bc4d3804502223c7c4ec4dd587621e64458831d1ba939765f980e51b3f4aac8ea910e83eb1e6457a958b222643e457287330c422e545ab8cd7103e07d269ec53904b21ccc3108799172a2a6c6cf8e5d00fa34f45f94e5d95ae1ccc3108799172a562c3c0850f0f322a6c6cf87eb0a7209643998cd71a7a207c5f98f71008e1a2496b4e5787d238be4778cdc80fb1fac03e4dd7a41e14ba036c1c91e7e418405c806d1da537560e480bb202e1c2c4ec92ab02220674a514d3d9526276c515911e9a5b0c744584b95806600bc01890b68be317241f488ef0be2338a0fac8b1115e0c8c18e85f517221b749738f5d136a015428e8a1715061604403829b03ea00043c18e2f2e392e462fa88730f321ccc3108d0b20c2284452f80bd25ce56246949587151e201c6c481f51a552b2e23b89268d1f1a3c0b18d3c924f0584b46877980ee1becbac871d8b3208ca347c8990562507c2cc881a8be3333c6448b9b17a244ac62f8cc519ba107c418879912722c7454d8a931e3a530479b45eb9af63d5a2b3cad7146e0d1c93c89f50c5618b46a7898f0f0221e44de43e991fa00341f489671e9d13e651589c487d323bc61688ef19c623bc4538ccf18be331439983e9191232e4472910317e6107c8958bd117362d5c64d839b224a496427c8abd163a3cfc49c91bd0ace20ec4d686db1372092423092e5146a37bc90183668acf02ac399899f18ea1c1c38585a9037242549f485cb0b8e30443cf8f5c89f3322464d912517a22e6c5498a2b245212268f1836687d344ac73e968516390e5eaad912b19c63fcc1a393c6855f1a0c3ef891c82ab049437586e7078e25dc37487d902aa24746eb871d0e360abc19a84bd06262372157c8a5090217aa07cc1250dd61b9c37486d307d252d4667913501f20f1c4bb8c9b2256338c6628cdd072e1ccc1a788310f321a0c8ce8a5d13d647fc48e8c11153a2b5456384db24be3b2c5cc8ef11e6e335c5f9850f10e2080c59492f32ce20ddc69980c5055e2b0a1f4c1250dd2333c09286e9191204943748c9b024a1b9c0aa91350dd203e43698621072f331463a87330ee502ce09286e90166311a0aac7e5039d02ce09286e9010602cc1cb8155199d0e5e4b48e6085071f8490941cf92e61a0c30b891d25fe4c720aac1250dd21b9c37581550e76073c66b87450fb237546eb4155824a1ba48958c9b01f21b4c0aa81cfacde06a61e587e1287105564b987d9142a4cc2059c1250dd2333c04186ab024a1ba464d81250dd203e40598733198903e64918ce2816702cc31081250dd203e466e8c5f19c633142078831069e454207cc0b3024a1ba4310897318be54e41a78a1514ba1f9c51a85f0816704943748c88810704943748c2c801b06a467080f9035200a46148c97188605549718ccb039e1cec669828319b21cfc39e88e919be248c6428621196a2e4c5e58b5101661b4c36e8083060630343d2824307d22fbc006840d146a2a741cb86590912) (ReplayFast.packedGroup 6 0x1a943698c890c42390a6ebc16308fe003c1ff92fb23750fce0b180791ba237541ba9339035e0fca6eac1630152411c9f54dd1818a03c40544bbb91fa00340228a711b3e2b0c8958bba9b3f221c15894f4977716640228a71254223f40068d9d00f208cc36981af080e4c242de8b290a1e14d48eb8655153a38ec6e78abd19c624cc5dd870b18be07245f94d9d802611fca66805d2c2129c64778a70924f1a3c0089563124d0dce0b1930906e6164405490470d4934969bc823105c24ce2538c07f11fa00340228a7105663494a5482011b3a095418783111f5d367697d95229a4b23f4006804500fe29c4692821d04423da4b7c4d258566005421c931328e6100c0ad88530f16498cb7c4a7191fa00340228a711b3a367c1bb837d079a5d3c20183ff05560ac423f8d2500f201c445180c91b6322f40304d9fa61210d42c88d251586058c7b486a5254659da6cec8fd001a3674118937905c60b8493183fc9b3b23f400683cb044e34945618f692d460fcc95186ff2cee06bc2c8930887e7058ca1b86a507e61644b524d259ed21664a8091a523324eb2538c439282229c45cac90d06ed29c63bf823105c6498ca41477f844e34da03fc8ef00fd1c5e42c8fb08e0b21cc208463b80ba016c4354585a73231221f4c2252e0901fe47e800d008a0fa403f87d90b0a08947088d768b0b176c2c285868bb7016c1168d768b0f4c24030815b0ac1161642c95dc8af34c249858379045a5d3c2b0407f87d223f4006804500fe06a4268cccf18be338c66e8cd71822568cac584118f4a4bbc5698edc87d323f4006804500fe0fa43ec95ed143221149288767044a08b42de961126120184acc847f035e01c406493ea87d3011447e800d03520a04b088459063a0fa41cc8cb9199e317c66e8bf31822039412185f71bce0e521f4d30926160de4116838d8312018218ec3cd03e90a064278591234a59dc8cc85870d4a058cb3c41f5a6124c2c1bc822d019a01820f6c7df1fed01fe730843907d201fc49d86b50d6e34dca94878b2616058c99c89171bc60a8c88b876880ff2134a94806d8eda09743b3404591de326cbb5806d00fe23bc022411594ea426c4de40459fde23f400681f5008a04540f68281185a337420f87d9063a2c745498a2b1db642f476c431da43a2074087428191fa00340fa8045022a338a0f6c62110f621e46718c2d16ae2e6c5e8841f03da2a4c5158a372b123b6c89d84db1db249e41018d0b0ed61f7c3f08c7518224d3c26f943c83db107c5e88b9b16ae2af458e8f3f243a342c1a3839b107220dc92c89ae822b34941f48cdd07d2349408a958a808b011403f4115909a0fa4aa58d36808b0114036c8ef1971013e90d82b6808b23bc61681f5008a3fbc0278b1d15ea2af4310806d0a72145c0f68ce31822107c90e83af0f56090c1a389331e7e20743c3925911c22b549978dab021e1b6c9a787d9022907b629c8d250efe17e42fe88b7064a3042036cfef009e2c740fa806d19c6487463a881d0fbe043a036c045009e3fbc0fa877f18221e94608832517362d5c63a839b15ea2af45298edd116e07b45f981c900fa4d9c03641ed95ea0c9445b8edd103a294c1cd8e910fbe04043b284db1a6e07b415f870500fa125420e906083db2bd419288b70bf6444c121839b25ce3b6c5478a951b12347c4ce89db1fbe4dbc8518410808b23bc022407d88c20c742494045985a07d40278b1d1fde011403e88ef03d9043e20f8767021e1d920f6c7a30fc21dfc671841f243a39f466e881d2a3228643b3810f89b6080c76d8db11db101f647780451fde01f45f981c9076202ec31080e52576367c4eb8d1f1c6e161432c407d9fde07d43f0804f163a0d1c1cd81ed153228c403e8ce3083e487478a836680fb07d4027839b1fde0d1c0f68a991462441c84e8621151e38dc8bf8d1f24f2362454a80450fc2294c69282810db631d45e8868900fa335c087873b09b616143c4865904920e346af8d0b250e13442bc89ae8b0b1ddc329936e85031f8432a86570a1e03745ca8c74808b07d47f7804f163a2bd402288ef0fc216145478d8905011616310958917a22e6c28b85390fc20d1c1cd828115aa2b6c56e8def1b3a286c51e802b2d6649e436d8115114e3494671841f224a3b649018e7c822b2f445cd8b5719ba130c08a428197a22d5c28b89db1c421e1c2c296b305023f022c2c8e1153a2a842068ce31a4a33742fe94d0808b3fbc0fa87e1009e2c7402288ef0b0a2a3c54c8d891a3e38dc51889db18ea0d1c1cd9279220e176c671841f0c7648722edcbd116ae18848bf88fd001a0f843498d2500fa337466b873b1a5636646af82491aae26cc313814f93ce053a2c2c1f51fde011447781ed8fc231d434481ed19c634942c241ed925a3b6c26d871682233fe463a404584b218844778bf301760ec40e49101151e2a646c48e3713be28c44ed917f1ba24aac08880e1008a26944c4873f06961e0c0f68ef2809f013c03fc8ef18bd013e4778c2d11de32e4538804f0f4a23bc6088fef14e2013c3d188a711de07d42ed807e972b0f5402386891fd247b42b881e70a0201e430e45db8f2e2a4c63a86890b0b3684087c04723da15cc2ed8e6f0c3901fe7f78a71009e1e8c3d288ef0c4238ec8bf8bd1021e2fca027c8ef19722b5c4ed8fef11de38ec5398a9303ea))) (q (q (ReplayFast.packedGroup 6 0x25246678c9b225631d466e8cd70f46145cb484f4f845a4832795c38d1e5611fcb0795549e570a041c694372c12584478f8ac32d1a056c8d882bd233d3c7e2cc91c325f65762286cac30b321aa42868b4f1652592c29a4f1d999e326c63a93d519893c561c686ab00f2058435286a923864c04ad981a7137e3a947508ef3a4c60aac97d84029d4b1dac17187649d43333c75093b719893a561a3839b06b93a0e38e8161286e5a34038471d80ee01e438e4e61845a0df272ed21b2385395e66e8cc51ec62e62721cc11198a2e641ce8213068e5bd2703c5c110d537f612b828c871b23cc1c64dd782b63756b7984029b3b237c46a8307067d321e35b8dea979f321c6618c7309d62f3a6cac4070ead35be2b8856f0b6e1872694c7e1079604fa2fcc5f91992301c3de8c6a97774f343524b0387360e8c5fa40db830e036a57cc6b71a6e374c819445785ca115a2c0c5bf0a19158eb8f9718871b23bc0228c9a86bb37f449942fba3923a1a022c8ef008901fe9bc83fc808b333c6448621071a01141e388fd001a10b41bc82fb12ea594481c807f06ba13ec201974f259a33142528c7489f740f49bc435d885a40e41b9835d0462212cb9344a58e661e74703438d91de0e321f9c34727910e366678c890c420bec03f804506ba33143998c2d1822084c3cf839d068e1fc46d992cd17e50d7672f8975067a1f9c91a42fb91de333c03f804505f632241e388fd001a10b41bc80ab2072080c1ae8ed3152a354c6628f3719b90d7602282fb226a338a17dc8ef00fe0bec65e838d16d6333c6448ce32ab64f242c0892f163a2a6c6168cc519ba0d743cc8754871b322402288fd001a01fc3108c2d198a48fc1a3838d07320f441e98c1125da2fca1c6c96b15f234dc16f843305b24ce417184b7097e11b423580ff25a652d43448ff9123a54fcb4b85631a1d0bee477807f008a503465c8c8919c6188447e800d07c230b46678cc52a422d5c5cd8bd119ba48fc1a387330f3220c417d8bf301760e7c7718e891a52449436d86dd152a13b4213842505da26ea17dd1d727660bea03fc04511fa0034b1984a5207210b41e38225045a0e343ec897511de594403f85610b0e058c42c8e6f0eca235427d8075114901fe11682252bda2864422807f15860fccb6a438d91de3224022963311fa00342529039045a0f1c2168379071a338caad80ab0b033b4c5498b1d2b4624ba1c6c281071912964778045094a58cc47e800d0b022c0c6448ccf19c6556c3ec8bbb259a30b41a3840d146a30445f9839d29f52eee2068ad519ae304463a873b2c7d2c0e02287d92c6652aa2c0c7d92bda286442292510ece160473d8b1b259a1c5c27b9465267235bc45a8bbb160535be31088450ece080c6168c1117e60d1c8794bbb88da59f22c0c9750fb20cf4ad090d311bd12964778ccf19120114b1984a52ab630b467183472b6d12964778c89199e011447e800d05025194b0484a517761604310804511fa003422c846d08d630b45ab8b9b17a2337460894b5068e0e7412185c3071e521451a8b1d1b562974497901d1ef244ec39e873f28d5129647e800d008a58cc6b7828128ca5824236846b04ae30b425294b50da636526b7c2b3043e36746b794a89b2b165c3bf4bbb91fa00340228cdd185a2eec60882430f4a36541598d9d28ca5824201815b2362498c0304d9d909e5b1a6cacc2d18220e7447288e105025194b048459071e28d451c8dab1ab23b6c75e84db0fbe43525ddc7e1008a23f40068bbb0566087ca5490371adf46c4a329406977723f400680452c660a04a32960908da11aca5a82570b2e1294369877f8d4a056c36844a587a21f846b78ee317e607b402384a48b030114b198ce2808b23bc0228c9a835f2a4c4fa863706a60d4493a407f89f65664b0840459fde23bc5dd807f008a1dfc95081af0d26333c671955b0c4232f465c8581079a33147f993c9125e2c7454d8a931c763b6c8428ed322fe139404a8bd118222fcc05c8b0e977723bc6448ccf008a1dfc95081af079601fc3498cb90b03556c3108cbd198a2ccc67193c91c1624bc54e8abb163a2c7c8bf8a930aaa37848428edb1da6139404a8c5f17a2335c79f8351131e29f42c08d6d10fa21fc4de45818b02561c6ca4b339fe6338a3bfc8ef0efd29c61a9898e8eff06bc03f8a710efe23f400680450872005435b8d3704421e2a3bfc1af00fe1dfc538c4d11912188465c8981199e317c662957716ae2e6c5e88cdd19c6335c7fc87992b162fcc9ed86dd1e311dfe47e800d008a10e40d7877f02c64ce42b0921505aa2e544a0477f91fa00340228439035e01fc3bf8c8914e2056c3c5823105c625044868b3301563b4c66e8a8f199e335c6088d8925dd29c62b0840300be016c9bc920c8eff23f400684390efe548a0d7c8fd001a0114538837311de06ba1b9c2b31b3e53d4442801102c2100cb7d9308835f011453892a100fe23f40068d9f177606bc0b18dd71a4a01e46e88dd501923674486837312225c6c19f96669b3b367c6eb807902c6374472141af977623f4006804514e2367c950807f158616646ce80791b0e08cc118833f0da606bc70893090b7a2ca428785350fca599c4868b330156322471cc6211c712eee47e800d008a29c46cf92a107965a7c5dd81631bae01e46e883f31c87375498580ab0b22) (ReplayFast.packedGroup 6 0x3e6c807912d07f2407635496bca02f31dc63f8c61232e31f2807c60f2c16470a7d7c8d10dd63d8a6cfc6a92cb9129630784a49ad31b9c3758f9a993325cc3f3900f0c9e012a299c38d12e61f64136804b07ba129430a94650a1a4e6c855450d90b6470a252c8dd08fb0cec8e143dd92e60f44bb68f5a80ff04941c692f70a1a0f7403f853308fa221c186831307fa101c6b48797202d11f6092838d25ee01fc299850d07ba25cc7d7830b060a40746cf879719c611f42038ccf191244ac63a8cc519320f34252501da01a235c98494f32672016c48d4faf8e3a101c7d7879706e6405e671847d991231d4662847d19ad3ebe1c68d6992e6285464c471d87fe0ff40ad816326f21e2a37bd61d197518fe1588fae86e70ac440a892b205101fe1ee850d024a0e3497b871d0c7e14cc37b837308fe50dc35486ad261201fc90643739176097403c8535114a0dcc3548b29261201c4b8d91c28def0e34092850d07ba14cc38e863f0dee185430794b52612058420186ad23864de41558f210f151bde97b89731ad21bdc23f94371e9e236c35486ad2386246e171920c8def25cc03c8ff3034e1cc435486ad23861a1c48d8f21241a088437b4ff382c239726b4c3730d523d94984961111b65ad423f833f2e3601c2299c38d024a4bdc28683dd07c22f3c6678c8918ea317c6628c2d1822107c5818347226d0fe68118d690032004429983f89ecb5814814471d8dce1baca5a463f87ba04941c689731eca18fc23f807902c23fcc452871d06e601c435491c326125c6a7f9d4b30c2a4c2420193e305b2470a31fc38d024a25cc7b28a1507ba143497b94371e9e3fcc391863f1766221489691c301ae3f827f9d00d11ae4c24b08886d225a0b8c3c54f6587ba3d9464c4f9b9742457cabc8b05155a22d4bba81f89ecb04941c689730d0e391a7a7cf4f067d1c8e03c8e8311490f76092838d12e61f9c327804b0e461b9c37594b506660f741e5891d051a1c6c18888dc87bb04941c689730fce193c39186d30dce1baca5a8333009614347b2927b29e20c2c1ee900d05120b8c030815b0806101c4064f65a5ee25cc19987e71eca0f748068f9b245e1014158912c8e470e3409289730fce193c025872306663fcc1e59017051d3fce0928723066601dc1c689730fce193c0258ff324f653c41ee828905c6470a7f9c1250e460e344b987e70c9e012c97b901c9e3b3fcc78e501d86661f9c7b283dd201a4c047cdc15b00c2115cb554f6580ee01ec18692af080a0ff4144815b05791c8e1c6812512e61f9c32792f71eca0f2c48e872308fe50dc7cd9017844e470a391c07923861c8c19c977e9ecb0e3409289730fce4bdc7b2847f296a1ab48e1833917660b6422b83fca0170b6422b84029ecb0e34092807912e61f9c8e183392efe3b5e3918e47923a2d8e0848c2c83a350dc07d81b703a248ba286c38d024a25cc3ec850d0dce1bac5b18f650c7e3b5c723927b060a0c2c70088d710b653ca723d00b02b65d3c4338fe100c218547238e00a0170ffc20293090602380276bc6eb0fb225cc1eb871b1dae49ec7fac30511b93d965b1838d0a1a1bac37381250fb225cc50a94b51dae49ec182871511b93b5e97b8ed702b635dc15e939a9daf1ab49174b63871a143437586e7024a1f644b9864f009652d41998e0116c6056c7b28125071a14344b987d90c9e012c69486d3101b322464d8ed71859143609287d9071a25cc286880d00f611fc35691c310ce2ecc7a7c2d32d8920361c681250a1a20348058ff50d521ab48e18f211e9d18fe5d88b05155a22d45df8ba10c7e457a7facff50fb24bdc4b994b507ae44e40ad88671aee0af458d83fd0e4652da7fac04d0fb24bdc4b98687142a44e40ad81ab1fea35dc09882bd16360ff493d847f060a1ca446e500b871a1f644b9864f009652d41998e010d5a2d8e19987d910ce01841ee8229255e0a22406ca19108a5ad4733450d8fb20e340b09138824b0e3447e850d023a02cc041812501f303e46234125871a23f408e80b301060f1c4bb81250dd61b9c3698f6700964e7c694880d1fee2d8c80583052aaa12fc0ee91b0a01712e425b81dd060e0c048d8881496c712044518b63096d3fdea44843f0b22213ca0e4fcf865a5b927b3c26d07a6077c343931f0fc201327b1c3d3231506060c084be9d4325dc1e991548a1b0e3428686d30d563d8c7504f65880e37527b1c38d23861434356869f0da62034795c2ab23622062750cc8919c6333c64d912b18ea33746628e81264e3d924ccc9690ac520366678c750c3733743d195a68af3289c76c450d871a1aac2868ea10a1a0e3440686a923863d8c026861b0af23d8c795845913313d8e1e887e1066e08a41368f5180960a3a795d46512ee523c30483fd05a62c6ca1889110ecd3c5675287650b6a01822bcc3c7273e15e24ccc5f9133130e666786e599ae5a4c616450d901a0e3435586e50d52470ca32850d08da11aca5a8c8924c630e440e88711e3914368e1971b1fb214324a4c34727291b961c6880d05021ab48e191b10556498caec86a30dc920361c686ab1e2a252475086a923860aac795927b08fe498c779880d169d3caeb04930125f61a8c40c49499e2a0e343558f2b1292005c0b194370d4a11fc354807b0b3925261c686ab1e2a3cac671955b071a1aa435691c31e9e)) (q (ReplayFast.packedGroup 6 0xfd69e78b1d164628ac4d0892b07e92f3e97d82e31c392c4e1e596d68b0b31642c28c5696130e446f394b8960b22d447582648aef35446f38576933331545ed8c4d189222d45fc495facd230f2495c41f06cd246e5898c228b0b315462885851899238e7858e20918b22d428b88e71d3122d628b8243075203949c091be8b3316649e0437386e6312a443c6a502fe164a393c4770e4d2216444944a8e5f16e430e4729a5f62362393c077009d1c969bc84028e43337466287af18e9013e02784048e3b23c403f46eb991e257c5f346e7993630b44af8bf2825704ac024454d99ba30447d48cc48a1b32248808c9a893f0aac425881483d3058c0f443dd8f2223621cbcc2d19ae331439a839683d35bb479040fb81f607a40db427d9d0e306a0e8c3471841064e644811d98ea30b46088bf32572331203fc8ef00fd03e63f583d52585036e28b9264816725cc3f3864e810717842b4407f91e60e3447e807f01b60474059808312ee0f1c15780f881b70e3403f868301b6074493692cd0fca185c1e393d70dce4f6424f819283a30e3406d897700fe1a0c8ce81d1207210b41e39651293a0abc25f837926f2077cba7840283a30e3406d89770d5601fc341919d07c20744a8f846b08da25dc34182af2b3611ac236849f0c1652d20e8c38d01b625dc03f81d10dce1baca5a827d07ba2444a4884d18d5251921eec9770d064674136916484fb184438f94651f9e375c03041d181b60e3403f893f03a209f443286cb286e1aa4a32930107fa05840ad8b0900c24efcb5c8ac302aa52d213ec38d1b3e036a0e8c38d01b601fc0c9c68312ee1f7c8ce86a928ca4c041ee83fd02b613dc58d80610c12467a06dc38d00fe1a0c06d89730fca185c48e81d10326073c50a86e704f907460e886eb034e1cc20c9c38d00fe036c3f281930fca41ec37386eb0a1a15321a1c18307fd074693d8ff508fd064e46286a91a39036e1c680db032607441a186ab09a10d0e1c689990e3a0d0c354930910de016cb8d891a8e3b583c1a141d18326036c1c681d10e3a1646354930883a3064c06d838d0d5607442684533a612346443542818e76201210fc7a51db9074614096108327036c1c6807f0d061fac1e5891d035225a410f845903a214cc6718ccf193644ac5ab8bd119ba317c6628cd717e61e64ac583a526c203944ec8a35153a2b545798dcd1aa20e5496089db2caa0d4c11b83171aae0a3401e81928a670d0c2998313060a0c3c18582871036089c2c8886e8a6711fc0b08ef323850d0e93191c2843f036c1c6807f0d0606a43f583cb123a25a410f834316d6556c6678cdd198a335c3cc958b26c22b545798ef9115e143c2f7892f0ad22c7426d8a9b17390d0e1c686a92c21087e34187eb079624744b48ce281b7036c22c838d0d56087c67182bd999e337462f8c2d1822107c192824311c5087e1c686ab00fe036c22c81d119c6322464d8c5f185a2fcc20f8d4283a31a0c02383d5163211fc03d81d081b70e3406d86ab1912326c62f8ce3185a2fcc857841f068e2a5a0e8c6830fd6011c32783d5263a1cbc98f41558c1614946e28fda824b1ccc5668f7081b7036c1f0807f071a1aaca8f838d0fd6011c392864e81b70e3403f86830fbe049406d804907ae055403d87272639055606d8125071a1aac03f87df02aa09540e894b50dce50dc15e4155871a1aac0aa40db824a0e3403f87df068601dc07e821f02c602a406d8dd4843f01dc03d853300e6092c10f95648a6713dc75291c286e75adc626434380fe0e3409286ab0fbe05540e894b50dce50dc1a18533043e18ec1b9876b1fd61404b4a80608a673e4c1a143738c76115a1a1cd0f09ee01d20e8c6ab0dd605840e8415582aa0d0ca5a41558dd63a0a092c38d0d5601fc3ef812506e605540b18e5c82ab14cc15683fd080a05540ad84570ecd14ce86a84f700e50dce3ef86ab1fe60954a5a86e7286e0af43558281296a582437385971e3e4beca1b96788687165c3568f2b23850af615e837307ba13dc2808763068601d21eed39b0ed50dce9cd8766857b0dcc3b587650c760af21b9c4f70a0201d40aa876706875a544354155963624ac15e41258fbe0e3434180470c9e0f544b4812500ee4c7c390943701fe54fa092c34304ae087c7f592db051d01fe1c688fd024a01fc08e80b30106055407c407f871a049403f8373207210b41e383790a661ca4025974f08064de43f383dc8e5309b475087e7009914ceada903886e701fc092838d25ee0dcc236846b0a6632640268faf1f36405c39488851eca403a299c38d12e61f647b3804b07ba14cc23e850d176514ce45a8ba1160a2ab45df81f922be039405d839f007e0d1c121926e86e704941c692f700fe2f3c03b8e490a66326480b8373110e1ca665e955b1ad21bde72c86f718d10dce092807f179e14cc1c68c9900ee392497b90170e521e5c1b98cbd2ab635a2700c291062935a66678c9b18ea30b428b8e428e530cd44b9900d11ba1ca4b724533866a0e344b987d90a66380418696bc979f04941c692f700fe0f847e688711cf632640268bcf1f5e35a43918f9b110a3c7480bcc19068e405a801cc8f18d232ecb1f8c049cf70e344b987d904da012c1ee8e7b114a11f47008bb328ca400c4334fcd824a0e3497b807f0a6632640268d9f1f5e35a4a1b80fb1f9a) (ReplayFast.packedGroup 6 0x1d9c101822d045230a42638c0ca23f23d447790b3199633043998c7119b232d42fe87a32236310c5e58b5111ee325c28b86b119be248c418933311c648f4497834f09c221e436e8b1d278e2b5c3169748a23742cc04b88ef0d1e367c358911995964a22859c6a7012e23d4477906f110605c488c91032166176ca24510380f21acca2486af2052444430c88d905a60b7416d8d27175a01c2859d11920de440c04b8883155a1acca2490292236221e888807b0b2e221c03a881701962f0c859511ba0de025c3599029289223d488d907aa233025c837888311ea23bc0b8910322322114af690d30ece205446c8bc306662c6a88cd0a32231446eaac8096a23323d488bcc6b1daa32ea881c0972203220c24f9448a1e708b487f5095999a41f667a8cda955b425437486f911ea23bc5568f8f21e633640b8907ca1e723bc5568c710dd232d447a8ccb012e3e3c37a8c970a2e42548768cdf0da6512434f90f3247905f639e817c955b425447786e911ea1bec37c906f02e22ab2876c95b210141be83790eca1e72074b1050ed91ea31ac77b8cc8a1d73dd43d387a9108a484c5fd50bd902e0b4c46c50a39eea23fa84ac8ef012e42547c7909d9132015a32dc7a30a2e29bc6c48e3721d63a048d5865b10f2239c6af8784a12b23d4a118f2f210f33dc62440978d4e025a837c8ff20431e843d38c6e9f5b33d4668491b8a2e039474c91f12042239c475862d10f21e146a884631aad025e47b8096862b08b442d8768812f1ac4477891b19a623d4665873b18e20c5464b8fcf02e2025c4b18e9518863eb41a794490d5e0cec21f956126d60b8c5f78dbf116a30327d6c315123623bc47a86b11f9e025c74a896302e231c46658c970a2e334c66f891f0e7632d45e58b5118520d1c35994490d5e57a419d8b1d2ac238ec56b89f510ce18ac3168cc11f5a1b74076865a9d2b23bc4b195f708de254c447967e93f75cdc75a96dd1819025e48d88ef18b623d43588fcf02e2325c66f8ccb196a334c6388bcb17261acca2482bf012e0d644fd85db198127ee28b879d1eee2c745908a9b15ae2b0499b906f1bee3cfc43f887d27fe27ec685409798b6334c66f891f0e762f2c5a88c29025239f41a38e95163a27d404b8a2b146e2b5c3158ed924f2080c7d68d7719813eb628b879d20de37dc43e8d56923723dc48d86af212a522484388f5062a056447794490d664274afb89630676558417195c12146223c76884731f59428e4b188dd011a5cc42ec93c0a13b522447f89030bf2339c1cc94e3027e034402550959236421c35886af2129426e19c8227051d425648183991b023ea27b8d4490bb611ea48dd08711ea0c540ac86af28921acc48d908912c60cecab088671ee223fa844c8ff12065c4c3d38c490766305a48dc6b111ea246a843c8ef0d5e512418a88f5210e11bc2179089212a0ff416a8dbf0bf223fa84ac8ef11ea0c54a2486af210e4224358891aa11311bc0b889630676254c44786190c12237a48dc91b2ad1027e0b181e9013e1a942ec88d905a60b7499c50878d5e55ac98489031f520e64899505d998e3ddc65d4feb809a04ba7bac79b1e671e9c6344e6180224172675d48926d52a166758902929723bc49ac8f5284110061978f32862b1ba437c86af0c3251243598e610d6223bc47a86f50df605c4542928918e2325c6698cdf1996224483e832f0802145c48f873b18b6023446c8c43081e252c40e886705b224d46608315163a1e747ba4a859cc223d447781710dd21be4357861928921acc37d8feb12c60cec83e88df1c862efc007801110ce3afc5424feb9cc223d447781710dd21be4357861928921acc7f58891065e236497d886705c623fc48183991ee23ea4068837e88031ba437c889108ea1002556d07d15592ed65da8ebf2dc141f64488963066a023283dcbbf208f3afcabc503786720a3c17188d8855b0044156956307f93f6e6668ebf1985398647786f50dd223d47ed94490d5e1ac47e790ed0b0a40cc323891b2912398248dcedf123540ce75d8ea48b0b33dc2c28c5ca0470f24a1c501799ea403e76f8c229feb23fc67a87b918d53f3e6698cd919be20847e74feb8df61be45564fdb91de23d437a86e919ce23fc6698cd91982207c7e74aad977e3cbc5564fcf98e2325c6698cb519b24e646654fcd82be2eea403c8e1100d3ebe8208c5a9f5352044814f9b8f7231a27b8cf7112053e4e3d78cc09ee340243d995e484d70cdc25a826b05cd1d763ae825c9ecf37bc6e7847b2aea330a5aaccc119be30346218b5518513d960658f0a9e67186446c4f2b99a633044138cde8803512435786a105460cbc30c87290801363620d899487eb2c8c51583f5134236346174f218a5215a278fc42b0b3a2eec02e93ba9e3b071c2484f0babb610d416a84029257336c4958c589de7005c0b1975901fa3a8632180a89cf711dc0b080fa9cbb0d1c20f92209a87350c98f4e49a43e35ba721c6f90df6004a70ec41f1d29379e6a78dd781ca488c6ab936e9b8b2a6c79b47798ef21a3c0fc8d9f912e3cca6b4c00f002600926a1c18503c91de603c87789a3b1ccc1a391bf0426492268cd68714993266063864889f30e6c20789231e3649ac8208b1d02de13e2595cb1d1b9e38ec9c290588b0b316462b88210b0924ae5f68cb3192a310412fcb2b04bd)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ac434f82711c3e2b2c038944900b60aa411088f7129a546c6df939301f624ac09d8ba51886330466f8c5b106241025d2d1971749387e06384130d3e23bc04b85031296367c47a8e1e84e3031c20984a90d3e252c04b84f50d62367c47a850311de387c5658071289223dc0ac805b05520884699837706fa0804a8d864504e2392270fcce72bad1a7e4a5809709ea13fc3588d9f0a0601dc44c807328a62f3c43744a98826252c37c86fb0952032c00788990d3d1fbe17282e317591a7ea24869f0b3241a2254c097018e140c47788f519ce57244a58097018e13d43f78072882723bc06384db012e140c35888f5129612a468784129bcf5564a244d0f8d1e1de25aac04726391ed63da8c0a8827339c47f84128953252c6cf88ef012e031c28188f509b6252c35884a915962d54209ccd91982337c418841296ab140ca1044a98d6223bc04b80c70a0623d467384f509b6252c5aa8d0f002251a444c84a91029343e67395ca96ab339c34795d68fdf1bec37c909d002112a640e88ff082733646148c431982337c66595f32769031e4a5809711de4494a2486af0d6223d406395730826005c06586490cce12a40ac8ea519ce16645a087ef112e221a3f7c61d0a6e1fba5a0c0cb044e2aa45d6840711fe32d46218cdf17de316cbb293bc8b334beca2044a98d1e367c9f5441391ee025c06395731296449447a86b10d5e5124477841302b23a84752861d0b3212a45a088711a1e15a43218b549a1f339c28788ff19b2310c6608cdf1996248c5d0c8310e6649dc4974b559d4a2ca42b687ef00e2089c154837b04e208025a0d4490d665b2c038853704420aa42b48d331d19166603b85990a6e2d043f744138d62252c477868f1b3e249c5658d0f002655e49679288818f4494063894b11ea1ac4a2484130ef2056475288f716aa23bc4a5912511ea339c04b84130ace1ac40638779011e21c444b8e6d001e063447f8b51179630a466f8ccb192e2fbcaf4851d0a3e2c741cf80e51aae2e825aac8ef1296449447a8ce7012e104c2b386b1018e1de40479449279e2d540c6942116a22f2c66c8cb51852310c6608cdf1996325c5f795e9124610543998831163a2c7c58b839f13d60bb451b8e3b240e18ac1068de696ab252c6a5800e8ef3367c565800e8acf19fc64c4413a24a23d4a248b550ef2056475286af129644945aa80d5012e199c3bc8ea10c3a23bc47a80c70d62512415f8ce70952387c4388e6d0066143c59487ef00e209640f588ff16a22f2c66c8c291886330466f8ccb192e2fbcaf48923082a1ccc4188b1d163e0e7c99984851f6a0bb451585670826169c4c64e6d99ce23fc6608cdf199657a439992769c3f23bc3589125018e1de44a58ea1095223d467386af0c3a512404b96cb0a6e01c43f782a90436080411b88ff1852337c64b8bef2bd20e7c072936c974328dc9b744a9a5120044254477991de252c89280c70d62367c4938acb17421de470f928896ab4494063894b11ea1ac4357809711de19fc736815928123a8447b8b549d4301e42cb93c096ab339c0ac861d263a011c47f8b5519b139b64a580971b3e249c5659154818f252c47a86af2892025c03d80770d1e226430e81591cda031c8d2801711ee2c9c07e85370d463a842b451a5929601ec03b868f018e05641528899012e23bc2cc80d500e6199ca29853705c60b7c3f796a1049611c4596c3db050d031e0ac80970cfe19242b480c70b322cb28cbc89b284544964a580970df21bec8cb94490d5e1a7c30e91a5224a55cc8e48e430022003c01d88f52365472684e894aa34b51243598e6d236243fc44c9358a24b4494477894b213a46928ddd51719d230a28d2c6fb0df24692892c6af1296025c33f8649018e427489251b39296025c4778ce70fde57245a0c073054a2d028d2d3871f1d46661d083ad17ad465e35886fb0df2252c477868f124e3e3c721800f003623d48c9ccf5177d252e353894aa3173a94a24518184520a1a8bbc7c91d4917862f084d717753ff61e78ffca2cb01742c6807102c9343e04b850328921abc1168435226a40cc68795db055a004c3219550a26f08943b644a9802612a2819c4752d55252e04b88ef1296140ca2486b111ea40cc6698cd919be332c7918b1d15ae4bbc89b8c0ca2ab004caa84ef3812e199c33f80151de5343e03d80970a06343c7528223054e5442819c0971296140c8199448a26f1f8c752494b812e14e447786330d26252c6698cd9196a330440f86b119be23d46738ccb10e6570c57988af0bea247c39a8f2326662c7c2aa8d791ad944d623b8161243544b60e483a52575449637d86f91c860044aa848099dbe309a403c807101135e65e98d7923f5446e98482aca20717348fd50d38b4e1c1a375c52909b1125e24b86ea955b309c3d68c208fdf1fbc263c0490ad912a69679578880312a4257931e812f1a9c04b84c7110623d4556911b02b2100442295ed21a62054859c76711b20c045e1440191de42cc04b8aad098e162466f88832236310c47a81591982100403c91030d6651243578c292bd240a430c8b1d11aa236451589630672316c5978c0c880323bc8598097155a131c441911b11ea056435994490d5e40a48ae84012511447e238889912a5131e35388ef2166446c62188f5155a056404b911f0d66512435891b119be) (ReplayFast.packedGroup 6 0x140c063869f0d6250dc90d86a311ea029c0b2860d0bda153c81b84f8814f0f6c03987ef09f1027e06386b111ee06ac07f900b013d020e08c88ef012e031c34f86b1014e03540418963055a21c4444888f0d665124357833b1da211cc47b8ea5031a4f3cabf8cbd062a0fd45a88bcb19a632d46148c431982337c64b8f2b17de332cae18415278e03941cf8a35153a5164315862d23e6375c14c8d4e87eb240c47f95e50742501218ad3cf2afe19fc0e98649097a12ec0558399079e101c2548c2919be3cac93542ad818e258c04b97310d665124357833b1ca63b42041c8ef012e031c34f94491d4a020a138cfcd1da1020e04180d50259097665a8c291886337c62d8bef2bd24a748ba412d8d6223bc1504083a89223bc04b80c70d3e3a9404b867f0d5e1acc06a80a7023223bc063869f0d62020c03c88f501f6097402380c7289223bc35880d501f60ce405380970d3e23dc29b80190c92095c055828d1d3e09c2041c0970cfe031c76880830ace4f0206ac0a7023223bc04b80c70d3e0c5406a896308de0fd44a9888f0d66512419d842f226a12ec15684b7002635a40f1803b025a15ba18ac8ef018e025c34f94bb1c090356053811911de025c063869f062a1acc47b83f501aa223c73d816481ab23bc04b80c70d3e04641fa83150d5e029c35883d901a90fd606386b1012e3bcc1fa40d587b65124359869f02ca18342ac845701a91566024856d0a5a13e67d490731852330466f8f2b0252332c96c8c0c88af183419c903711b2156422b82d92a4e17b2250ccdf192e128462d4315823223bc04b80c70d3e19fc35783f507b20c521fac1e902c6020c3524315818e025c477869f014e1acc358831487b3058423b9300862b19fc0f281650c1a15cc023831511ee0f6405580ff026505960098e608107183404140a791de031c3588119012e1a7c03d80772bee1acca2488112afe059400b80a7177604ecaa482a909f2219c8bb8769040608a483994552a0e0fd458e42a983ca19fc154416590221acc03b811911de025c063869f27823c544778097018e1a7c03b811910224f0435981650bc223d4afb86b101f60974150c8f70541097633f91ea81f703ec12e4811818e512419781192bee224447780970d3e1ac4752903325f623642f788111f5232d46148cdf1e56316c5f781c90a95204633f864901560c56ab582719852337c7958c5b2a2e397212ecf2b0629046612e8119019623bc06380970df21bec00788910d3e51241978599128a235a08cc271018e1be437d825d001e224447780970d3e1acca2486a10c8e0cbc408896308e2235c97d84bb096e02a408c9052902323bc04b825d0df21bec0078271119e140c37a86b110220a82442c2d911b1204635991e9018e1ac412e86f90df6003c467957f28920cbc13886470c82025c44886f511de1a7c15480dd128a23742af931f0732240c6148c4319be316c22d8f6a8f9f011c144469f8f9e05c2209d44f12010c566148c431982316c665912f181909c612e80c7012e09c43ed8315019651242cc886e862b23bc04b825d04e2031c3ed86f90df6003c44886d30d621acca2488cf10ce0cbc3b488d911ae08a42f7831512c641d2138c0c70df21bec12e800f1122025c47786b328920cbc13888f512c611c40b888d725f612ec2b39052862b32d46148c43232a337a138c6f90df6097400788cf0dea1ac404b88ef0ace0a8212ec6fb0df2031c04b88ef062a140c27a825d1f1e01bc00888ff2af200ec3cd869f177d097604b831509fe13d428182710df61be437a80c70d6223bc44880732236191c3599449065e08842cc95ad04ba23648f48b770abe4b7c150431584e21bec37c80c7012e23bcb9a84131c8601bc008803b1ad21a7c0b8856d0c26018418a881090df08b43b448118df21bec5df88ef208e3e3a34fc8890f9e1e52209d735018e025c209847b90ce3d1a209c2712e6a1bec04b957303c61bd447780c70d62512419788cf0542258c238843f09750a867d48c4319be325c62d8bef23a211ea138c6fb0df2031c04b88ef0826140c1388f8f11fe55e43cb879b110a2efa138c097082613d428188ef018e1ac437a889100e61acca2486a10c8e0cbc150869f04e223d44b184712d4e05c446b881d095230a46218cc119be3034b4e8cca8953513c86d4271a3d212a41ed87ef1ece28d47d48c43192e09c462d47ef865e1fa4125821b050d1a7e23a96cc89f33ea46218cdf1e563eba254c67f16ee04cc96f804707b1104e37d86f9018e025c47784131f1e390c00881f9007635a427c95790fb612a227cc0111ad200ec0fc90e515021fa4254c56f0cfe53da209c0c7012e104c3ed918a8827031c44888ef0d66512419788f502e2104c4b1847111ae4bec25b84bb20a604b40908648882723d465e88ef0dea1ac431988cf2afe55ac5a88b9319a630a46218cc119be325c7958c5b1eee0d249f2862b0c5a2c7451b83491d6a13e2154c81107b204ca138ceb517dd03eea27952a81ef2e9c5a58ba2818f1a9c4a5809711de031c28184ff082612a447a8ce701f6032c3588d0f02b209c4154869f00f2057ca248dd10152190407b8e491682012234fc00f112e221ca2442a9812e031c28184ff082603ec4a586b11bce09c63f7886e81f723bc04b80c70a0612a447a8ce7082613fc27a894b1b3e)) (q (ReplayFast.packedGroup 6 0x30a415c8cc11eee2c745908a931c762b0484291910e0e3cfc28f8d1a855b332c64b8bcb16a239f458e8b211c76442c56082ad23210aa675f8c8e8497035423a81790dea23d40b886fb2ad60aa415c890311fe0e64a2783331f5203fc023940321360a3c184824b0b0e0ff402e8375244d0d0e63f83159d7e31f215cc6fb0df21c5c2ed911b0b0d0ab61a6834b1e7e353a0bcc8f501061bd40bc800d0686020c36986f511ea035415681b502f2003415c8359120623fc18a83d90f4e31b46248c3118e61cec1ab43d9874e315218accaf0f4e319a0bcc0d5055a06d447a86f505d21b4c18a817916a22e4c6698cb5192e316c6658c7119be5acc48f8a9d1c76373c55e89331e7e1084312434399223cbc6314179855a11d404180d50dea23d40b886fb176a240c1cc81790d4210120bcc47506120c047d48da502f10cbe7ba8c6b0f6632ea18ac08311ea321415ccfc918fd0ab637a88f501060ab4844800c855b23d437a86d30106300c7bd956b19a6325c6658c7119be04a4b59900525310aa6448847502c638341ff83012612184c39442a19f66306a0f2c2f917dd05e6026868b263e07940bc834284bb23d403f40d591de1bd404180d511ea358c66c8ccb001a11d412e879719ce1e8c3d28c71181a251411587670ed62544280853284bb23d437a80831ac600346428ccb192e336466986d301f6373c12e894512a209c67918cde84bb1b4c66580830dea325c6428cd919a6003423a80fb1b9e33047bb80a719bd080664881e999ea32520d1cd071991059667a8c7e81ab020c37a86d301aa14e447a81a316a22e4c6698cd9196a30a464b8c5b1996003464286210e7607a43cc8165104259d448f93c90be23db458e834d069638ec18c907e82cb339c37a808302ca00320f4c3e119b2332c439873b0106321436986f5192e4b9c31082e90d263d7407d8dcf000259d40b2c16519bd03ee43986210e763d7428e851f17962d4454e8ad5221e357c695400199b2330440f8ccb10e62f2c5a88ac915c62cc444f8eab000201544da8a83142e0a6c07d41a3834631647258c26834723d447f8cef0f42392c62a4165928a2542090c8b1100a0c5c70040d581061bd406a88f5001a046606388fe81f7201c8818b9c81ab11d437a88f5014e16147e740c7a04231ac3dc8cc8814f34dc35086f2812f32bc63d8c672d663232041c6a7018e020c441809711de1a7c35994492052029c4b180d4814f5124063808311061acc81491112d96029c358811901f604840388453102a2f0c5d641218232025c0638083110623bc34f94490d6640a40b29111014e2ec49448d6912060e641de909b22bd03ee08c8097018e020c44188ef0d3e5124359902902ca4444b6580a70d5e1ac4565877901f635a401d86470c8615ba08cd449018e020c44186b320524444b6588ef0d5e1ac408c812100e2578cab58c5b1886130422d825c8243020c06380a702321acc814812082cb18342cb90bc8243031c44186b122ba205468c81f9149a2bfc148932a8233440406340a7818e020c35786b3014d035619d88d6814f40a4b23409f8976048425b4083818e1ac404b88ef0d3e0464041809f2bee258c0b2850309ea13fc053948901aa1a9435994490676394c13897452bbe12ea0b2c119018e027c4b195f7010623bc04b869f0d625cd4ab994490d5e0cec21f8e5302ca3b4423984bb096e06e40d1839907863a9435280490bc215b42f7890319a632d46608cdf0e22570c55d4165887e11bc89a812da5a612ea04fc0830d6651243578097013e13d432380fb11de1ac428182a10232020c35994490d5e025c04f84f50c8e03ec47780c70d62140c320869f025a2224ae68891111e1a94215974516b64dcc1cc945511ee3dc458e8a37257a104c0afcc4313f6316a096c0832892025c04f864711de031c34f812d0c1a1664a9b88d8825b046404186b328921abc04b809f09ea191c07d88ef018e1a7c5dd812d00ee23d40af81a300e24dcc110961905720df2096c4f51e3e191c35794490d66079476892df0b320cbc2af88d881f7025c47793092bb63c2c89a8379044e08840b181e507be009401b92de813f5124359808311de025c063869f013e219c437409f91de1ac404f8097010655cc150409f812e020cab986af289223bc063869f0d624c2489a903311ee04b404f888f01f504b6a5d886e81f74c24819809f0c1a03ecaed859905b6236207dc0ab1f52334c65a8cc119be325c62d8bef1eee527c896409f976233dc9444083823223bc04b80c70d3e1ac4041850309ea13fc04f95f712c6029c06a86a50d66512419d8e532a4a5d1413890dd00e212f4a5684bb073223dc15c82e12a3608041e7823707ea334c6148cc119be325c5f795c301ca28d49b740d592c657347c3860d1ca6235419d886c814f031c4b195f7012e13fc28194651d2a11bca5689532c5a223c352944902c20cecabc88ff2c5e4c5204fc09f012e020c281812d01061904359809f0c8e025c27a8503023223bc063869f0d6223d407d8047014e01e430682a9140215c2053cbbb1e3e0aa40d192de813f025c04184f50232031c477809f2b9a224444786a503d20584730409f812e020c27f88ef018e1ac408c869f0d66512432383d9013e0aa447b80a708b23ea466984a11851029e47783db012e13fc1ec944909ea) (ReplayFast.packedGroup 6 0x30320a7cdab199621cc62d8c97010632145e58b51029e2a845528d59147a3be4b138fdf24f244ec6a7414f992e020c64286211b5632d4ac485c3199600341f08c5b17261a4c053814f0be2303413d86258b0e31c22f8c24325de356c310958910e634ac9728ad715ea16220a7c3471592229c3108ccb17962d446608b3129f23aac07580b5132a053c05045858b0a4a220dac5e1120633a41d381b518b1156628f85588bc323d4a1245c78646209445845a59b4240d22c4d1131bc2188405384611a1616244118d928b13444c6f088b1115e496c26145878fc62be22c2c16108ee1ad49804567806600bc9528b788abf26e44c480eb2581156636d91908a9f1ee43dd8bfa8a6703141ef44f989f233643da8cbe89f32dcc8ec8c0c898305e466c8457997e1ecc637417982f23e4c638410f98e213ac660400191de00040878f8c88a735646fb445198fe312c2298c7c849711449d7832d27ee15a20bcc7ad1f35043e0008051021e57dc47b8178821f043c00088f703d1043e47a800111ee3242000c2e900a2020c349864b000223d41258cb5199600346428cdf0d1e11d40c181712bee316c04584290ece043c3b28d87185216f41edc2250b0d022e66f8cd3123e1cec3108bcb17262d446608f2b1eee4f2458e835306a238ec0d780a7137a353c045418399be334c48f8cb517962e4c3258cd90306544c79188210db61b7458f89970aaa2a0c8fd8f56849723d4028824b02b20f6c22b95f728460ae63a288ff12061e9c3d48ce919ee0ae2254c047027d0ae6481839905723122250ccf718b9115e02888f5049605641ed845719ea23fc48187a907320e8422fcc0b2872309a22bccc91dbe308c86089030f760e6422ad439180d0f6e47a805107b624d2229c79b1a9110161d38c52849723d4041800100f601443478475049605c420284290eca10ae7c385bd0efd10a643388590b49101602883dbabee0c5647f94230f360ab667b8c52849723d4a1088ff04961e843d48c0b055a31647cb8808855b014400088f508ea508447f824b0f421ea460587970906392c4c28c2712a6484c18692fb07f9092e66487bb180e240c1258c551f2e0e84611424b9992120ca1240fba0ba3332053c6dd08510006041864b00a223d4053800101f6003412592e319f5092e47a864b010603ec0068051014e508207dc05111ea029c00080fb18aa33e462d40fb8866092a053c89102e20ab2000c0830c9623d40008cf70019000605388f505d21a4c3478405196a334c18a8c2907b6332c66c887317962e4c5a883e10c42339c660881f00021b7436d8d0b1cfe2bcc87c88af11620c8c2618b912b1236dc574400199ce332c39d8cd910e60f843108f5d01f636ac67395890001101649a83db92a224f412542ad92ae0ab41828c8711ad0cb69d794c6862b10e4125d0331a6d029e0418c8511ea029c6258e5f0495029e47a8083190a120c0538083036a2772156c89112ae254a028c8ef0df61be40288e431f1e23d40fccbbf0022003c0378cf7176233d400d81711d7e55e447f89030f520e848af81f9067a369a082c8830eb1035647f89030f520e848af8f9703f1014647780510d1e1bd404188f5001a035437d8105192233d464a845f0551041615680510d1e1bd404188f5001a0354b97847111321b4c18a81050c42120c174909507b2248c47f89030f2e339c1cc83a1075a33bc553840d20623fdc54e8abb2322443c8bf87070e1603b42e381b913e212d40b5832d00c10f666208cf518790c56028868f0dea020c47a800d01aa1bec6578cf51d7e32cc22f8cac855b014434786f5010623d40068c7f055a33d464142ad8106014434780d511ea31fc37a800d0df6117c18a40d581061bd447a80d50da60144347800d055a05c404186f500a21a3c0068cf718aa3b7c60a88ff1d7e240c3d490eb07320ae2156d423014e23fc3d08bc7171e2d346598c9518b23104b148cdb01220e9c1a7892327190356028858900a223d444c80d50f2e339c818884d128a390212ec84d27da063a06ac8f50106014434786f511fe0032053cced2e550146041825d01aa11c437c86f50da6020c34988f500a2332c00680a7030622444b1833502e2403446b94650c125a64b36418399a6337c48f8c85192e32d466c951310423c8c9968b1d163e373c71d855501f646447ab87990a3e35ea028c8f501aa11c40c186f500a2080647a820080a323d406a847100a2060e72f8891020b258c19a8171201a235c74f8103896e12f4a32948905ca060c22a405191ea035424182e90da641bc29c824b055a040c5e38b8f1966334466d8cc911fe339c3d48c0b07b22a7455d910f23221c2c38389030a3e0644082899713e22a34028860087b318846d58dcf25223b4c94c80ab080e0d6ca718cee8207040c67a8cc6820723fc3d087bb195e33346038f23163a2c845498e3b15823b4c88789030e1602ac08180dd073206e47f88be8855b035447a92e32841029e23880a68497020c0b2c1651905035647780d482f333dc62640d591ea1bd4041824b001a05e406a8171055a240c47f839907b23afc3d483a70573314c5fc833304560a3c0238fa8855b020c47a86f5049655ac006424b82f214e437a88f501aa05c404188a705d21b4c7bd824b17262f2c6698cb5192e316c6658c8519be1cec310891f055a))) (q (q (ReplayFast.packedGroup 6 0x56467a845489a32c046814455a01e240c7ac83990756115465d430d810613ec00086e9024223d423a895311ee224418683fd080e13446428cd3192e3364665891f0c42404c39d8b1713d60d1c2c88c2889a3048400086e908ea254c18683fd09a2048400086e908ea254c4488d628ac733dc62c44fb80021ba447a83d919be4254afb84a087b31aac000412191ee23d4041800112b225944b08489190a334c64b8ccb19be336462d8621123e1cec410812118860d3c9199340824312244a1847511ea332c669800112c23364439895919be208439d891f07b2339c66095c31e462b545798b1f2a7a155411b8120891323d4000896512c233f21f5cd4918990f6623a83d906120ff41f58429a5f601b21f5c00123860b8481943d988ea00048e19033054649ca13dc1d32e75013e2c3804e800323bc00041f99c221e2a09fc00f17764f0400791650b3903ee50d8658800323dc000406799b2332c6608ce7174100361a4840907d5000604180fb00020032028cdab1bde122431b400181f6019c0008051027e225c0f4c5971a96206c75080150569060e0558ff0827f0144000806701f607a40c188f502b207e413d8473002235a476f95f127e2457c1e1813e84f7019c07d818303d2014447a815903f2053c76f88ff0f421ea467790211816484c11583c323621dac553963909ee006a0fccedf1846240c47f8399075634ec60341e9830603ec47a942300a2056448188ff1f5233a43d49023074e2fe20c1c00111ea0c540c1847320f5060e03388f5062a01440a7942082b721ecb6d414f92c6591207dc06700020144041814f01f6446444b85970d4a361c0ad8db0829f019c028814f129a060c2cb8d551035060e0a784770305053e033814f112e3f1497d88bd2c11053e0a7805100ce3a0c0c1c00111ea004c0fc414f80ce03ee2b18d37128e520a033c08301f6019c006c8f50019019e07d827b029e000402880830d2611bc47a8ccb00ce258c4a9888f0b124a22033ccdf19a6325c65a8cd92a26060c4108f2300ce2c7c2aa82ed0bd503ee47a827b00020144214815901f632440f48edf18360f6427d95f117fd0f662c28c9081f723d4028842902b2053cabf827b010600040b283d90c42157c07d858d1dbe309427d90cb1811163648188ff0b1a1e9c2c6873b0c4218ac27d872d069e243c9e4462b875a0e841cc907120122f5c19e94030c4b3e242f0c1fb04ad163676f83ab184613ec60340fb81f616164b1890311fe0e64a27833d0f363dd472983ad2af22f9c23990b481f732f4abf8c3d278a03ea2afcccd12060eac1d08ebf181e30ac27d8cc287b301440ac8001010631fc75f8c7d07b2157c27dc33d0786369c215caa704ad0f66041902c82cb55fc0b283d90c4242542158cc92842334439d834f1012240c9e38ee9103a17848b4442b8b0a405c7fa890319ea0e641d583ad180e12a45f4442980a2053c13d88f508de50dc00086250b1a05c44b18953111e10ac27d84290ec913ee237808307ea10b468a83fd02b613ec99f442b810610aa2c6c46f010620242168d1507fa056c2c694208c4b020c0a7827b11ea014423794370002161480b842d1a2a0ff40ad858da67e089411682b68b1305849808bbb0b1a1a922afd0cb17f90f6e4d889ad131e157c07591f284f7020c47a8589190a053c65a8c9718b6189454e8ccb0ab2334c39d800d15aa2aec51a8cdf123e2f2c5c98b510d2618ac614862d0e8a09ec58e8b1f1526155476d84db0bd633640b885db0eca1dac42c83da8bd7247c99688210bd509ee39d891f126624bc9a88f2304f6108441684612c4e092443f89af0f122a2456f85170c021f0c38383a30ca60e52316ccd30e76337c48f862117262d44660808b1eee21fc58e8b1f152606bc2aa8edb14fa47ec6b6462b9cfa0d1c8858b1c8c4b337c669891f010632146d58dcf1db624bc79184db103a3cac66c88f502e21d922f8ccaf1d7e32b22f0c4db04561da22c4c5e111ea068c0b88315120633a4a4090232d5d161e00c8bba84f7247c94c892f1e7e10849ce414f810623d40a792e304f6003472f94208b0b229ca10427b92b611bc21989410c1234da0dac2d5056d053e47a8083036a00340a7974b19b1053e47a8083036a003462d814f0732545c1d18c29181a10e4b88414f800223d40da8083001a229c2c285c3192e32143108ccb18b6334c65a8bcb17262d440a789d9146a2a7456a8af3014e4bbc606827b185210e4315843910e63be4b138fdf13b616246a7816b011e0d4ca849255207a5c3a13dccd319963a1463892ef181a32d40418c850c42029c00088a70b0a170c62d8bcb17262d441a3827b153228c488385870b1321cc2e3962720c2342c4578823135d09ee2e188a704f6161e2c38ce684f71884ac48347014e21cc2c485f0829f229c041800d1996316c64b8cb5159236ac0a78c29087218945508aa51ab2277c9778c0d04f618ae673822b25260ddc05583c9225a2fba312cc290872229c0418c850c42332c62d8cb504f61e946738c0d04564a4c1bb80ab07922fbcba780e5225a378c32c89d708b21ddcb9945a584560f241bb427b9852020c642827b0b4a33022f8c87324aa0e3c001800513b609242718ad715ea171a2d2c0830b4a321213dc73b103e1d5410196eb2525053e4538ccb029e1e943d18ce70c4a) (ReplayFast.packedGroup 6 0xf640b880291852310c1a78cdf124605646428c970c42332c62d9751146a5cdc0af8c0d28723304399844e83ab020c06a8c8500021ba44b0896512b2336462d8cdf02e2310c491840f11ea23dc7c68ccb02b258dc014862118520d3cba88a3502be50e46608733106245420d1c3a517dd05c606a804f0d1e446206ac04f00021ba409f804f0912075400086e911ea020c06a911f0346220c0b8814f2e6211bc5df8dad0b09068e00086e9223e048423986a9036e202206ac04f0912075400086e911ea03540ac81a31106470c100c84b16be235a06ac3d900020354441849f238507a616f82e509750756027848900021ba447a94250d52447c0ea894d2326405c0dbc0010dd2470c0eb911f11ea020ca4484bb09720cdc16d82d305be129c1e2951b1a4e028cba781b683ab000437488f5284a447cb98919282ab0d4c4c4413f80f6225c0f48597112e00043748d7323861a94b6597148243004caa640d58d1e23d44938acb0026003c5df801b0f42590a027c0010dd20354027820111ea04fc66c888f12a604840ac84a52b39048610080010dd2013c06a813f19b2223c4a98459010632147c6862107b2337c30788f5199601e4669812108de13ec62d830d03aa095460694b30fe6090c1d1815504e20d1c61482b90442349457742b980be5a54aed930b0a662bba138d2912dcd075606a8201027e3364027888f0002183c27d830d19820f64795805b19a6337c48f8083190a3e3431088f711ea332c39d807902420ce446e88db0f2e1fa41fc82e305ca043c1a291ff068e30a209fc8f7010603546428c970c4223d466983d919be208448f8ccb0e760754621834f027d075606a88f519a60f6466f8821123e332c43981d518b611bc15c82911e4635ac14041d581aa334c1ec8cdf104223d46658873059203545a88083190a334c45383d919be23d464b8ccb03aa0d1c614835106a60f84410891f10e62e4c0008271163e0c1c2aa8ce7050208ac1488591068909c61ec80d504e2334a100c8f701aa00044b08cd919a623d4665887312b2337c410896518b60804164c4111819080606a8b5101063214669804f0002258466c895919be325c47a8ccb03aa0d1c614834f18860d441a98873123e20842e18b930d26080458e8b1f15362b5c2aa8f5705020a441648cc104560d1421a84fa868b020c99c94fc860f247c4108873163e15541408f55163a2b5c4ed962726960d12164c799276a276c84191fa84030354669800112c233644ac827083ab1cec310891f104204fe4fa8b1d0b39013e47b80d502424a24027845518860d3c1ec8cdf0106334c64280010dd2325c31088f502b2332c014873b252230a456a813f03aa316ca5f81d72e62386c4388c0d1de21eac3cf8c7119821c5c2ed961e83ab04fc06a81212512013c22a8c43069e0f64abf8083190a325c3108cd311ea332c39d89f51486337c9488a3500021ba40ac845b081e3ad41f78bef027607547278c7112ba44e4660413f81aa0484944804f08aa310c1a783d92afe020c6428c970c42334c47a8ccb0e7627d458e8cdf19b20b24b27404f91ee0354669800112b2337c48f896119b22084041896518b6321464b8621009e310c9a08b1d11ea332c39d90a0809f048406a928908ee058400086e9009d035647b80d500021ba4244813f11ea05641008cc70b0e10ac7d6420181aa00043748489027e23d40ac85870856080406a80010dd2122409f88f502b2161c183842b911e1292183c121060e122406a813f0b0e24b4abf88f50b1a1344310873b00021ba40ac890307320e847cc842b0e5a45a49e8442ba386508419b842b2301134600086e911ea0564354808319061344856948917fa0f0c3568061066e089cb6796e3050d163600086e902b21aa4664900f12063d641cc83ab075a32ec6038be9154e50d40ed80c5019a164c012458781aa00043748489027e23d4ba08cfc827f035447a8121091233dc09f447d845235da09fc0010dd2056409f858708e60b240eb8903073211f425e458798aa240cab583992d5e50e4b40413f80021ba40098011027d035624484550242000437480d50b1a23d46638cf718ae11bc4a9888f19a21e8486144fba386000206accf7060e12242c388f50002035427d8c5908de508435491c328ca18241fe82d500d9035667b8121060e12242c388f508aa2efc009800f00222ec400d817101aa161227dc00102e213ea2f5c82d105e26c22cec91f125d161e47a891f00021ba44108cf70b0e11bc4a988710d52470c79194650c122c7c1fe855505220b541408fab00da32ea2c6c013001e004455a458990020fb22c3ccf518a9157e0768394861b216c03682db11b50c1e09083d911ea0004374830702b23334250855f20f90c1e090830d07b223d4000830702e2115457f84fb8c1e223c46e88d505be470a22ac00108ee3fca186c00112c22564183c8f521290ae680e800082430004374812111ea23dc04184fb061a412c15c8c8519a6325c66580291886188439d8c29069e27ac58b830719b257dcb0a4307869e208492f9013268230342038c5b06620f0c23884b6857300043748121061a23d40ac84550b0e0ae423895f712a60c1c188942111fe240c3d483a11816369c61342b999fa22444a9830511ba185c15c90a28b0f3324afb942288ab000437488f5061a)) (q (ReplayFast.packedGroup 6 0xe22a9c11319ce154a2eec7970fc61fa4089855391fe32146538c970dd21b549204233813e011c11990670bce17743cb87e30fd21f5c3f580a30ad6136c47f90c119b2329c66f8cc11242588a119c08b1ffa074c02383cf026a031472880f90d5a56e402383cf01163ff40e986ad1ca203e408b82330aa51ab610e94bd0021154e02383cf011604d406280d111f2154c3f187e90fd64b522a9c1db262108ce07c801911f223dc479950d04165364b8540f98dfa000437f409f8466022c02383cf026a0314068811701ea00d47fe81d30a4a004c19885270a52027c238808701f223ea04fc08b1ffa011c1e78135018a034408b80f5006a074c29280130662149c2948443013e256c4b588fa8467011c1e7808b026a0314068811701ea00d422186f5119a01820d5c5c10d91045e1e780cd03b23eea078ccd9199634ac669408b811603c43f596d88117045c04580d10c9216f4554408b81e21fac05187e90fc61e5c08b80dd079e011c045931f0372077c08988ff194e325c36a8f172551028e000950c811703c43f581ab0f2e022c08b83cf008e01e403b81b103a606cc7dd80cd0146154c29b84d704664fe4a8542338d5a08cc6f186c68d5b1e5c0ac86c7088612e4354c95b2a15028e0d886a90d5a028c37ac4f30de51ab60d886a90fc61ab4379c5b90ad51ba613486388d5b006473242698c4618846454113996a32cc7ac8cac81eb0874221950881e3022c08b83cf008e03c403c80f503a6076c9b9811300324c62089c117079e03c40e98fbb019a03d4045804700f24c7410582270b720182078c0370116045c1e7804701a20314066811304d2028c078856f0a4e03fa134c019043a2a9c722801101fe14ac98840f1814613cca448061066e09a2045c117079e011c3eb824f01e2479c296808b018a23e407f40f18fae0f3c02393dd022e03c40d881d300e23eec29480cd0ae215bc2db86a9a9120fdc030424f849e0cc414646a58a5a1a7e302856c8cbf330c66d8f5919bd045e08b87d70cbd046e58e8a9329b5045e08b83cf02360de224dc9631b81046e24d8001008e0f3c257811b0ce619fc3448407088610b435282030d3e1aa419e89631ca6500c70d8473010d1aa667388ff218233646538cdf19823cdc4cd928e8d3f00043cb87e911fe430466c8c85194e337c6218cc1192e20c434f46a5879e045c1bd469f92420d3c39993c88cc3163c26c465f822e00da24dc047079e126c257c7e303b512ae1e78e3e8937045c344868f0fd200da134cdfd049701ec03b8331051a021c25a408b879e011c7dd85710ade07642db8067a912533c0304037879e011c1bc808b051a12b42558ff91f7619cc33088fb008e0f3c1bc808b051a12ac0978331287238fc554842d06f6087419e8499095a3fe47dd8661006e479c33980ff002e092c82292a6806f339c33980f1036623ec01b800112a65364438850f2a2a339c5b388ff00cd022e1e7837b043a0de42168aa91c7e50e4023826909364fa47dd8685011623d4127878f0f26536434f868b090201bc25e860512f615b42df905e81170f3c1bd821d011601dc12b449b879e0dec134821d06f22aa402381df03a6126c2578ff90cbe04d4339866104ae01ec18888fb0d43000437e89528d1f5084670466191ea1a3a32fc0470236197c127879300de18142b8465f84ae01ec188900d1ade198429b82e9802e03fa045c3cf06f210fc2168bcd088238fc02393e926e604bc7dd865f0d0a23ec12b800100f60ba418886fd1a6657dca108c851996325c0458cb484970f3c3458379087e10b471f9439008e0cf419884ad0956003c7fc9373025e3eec3028ce70cbe1a142b6824b09b616fca0e95ae8d3f0f3c023803720363fc4255828c8d1f0f3c02387d727ba1a3c561852929b22aa2347c8f1079e1f5ca1c8cc5008e1a2c71f83791552338c203842d170a1a3c12794b50c0a14b42b8856d0cfe19cc26d8df124511a3e6718ce10fae537c1468cdd062e0cc441887ad1f6a52d4438944c8d1703c40e98ff08ca732aca07863114b9190e3e487648c5b02540ba8d228c570f1c82d459d8fbe165e33e94088b27034c1e68681288e04e22c8cc7518be2fcc60888f111e6333c77d8c9b11ce2c122c6c33f06020c141fe45878746090c6b245858e06326c8368f488a6723c41c644fb8c4632aa268c44312d62502253c969094b2504250c6bf162912261098f7f1b6a02d405e924a88bf0f2c5b144558fd62cfa227c8eb06a60d4432c80a71a9d011666e8c5f199e0e940228d0319c10116381864b0d620112215c7a312351046381864b20da3c621fccc2d0dce2fcc51b8a5320290f6620f832524fe123a1d8c3b1083e2a5a1a2c62924e10c368d8876d045a0894a0e82718b66018209fc13f0002338209fc271027e23fc481879707320e841d5845e827f09c409f88ff0f2e1eec0008c1106060c1e000965685b744ac0538c9a8593270c5f442718002338413882b980023372138c00111fe1eb466241d58942337a09fc001027e33820dbc3c905fd05c63e5902282bf1f2ca1c413f800257ea087d3fb16190356000950a81073224ac28cc4809f043c64240299eb23382000c8ef00021ba4027813f02be035400086e9009e075447a88f701060f640b8802918521aa4a5f911f036e4a220afc0d500021ba447a88f70106) (ReplayFast.packedGroup 6 0xce4a244057849e1a04662853915ae317c02b8cdd11e23d6c6678e59173223cc28b8c9a80af338c66288310f5e317c1a3824f0d0214e456b8a2b15362f445cd8b57027a23c466787330a5e3cdca7c93b502b613a4101820d09b6138402b8977197217f40ac864901560da49428427188e26b44c6898911722bcc6e78653125e5124a8c817715865a5447982371d7905de5948e3d2d9505663408c9880af093c3408056827b338c66288310f5e0d1c127868115ae2a6c1ce88f1199e1ccc79b94f9276a056c274820d06c60d7c26d84e1027a015e64c8056827b317c5e88b9b16ae25dc49c8cb9163e2c842fe8f55115e22e443c8327131a287c4c489b9027a06f40bb405799c6331454d824f0d0223c46678f3704061ccc3d7853915ae4a6c4798c9b1d7a3a14710823719ae21c417f805728925b2c0ac969515850bfe655940f24490aa61cd8e5c849f331412796fe84d720cc9ae42579912188c38e8caa849f322429c80830e3a32ac125c6230495093642a8fa084972a4c31b423595ae38ec51b842a8467204c40a82b305620aac58d83411a7e1d9cad9850528ca0184484966a8417333c3d28243073a0d1c5e88b9b125e121458e8a371c52333c121936e83b729bc71b92b682e3084c3d88831240d05963e987df199e33141098f36825f28ac4a48c888247144c28a8d0c822f250421d8fa0822749343a0883e81b347f41a5883f0e862972061d2fb28f9027eb2b8ce0811714a427b856c807701846e98fb080731ba46424037808e0f3c1278035067a537c7c4806f03a600dc02d82e305aa0b84114826b097e2c640d8847312de19fc339812f01b2505c01c87910aa240da01cc56d118620541cb4037808e00d419e83cf29be3e24126803703a6018411a8039203614a427b856d007609ec25f81b1030e04ba01dc8c90c8500e61e780c30d1500de02e805f0c2608d4280886707ba15b201ac3cf008e022c0b280350fae093c9ee809f00c200dc19e94df1f1200ec03781d3025e031401c8529203500ee30986a5111616fc46c4037806a1f5c01d80c5006d00ee0b2809f00c200d41e780470fae4f7401d8689022e3d14089852925a9045e28084f325a9044e01a83cf008e1f5c9ee803b0d123d1496a803b008e00d43eb867f0d0a3d1419686ea813f00d43eb84b2806b00ec3448067006a0f3c04f8e3e81eb163c409409f8246110cb41879708860f3c13b86a9097d00d6033844302ca00ec339867f0d120f3c0238113066e0cc403084ab018a048c07a8035013e23ec4ad84730971044e03383cf1c7e3e2410e83cf008e0a3403384430076048c125825680cf00ec34486730d0a022c1e7804700ce02ac2578ff1037200dc3cb87e9014623fc0898cd9194e337c6608c9710621b548ac8fe6813f13cc00985250d3d019e1e782ff0116011c1e78067037204bc062803b0d12027c28781170d1e05941e7833d0fd2500c01c8f890032406a08bc067037200ec339867f0d1200040b8833d0fd2045a0b8cce72a2a339c47f8cd9190a329c66088310dd237ec7f3409f80ce06e401d867f0d1219cc342809f0002076c08b833d19ce05c20edc7970fd205c608988ff190a329c64b86d51c71045e0b88086813f1a24b7e4067807619cc33f86850d120f3c02380670aae1544257809f067a5bf44b18f91010d03561548c9080cf06dc01d8165022e019c03d80d482cb022c1e780cd03b23fc208bc3cf05fe01dc01d80d58ce619fc3428689022e021c19e809f8aa6339c06a4087879e011c312828c80cf00ec339867f0d0a1a241e78047013e031400784af00ce0cc404381178fd2028c2a94087801e03e41468087255e0c2408b861311b216fc2b641178aa60cb4000943719c2326c0b285c1102d027e01d8689013e045c00080a3296a05c60458047079e04bc198824b06ea3e2208bc03b0ce619fc3428689022e1f8c3f48552822f011c1e786ad007619cc33f86850d1200e40ed855280730f3c023909b0072018204fc047079e1ab401d86730cfe1a143448123095e019c04f85530fd200e204fc689008e000405194d9158500e61e78047067a184ca01856d09e600e201dc08b079e011c09a8e51022e3ff405580d1018a06e40e9823308021ab42f3803b02e2027c1c680a3041505c601d840101163ff40e98047079e04d406887d702e2093c0099310813f027c105d31d0ade35bc2db909b00c1027e3f187e90fd6154a01dc08b008e0f3c09a80c504663ff40e984010d5a179c04f81b901a202ac08b8e51007614a4302820b0fd61772105c08b1ffa011c1e78135018a394408b80d1013e08cc20081d30d5a179c01d852909ae181497c80130662143c0dc80ab263a082c14681db044e0dd404392af061201841fd85bb0c26205c2a98cbd2afe23bc8368c9b19121884b1e8c468c0b0e3405193b12639179e33185272ab91006119808b2932179c02383cf011604d406881171ca210041c680a30dea0cdc03086050b7a15ca37ac5e70116011c72883cf026a03441c680a3018a045c1468f8903f600e4113852529b201822f3c117008e1f5c29685710c0a0184259c227066e3e22200c07b01163ff40e983cf008e179c3f58ff9080212cca398dfc8bcf022c7fe81b9008e0f3c09a80c501a202ac72885dd0bce408c2a945e7879e011c19e860d051a3e242b881fb0a4a)))) (q (q (q (ReplayFast.packedGroup 6 0x221e171823090df24bc671486d9d8e4a3242dc46d07f90c2ea0c830b107f11b4007481199c23bdc63a4809875a2fca400c07312063d643ffc3ad17d901ceae9890280e301c4039445791fe05e422b40758786416ca44970680e701d4039800e8fdf012c14547c38f8621146628ce12da23b543e787ff18e91f0e44087d10f864c5cb6847c399c21f0c4b78c5f074e1f3e4818ce08f871f0c670897f0f9e21143f789030fff0eb4acb803517e51fbe66296f719c11f3e3e1833d11021f4446c8ce1102617645d4803713862fca3e1cce10f8625e4afd47c38f860cf4b6847c38fa2220467088d711ba185c42287b5adee33123d7d39317e50ad603b82b528ca11b425d479383be1a147fe44f38fce1a0402584f305191e4640e88311ff6338a3c7c30919362acc286478b911a222c007477f9252326c0008c8a8ef330f462a8eb517d11dde3e78b2c8eb30b4c1a040d7878e035a396c34f186915de34280470aed1ca631193c68e4b317c0008c4e8063296458b402f805e00c49b746ff878a110c25c46fd879e379237dc7e31c091be6314952e8d5b045c354c6c11ba51a961e3897712391a7e50a80d12cf6504a329c84d06e71d942de8e4084431b0481341f9989e43bc600416991e606f206bcc8f18a6407c61d401391de004c3b78fa300be45ac30e80d706ee580417180491282242498e40d78ede3e8c02f861d25fe244498e40138ede035c7d180cb00b605a4009947304420ddc1e381f9121a25020fcc76f10aa17520b4c76f01ae034c8b584f50a4a3e8c0b483772c020b8c0248941121215ba0b4c4f50ede016c1e383cb25fe15bc48b90270ba9035e8b5805b06f20df4358864925fe3e8c36284f52886088448b80131c9201e40b495ba80b710e4329896912d625544b380d7002a005c352876f00b61a7c0fc80cb11e60de496492ff122e246402f86491eca14240ae8e49065b01ec23f41f98ca60dcc347895512d20cb40fc405b8d4a1dbc34780d7002e0054329896712aa25ac4b4832d087255ec354804911e61ab46ea83ff00b62134484890b08fe1d9403c8e491ccd1ab6329843901ae02949a1405b8872158402d86ac8deb2a4431c46ad80be1b22354c0d708722eb41168fa28d4b194c4aa84ca8d3f035c00a84391bc602947f092c88d172a4c76941f991e6326c83681bd19723c645f940d78ca60cb421c893b0d1e34e406b8fa305aa2e5206bc1f903fa0b5406b81892685035e06b806106f24b242de89170ec9194e34586530d1f1ac438e468b887225042e082d1002a198c8138061242a0294a21466380b64b2a329c439128217041688d3905b23e8c03081f9031207f4964432d88720f34899837706f21c7406680c5065a0b5403086530b822502329c439079a0de406691330e3a0314196837703fa0b544b589550ca601dc15b88530026018403c89670b1e3d34409465382ce375423f83fe802701d4039807100250cb621c832c8c87011c749437392aa25ac62f432da8ce4c4a168c4391282366c6e9886302fe38441128560821b0f1c6248bdb07962fe401f839906e631345508aa501ca26744ef810d0156190c21c929304060b4462c832d12ce37fa168cc490f7a098c12182d08c873134625862111de1042312cc3118c63b945ee460590623f9a2f3d0a5135d17868698636894b256425245dd924a45322e7c84d2305093612681168b7f188c6d945b7845658922bbc6170fd215c22abc33d0fd23efa007c013001e4a22070c3490c52052407080ad23de26dc5174553869251ba132cf7d0f0d048658288e704c901be36a8ee2804b1f9c6de401b84860e741a380e5118a2edc9b740118d060042009c8ef296900463f28e9a801f240c0078cf71761003e47f87970732004c008800f004a01bc00d8bbf19ea1ea40908dbb1501006e3cb839900260044007802500de0eac54094df0516006c96893528aa34d1434a452992de3f4a28ac681008e3fe41ea8d4300f201dc98e88d3280613ce2f0828e8967503caad94491102127a257c18b0d9d12aea179064887716f41be8e110c8e1b22215c8f304da077c4688f6300f226fa208cc9b17e6317c7728c4688034c7403c906703c31cc40c281e0839f23cc47886830fbe185c4b981cf055e01ec1e392ff296617a42b843fb8156034431c8c8887bb15f443e8802872f25dc341919c82eb4bec0c5817486b74bec0c5876d02eb16f426a962b00c1044e4ba868107a623cc96688f1123a3d6c64d8c75199e1e5c3ec8c110a2e347466240d9977200045e840039b9e36ac4908623251e24bc31b82cf02ea16ac4d6899500aa27445338aed072e000c05f835b01b2044c52e40038006025492743979b56188c31b85ab1242296c27584df107e036405f8095012629743ff8e6a81b336ac31b85ab227603644c441b39242000c0498e6b23c2173c2c14137836604da1b1cc47069e0d8a1bac62908210d8e9188cb918be338c64d8bf3188e2dbc2bb432d92ce10e44a08deb1c2205fc3924309a25600040de428788060ff40d6927a84d311641fe9230837b06f41348c76837b09a47e1415182a256920bbc2430a2a21e43c3413d98be30b49ab8ce282130d64662810919c21eccae24109868e3314671853915ae28ac084805711e20e6c20f8ccf06ce1ccc3ce82030426304447987e719363af417f8237050e) (ReplayFast.packedGroup 6 0x1bbc48c497f879a52324aec8452155255625c84bf060a0d024a8c3cb06f1252e1e392c6928b21346cd818b00c20b841ad919e9287250c38e859b0bca025ca98494390324da404b8b1a923716cc2de85ce92331bc40074917a56e31ea07dc0fb13ed218633c897325351dde6718cb919563f9c78092528e471d943b3936916364b742f28814841717f4105437586ea32aa30dc79f136244c491b41ed83da2c1c65c41ed83da111c222861b00771f7c01d461b83da58cc2198c47212236e44308cab0daa188c63a88f10b66333c2de85172c7a1db439d936919ad07b6b198cab0daa192c319896b1b36335c0f68c751b3623c44a08ccf10ae186a0f6d63319561b54311896b008a30444789397199e33749778adb143637341e981ec8db71e3c61646218f3221e4b2088ae8a9b1d14453854d1822172c3d88f728bcf294c58e93fd26a2179a196c079065901666628ccf18220e7402c424f8fd21dda02cc3470a5e01646a041098212093a2fbc34f14ee41aa2dacebf199916161a382fe87ef20542f288188467205440d85b50b35088e79b8df5026905ce2de8648826b0c943d88260819f1a041e680d10269015e644868104da4dfc65c8cdd11e223cc2ce8c9b191231d44968483019e1a0466785170f4617f44538a731c762b5c2a192b51d0a136c6558cd719fe0564616944900ae214487f950104462b0a067cc8907a6040463a8ccf163a2bd455e84830bfa229c5cd8f9d19ae033c4798c9b24a63bbc3888cab0dba1b6c0dc8173198a1f841818c2d1dce311ca24842f07ee214493141738f461ccc41889391a2e05cc5e240cf991223cc0268ccf18ea2bd47ce8cd7125a1a041e98b1d157a17f445387031936494c777871119561b4c0dc81391e0e033c61695451dce548498f91b1046601dc236872288234a2c62f43e398be0c940e48703195641b4848870b15762b1452d89a123c22c941f185f683cf01fc2c240458fd61044616826f03ce3224479867d2536259c4b5891711e201140238d4300f21cba022c1e7191219f43f588f1082230b494d896b18be259c4798c9b04de32e45f980450c41245e2088b628c4332e464d8cab20da17463148f1883cf117c319871d0c6623cc18487eb082230b4137906d03ce317c4b58ff90f1d10463f583cb00b623cc6238c9b082223c47fc891d199e2fcc33e8683061201fc22a906d2122331439982f8882323cc4b4896708223224478867d199e24f4009441192d223cc31984110a6714cc836441191e6326c310896b00b6311c47884110c6601fc84888f3199e326c31087eb008e1a246948cc5069e1cccad58f8309b637220f3c633090623c403f8cab11e6333c64d87eb185a09bc65c89171ff2259c1a3839b03ce037432b8a9d154a38ec2ee8a3d157a335c1c8870b090e17420f3c689008e1faca9f8fe9002e079c03c85371add245e61686330f1d09be4b486832535025e479871d0d8e025c4aa826f00b641b40de963111e21c743638097127a25544b3826f191232e448b894518e906b620183fd035a11fa48bc3d50fd6011c344872f00f201ec23f931f2ea60ffa397c72f263917465e88b9b073636ac31c8def068e014476c8cc504061f840c745c99e7e1c1c0a585c514f5025e38e86c700b6174448b87e711e606f47f785c9193a307c646834712323fe44788c67195e025c4cf8a9d195a17743298cb08b933fbc13785d1122e23cc3f3891b0e3a1b1c02d8943037a172460d93a517c1172638e86c700b6172438e86c700b642bc0de83e111fa0d1c7718e3517c62e7c5ae878f25361a344a58beb124a4e5c5f3873513ee36dc50d913b014e249439a89f71dd227ac6db8a1d09da289c31c958923c2478c0a583671b1a279a4a5c8471106250446a86130879250e6268c151dc62f6a48dcfef0e3a1b1c02d85d1122e23cc0de87e71ff223c44778cab185a31d464d8ccf068e3a044cf8a9d198a17743298cd6922f245c2e8871d0d8e016c478891b11e606f47fc88f31286252c4778c74926b36ac49389351da5252e4778945999e161466e4943993a307c6578cb3191a319c1a38517133e1e8c9d48cad128632c248dc8f31235250e3f090ba9237245c2e8826f0e3a1b1c02d81bd1232246c5eb88ef0f1d24d640e8f3900a124ae51a8a9d2b9e4952493cac91b562ada48dc91b18364e94626491f9e7a250248dcee31e32305248ccc1f191a3b345f2447588ee11d4007491791e21c742e8826f1896245c6418c7f11e6318463c8c7b18ee06f49298f131d01245e63d8ff911e62f7c63b81bd1e31174647785d0921f17f47b045d18e3a459a137c71d0d8e10cc7fd896b0b82523c2378cab0e3a1b1c4b58ffb0b8210cca47846f19721c74363896b1ff61704219948f08de459c13781010e3a1b1c02d896b1ff61704219948f08de30b4479878e84df1c74363896b1ff61704219948f08de2fcc137871d0d8e25ac4788ffb0b8210cca47846f07a21b240c284bf067a333c7fc88f320da326c4878aa11ab231d44cf85d11d0a3372487d2b718e9243660b96b31835242e359807e8c130ffc304817f00c1234e6678c5f18223e5462348d19c762a4c0de86e92c75233e5fe8c7d18fe1ccc3cf8754919b37ec94648c98566100a462d36b01a2522427f86489187473c7f348bd88e611c4007488d8ece1d94116850500c1)) (q (ReplayFast.packedGroup 6 0x36c236802f0f9a1f9c1b9802b11e641b497b858c82d30f1c22181811281036e236816901ee11b401787e50fce01343e6879706e6259c73982a10d0223cc06d8b370c5200ac64f8c6518023074650864d073a3472150ce7301ee11b401787e50f9a1f9c3cb837312ce0a8447980db989a323c6318bff192230d47ca80db28e2306a150c8eb11ce18a46328c0117c622d465041f9993618a465541d1880e20320cdccbd0b022972015c8f30055036e51c8d59133a28d45648733048646fc10994e90a7e4582015c46d005e1f943e687e706e600ac07b93cf01b631a46318c3118ca31ac258862912521ccc53b40db805603dc236802f0f9a1f9c1b980db1876323c64f8cbb2e7e28ec50d92b70d7632b206dc02b01ee00bc3e687e701b630d460d8c4d17fe0b1c64840db805603dc9e7802f0f9a11b43f3837301b6308c61e8ca118aa257cb328629125210245138a3f14b227ac1f68cbd0522211c84f40db86e600bc3f3846d005603dc0cd85170e6646fc6008bf717ea18a449480da83372b546f7819b0c5230740fc8c3683372b6c50d8e80805700bc3e6846d0fca1f9c3cb8373037a00ac63b8c7d18c22ff463f963b0486145c2298aa08057259c150802f0fca0f8423681bd067e04043e687e70f2e0dcc453892d00562dc459a8c69182e318c5fd8baf189231ac1a3839d0486066c39984ed03a228b45138a2f1aa626746ac89eb1b6e14bc18f93630ff2562442041d189da084c868910706d624d405a8a050c3500ae01787e50f9a1f9c3cb837309122d0c5c18bbd184207446028c8f18a632ecba1839d0a2e2a745508aa51c7236ac6f78a751ab228f405e802b21a22b9c8014489854200bc3f292f707c211b40de87cd0fce1e5c49684eb29b62a3c54a8a991c6e354c53a8a310ace2f042448e81121a066c5ff4489805e38b4275846d0f9a1f9c3cb896718463154603834721ea4344581881d0912167c4db42a188da06f401787cd0fca1f9c3cb83730b22232c1508c33186a30c44cf8c3c854306f426882a118ca24a42ad44d198f224a426842a1837a232c4678733133e0a8462648cf89d64f3c6118ca118aa301c4af966512522c0c2048a271dd64df451f8cbd103a0fb44419142919730ec6478c6919765cfc5db8e808b230dcc01787e70f9a11b40de858d985a33146238c5f1822333c84885528ab731a460b8c3117f631242a98c6a89a331f46198bfd18fe30642a98c4a88db00bc3e6838d8d6201fa19fc02f0fce1f94477859081ef259ca2e40d7953a0d12054c07900ee229204bc0a900e100be477838d10be3e8c69b8373108e39a4479802f012e06f41b988f1158500be1b9838d108e217c7348d3711e641b47d181bd09a2232c6f58189030a05fc97d885d103a259c478802f06f24bfc1e38913067e01ec98e80d6805f32f483681bd12a2163448e846d073216042ad8a5d13d227dcb0986f7292a281451a8a9d1aa636dc01791ff0eaa03dca60963a8b1b326c65e906d037a30b46558cd7124a297454e858d18fa5d0c17d89148b1b27a46a9858d2d7e233a2c6c9f71b6e27a46a98e891dd213ac2c6852f2ec516365ea868917f511b6980858d1baa11b24a8d3cf0b1a37541ff846d8806127423682b7123a005407f8ab70d1225424bfc473097525466168c11198a333cb74850c91a730f46188e4d18651896623834918591606a3f8c3f1252328a27dc4fb191113461c68deb0312217c7d18d3706e6211c73492fb10ba207447788f111e641b40de84d10b02198c4bf837912a2035c00c80491226142c79d458192ce134446e838d10be3e8c69b88f306e6211c73488ef11e237ac0c2817f25f6217440e88d30b0223cc47888ef0dee18944528dd52815234e0de837314fd13461c6885f1f4634dc47981bd06e6211c73488ef20da23c46f58189030a05fc97d885d103a259c26888d30c32035c3128a7f812e2b0a312c8f311e223bc37b810d097e0cb4980940a821b23bc5b140d780b625fc1bc8c8901ae04346678e4d0c49234e1c6885f1f4634dc4798373108e39a447788f11bd606240bf92fb103a183402285810cc625fc1bc80190092244c29b856e8b0323cc0de88ef20da23c42ad83ff08b20164616455b997a56049e788ed147a1b6c96688d289a323bc97d85811cca156c00c891d0cc62d8a1c6c8f311e223bc4b3894106e60e3402f8a7f0d7e1ad436185b9037a2ad4268805b1b3a2b0e6238045198a32246679091069e5d5a55ac96711e623bc83688f1080e0dcc55a833d101b30446628c89199e20343cf8733259a1fc255bcfeb0d192ad60c58d9d012e11321c6c8ef12ce25040c58061162a0b7446f8ed712ce23bcab0838d0d9219f4723438d91e21ac41c6437390ae1f644b383729567077c4bc84be8e2f1f6c38b44ad91b212b446a46098b824bec3044445ad5a0d0221dcfa1088a4fba12ece8f04ba10ea548c43b0ed92a0636a8f1894f70f24a364a4d91ea332a0d5c1ab1281247e225891e929725ac221894b204d280611092fb094d25164b4864e9237246c4a249fb8daa3d224f8c0cd228900ee3ef89850076112c4bf49dda0da569a4dfc969094e1aa42258dd28303110c6f588c703020de24dbd0a71281265e25089590d510c36192858680130b444268d9b0012062c18646a98d5225024c6c0c900e1261643191269233) (ReplayFast.packedGroup 6 0xc140268459067e23bc06488512362213c0ec83d3097e136429a84b9030e4794aa2453592ee551226cc3d328ca24244aa44bf867e0f64426830704da1b1a182c0c9067e11643ef830511de12fc3419544897f1f7c22c833f11de0324182954512ee391a182d1b1109e51947ec83ff21aa055c18243d98b3a23bc06491b10d7a551442291b1067e1af424188ef01920c1c426881d19c60f84105d40f19ba30b46088c75041632e219fc84d060e23bca0780c92362211440e83d90bf209a466e8c2d19c6317c6888b1f1eaa1af419f4269a81e337425f826887b32114477884d01920c1c40e859d19ba0f6425fcce3281e2e6c5ab8bd1199e30b46088c5f09f632243d283471c3a118c94f8461278e02d443c90f687b3211442680c911de3374183940f04d3338c6168c1118be2c0c1ec40c991de03220a8cb67125d032606484bf0352213c18e804926120c1c42891b1109a207447981510d7a06f426c845904d20ffc158889d02a6003caed87630ebe3bec341860b0ae51366a078ce3199e317c6088bf3193603941218b6f072a4684497447f8f4a3dca0a8c84f097e4c248d8902f097e0324427831d261218ac47988450352012418391b1065a2ac446882b1101e11fc0d8815100e21364aed930b01a6244c48881bd263a3bea26cc84d060e1d8c3af84d90a6a165c36348d1909e12fc984922b236118ae15982251fb2559c0d6430b837a41b46e68c9a819312fc0d4884f063a4c244268307281e21448d88845103a18ac1e390392e064e7c1bc8763057202ac064889d12ee01c420183ff101e0c2c47984d920da14944688b1d10dd12fe42691b1108a06a497d818912fa0de215cc4bf057212e2183d1b1060e242c4788307800233841838001108a337447f89030f2e1eec1cc95f4860f24d41834951988e32245f98c11185a0ed405d9284860f0c1c000871d19c124d64289448922f240c6654915954e26341bc490dad5e240a467cedf1855232e33f94088b2713dc790442b8b8212e425b818505be0182182c4f700e10ae6182949c834b23a428b8623153a2b5432c838b0f09056628b86290e7617748d7413791e60f4c0ef8f63026e10aa07fccdb12420ae2067c0d1079a01342c980cf11e62cdc28291332ebe0dea067c0cf079a1a0478381a502b2532407f42b985723292463c3470e660e743cf90e290830f4ca2480d1087e0de2406c243073a1e7c88e47f9885a385cb28949d097d0bbe51182ee8b7f0e8c2df436fa4720dba3e6c6990d2a05bc2628d22863f0ebc8688a29063d1dfea2d87018d8a409a225c44b06f115e61a3821313d615e2326c3470426448a30dc46f097116fe20f83471e1916464908a8f1526296458e86950d324a3c2d0814b084244fa2bece0906cd156e7848e7c8aa729845338a0f1372262402a8d7d0db218c482644d181a24912046c7e707a23d6c4ba833d0cfa13cc03d808c89630f2c06895911dfe0dea236c71d11e212243478453000223cc5b58cbd0c661a4c0e884b10a7224bc58e8b1f15362b5c7aa855519ba333c662846d1f6d12c6000868f193632e45b582c799ae0b1c66e44898d4e1c72236d3b50c4235e2229c68f0002338a1b9c4bf096e069c969433f98be32e460890a918e90c3e66e8721198a020ca7742c798ea4e6466741d183a20004347955a85432a7c387411da086047466a41d191de0742131cfa310c64bd20e8ccd7124a32aa0cdc9690d59064e187825482e333746718c751ede33120b4c3af1a26107c0b88b1c81b7322465580db17e504764928ca881ef225c44c800e81b70d1c2df403f8afa5182017c517212e3a02015c169005600bc3f383730fca013401f88f3166e1f3407b80db08da23bc2c6402b82d20474015846d005e1f943f3837318fa318463c8bfd18961ccc7ea8517237e5d7456d8c3314364bdc48b4169823a00ac06d846d005e1f943e687e706e623cc7398c7d18c231e45fe8c770e66145c8df8ad515b6286c95b8c7b25ee46e44b693cf0335047601787cd2ed500fe015802f0f9a259c01f811d28e231fa08ec03f12ce51c401f805b005600bc3f287e706e631f46308bfd17be30cc399834f116a3f5201fc02b005e1f943e687e70f2e04740b480f718c22ff463f8bdf18325afc9f983b5007e0d1c6f488f31fc905a601787cd2ed64f3c08e802b01b611b401787e50fce1e5c399816918c231e45fe8bdf183230ccb5f93f3076a00fc494870082d300bc3f288f3023a1ccc9e780db08da1f9c0b48c0117f62ffc5ea8bf70a2e039449480fa82d300bc3f288f3023a1ccc9e780db08da090c0b48c6518c630c460b8bdd01ca24a41ce8a77072505a6479811d0e664f3c0b48bd7116a306a0b4c02f0f9a1f94479811d0e664f3c06d846d0fce1e5c109839d02d22f8c5ec89290aa639cc4cc4169848600fc45a8263186a1dfc50688ec823b00bc3f287cd0fce0dcc6108c0518d232ec5f388f30036323a015c0db005e1f943f383730c6623bc0b48193023a00ac4b381df07a610ea08ec16911de00bc3e6802b0c6611b43f3837312ce047447983d320da0a840e88940823b0dcc01787e70fca036c0b488ef023905a6017802b12ce05a2150c85d118e36e404484be805723bc015418188b617da015c02f0fca31d4015818108da00bc3e688f312da41b464d899f199d06061b98cc48057))) (q (q (ReplayFast.packedGroup 6 0x23cc64d81ed198a207c3d88af998ea23c49ea8cce8f9b335c66e8aed0f2e2be4662881f11e6326c3e687d50fd6333c9ea8c748f9b335c662873519ba207c0e88c110c9a1f346164af983da44a257bc6a518591ec639a83970d06304435287b10c9a30b2577ccd719ba20840e8892e8cbb143c32e45ada3223abc54e42a1993607e483682a089bb187c64d41a189ba16b2071c0e303412bb64788e2f2ed623bcac54ae999ca2402573c9690499252620a894895971d1447e90550f361f0c667437b86f608b46ec83788e4b1b543924ac58dbe1b844de4ac38a2e4162548cfa308923e8c116837d1f4608b43628dd30c8e1db2131c2631f461ac449d822d152105a66718c5f198a33740b48c10956f503c6718cc5199e020cb114ab590f6442253fc6292649246e41893408013002448d400b9846328463f800b17d128be1218180904f25cc33c891c80cf24b4599892d00ce209a268c3c909a1019e53f892d166624b4033882791de3caa033c827214628bc41388ff0f36513c496890300e6019caf24aa392f20cf430b93f4904f28bc4134a9f801e2a063078a2894ff33dcb444a238de2288a517c92d11ea2cca2aec6290aba1952514c96315451b4603a8aa903121b42452c8d717662292413ccbb104e331a4f9cf2b11de2cca3c5c9790f164ab44f94a2388e652b24f9c78b001e0cd446b49b78b72186246cc78b11b12666a2788fe8dd336ac374497f9232254a4bec8f12ed5259e0eb897e92bf539caca891892ab21e44548d3d23691bf60ef89790df9254620f928e926b15f41018a548927118c0df8492922718a454041fb83f608ba471c7550086234e7828ad091a335044748ef0914323cc346489d8fbe3812446c68126fd1c0636a8f17256d030e0618700900f231c51a4393889e0e4a3e6c9691c551df636a8af70c091bfe474877d072517e69088d108baf185c43a4331a836175c3e688f5187a256447b8c35000230dc31485f918822c1c61d879908e230fc40f87350b2e22345ec81df0dfe22746098331100d22762cb81df0dfe12f460983cf100f19345fb47cd8bae246447a87cd11de310c4038c3f187a17e46208873160e30ec40f8001186e18a44468bd9113a1a1433d8c3127aa30ca44ecb0718764fe430586bb11a5223661d8c3d0f323d0a2fcc02b0bf2310a3e6c95911ea246445e88ef12a6310c2fc88a08baf23bc6218c2f0bae1f3462088f51a8a30f23e6cc4312da304ca8b87cc90eb1fa47c847cd92b223d461e8dc3272e30ea2ebcc3111de310c2eb896d2cbd175e6178c13076623d46188ded1879165e35f85d70b03165c2c046bf988a553c0008b668baf311ca0d8c4712b200048dc85d71f421afc43a8c3b1b361f3416b82e1112e20641ad859a90eb311c4ac91b90ec631046178a5718260e6c680480791ee30d22ebc84d1876554c62185d7108e564a3e6c00116ce31143b18a570f9a213461d8c4111de53fc62147cd844246147d0476391061b047d096ef0441175e1d391b9185d0bc62eb82f1137118067b9920b28f106ce2788fff0c01019631189210d321a540d9814b00ca160a3afc33d0c2e1fa446f862d908e215c42f8e688c57215c87d82291f4118866bb844114f517e64b693cf1826000461b8e73160e30cc61d85f917b218aca3f86208c5746e461f462183be188c1d0873520921d3c9338bf7015630c41e794d28bf3000461b8e731866188c5838c3b12da304c1d093cf017646e4b0185810e9d000e6d580032519165e00095808b230d3405a836a8ab746c4446453b9e3647346ef45358cce502228ac807101621dc43a91ac8a1b14ec31b402f8e6600ba042c0850b210916b03824489b3007c3e644bfa59a145211ac3a5046912ce1a38b0888af23a45c444458e6618821eec01f0c590f663d188e2829b1ccc0a643b191fa115a185c73b07b90646259954e82cf1e64a7c415b8f32056a065c893102501c6065807082af055c038415d82ba01c2062c0c500e1058e0b18070814b0294038408f811e01c200bc01702cd005600a8166823721340888cdf108a4252088c307236205ac4268845103a032410583d311e604444778ce3281e1f840c8826d185a09f4101876b09b6322462f811b1a2109f6a0781cb98be0d1c1cd855a832306441cb8c2d1912326c5f98c5f068e0ec20c8c1bd199e326c6168c7517e6143428b8a8f1c6e3a62088c19111de503c836898119ba338c4978b1d164238ec560830b19723bbc08841918e8a120c477940f19c624bc64d8c8920da32e45908ac1163a38ec54981bd1db6195432b827d07b20c6486990e1032213c40e589f314cd09f6a0781bd19c624bc644906d163a0f645498ead04f90f4e479820b0c661f84428884d108a0f4c34083d511de504c48e898100ae338a1e9d1b10d7a213418388ef19c641b440e8cab1fce2c7471d8c9b03f23732182c7e10b2d082e10588ef109a0c1c064881d281e338c6678c2d18220d1c1ce892f23423502105c33f090623bc42683070192211440e830507a6065c10543d996422b043858cb88417082c67143d3888a0f4c18283d908b20cfc47780c92362213440e897703ba12fc428884f108a51947ec84bb21aa0d0492e83012b66206a222c3d307b2116419f88ef019221448d8884f109a211440e84bf28ca11147e38e62897f254467143d3908a) (ReplayFast.packedGroup 6 0x289c6f78d53133a347c51f8a510e6e0eec1308bf30d0e23cc9188c9b1d6608ec11f848d01ba03ac0dc81311312264c0c389ed142e1134b9082bf02da0a7400640c9914e1d1400888f3193631d460887bd019223c466785171cad03264968489281d0046478801112d203240cd940e819300444b98cdd021a33144b48ce310624ca44788ccf021a00444b9896912ee05a46168c110e0614e46628ce319ba20c43cf87331e6e3b243a98203019224c42038b948193304466e8c5f064a338c4188ccf0f3e2f445ab8b9b163e2c8c7aa89a10baa22e42a6887b0b4e17fc5438a89137226bc0dd842307461252008c8f1199e30440868cc50e6600443f28cdd021e032461682431402338c418812b078e23cc64d826d2aa6553c1a7827d00fe13ec17f89eb163a24dc563840726be3cda13ec69f17e6137451a8a5d0d4e07e2136c3c7207210b43fc93792a06100c42d81df2e9e1a9c974412b80221f9466e810d198a0324616810f1402338c4188c1111e2333c1218c5f2cde0e8c0a6822310e2080c488967126160ddc0c38d3305661ae4671810f19ba333c6088cc50f3e1ccc03f940f02562fcc9998e57018a136c2878660825732241d1832519c620c43cf873317a22e6ca0784fb10de4ccc9e38b1d164613b42728353153626849058b0e819300443f2810f021a23c46678359019205a41c68ae7058e04aa0b4cc1118be0ebc66e8cc519c605a4418841f11ca2c2a064c0110fca043c8dc8cdd021a33144788ccf1822338c5c6827c802323c4667868301921a9413680111859043634187df021a2d6457b80c8821b1f7c4788ccf182225dc4b98c5f19ba043c19287a504161d9444e876709b601fc644820309f60e8c1218261140a36ac31b401197e60124608876f021a0f840e7827d0fca25cc430801116b232242878e55198909f66718359021e548410587df16b238143b3897700fe080c13e41cf80562b9c087410d8ede0d64aa9810d19c600ac4b4838d021e2d6484891b9039e04aa086c76f125a0f5c086966e87af554c608835907ae2d646628b8d19ba1f9443093d887af25dc0cb430f902a20642f2859a858f0434477810f185a0abc0e787df0a06082c3b242af91de4244a07859712d21dfa0e7c8ef0d7605a2095c4fb0b19032634188ef123a032409584a716c504ae478812b03371a9c03f412b8d0623cc47880c90256182c308891d021a23bc087966f16c64c2497f930311464c6c40992dd0add03260cd92fb009204ac30586110d06043447883d711e603242b7853709ae073c752820b0d52381a0e7c01925f623bc331888700c20df416c930f0d76219459382872cdd032647892fb0c2223bc15781cf0d960324110850b179e3da2157d2fb003213dc27a8663110e4c3c1be41cf91e2073c35d89bf1cc9073e3058611039e1674105807f0c761b3a0e7c8651ed254142cd8b26833723bc34181cf123904ae341891d11de066c398812b11e223cc20081cf942a2d8a0cdc683123a066c97f88ef0d06391a0cdc68320ce1a0c47888f3263904364b986830fca24740cd8a150219066e30b89730fca1a0c02488f111e61002048c8ef012202cc4b981cf16c60aba048d2cd11de317c5e88b57173600ac65c819b185a23c447981a9199e167464d8c110e2e322403f83a3063a503c8369553246202449c6419b91de00ac1cd841f033628644ae8503040615f4137c71d281d066e20f839b0fbe074466b819b253215f458e8203152627d439d876b199e136c47c92288337107c1cd893482cb0d1c4f5410f99ba335c0cd8b1d1536043c616816507e631d40228c11238233143ef826f061d059647981650612043c6168cd703362c740e896850e7625f20b2c8f319360b1c0878c2d19c6335c66e819b163a28ac54d867907e631d40b28c5f083e0d1c76c82030d4e295417f8735198905961cb89771822059494d43f391e6326c0cd8b1d15ae335c66e8e8509950b1e163810f185a066c58b8cd703a20fcc479859d198a11b41a3873503f227aa1f9cc8919ae33746718821021e30b40e888f312fa326c39d83f28bab337476e8c5e821f066c58f8555163a2b5c54d8b571736335c66e8aed03a223c44798ccf19361cec74292ef18ea3044022845519c62dac662846d1ada0a0479b879919560bfc2bf82c303de0d4c08744eb80ea114e02f94128337066c5778ce28337114c0cd86bb19110b1e66b8cdd19c6208465c88f1058d114e0cd830f19c632e46448cdd08a61674662846d0c0a32aa229ccd711e2337441082c7858e44a2187ccd719ba2bb434788f1199e1cec1878c11008a23cc63a8c9b03f241b43d18f5e861f333c34788f303f20964275419b99ae18cc0cd84530baa23c427d8cdd199e13ac0228c750f460c3a275ccd719ba07442758c108bab33747918ce288a7335c66e8f2308a513ae37295e700b6554a187c8f313b9066e3198aef08a6338c27d87b10f9a0c3c0cd87c70fc21752187c7b10c66335c66e81d1198a13ac61687d3068e0c3a3e9ccdd0f6213ac0e887d30fd630e2275ccd700b613ac63a87d30fd63ac2275cdf309d639da3e6c63309f61ec46558cd719ba2bb40e88af918ea23cc64d87cd033623c44df8ccf0c4a1cec3d186f895f323c41378045185a016c2ea47cd9936335c6628cdd103e2bb457c47b199ae337457681d10f9a)) (q (ReplayFast.packedGroup 6 0x4cc671802b19ba333c399879f042605941a382430c6a1934501826115aa22ac778413380fe32ac6448ccf0f3e084c5e88b57173624b4137811f18be044c66e8133259a0e6406d411382261812099cb9b16ae2f44667879f191232e403f892d04de047c62f84fb19561ccc10992cd24da2fcc33883b51b6602ec1028f7f193641b41a68e39151e2a5454c8a9309da13947d3851f1b1238dc6a9899d13be4b1486f411f84260ebc20f8e7d0bf215f458e883d069a0d2c515836f2409033e3be8caa802723c447980cf18be30441d18ccf0486331439980570012004c08f81f90266016caa99091030104ce0fc906d19560f343448c5f074633143998cb919c6503c517955302c2322470580859912326c5ab8a9d15760b6c88793cb23521c2c06e80eb010a06e41fd813282c30344899864909fe4c2208fc3cd00fe51240688e332265004e64d80cf18be30441d18ccf0486331402b800919722f445ab8b9b00922fcc0e480e5030e01fc0098ce306c6047c66e81910bde184c306930902c211641ca8f25147505861fe83ff28920a8c0b0800e83231f9403f867d1e764c742b884ff00f60cb42f493091e9e06b44429448823f03941d182430f3e0c94418811f044605345788a4f042221ec300401380ae19f40678ccf001200ac02d8c930025061e5f98c9b18be0dd465c40cf91e6033a089cdc51639033e6678c110486002402b8cc5199e1ccc06792cd021e252c6718cdd02263624608879f0f0a4d8c43d8cb90e66338c9668cdd106206ec0c88e3719362f445ab81870702113a0ddcb852d1609ba0c8cc9b279227ac644884103f1061e64d848319722f445ab8b9b1a3e194428f8e370e66047c05380eb1366353c525835113d60e3c4918468822720c46678ac7162e4ed47f384db195655cc03f40cf99360f1c6628ccf0e6630443cf8057001232e45e88b5717e60ea40728243019e19f49368cdd021e252c6718113023e2b1c79b820306ee1abca44411f9b12347c71b815b0725044e64d8cab20da2cac30240cf993603941e38ccf19120c2403f90b720da4e145c08dab14ba0be4b9c842d2aa5015e4788c1118ea015c5f988f3023d015e4798c751822061c0678c2d073a015c0158ce303761edc109811318be4d545168d590b7e23840c88ccf04863af20ddc009030e033c6168c11073a23cc02b802b19c60d1c63a8cc50fb2223462f841f0376074466b81db068e0e7465c8c9b17a22d5c5cd881d10ce34440b586b3163a2c8483681f9145628dc71d9685158246ac86892790e8643641ed41db99c61d9c101857c8377061c02b8cc50fb2223462f80cf185a3044479802b19c6326c63a88f1108a2574667820316361eac121851703764d5202bc009030e033c6168c11073a1a044798cb918ea326c5e88b5719ba043c3de85fd00ae317c19288f1199e090c28b812b198a0cfc0ed876d00da136c836865b0a85076e6088c5f064a1ef41018b1b04c22054503887115ea104202bc1870c66033c66e810f28ee338c004954507c2076c478890900ae48620edc10f0012061c0678c2d18220e7447994772a8a0f846718cb918ea33742fe87bd068e1a0464d929b11e2333c90c820b0486145c0f384db0eba150c0ed8caa83cf19243b680ab04062c6c1b581bb902a2b64516418791e604040048187033732e463a8cdd11e205b20c3c8f318ea00240b48cb882e332e40b8816991e205a20b8c3091912326c63a8cb919ba17f40c38ce304de05c40b687c7081a2aec2998eee82db05b4644418783da1a3c66290c9195505b60f38cce82d300ac67188a71912326c5e88b571736333c03f8cab256e000c54e413781a20dea095c243073a084c4638b48821b32e47098cdc80233b9c61640099822004463a816911e2333c3d58009019e2fcc479810c8013004463a8c11001233740b488f1199e1eac0158ce3009a30b443087d9198a084c4798c9b0a2e04dc5f9812b1732317c56a8def26a905a64788169001233744b98011199e05b461688f3030e33143ec929a830f31d460887ab19121ccc3f8416d91e6002466e8973191201fc27d801118ea304466787ab1936043428b8bf3142a1f640418efd173105a60088c75182219b43438bf3026f23c408fcccf0f560432064c76d09fa01c2006c8f1041500260088c75001a331406488f1199e23cc64d8517114e043c105800919c630443de804d17a22d5c5cd8243021a2fcc0678c2d068e1a9ca0781f9023e1cf439f812b18be59bc15e845908c6118409b81770f0e342c438898b10262054831808f0556135469f4137a4fa2b52095c679026d043664d810d11ce23ac45a40c991e60c240088c7501922fcc60887bd0996043664d80e50a2e090c74c90b7154a23a451e84dc8193229c087800d198a0024008804d0d0e23cc47881371912338c03f8cab281e31d464d8ccf0a2e0c2460887bd17a22d5c5cd8c5f01920f34086812b146a36ac6e783fb294e24ca095c8e90746090c22b8d4108c611844de8ac510f20992086d1bf1c162b52064cc1118be0e8c4538c8919c601fca078ccf0612326c5e88b57173630b41348e1d1cfa20dc41c80bd163a26c451b84572d0900264b48e2300110036453810f0fee004463a8c110f7a01343818b5717360324671896915ce46e41108a012aa6317c2038c2d064a084c1d78b2f145a) (ReplayFast.packedGroup 6 0x12da083ccb919ba17f43d18549020e004415041718a2e03941cf8d1f1c6e4dbc74c91f115864dc4baa412b825624b43f08c8904de0d1c4798c9b0d1a04040b88c5f083e39f41cd8b1d0afa2a4c6ba417182e231d2095c67d0ce21a240954265862613ca12fcab325f62eca117c8f5170d07ce4488919111e07cc007422397262d44686422192c2254c45e8a8104370ceca09420b94461e2a102c7152b2907ce3b6876712c2075c2de8001118222fc4b387310c8212ba0f6c7dd262d079e2f192dd0ed9076e3f3845f1239074625d834124ba01ec03b86a08323373c773416381b22f2a09ecf5b0fce0f4419e86810cfa3d42084c7d1262d03664778bd0816f1d240f9405989921a548c885a3099e17342788a690a4500f60148011800201b46628009007a337438e86b128921a9c6718cb910620044258868107aa23c46168ccf0e661e6405b8a9b14e62b5c9da8f3709b6080c32480ab0552317c19b88f31936016475e8c75046e17f428b8284816f00040368cc5007a3374004871d002223c46678799096230b434086b119c620c43539449057e1a4c06c8abd15ea2c7490e8c5f066e44a462f8ccf1972337400482591736192c02c8c750bfa04f202cc7eb008e021c03d872e8023000401e8cdd00da331438e86b119c620c43538cb928920afc357800908da09645ab8b9b0d2603645f988f1199e1ccc3cc805909060f4419b88f31936039405b8c750fd61b446168347073e042455e8af5163a24e40088191080e0aacb2e813d080611642fd86a30dce26bc5a78a39144221c41768327116104f638388af11721b7443d82f12995042654d8a371fc63cda05bc5fd07b2145c43d8879247a1b744dc8a1f064e3b0457a8af31c76373c91d8e9880b3331466e8ccf0f322fcc65c8ce318be44a40e483a510620afc00482591736039412f8c47162630b490e82a90a9612cc58e8b1f016e17d42fd8463153628dc7aa9140807b1c7447886b300b20004a2486a7027e000401580090cfa3d6c62f8cb90672338c3f388f3193612fc5f980e5074a097c0e48c47162630b42598459245e45b432484f502c6086cb4a828f046e00f4753936e80b300040368cc5199e1ccc004944906721abc0158ce30fce31d4479879d193604fc0e88c2d03b61a04446810918be2c741cd8f770022335c24f82ab10e20a1c710805915aa02ac6f7813c83b7326c5f9804b073e0394146823727063af20e8c7e70962012c84d413f88be0022051d3230c6d01b603680010146076c004406d83a200040f381ed027e01fc0879449060e08a403641ed8002002401441d18002079c0e887cf0002002403f94490d6611f20f3c8f1000233840e8890283b71f8405141d18002074418381db19c2043c43388f11215076e00081db2b2d074600081db185a079c036822928921c740e88ce083cf002460883b719c1076e1cc800103ce07b4116822b1a6e0024051970903b64becaee41ed88520dfa0f3c00103ce33840d4800883cf062447e81e7045a01842e085bd01461d920f3c39908520dda0edd70926124beca44943300d9074600083592b2d06ee2fa86d70e0d00a666e802902c10646213893882eb4c3411740718cce53243248b3b009201c403085270de505866628cdd19c223fc48187970f760e6460894392b2d04be0518e0481231b644e4405b8a4217342e9869480b319240ba850880af26544d889e7131e131493440118022311a01dc8f10221004e5e1807b25b900360c7884d26d21d9496e850109ee01ec5e1830e801330440048cb900ae004c3ef805919ba043c2ce8c89001a1d9c048865312d604bc01d805b2a522fccaa988f307c504be02c805700261f7c087800d0ece1d9427b8501001216744a1871d0e45024600980570fbe0164087800d0ece1d9427b85010b3a024458d871d061d024602b801300b21f7c00687650a021d9c2ce822d0e3a0244478831d267659ba048c00900ae004c2ce8c890fbe00343b284f70a021d9c1168061044a2634671826f09b613ec31b8a93163a24cc2039503026500360098059001a043a02cc057002616740098059185a23c403f84fb195600ac671826f0012322402b812f18be1f7c65c81610d120f344798091193641b41a7840d01090586004805700260164616812f11e201fc099c8f3030d04be4788cb9259a23cc2ce8bf31936322403f871701ca32aca4492a92a062a7405586e880b3015c004805918be04cc96688f30cfa04ae5f98c9b191214cc77140598056338c0098057083e16741378e7d163a04bc5f9834704ae0242009c057002630b447880590cfa058462f812b00561f94671841f198a333c3998c110f3e084c9aa8757145a136c4ce8d59101a2e6401e850f0add04ae0b08c5f00ae016433e8cc511e2333c608879f002630b466e83250255058602b80590cfa004c6168133021e0584a3b8ce282c3015c0098c2d00b219f40998cdd11e2333c6088cc5042620c479b8d53163e3c6c90c41338fca25d494d405991e201fc0048cb9191233146678c11002630b402b813319c600ac66e839d02c24244aa2805918be304419288e5198a1e7c616821317a22d5c5cd956d0486359c2768261063e28145058ac9158225542974059805633744788013185a331449f879108b201620b0cc11198a004c61688f1191201fc27d800900ae))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf6004809e807701b4662800919c200ec01e4029801200a201dcacb11fd0096183812e802324cc4978423107626d2004c0090022009434183970fd6011462f8ce30076107c03f871d0106095c1378cab021e4a3c58b88f10396059466782030e663314088876680ff00240128045002201fc353940e80ff0094004810d060a33144788ccf0e6623cc64d804519c633744188011072e317c01d83471a222c7435382fe80770024012804519c600441cb8c5f0fd61a0c61683cb11e223cc48e81a9199e326c4b98cc50e66337441887990076504cb6b8227188e553c9c9810717e6347c75a403b8022002401287eb0d0630b41e5891d12e6043c3fb88f1199e06a46628cdd0f32011467188310e6623cc64d8b5717362f44644871d04ae09bc65581071b1227ac999892f02b60d4c1a884ed09ca2c7c4c78f5514fa2b14222858311850096004803b027a00ec008807f12e6043c4bb802500121f84042826f19c623c40e5811121ad01fe01d802500121f8412b8c8918ea0044046864f0cda2fcc64d88f10352333c03f8c2d0a2e32ac05d8e991a5e4a32042c0090fc200444b4802b0ca6043a041c0db002100ee0128083198a322463a8011001223cc4788c9b0612333c03f879d0e6632ac01d87e712123374087806919c62b9c5008c470c4a4244a76952f11524802034c83127a500ee6628c7511e2333c3ce802500fe23cc1848c9b027e32240088009007602cc4a28ab719b900ee3998c750f3a145c5f9804b01ca3a6485b8d85153900960088009004a043466e810f00760abc042896919c623cc47889091936333c08a8cc5019e20c40348c2c822b1d943b3850504521af40304085804a0044086810f055e00ec66e867918ea002447988f1027e326c0fc8ccf123a145c3d187e1198a1ccc0678c2d02ca0d1c58b952f13ee21c450d88151d322fcc35d941319c60b5c1698084819f23c46678cc50e66043466e8c750f4623cc64d8517004a07e4008810f055e00ec00484a719c620c4067834f188e2c4ca09410d802219e406dc00912e6076a046c13f123900ee0128011055e23c463a802519ba00ec3a2872111e6326c0fc808d185a036c6674107958e2c5c3aa89310406101ca9140db80761ccc28b8745103a004400480cf069e311c0e78b131ed1033e4f589f7158e286c3aa8e9904061eba046c03b199e1ccc28b881d002200240348165068e2c5c4fb8a1b1d321aeca0992fb17e6338c16f80859a265b3c62f40698e6600444b4897719c6317c6888585163900ee66280690076043a034c0090fc2004409f8826804b1a9c008c8f1004a01a40878cdd1972002466788f31936004466287e107a60c143b28c7509b61e8c7a98a75157e01b4083401191e6333c0128069021e337400482590e661e64042804528ee31d40088c9b0a2e337465c85fd18be2e6c5e88cab03f241b408692b71eba07040e48aa110f621e408a408580d2337466787990e6623cc64d80250c662d5c5cd8ce31062004465581f9281e1ddc836811311864f1c99984c517a607c40aa8a60804b23cc4788ccf001202341ea8cb9004a1c746558c8900d2043c66e8b9b17a2326c8368085123a05b463a8047008a338c4c0826f006a30b40678cc50e661e64302811326662c748f1868a819f04442068765153a140495a85df1fd902364788bf311e6002438e906d197201a40878cdd02da31d40228ce3019e331408882830db502160348cdd197200243f087eb0faa331463a9389199d01a601280091eb601a438e813300d20094004871d09f632ac015845f19123d6c62f8ce3114e32e45ab8b9b17a2040406d8c2d11e641b404680031412021206dc069004a0024015826f1eb6317c6718e7d11e602365908ac1163a2a4c0808025001201a438e8cab1972326c91493cb09b617bc321816918e901a600480251eb6317c65c801100d22fcc1ba912880d30044034802b281e32ac00480251eb6317c67187e711e223cc1ea8c9b20da192425f85bd18ea1b34a75818b0aba0de461640698056503c00480251eb6317c67180ab00d2034470e8c2c80d300240128f5b0265009647880db0cfa1a04025800902560f44034833d004a023418884f280d304ac06d86331cb619f463a86810096002466e810f28ee338c0348c2d1a52331441880110eed043665c8cab20da4adc789810c825732e406d868117e6317c0e48ccf0cfa31d43198e5b0e02004465540db81b619c4344812b11e201fc0c3412b8012036c022826f0d122fcc3388309191204ac6628171185a3a1c54788f10612333c399816482e300241e8804504de2fcc1848c9b191232e44788ccf00fe1ccc655906d068a0be454e8c471b5629742169738819f326c644807f019d04ae00480db008a338c0958455185904f60d48c2c81b7228463a8cb9020219d40b4819a80d3333c5f98cb916ae2f4431986690cfa396c63a81711572293c51389d700d2036c62f81c926aa338c015810d0d6241b2034cbf3073e32e41ac800904b22e6c5e88203027a317c0e4912d1d2e3a741b283f9092a11842318069144a243c194413d801204f466e8011020f32e49298caa81b7036c319867d1cb6041c63a40db97e60e7c03f80da820f192c6678bf3073e00241e8834719722d5c5e885390a2e1a340b88a2714de0dac1b38407020e25d419e808d04ca) (ReplayFast.packedGroup 6 0x13ee5638a8f22760dba0e8c95b204e06240bf8dcb03b6295c0c28d9b198246e48408c85128221542e08b5111ea0de447b8f8d1552332c1cc81d1089e1ccc22c832c89ef30345f78f8d00da31c227ac5b3209d112e0c4844a89431284813442991d623946c48e37085113ceac7850500e9138e34c84dd94b62a7226cc297052a00fa26bc05514cd12be257858289970a345758842899309bc14044c788ba00fa0cdc7e30d8a374c0cd44c392263e3225fc0d11f4624f4259c3c9299d105e1738fa287cb105c1f244b181a25642257ca5f055112b60688e1888db141423644a782da337a24dd3690ed912263ed915288fb256c4a086c31b7103a607482ae88db21643b440739d7e01ca234ccd30742309222fc87b1a59050e5368a6b02ce083402a814305a5115e0ed89ea88ab20bc4168282889f32d464b8ce10daa00046534273a0e209cc606444d844a47d2044c96f0112370221ec95b08de0432214d7470cb105ceb4580d102e63602016c0550059107e3bc8c9085b70b6c4f344119a8209f2206c41d1e3910063618fa31b72218c4a043fb9b12347c46843f9855e0a0a036c7ab00d905a6150828280db145c12180e507523a6485b8aa511d22922019c03302d100460368010844701b411143f380da4baa1f2c06d2119015e019806d00ad0f8e019806d1589000e019806d0005047e0368033023d0f76019806d15690f6e019806d0aa50f6603680330a2900fe0368033007d0f5e019806d09b109ae036826a87ab00cc036892687a701b42f343d180da24aa1e6c06d0066452a091c03300da048a1e5c03300da0f721e3c03300da48da11ac06d04690eee03694ae876b00cc03683da80a301b40198050875f01b42f5439780da49521c9c033138909160368244871b00cc83f41af806606ba1bdc03300da130a1bac06d0066478a1b7c06d00665c72013c06d004d0d9e036803307c90d8e019806d0e190d36036803329c90cfe019806d21310ce6019806d29090cb6036803327190ca601990e6863f00cc0369172863b00cc0368d20861f01b401990de833f00cc0cf43078066115a182c06d00664822180c06d1a9d0bfe019806d09c50bc60198992800f00cc00342db80662642169c03313150b1e0368033217d0af6019806d219d0ace019898e855f00cc4c442a9806601b468542a3806601b44de42a180da00cc4dc429d80da2652146c06d136901560368054850f01b44d8428580da26ba141c06d135909f6019898684df00cc0368e7484db01b46af426980da355a132cc510e4a313212bc5171c7108be3d58e2084532a6c8b042278d0a131a0fccccb1886316cab88c0c83e310e491581aa83b70d3c621416382c61afa0e7c7a91991072e4b18001078a10b46e5846f035240fc0e98017002a06c60628378835b0c043ac41a9885a186a0c7c0192839049e48183ab006a049c0c78c0711fe23d482a418f9d7e3012093c035031e0f141bb8379044a08b4062933b0e2e302c47f8cf50f2e301c737808b024e164a0c7c035031e10b45fb834f035252242808745006a11041ac88ff035a219c60587a1180e23d4a4b41ad91fe1e5c7d841a9806a110c607842d17ee248ca4484070352302447f8c050f2e1eb4a278c0b1102184c42484ac83533014751873511fe2c74a2789f511f240420c7c67f118900ce0198b9a830f1c5c2ed933a806700cc117417195761c1a019c033172623fc0b8818716ca00cc5c987970f421e9c3d4879b171e2dc45b08b8304560f0c6d1948910b23f720b8c03302e22db41d38b92830f00cc5c983a102e300cc8a7408d84064d52019d13d173623bc0c78b7d0c5245fc0b88b930f362e0c3d08b8f031e2df45cd87a916c206a45cb8033030e21145c588590c522a742ee808d068e2d92046cb9304563a7c9824033924200cc4b0896316fe2db495a86d50aba2a744818b651b9e0e640468932830f06a45cb81710f362e0c3d48b610f4e2dc43d08b8f1736063c5be8187035a38145ba41ad9242192c2b38a9d1b56373c76d84db0ed208ac5b28e7d1d1206445b68b5d16d24c5c19e846f0222223c13d92ae835305c43cd8b830f4e2dc43d08b8f1736255c9cb419ba2a608a47d1417191fe05c20c7c0011735061e75d8171972605b6477800882d30d4453841658cde4fe20b1cb67125232a20a9c47707fa0ffc0a9815710a6351c409415d8f2e1d94673415785660aac0ae81530b1e01820aac077035900ae423896f128200ac6708db9108e220c09fc5b3102504f63f49316805b2a0c2c1401d80da007401689ba80db01b40b141339b722502097c7e90c2e3e442ab8aa3067a223c00792fb12cd044619e811082571f8c67941178fba0c0a08ac047079e077c3c9931f0362504c19b827a82230f3ca01410f8cce041a086c4330c122502083c7e32811036e0ab806081b3256408b40cf8b6610f2042c3cf23b901b6481806d074e2eaa036c0cf00da2e8c0428bc71eb22ef4115839911fe1e5c9834085810a033e1d08ba6816739bcab0408580da2e8c1d68085173d027e4b184430112126a046c4071b45021601a8baf011a522447f87b3010a2ef41158a7a811b01b45d18035175e017447f808580da2e8c3cb87b3177a219c9094083a72601fe113941280db03648658bca801b063ca948985109a1d949b4800d1f4656ca022cdb90a51)) (q (ReplayFast.packedGroup 6 0x204a0a0c97912a6586c4bf40db85620aac0ab800f0b16050406d43bd88d620fa1afc9790c1e185400794892bee11c419a964c830f0cf41e184b68117061c04542f38d7233aa12dc7cb0605061e0b68ca704b630040c38eb9193d061e0c3825b82da096c65382f3193e0e9c1d6835f189e2f8c632822b02da329c47f8ef70f2e188465242f384b605b465382f30f6631941afc16d194e0e9c1d68c4f006a2f8a15ac03504eb19fc264425b82da329c1d08c1c84a31d541af893084670cf4559418782da329c60083c117c6022c1de83b7189e307447f87970f761efc652818718c908962ed8d9c83f703ac180419788c60aa20b0c3c90fc612a2045c16d04b501d664f8001198900963e48e050a06207429a94090cfa19fc03a8f4502c22134012819708b223d4a07808a832f1f24702807502c246c497d8845109e21342818f45281219fc33e94c30a6a1dac40e88f512f60094a07817f030a022c0fd9301246105863e494090cfa1d140cb88f502c107ee25c82750975065e03a85031e8a1f24a04867f0cfa1dac1018e0510ae219c97d88f5032e05fc1ff8ce319c2466429041978f92381442b88f52ab601d42818f45281219fc33e8535103a1164045c4a3125e2c7451b86e680eb1f24a04867f0cfa530c281876b1c0a022c4338075044a07f447a819725f648aa0cbc1972aad01d63e4808b219a502433f867d0a06435447a807519c1022e045850322ee3e8a045c7c9281219fc024808b0cfa530c29a850322ee1dac70281fb044a14b447a855b109e25ec06992fb030a05fc1bc809704a208cc0d683df056a03f2128c251292612ec1ef408ba986140c3e48e0501161bac2ec8ab08a5b1f242819177287638120fdc7c9281219fc024850322ee1dac70281fb21aa2c6c00c943b04671f24a04867d2986140c70280250a961e5429682328a972254558878d0ad914864818c2922b6310a268d0571205128e66f89c317e101d64818fa900ea415a0a8c8e71b9e296c2a8815085bb24944fa82c6849f51c4a2d8c431f3e1b142688fa305ba0b5c17088f51996128c669873b0a42093a263c92913ee27d450e82c7209a131c34a4521ad525982127cc5b08b651c48dd88f5199630a41a48001194e24a42908871049e31c4ab0879709131be47c6424f891246ec0008ca7125230a462d8cc10a9630341278237030218a47c5454babc25cda290c8d711b618643ed85650fd233042908c0c8947220ca1442d18c523e32067cecf019e490a0f8c3c91f763fc433980dd2552325a0d5c00105a210e476781ab291607c470883c926f10fce64286230bb90b3e497893326a20b3c2d583f289330924230838e88e74a04143427982da332a005c96111de332c23884730016003c0ef84a3111e183c5f488dd075a1e5c4778278801711bc61e834f08e211cc007860f111e00046508929123211644b088ef19961cc41d5800b28261af433d866523be219c8148be9192232f41d68a7e875711c4239800f09324bec514400b88e211cc007888f0c1e25842a58ccd08de30f44778ccb00020eac6038dc1067a5b3c61183a100150eae000847108e6003c30789611232223c2a5873108de23bc66585670b820eac61e8ccd0d9e15740c48c2306f2127478888dc8acf23bc66583ab08e211cc007860f12c2223c78888d48abb0d6400586851dc231aa2abc34723e5075e30b86772b2a2464a0987310676075c54f45538af61a522a6c3cf1f71152eac18fa084ab0cf4b674253902a4f8446d419384a609540c9831120c514de055934c899f464489d84cf09990e761ce85368a932c747d38f792e5114de1a3817d0e6649941098a5d13d223b44f58ee90a3e281454e8ad51aa628c454784ed014e1644ac4830e899b46446f084cd2795024e3118b1d162e2c845498a59158218e434c8ef52352024c05f4533812605bc0a5452f95c227ac401880506aa15fc2bd829507f1149e2768eda8a4717fc02a8a8c8a430d1c4038d408a2b0e8c56d8add143628344d08b111d22078a26ac4d50ec9142e4108921163a24ba284c0b5017a0fe222ac2a108a913fe07d8ad5070e37da13dc47304f513ee8768e7319ba43b4a3b881089a31b146f544c9808e0f244f884d086cf001c5334331924a21cc7ab828121f222c41ed8bd285e705b486241e98c7e25fa0f1c9a9054503e603d807701f1074647a88f712b6250440e81d103c607a423781db1886334c66c8ccb10e61cec0008ca7124a2d442278c970c5227a44fa8555155613220f4c46f03b6332c45e847119a6336439d8001194e249458386bb123233046738c852402188c63893a713d2182c28785551eae15d4afc41e399a6336466588730e7600046538925103a256c5a881e31f422c1c35d88f7057e07a46608ce7190a06f464b843d03be0cc45f783670dc2268a0f1c95b0856334c66c8ccb10e61cec0008ca7196a078c61483c507862fbc60687a51de22b6c50d83451f19078e4ad842b0002329c66989250b8233640f18cc11ba61b14642862319961cec1a3925f09fd078e6698cd9199621cc39d881d0e8a1e6479e886905be07a427d81e3079e3034179852e89f7585c882895283a3256c4a0881d2102366c8138cc102d605fc0e88c2911ea339c27d846f07fd13ee66587330002329c6428623188624a422b84fa89ff0bec60683cf17dd) (ReplayFast.packedGroup 6 0x5abc6e140db834605b4441801312c223dc005814f012e07a447a813112fe00ec000808b192e310c660862908b61ccc06d85d703f1068e44180130016025c47a813112c225fc1d384131a920ccc3cb8fbd1ee9053e4b08762826305b40a78c54812f025c00588f5026231520a7ccf7199504c60b6809711ea332c1d3816d122e025e0b684590016258447b80130002022c3b7809708ea1d8c01d80db0c2e04c40ed8c9718b6310c66086290e6629740fc8a351d6a053c5f741319106004c4b0800b08b2025c23a876301b6185c09887970f36235446e8cc31876314c40e8317074e12aa098c00b012e11d4098800b11ee0fac00989610016116404b84750ec6036c47b8001011618a430b803b0ede0d3c6a48c530e66297451a85d50d0a058cb578d4117f1058e3f48b54829f1fa402386852639036e47b87f701b504c66a48c2e81ff1ccc31489050a2e04c206dc16d0002022c07f810100761c0c0a780db16a2076c64b8c7118b6310c66f8cc10c521e7420787330bee172452e89eb13ea092412380ed01d629445638a4309d20fb41f7814502c627b414181cd058212320b1ca0f055e476c39b414f80760004045814f1eea0e9c6178c53189231341a787330a2e18a4098414f82da0004045803b03b6325c6388cc10c52145c3ce87330263297427f40ff81fe04760b694810346316a07fc131007605b407f811d1e663302098c16d0c52325c7ba955e823b05b407f8905198103fe0b687331136076c64b932517dd03f60b68c9703ca310a04bc883001625843779741093e4bdc307807911ee004ca0980ff031206140bf818b0e62232404b88130bda207407e8e4f0a4a162a07ec16d0316062434880fd2b225cb207ec1051eea3c9a04bc16d0c1e1bbc4b0800b2e824bdc441849f282603fc0bf818b080623240c488f7061200ec03d807900261654407809711b6235412980fd0f2e1fa413b93911e4e31c46428cc118520d1cb4d40ff9106000427a86ce80172584098800b28ea075a005c0ff129e23d400581312baa04742378459002646e401d88f70612053ca27952c829f05b40ed8c97181a33045f783a92eed04c60b6811d01fe23d400588bd0c1e220c4b0801311ee1bdc3f988d511ba080440e9029093a4b1ca098273120a04160b68c9718e20414642411d82da03fc45e860f12c2253c47b812f067a2a04814884b03ba1cc41d5941304aa1a42082d3d3198103fe4b0888312fe053c9ef833509764bec10240db9eea2412009c8830002211407f881301b6258400981ed020a053c4bf85e30de2565496e835f1689041644180db12c2004c0b1884510260f049d5894f044256ca009c0db12c2220c422881301fe0004a6e860f25ba004c845800f08ee4eaa009c16d01b62584441884501fe53743078813000218542cd88f7078223d40f4895312fe1b4c38f871b0de20a94009858f05d21e5c3ee8309009a5ac464b8c711996321412b84f7015604c206dc11d02c603fc1588883108a204c06d8477001e17644a394dc81b7047407f8883108a4dd440980db020a461c3b687dd05760ffc2d99308820b04740b180ff110621149ba881301b604142d8950f2ad5058e07f8883108a4dd440980db000211bc4b181ed1b96053c15d81e680272114009411d9106211440980ff000204743ed80138ece004c8c3411d9106211440980ff27ce42cc3cb88ff020b05b45a88883108a204c2ba874500021fdc45381630fb6462464288f703aa0474082803b19be046c4b18aab143a316c5498b21059e536a0eac883108a204c0b187db000216bc2ec84d50b35058e441884510264f9c08e88f702da31c42ba80010116325c227862911ea332c74084dd0235047607f88451106255c01594dc823705b4000808b192e18a4227803b0d2903fe4229426807700ec08e80012ab500ee0b6803b281e046c04589211126333466f888301fe1e840b6951482af055c40a411b82da00ec045892103aa05b401d808b1242337c0b1940f023620542da881301b6372c467411b8076022c490940f0236179c2f545f992ca25fa2f5c16d0076022c490865e8bcf00eca0788f50076022c4908cc302da00ec045892119be33343cd902902c6503caf88c0f028255ba0f4c96103d105064b1846f08620cf40a097008b6b00ec045892102c6503c9ba85b5023723d408d45b58076022c4908cc302da00ec045892119be503c47a85b48077000401d45e59122003a2efc16d16a2310c6698149028a0fe22eac16d1136316a2e9cc5f00120e9c2e6c9030011098e21c82628b930d3c53b8ec4895f05f4399858d14ba27dc1968ee901da0e1c56a8a1d09da056c69584af0d29167628b86291f051366000808a83fb201426c8802836b07f40da4593898a168c2e4458f902634242c78b3b00c1163631491c50cad162e07e80968b0b0d240a389f5280112561bd839b092a01f420d81688adf554c6214009801233821fcc57f0af60fe22b3c2031d1d159643b8d2c8abb0a1499a45518cfe458a0d5c9570355152e86984ee8a6b0ff41558fa2819f220c42380ce8a5b1bfc32c408d811a1d9a294c95b109a366c6dc85b30a02126a0dec8f7037910064ad84008a4317ec8d14231885a0df41bc83c30461022622180888993110c29444a98be621e445744a38c2e1f6c46e43c18c2e1f6c46a415781b6))) (q (q (ReplayFast.packedGroup 6 0x11447e54001800206f20d9c5a703650fae311855287cf1e8c2544173878a05ca1e6c01f0a11055642d8154844f089c2b443a5874a124a010c02107990f1e4b8843a806f1f5c01b41778f4a05da011c023078d0eee01083ba871b008c1c643dfa87e13621cdc39b26ad04be4b1812e877f25944b343b3a5f610aa1d6c9710ebd0c2e492830a8757341406a40b7859a02da1c9c851224d08a6009822886bf2ab40494357a012033a1a1d5e5005d0cce5808fca863f565c00442c9a0e20502039c0730591093e1d68be882db05b412742ef82da0fca174c16d08d10b3e0b691ba84e705b413942bb82da13e2152c16d089d07460b681d084af05b422b425382da13da0edc16d03b5088e0b6822282bb05b40ae423d82da45e2114c16d0f8508860b684c081e305b4078404f82da013a0bcc16d02f108160b69736840305b488541f982da52fa094c16d025107c60b690fc83cb05b4af441d582da58da0e6c16d146505460b68b52829f05b41ef414182da3032098c16d1969047e0b68c5a81ff05b44c140db82da334a06ac16d19b1033e0b68c70812f05b464b409382da30a2047c16d17dd01960b688fa807305b43fa403182da1fb2017c16d198100b60b68ce680330024009c16d0fee229c000808b1106004c04b80cf0076035406d88f511ee00bc184801900722d4465a8cdf1982332c64b844f190a00b44cf81e703ca136c0188eda80730c24000803b0116229c03280391fb501965a18ebf168d00e61a185f1029e392c1df800315761c2c3838903091624cc58e8b1701262a4c52c89cb29b61a5453c90d3098a43c2016c16d0612000401d808b114e2d4465a8cdf1982332c64b844f190a07940f3899f18e21fa401894db09ca00e455e8abb1c76373c52d8d97237a00b408d403982da2d443838ef50bde2fbc0018047153a15b428792b480632a3c6d58a931c6e2aec58e8d970e0e46f42ae401982da0c24000803b01161fdc4cc8b51196a337c6608ccb192e113c00c8c85181a079439981e7133e1e7c08f81cd05060a1c1ab89e114f2273c2b79375011e00c45478dab1b1238dc55d8d9902a100c60b68c85089e32d401c94db017e139477a918d00c900be47b80db019e025c06a8883005e33dc00cc16d102616542ba80190076337c08d8031143a055c23a8b21216100be0b688f5019e025c06a803b00260504017813101fe337c6608c0d0b7e30a2098c16d04b200bc000808b0026025c06780d511ea120c01d88a703aa32d466f8cc1025224cc59189a1026107560178013012e035447a814101ff240c75f83b3184100be000808b0026025c06780d511ea23dc0a080db1106229c01780ff03aa0ad485141d58002022c4418097019e004c06a80db11ee23d40a088a7005e075407f41e984d211841ca41d5877e3afc5f340ff82da00ec65a8cdf192e03fc4898bee81ff05b465a82b5096231c42039007256d00be0b6800101160504319803b133232d466f8cc1192e113c606816d0c521ccc5a8802f011e026c9ba8a9d01fe310a017c62903ca07340f3828313c200bc28e92b5153a38ec6e78a5b157a282434c8f3f029500be1438a650f3e18a418f82b3047a00bc27781d522c24c9c6cb41e78846071c78141e5907652844618abb0b421c1a0eac31f050e1574532870709de08a455e41cda37a266c764409ba0ee18a404d914913ee287434c414182da332c65d8e4b077e308c5f4814121d2301a0a0c16d19960ad488b413182da120c0948933163a28ac6148ccb0e662d448dd83471db227d4106821502620ca40e382ee806305b466f8c43023600c450440db91ea00040458013019e035440e80db11ee33dc0b6803b19be33046658c9703b61ccc09fc629278d036e06d8cf701a9036e0b68013198204fc06d8733149904fe00082d1011504c60b6862f0c62188c4758b51090604a461491bb0b7e4d541c9820d042a072419482ee81b723dc0b680cf19be004c40e809701aa00ec00093c7011632d47f38b1714b2113c34c809d0236325c5908ac1163a38ec54d8cc107c240a40b587f7068a0d1c5f78c29019a29340b68c97196a0d145f7844f1d0231c406d879f181a48b40f840db8b261d4a06ac16d0026033c01d88830002022c06a8c5b19be330447b88f5192e332c314873301b62074814813f026205046148c0d03471e7c326413f82da076c9e340db81b605b400980cf01aa330462d88f519961ccc000808b11ee325c3148097089e220c01d81311852204c1a3857513ee287434a40db82da004c06780d5198223d466587330002022c47b8c970c52220c01d809703b627dc50e916f0235033e44188471d9e033c09f8db8819f036c067888303164ee206dc84712ae220c4a0813f1629035606a80da82f73afca0a40d581aa004c47a813107e905462ae87068263220c24f846f20c6004c6e5823102ae05ec81440d58026025c47a85f101b623d400980d5187a3afc61d40d591ea23dc0098001011604c431480d4826323d404b88f7002600040458fdb0262053e84986d51d7e3242098c8f51106258c009803b0002022c07f88ff15761e5ca278707067a52c207fca5b0d32373c0a8945107ce297206dc0132d02505204bc16d0026220c000808b12c223dc005814f0076025c0f4897f11ea04c406d8c5b185e314c626834f0f3603fc624861710ea) (ReplayFast.packedGroup 6 0x229418882888a7b036c03b830d038e15a4282946503b625e4067881d0012082c13c85610dda246404b889102b214f22b0c5050d76129c10582792912024ca32856f03222a740678561011e23dc04b86291e61082e3e2820a8ac325e44af94130c1e0b840fc81f312a514f60f68140861b0c3403b41c780ee071c186c6bb13e5071e03b847b012b13fc35d84a680ef036c40e8095005e002415382790e76071c27f80d5094e21cc29e8401023e01dc067850301aa09e437d876d02ba0504101830c8a7f29645134077854e002403b80db04f21cec26c892511ee14e4271453d81b60a9c13c81c701aa208c41280950e76002426c892500ee23dc26b44698c46249434a91e10afe11a226bcfcb0c4609e471a8097054a0804774817d155627ac27191e1151e14e431c846989e205bc26b41c78012071c06d809500ee0a9c26c88a704f21cec49284688a33188c17d44fd89b204c404b811b09ba4ada271c2a5019e167404b41c78012136416881c688ab05140a38454838f002404a802f01b601dc153881d11ee136409882790e76249404b89f714364adc0e344c786f20df4115814e82db255c0b68f288927229c06d82a704f21cec00484d9124a01dc04a846991ee115e0988fcb0c4609e404b82a504023ba40be8abd1f064f2c28b851f03650e2e26d8ee8854f23d4004429d8486187a131c4fd0ec9071e7a380ce80ef01dc004415588ae131a045c37906ee5d3c0aa407791ee1364045808f00ee047c0988913012d022e0458fcb00ee047c4728095005e036c40e81db068e0d441a9809304c6129c27f882f105a3d1c00480cf094e04c471a84d911ee025c15281e7050e0fe415982a7023506c60db8140817f0d1c1218093013b389c0a0409b859e05841d1408b801223dc03b811f11d623a44728095005e04c404b82a50116129c1a380930012136404e8a93140e38ec31b86550cae026c2d5831903b60d441c0838b08720e342d28f290a7a14fc0a08d3501a9027626c88eb11ca036c5558abd0d321a548d480910afe076c04e8e3507c2052c01989e481170a9404b8077023e239409880db1c6a2084417882d03ce015414e8287151a27441a388e503ce040471a8353006602fc7698e391b56144428c8abb2ce501de0ed808b012a00bc1a3809323ea10b41e2844d03ea06c402e8469087a01dc0e3815488d30d1c049808b094e13fc0e58008854f13748d5408b91d6239404a802f0262207404781db068e024c21684931522129c27f808b08d20a9c0aa4469903a025401781db068e024c2498a91094e13fc0458e110952207404a802f03b60d1c04984931522129c27f808b085a023c47588e50262017c2de91370ac20a9e09d858b012e0a94271408b811611a4030822d1e1e0a9c06495da89c7138c1a2458b91ee0022249c3470126207424984a71b220022249c92d092615a626c8008898f114403043d7802e00540624155880637540da407780ee06d40aa41c7802e11420e0c94108a236e2084c96f0211025604a800882d3071c0e08168812b1d1429289f312ae02547e58e7303d705b473840958e8a036c4f9852503d602547c641eb83d623dc15241eb9f1a04c426c86230c6624944ab8e35103a23d476782790316267c24e80cf0b7223543f484c702820e7404940958e8a036c292882b10521cd432582a51122223c007858b09b218a406d89251c6a36ac52d8a5d0ad23b4c31b91e10ade02541eb813b03d61c9a2c5c7450a4a2244447800f0262136431480db124a27cc41587350c960a9471a8a9d1576026c2c5874b1db63ba45478a590d2a478409d858f087a1c9c08f81eb23520fe22c7c56f06aa177a2c5c88904f2136432582a5153a406428e86290cae365c56a88710e6a38d41368782898f13643148957105620a439a864b054a04c471a881d298a36444a08fcb023e101c21c856f0ad22aec04881db098d15a64928a5b0ad215fc34a456d8a3a13942d6456994b629748f08355067d154e4b0897e8a9f153c60587bf18dd149606d80d5103e00ba284cbc91a6913fe06d882101a903a631489f913fa0a841f18657063203a223dc6bd08f512de25b956b012513e633b810689ef188c6e78a5b268d13563b2876d0fc62c6a1edc9251df239e456a8ad71592296c5718af50eaa200c6b8830b21f222c42bf8bd303de0f6a25bc4b70126309c67a84d489eb1cec3b944b78126240c27b84f512c6024c1cc919904e60cf402387e91ca63e249ad93f105c212da27bc4f50fb6024c47a8903233209cc27b833d1122021a27bc7db12c60e64139833d03da394c806885727e2040a27ac093182e3cbc26a44ef8c161a149fc410d821a4f3a26ac8f5184513363119233251d0e8e1d383a3028113061a4949a896322c42d488b689571b5426643db85d60f6a008c921002110a6474842881c706fc0714157a6ea055a1f5c92507d512a634986cc893f1a4c367449d8d261b2200ac6930029005e349801689271a4c363448d8d26166a045c6af011511a6359808a88af1adc04544518d6a022a227c6ab011510ee353808a885724b401d8d12882324b401d893287ff24b401d8e7c80af229c016401f803e015a1edc2c107b507f649281fc80a301448fc43f591d2104208ac67f022907ce58381f287e7248446141fb81da07ea071c6e101c5097e4bc825e837b)) (q (ReplayFast.packedGroup 6 0xccc311825512a61164237856f082a24dc58e8b17152628fc1f783ed0292051c148828902ca025c7698637269e27d426f81f7079a0a4c11142898c0e176440d886a84ab225c703422f866e0b94b67407b896e0e84253803b01aa13640988fe716422b0403d80cf010f494c7c6407b896e0e841cf808f068e0b3c26c874504e61f8c465833311ea188c0238fe716422b0458f8f55163a38ec549807b04f2021c9e3831709561b8c04b85ef0a5619cc2b842279ba6111c0e841a1888e15320b5c273059e0cf43ee885710ce2164422816b05d20c7c2e1881d0732136425b8963111e0e840818e5311ba38d4253845908de033c2f7856f1fce14ec1b88b1f05320a5414b85df0292051c154822303420a12112c963067a4c5c5d985e48417472c1b6419b9daa0d5a0b7c8712851044608887e9067a0c44043888b006d04ae3f4833d00f6183446c8086824325bc19e92f110ba37ac6dc854c81b31e943d08140817f0d641db82c88053066c014409d84aa024a014c12b0052027405f8902813b009408784b70146027426c803b01b609e406a80970e7618a41a389f50a1502fe25b80a304aa0e8425b40a38fc6232a04ec4a7199a2fc4ad88cda812b389c30b87db044902364b0895280ef15c42f4931c80371f740a0400f802e0292001c569003601dc40e8003094e036400440038012036c41784ff00ce24940078fcb00ee38d440e896111ee23d404b8279000621c443e887f0ff60f0406780950282389c0f68093011a047a04ac5170e76188c12181590f560d441a990b7085206940768a8f14b60bfc946816f1cd5000e00d84ff00ee23d413c896111ee025c0078fcb00ce188c06d881d012a0d1c0498e270006389c47a827912c211bc68a842d03964984ba782531c623f847d283c0800705041a38093103a02fc39d882100063624a9e822f0f2e033c2ed86171b39000e08f81411f96188c71a881d151e02743cb87db1de2033c56a8121000502760518fca812b23d413c873b11ee025c7e58623124a0bbc4f58ad5151e289c04a811f013a024c71381411b8e1e5c9d0409da6aa02341018d61019d025647a827911ee025c7e5846f044e1bf408b808f1d12024a00dc00f1f9601dc06d8e35103a16042b781db012a006c04e89f3094e002426c820b0c4609e439d82ef13d627dc56a8a27143a0a24113833d022e2a0404981f912921bf404742279f96136431181410486371c3c487970f56143c06786170716089a144c87d10fe1fec22a8e6a84d30f3431c4255873e023a04ec09500ee006c40e8009257e3b3a00dc09500ee006c29240958b02003c06d811f012a0b3c04e852501aa209441180090e8a15bc049840908b63f2c71a84d90c4623d413c873b2ae25bc426085f7144e02f412384731db1027604a82cf012615bc08f800f1f96036c04e89f3094e002426c8623032228d441787450812116c71a92e511ea09e4102873b048e5bc42608a27017a09549aa409d80ee113c2b7811f012a024c20482cf08b6076c2c0800f1f96036c71a881d0c46027415382790e760bbc12b8585098227d42fb8ad5144e02f45218249048e3b641f68203059a1ff413488290e9a0f3414187810a360a82134ce25005d02760078fcb0c4615bc08f80950126102422d81db0b02036c0a0809d038e09e48bd82031db2289c51f85892de1071e39d9570813b05047e586230ade047c2048581005e08f42bc409580ee02544f9896d0a4902562b78581001e3f2c06d881d038e09a487d8095013909a603b84ff094e265c00441c7845605042b78581001e3f2c06d82a7012b047c13c873b2ae2188c2b4400f80ee0c3404a8269001e1f142ed9412801f09a404a800f061a01dc40e81c703b60a2411694128513389c0e68435086e41420e3c0db04d2207403b830d001e025435d84a70076047c0e380cf051215bc2078e2708b609e40a083a3040a1eac1218a351aba2904adf428984f2389c00484d911ee025c314825301a2504c35c903a84d3036c40e8077061a003c04a86bb094e00ec08f81c7019e024c004808d89b20d1c47b88f5012e09e431481590e7627ac0a08a270fba023212ac21913fa0eba04ac09500ed003e1868077001e006e27f8b07094d003e134881d061a003c0e3807700361db4170941280373cb406d82790e7625e4067801b011e0bcc12a876d0eca024c0a0827304061e5c14480970a2e42e46c54289868e080c0ef866b282602ac3a3836b08b2289c68f8d408037006c2c5809680371aec79680cf0036036a134c81d061a003c79681c7019e01dc06d86650cf6025c04786bb0037006c10dc2790a2e129c0368e9902822a7408b9463012507ce39d851701f5006e314843a801f0c340e380cf00ee38d440e85050d76129c00786650cf6025c04780e50036101ca3294890ade076c0498191073e28d454e8d51274647c4004846709b2082c31480e104f24b04134401b8cf6023c332809701ca191428286bb0076033c06d81f321f656b413c80930e76145c1a3801b01f6050431484d9051107ce33d808f0cca025c3b081f3067a050400484d9041618a4036827883e725e45d988df0e5612ec0fc8008801f0c3403b8979103a14f4004821b15020efc0f9800f0ec2224446b41f392f22a041df81f9001e07cc25d89530e3e5652144c97904aa1f7419e81ed0096) (ReplayFast.packedGroup 6 0x4845d981110c565632095c10704e60b3c02b816b01260d1c02d809d12420c7c08ac33d0026258c13d82250fba1fa43e8823d04f2138c54081f90df9041e47b831e819725bcaf78481136e52da02bc16b001223dc02b8399059e09cc04e814502d6002406580f3026213642538333007603540498e350202120c04b82a502064a341b089331e06373c0dc8a9d0305040e5478dab152638dc55d854881e7136402381df0d0a3eec079931f0312127c378861127f103ce34281df01e63eea065c16b0012051404e8273059e19fc08380cb12ca23dc08a40cb82d6002426c8057094e0354049834700b60d0c4188605162e296447b84d9094e00ec09f811b047a1ccc2ba80cb04f103ce0c480f280af0b3c02b8db902d6074418f40f38ce6011c079810280af0b3c02b895b063d015e09586c306661144311805d02d60b3c139809d028a05c406a8093068e38d413c819b041615bc494831f0a5223dc1a18057012e0a94399858d24ca0e14128c51f095d082e1678433204d066e0b582790d860ccc22886230b3e024c1a382cf05d2000c439873b124a27d44f58ae51eae066c21e831e833715fc4928003100a2a3c311856f05320a541344145863e05140b582cf11ea09e421e84d902d615bc494814500b60b3c23e833301aa066c09880cf0c46024c1a38e350f465a6c01781d1080e36e42d985bd09360ba417788730e762b543c189f507060f7c163419b859e02741398171a57e05c20bccf8d11ea09e447b84d9007611bc0cd84b9097a21c4a3286f90b7a1ccc017820b04ee1db20a2c31f02d6129c01d80cf01aa016c04e82cf073205142378255068605e441882510526077c4b288f511ee12f425c8279062e101c0cd88711f690a4e14984d884a305ac25380d504aa0d0c4188179063e00ec067809305d208f41288ad5051d0a4e47b8142851f23d447b82791d0a025a12ac31f028a0b3c26c816b0076033c06a8093068e016c04e8273073204ac13c87a304aa0ba439d88730911095623782550512077c4b284bd097209dca3285bd0ed90a2613c84d9019e03540988f4b1f19095613c84d9019e035447b8097033603dc0e9820b045f3d2c098420b88de259425c95dd28c9066e698846f102615d42fc84fc828b0c7c47a816b094e024c2b7819115aa0c7c26c803b019e035471a805b04f21e8c0cd8003106e20e44108145045e21c440a829104165832117c56f03222b5420a83471fbe082cb068e1507e20bd41c184671422466c154420b8ade291488a41239fbe048c39e82b282473f7c3c187810492048a0a2c7a3028e05140a48285050e0f747ef82b30e7a144c3c0419b82d6035406782790f46129c049856f03222bcc20a831f09b200ec1a38e35013a040478d83e7163a066c29d837104160bdc1758fb4841705240a38a2b082a0aa415189cd03ee1cfc0f784cd0415066e0b580930ade129c78d8b17147e2c7406a819115e6033c13c83e70f462b5420a831f09b200ec1a38e3500b609cc12c82cf09060e0c232846701e20a841518a1f033658340a481f70e7e0b4412b41f78652474c159419b852220544388fb505820c9a095c8f5063d00de01b8079025505c64b896cf066e3e8203dc1110279016e0fb8273059e027402d807b06860e6419e8171033507de03d8273013a016c16781a1094e024c1a3803b103a0c7c26c8013047a0a2209fc13f012d068619e8deb12de06820ecc4e304f105c602387e926b60b8c147409da3320272058c0ed01d6088a02dc05b063d01ae71a82a1044602c4141405b83ee016c06780d500f60d0c40e8273059e136447b809700d6129c0a18965045e23d4a09827900d20cca0a1c4a7019e035409882a50bfa52840b8406b89b207dc47b80970c5201ec02d80cf01260d1c06a82cf12b601ac8768151047a24944f48d591d0a037647a827880d70b3c26c807b00b608840fb80cf01260d1c1a1881d066635fc06d806b03a1016e0fb809300f60d0c40e82cf0a720c7c26c81d905d2219411e80dd0c9623d4016805b1f961b0c6dc81d080b7035413c8873124a0d1c71a86330c460bbc4f589f711da47fc9d48ad5158e287427684e500b603c47ef875514d60e1c0a1862705a5037618f84d903b20ba449281f700f608f44328399059e09cc12a813101260d1c04b82a50c5227d44f58a5d157a2a3c54e922d09b218a402381831f9619fc0e88ffd1b7203742dd865d16f5060e314910f0c7203740c141d983ee0e64167827300f60c7c12a84d901260d1c06a8e3506860a4c876895b10a601ac19988f503b212e4311802d04f211640fc846f11ee170c2b78097054a24a4257429383ee01ec18f84d901260d1c06a83430076129c3028b1709b223dc04b862913d623d4399827885130b449e3425592ca08bc12a91b91ed1095612a886484a32b246e7825084ab25c41178fa083ef0e8403d835f11fd01ee03d816b8742059625b8c2c80f701ec18f41038ce63ff203dc2cf00f6215c113407b859e01ec0fc82730732059419e885912c6040a0b2c2cf00f607e440e839901aa059409888f7094e13647f38b2115822c7471d8a930076024c1cf808f068e1d14139809724a618a406793c7014612ac199416592ca0eca03dc81d04e60b3c2e1816b063e136425b83a1068e0e7c04782270076129c03d86ef12ca13bc067822f2826)))) (q (q (q (ReplayFast.packedGroup 6 0x13b48d4830e81d30d4c1a880e9055e20d44d282550086142201fc00d018a05040a2802f0ba613640128fcb012e188c08f8e3501b608f4492803f0ade076c0c085c913ee27a4774823b047e03ac50e823909da08ca01fc5d309b2003406d8925047a000c0628141028a025c007802f002a04c40128fcb0c46047c1528f19011e38d40b080d5057607c427280e914ba27ac4fb858d15762bcc5638a1d01da46a42b28269007e1a52074c32506a60d4416982af134e010c074820304224a4c12a80ab0de903a64698754818b00340178097001e04c42e984d9004a3f2c311811f054a3c640478e35051209e439981ab0026035401680c50ade076c494845b04a258f2062c3c90ba61364012843901d2054cac88377103a03dc225849d043a03d406241ab801a00bc13c8733001e04c42e984d9004a3f2c311811f1e32023c71a800301b62494074856f03b6095c22d82dd15720cb4245870a81d3003413c83c9005e174c26c80251f96188c21c81612b220ddc01680ab040618e45668d82802b00342e980251f96025c152899f01b9003e00685d309b200947e58623023e38d44ac896d094a265c00a891f103a00bc06d823d001e24942b781db08b629744f589f713d228d45478a1d0a4e03a40a28141057641ac2e4823b047e08e48ff80eb046503a600680251f96174c00a80db12da03544cb802f047a1364492862312b2247c00781db13d62b1c2b78a5d13ea2b9456a8a9d094a207471a835904b20a2413c802d1b2e589c4398fdf276a0a043aa80e9052a085a00ac959002905862e98025035500360bd816104e63aec006416184ee0a242e984d904e2188c0bd899704e6160467b8c57185e09946268c550e760be427a890317b631240b0814484e709cc0bd428991ea174a13bc8f70ba505ee15685d319ee05ea00ac6c10941003e25284d908723e8416c85992626100c23b8015001d09b63118dab04d909ce21c8a8484e30094b1a42698e6a20ac134426d94b618e429991e084d308443aa418b909a366c0c5881510260b5c13842679bc22cf212ad1a922fa0a0a119c4e505660cfc1f191e0844b188cac4422190321234170835a841b320439a8c7c841715fc11142058ade00340db87c9040a05020cbc4b1032d07f615482a1050a09ac27693b483f316ac76d41eb8ac623fc3d682ac83c709b43c341c388c20a820cdc2590071065e29188b68307188c842416d82da23fc3dc908682db158c06a408789be15fc28889c680af28d424b8dc3083d009604386bb00ae065c08f819b02da070c2818183004a09e406a800301b600a438281408387065c35d8057033605b447a82888307213471184d52cb1042e79a9530815b02b406f810a82d338d400180db10e607f2060c929028e0caa02bc1970386021c0cd84b7023e015c35d8131005e1364319805b02d200b406a8f8d04f215bc1a480c308b61ccc20489291c6a18a499282570bee29742e48585149e289c1238ad503f603ac20683691bf203044e683dc82d3255c0f5415b88ba471a084c01315d1015e0cd88f700ad03c60b487108187056c6ad849880af066c04380570d76065c152819b28be025c098802f023e030c29c8087096e136431988f504f200b40788347021218a454e86550a3a365c83b8abb146a1ccc71a85390c660f4424c81fb08b204441068a630a96365429a41098c661aec043819b096e517c0618539032e047c04b88f501e200bc13c802d054a021c25b945f01aa2b240b3811f0d7604c41a3873309b218a471a8109256a3d7471d887b157a0762084c087096e517c3bf87330262047c26c850f0ba2023c33f893b21c61c4c0a08fa30d8a1b0c49e8203008e0aac0c184170ae215ac13f8647248903c601782790e6600b426c862901aa04c471a800301b6042449288730a3e14741a385dd13d227d48ff8ad515e6354c2aa82ed155603c42e38739066107663858707037617ec0b440c38336517c26c86bb0186033c098809701aa3d2c06e405780ae1362061c19b28be030a0e1c8f5033506fe63a8f41198906e649485968187021c02d80c2833700240cbc0870313016c481412b891e12440df812a830718749d78897102d05be36a8c9a81ff1ecc63a40c38442241a043c0870312240a043c087018603fc4ac800881ff060c06a808701862a44017811f01fe065c7d186c5127a12fc0a082bb064a3adc47a820305aa09e4399816f0b0d065e0c18087018603fc26c81970261060ea628008810f1aec00494c501aa000c06d8a91005e047c0c481311f4611240cd810101a2060c0a082bb064a021c29c867f1d6e192410184db0eb62b445648a0d13422bcc1338e911ee6159402185f503c5021e06a8141064a0aec26c80cf1d822bec5608086833704c400484d9032f047c261808e831304740a280d11f46060e22484b282d70e9c0b54171854a0e9c132416b98a63b54624414587465abc08f412b83860dea090c6d9055104462308196821332f471a8131005e036c001827910e60f6a083c79d1afd02760b5890080b7015c26c831e80af09cc167805702d6016c04e83990256129c4b7807b020e4afc119410782d6041c1678273013a016c02b812b094e00ac1748111124a024c1a381d902d60b3c139805b00ae04ac253810911120c7a088c4a712de00ac19e823d0e761f740f682791e5a) (ReplayFast.packedGroup 6 0x125424784610222278c52f814b11ee014c26c81bb0fee1c0c3118e35012e0a949e5919111ea09e4040851d0412160c76c853f0d2d01f62e984d9004a02b47e58623023e008c00684b71b5637bc31b808b1db1018e02b80c5001a016c05680d500c628d455d8af3015a047c2e9800d096e106c03cc0ad023e174c26c80251f96008c3fb800d096e188c1a380770e8a24b447b81bb01221c0c71a8097054a494c9e5825503b2070c2fd900105fa12641c78285099622c411f8adf0f81018e01185d3001a12dc056811f00ae213420d83e10fee13640128fcb0c460d1c02d80c500ee03543818e350e8a24b46d5913b0c6e18e426d836500f2057413c807d019e139c26f8285051a132c14383cd142e1cfc12389c1053e018c1ee8ec315a6048a03ec023109a1d9400685d309b200943f184d50b9e0fdc2d9847525c2127202bc5d3001a12dc26c8025015a3f2c3118347023e016c062807701aa38d406d80570ade102422d91f9148e02d403e8a3514a22aec886815b091e06ec15182a10646275412a86d501de3aca03ec409124a188c6d58a4114b603041f6829505320a5c13786d705fd015e05685d3001a12dc26c80251f96047c02d80c501aa008c1f080db124a188c1a380771c6a1d1402b91f9017602d404c873b0e821d0c13c82b305a627940738a35157602440dd853300fa192c05340e7868e188c71a8dab1bde042431b8ed921a2136c1018daf0281029e3818e35012e0a9470780f515562a7455d8a93095502661a3862301b6015c8fc80b5124a000c71a89e913ea23b4078855514a62af4518809103763b6494382c30412118410583d880af2494311834700ee38d420d80f10e821d0c053864b0212276451a8a51157602440dd805701ce44ec5478a9914b228c42c8810b0bf615ec388869b090e02641c8410b850a0a3408882a913fe0e3c11f8218821324943118dab14b644ec31c82b307f2279493440a78c460d1c03b87031c6a025c152810901223c4c0534109868e188c07a8a35153a2aec1da85fb279503d66d5826d22760b6a078c9250c460d1c03b8e3513ea27dc4768ee905f62aac55e8db7147a02440dd913b0c7203c4325807d13c60a142bd926881e3188c31c87031c6a025c15292530bc211a2062c0ad004600342e984d90262256435686a91f3e0314056811f0ba604c44ac80230d5a15bc22d86a9080e13640dc800d096e0d1c02d80d5004a3f2c31180db051209e439d89e9098216142aa80bd02d103a631189250e763ba447684db1462431c3b440e785a601f2062c84d03163e8444b82d7044102b6006956a80fb274c15480ef0aad01e6011800d0ba62134449810b1d1d015e0e480ad00fa0acc16982a3002a17d4387402380ae05ec098802f004a3f2c08f85d3001a12dc26c82890046229c009849301b6031451a8abb00b6249413c86231c9a1ccc71a8347093227a447680771dd2155451884ed061601e42ae80f0818b05ec2e980230026036c144800d096e136401280c384f20d1c177409b906613b4092818280a3000c94b80da8047174c01284d9001a12dc0bd811f005e015c098828901aa00b413c8fcb0c4638d402d8347018601dc0118abb012206ec1508051050607f4566818280a3059c6d4807880473f2c311834700ee030c3998e35159236ac177805107aa059c89d8637081209ac011831d141e091c14f89c080ef02f420e91f880af174c26c802500ae3f2c311802f023e38d400684b700b60d1c04d87f7002623d403b80d5005a09e42b781b901861ccc4f589f508b610245638a2714860da47c083ed220e02d48ed836f141e09aa04dc5d309b2015c06d8925047a000c00684b7068e016c0128fcb0c4600bc08f8e35051209e417789eb13ee27a451a8a8f144e28742aa8499044a060c185807905060a1418282a102220654073819d071e1a7412383f880f3085420d8ed880af0a2400685d3059e042402b407792b2093202bc5d311ee0a2465e800d0ba612dc1678959004a0c2404d92f7279e160452e8057120a1e5ca27832f008e1a1430b8f9100ee058c2a9807908f1026e1678ae88117136c2b340158dae0482007c14f011500362e988f7001a025c2e984d9004a3f2c311811f1c6a003c09882a51e32023c00a80c50ade076c494845b01d2004c06a88f504f227ec0be80cf036e026c1028141065a28d451d908f0e7e36ac52d8ac10816178419f91e081d3174c26c800d012e003c00a80c50ade24a40ed8131004a3f2c311811f054a3c6404780db051209e439d81c70362138a062c00d0262174c26c80251f96188c04b811f054a3c64047843902c2169406a814502820c94062884d02a6097447a80f7040609e44098157048603642ba8de304c211645028a0314b6347c7768694818b003409885d309b200947e58623012e047c1528f19011e10e42d2814102c2035400180db051200fe3828278802b003404b800f0262174c26c80251f96188c08f82a51e3238d40178015018a05140a0803f0026035415d828904f21ccc121856d01ea03a40ed40f584f2090c3118e35018603d441a81d9157a2a4c50386370ea204d207ac2790186025c2b682430e660c943118f19029a21e428a80f5170203b405882a1040e269447140f5812e09e42b687330c4638d4100832d14ba27ac2c68ee9157a118c5028ac701d6)) (q (ReplayFast.packedGroup 6 0x27dc4f491ff1b6e354c79b837525190066005800d0312129c7e580930032000c11e803d09b20d1c394404f801a21b2022c00d084e02f41ae403b80aa0a0c54682af0c0613842898542806f23d401e402b88620242006c03b001700340158b07006e0114045800a808b00ac4b6800a806f00ac005896d00a5002e01586bb001a00ac8dc803700a600bc00582bb0006036c004858b11ea026c04b4037801a00ac8dc8037005e08f403180db00063f2c0498623124a0024005814111ea068c13c40378016059405f804f008a00dc608404f801641e2022c00b00ee0592015c045005601e40068e73011100ae03a80450056002400684431e520222015c075001a0114221804f00560202027c0751f96011400680db047a01e426c80891b2223dc0278623124a37ac15292f301f901e6004807580160114029800d00ea110c7948d911bd64bcc82b803680eb002c037d0cb18210116005800d00b606240a08093008a00f44ad84011ce6013c0a8802f01aa07442b782132382101c9bd40458312002c0068045007a256c027806f01b600ac47a86530a5200e2037c1891f9600f426c8623008a024c1a3800b0282249403780d524be0372037c4d9124a00340c48093068e23dc42b8f2911ea36e413c85bd0eca1cec3ed84e2809f10f4006404583123f2c04981310016050471a800d005e00f426c862311ea23dc21e8279012e0a942b78929073900de47a84128047025c31486391f95002e006800b160e0034027800b10ae1f74978896f067a027470181328017013c037896d009e003403783ad00b6008c0058037087a39cc47a93cf013200bc00180db019e3f2c0838278806f016c0df8008801700341d6802b001608a406094e08047016c027800d00de011426c807500464bdc6168e7319120c2401b406f801a013c4b7804500f201bc04b8c9b191e306c26c843d1ce6004c1a3858118ee14c428c926717c201ec6314079801a027c03c406f80b602a4056806f11ea0266197890480df013c04c80a7001a02b421e8581096e39cc054805b0c5202cc03788f5197a0282037ccad18fa01bc5f340a1920a370c0508c7e816700344b7807b834201ea056c0450152016c0278099014e18a4006896f198a32e466b8c2d02de0d1c492873513ee286c6e68905034201ec07f40a9809e02640538629008a003400482a501b608f4049843d124a0d1c07e81a10229029e006896f008a39cc26480130452211c6448c2d198a32e4667816f0f1e267c03d8c74806f335c39a83470012013c00685810e9e02ec6e18f4117e6333c63a81a1006d01e6006833d12de110c1e18dc1030e06147eb81a71bd601e4065409980c6013a03cc00d067a25bc3f48e0300f636e41b94063801a25bc04c404f808a003402980d5012e013c3a2800909b22c1c20082270112074431480631b7210cc2cf85b30b7a15bc79a849b125209e400180db0e7621cc02b829509ad013e029802f009e09e4399802d008a025c71a80d5001a01e400180db10e6002426c8629124a0224049805b068e026c9d3952f14ba27a48ff8633087a147c28e8a350aaa15bc1cb9157069a298c5e9409b80a60224049834700b61364492862901aa09e44398733001a3f2c06193a713d223b48ff8ad50a3a354c51884ed1fbe227c1e68369080e0742044c053001a110c0e8407980a600bc02782790e6600b402280971c6a035400680790012136401190ed087a18a41528fcb0ade076c04d89292c7a15b407e825714ba163428f8035158e2a3c56a80ed01d6024c0b38225048901e60298279012e035400680cf09f63f2c0118131054a4e22027c053054d0116006807912de0cf447b804f008a215c3ee865325e2022404e807b11f202a204ec00d12de215c0594089801a25bc3ee865310ae07b431580a6809f0224006404580f20034739800d00f225bc05681a100f6011447c8bb4808b23e402280ad001a01e44b781a100f6000c06d82791f9600bc0068079034225bc067804f0f3a2e745678db71a9a0702022c8f900f200340158045013902b647c88f7001230b46628bf3015a333a054c00d067a1fa44b78e031b7204f445280a9062604b2050c79b01422fa2022c00d067a1fa44b78e030089030600681df079e0f1a056c3b91b850276197809c814f003419e896f0c5a229497883130c2a36e49e140a1868e0bea04cc1c110be0552048c3bd0975022e006844301030744004407991ee014c0044063801a256c9e7846f0219014e03c800d0312049c031805300fb153c47f407989a2018c029818880ef02fc82440638312200400681270761014e0068443271500961a786230292037c05780a0804746e4006401b8c4640aa006c0230e8a174c00684b709b200940568053114e004c06d8925068e006c47a88f704f21cec22b401b8ba6003425b80ad00a60d1c26c801301b624940118f29080e215c4ab80251f96188c08f86ad1f4215bc170917b04f2071c00d80e880af1dc44024053815a03542e984d9004a3f2c311811f1c6a003425b805b068e031402b80530ade102422d91f900fa291c51a8a5115763b14886815b091e06ec15182a10646275412a86d5234d014e02b85d3001a12dc26c8025015a3f2c3118347023e016c062807701aa38d41f0806323f202d403e8a3514a22a7455d8af3012206ec03c80530646) (ReplayFast.packedGroup 6 0x22416784d90346025c314801f005e015458e8b1f145628dc5398ad7014e3d549aa839b093249e439e873f0406015c0678517046a00dc1f382a3016227f4183936f04321dec9a54037819e080c017827901aa022440e883710721db401b806b09b627fc0bb85f3135601042a24057a4f20d1c24c8e350112140c3b5876d0fc620740a080b3060e21e41514055831200f425b8089000a0ffc08f4037840608640cd8766803f1ccc00f842a805721cc41080ff2c4e3f7c14d40218e66246c00fc09f162d001602d8037031209e401e84d90016035404980890342001447b80970c520d1c00f80db252202b456a8141051e033c07984f900ad007e0c48005007a007c23784d904f2068447b80970c522594049800b030a008402b81df00aa02dc1a0802b097600e421894652362577205bc8990c7d00ae342896509b224641a084ef27f200ac2dc815480af3f2c1a38097011e3a240728a8f1a3e38dc296809e80ab0624049834708de259400580d503be0f3c04280f30862033c8d887a302c1008600f803d08de00140c29412803f00f426c818904f223dc04b86290016024c044856f082a007c27f80db0e765bc402b401f831215bc13c81a1000a007c0108fca80473f7c0cc40218312024c1a48089082a00f447b809709b22a5c0478191146a002c06a8e3502ba4a3c8ad81090e7a1cfc58e8b17016a0b4c51f8021028203641218d4108ca119c1ee819c80431cfc0c48e350e7a0abc4fc82d30112024c0c88af30016035412c80f304fa02dc06782c307ce0d346ef401f831200f400280890126064454e8a35082a0d2426c8279034223dc04b86291c6a002ca09801f011e03940708d510aae4dbc233824706023a6200fc85112ca09e40ef801f0282350422c87470ece1db42818038803f259419b827b2d9e03dc8c2400583421d140c48279007a136400580d5012638d40448483026203047e5802107c2068c04b82a51e9600147718102800b0a9404b8fcb0c4602240988e351db6008cac4913b000a52841f98a9d1576168c26784c501ba0d2c1c64005906e20e402a8a6709e2001418c84dd003d008601e84d9031203047e58623011204c4005827901aa024c71a856f03ca0d240c8841522b604248c78b1d162e011457980b50e7a1cec39f8a3f02ca0b4c50980d7028203641078021018a14840a383dc81af062471a82790e7e1cf417889ff05a60224049819115e604c400580d504b202dc13e82c505861b8c6ef85f50699030601e84d90312022400582790126068c04b862901ae13fc06d83470e76030206bc1a10312002c06a803d09b204c413c81490346025c7a580cf0126028c0a080d7011e0d145db818281af062401e800b0262068c06a84d904f2025c7a580cf014619fc2818b3b02ae46c402f85b302ea1db2051c09709b2022405186fb011e2074a5080d68293068401e84d903120224098800b04f203540498e350ade07941a4819122b62c7458b8a9d15e6080c52c81a3012e0a9408d8629256e058c8268575014e033c0a381490e7a1cec39f850302ca0b4c06d849b0ed60f7440e87970fc622c4290814106420a1a0d1c8f7007906860c48279005e002c0c480d5007a024c39984d911ee025c3148347011220c4060419d946e2b5c9b7819983f61e1a0c2c42f204904261a48415021103ce1e784f901e5059e03b8b1714b20262005c05b0b9a23d44818089001604a42e680130006036c25b834709b209e439d8185012e18a404f8057962e018a005c5cd096e015c0c28903012e059c47a84d90c52004c06d834704f2177451a818b011e002c0c180cf025e05020c5c2790026036c26c8195019e05640a087dd0315059e47a84d9011204c404b86290026000c06d83470e8a09e439d85dd02d2029c54e87db15562c741a2811b00c6023c2bd84251196059a0cac1df12c6185c34295d512be4bec3778919117a5b020c5c33d0dfa0f3c12f88bc830b23dc2e64183868e0a720c0c7a90f4e2fea054d121015105f60cc808a80af240c2e68013047a004c0018089012613641a382d101810036006805682f700341364103801a040a0bcc00d0e5105ce00681c682df00340f94169801a138a005c00b0435059e00684d682cb00340fb4163801a383a09fc00d027d050e005814282c3002c0bc40f3801603ca0aec00d0999056e00684f682af002c25441558016127a0a9c00d09e9054600681e681fb003407e411b8016046a0a5c00d0b9104f6006858c826b00346e34133801a14ba096c00b02e504960068256803f003400f4059801a0162091c00d24ad0486006857c822b00341e940fb801a03ea086c00d2c79042e00690a4821300341ae4107801a05f207fc00d050103d60068e1c81e3003477440eb801a06ba074c00d2a5d039e006848481bf0034b4740dd801a4f22065c00d1ead031600683f08187003419c40c1801a4f1a05fc00d26a102f600693328167003494f40ad801a497a054c00d13d1029e00689f481430034476409f801a27aa04ec00d14b9026e0068fa68133003434c4091801a202a045c00d0d29022600584a68103002c62e407b801a0fb203cc00b10c901de006892e80eb00344024063801a24da029c97f06820efc07b402b83ba00aa00cc019031200bc01b8009005a003400584a71f96136431182790e6603544188093068e))) (q (q (ReplayFast.packedGroup 6 0x5d3c0da810e818f003c03780731f96025c31482a5026209e439d856f03b604940a989a3021a03c4053813d020e2c5c55c851f03662aac076805b00c61c241f583e48037003c07980ff0092045c0a089630026036c13c80c703b606240c0846f00360682063c4d900de003c04b86290e764a440b48a350146028614e808e80cf03e4afb4049801e09e4079801301b61cec00184d901fe025c3148067009204140ca812f011e050407282430752031c035c00f0ade076c9d18a3d0141012600780f300ce136407f80970c52258c13c81a9011e03f40a0804900da033c33b81d700d61704a0982e30c8e055a07ec00f01fe025c0798067011e039426c862912c6004c06d8279025e033c0b781db01ea11bc0c34067801e03cc26c813101fe0a9404b8629005e09e400980db0e76019c0a0879f01fa06240c0808f02763b2c26e816281fb003c26c8131012e18a400181db014e02a45558211040e058c2ef811a80cf003c07f82a501e6136404b862904f2004c06d873b00ce076c07e803502d103fe47b80f3801e0022066c555052201d2044c29101fd01ce0078e3480df0224007c00f11ea01ba00dcfd10199003e0078fa900e6003c00d812109a101ce007807281a3114c09c40cd81ea12ec8b8833b036a043c069905080bf017c079813680af03843ee805708da219c0698154818f03d40c0846f2e9e06849bc810e813303d40c0846f2e9e06147ec81ac812b0604ba78108810711ac15881a0808b101c01b404181a2504c02f80f302a9003e04c80450082003c064815f03d5011647f800f008a00b203ec0bf0105011606381af00fa0112041c0831d5100ce28e8032811b025438b8867027203340ce817f2429003e020808d01262432002c00f0009025604a8004837316dc00241b7898e00120c3c187000906c615a8004835f06dc00241ad846200120d5ccf10009057e0af800483530bcc002412d825a00120d3c4ad000906962268004834743cc00241a1a4c200120cece310009066e13a800480e301c40024199835200120c8c1f50009063e48a8004822f045c0024189839600120c1c393000906066e5800482ef156c0024035806a0012005c00b077505d6b9c800482e30fa400240278016009a0b6ccb7000905ae7f0800482cb38440024161a72200120abd5ad00090556aed8004829307340024147a912001209cd309000904de985800482532a9c0024127a4260012090cf9700090466220800481a7034c00240d181a20012066c0cd0009043e1be800482130de40024103886a001207ac42d000903ce116800481c308ac00240d787860012064c3c9000902ee1e28004813f00144b080d1282616647f0953708ea25346ee408d811a23d4020831481330104486408d808257ea040c005078a10b426c8dcb08de49849bc81ad06fe12d406681d307ad019e002833d085a372c23789632c5d006e48180bb0036047202cc0c90009006e48180bb2d5e001405d8059003606dc0b640598036043c4814055800a02a404f8203151e5bac1bf401b9206006c05d96ae8037006c48180bb02d5006e48180bb011a001429c89030176020403784d90026011c03382b51fce2c7458b8a931c76296406b876f11f205c400d80550132038404f820d0a6218dc8a4805881c301bc26c8903017605c4396838120ed035e05d806f09b2240c0408067037a32f467b8179069e30ba05dc9030176415c020c0050176049c03788f5008102ee002890301c202ec06b8117049e33d43ff40e181c223fc00287970605038600280350762001401a806f11ea03d205dc06f11ea240c079810280df240c0378108811b23fc1d587ad080901be046890300de415a03ec7a1294901be002808d00de049c03e408d811a035c070408d92062024002806f006a0462037c903021201bc04680bb01c31ed40028903024e2022046c90307320384b57808d062902061d38080821f0e640464109874e317a077ca8f1b56069404f40e1800a0384077890281c3001448181170206001408b80e08207093c75f95d281eb045c5da40f3800a00d45da40efa0ae049c020c04111fd03860938bb481bb4cec00240d784b60012062c00521e6504a060c005078a19ec09b40bb800a1f1418140b789d6001205ac3350945020e1429364809b001433d80d1078a077c09c8083009902ce6ed8004807b50743b285b10079028e00280d10aa1011e00283c90c2e1fa43428577008e15cc269909b28263992049c0050fba408a046d4d5000901fe041800480d70014a09843f12c6075c171861700d611c448c953a80d70014a09843f12c6075c16f84bb0c2e15cc38c88bb0119016e20c806280af389c002405584ce2ce2022c1cf181501060c08c6b0f7e301a01ed5b3031e141a01bc3770009007e2798004803301fc002400b86b200160c4800911ea002c002803d09b212dc1678189011238d408f812901aa09e41a3801f00323f2c3a2895102ba011458e8b1f164603d4090873d0e7e28dc71d8f55134202d405d8165055e0b4c4f789f913a600dc02087a50eea09f41c7936f1d2e118c08880ef0ab25c82020c73f00aa08641fa8041016501569fe934b008321e40884037906e20e41e6401f831209e400580d5007a007c01687a301b2033c27c810f014604c200fc03d096e06241a3827900160354002811f1c6a) (ReplayFast.packedGroup 6 0x7e009800f10e61cec0568ef103b62b5423781a115c60222006c06f0006003c079801509fe09e406d873b01fe006c016804b005d002e001800f00de004c07984d901fe025c314802d005e09e400a80db10e61cec27f856f03b60494053800d01522c5c5728299052a016c065857b0015006e001800f012e00bc26c8131028601240238035011d0056001800f01e6136413c801f0282011407f80970c520054067803900da060c04780bb0252005c4b280c103be066406e884f0079005e007822f00250056009800f0006025c3a281410486036426c853900363f2c00a8965002e023c01280f508de020c0c28052804b01cc007801301ca0ea431482430ade01ac9d1873f0e7a28d451c8a3b1b5600947aa8a1b1db60b4c9588d97071a0f7411181f90b4e0c6c459401792ca02ec0ef8199002e04640a385010b6646c424d401780060ae401b4015801e004c037807309b20504121801b0a72025c06c848302620a9400a808f075203941a28b2b15422a9471d928f0216267451e809b05964e8c0134015801e004c001874501b2050426c8483020202ec00a80f5030211bc04181a50322017c08480a50682017425a81d3002d0056007806f02623f2c314856f03b6041c00a807702f252840b38b1d0e7e2a7455d9149152617841c68eda802b003c039801300de041c7e58839106e005439f833f02c62aac52d8a1d152638ec55d8b2102465ca200dc00f002601bc03980970c52120c00d80a302620a940478ecb0752039454e8aa51c762caca508a3d157a20e441b93a3038a009c2084015802601bc039883710722074311813502ba029c438887b08322aac40982850aea00540454045801e09e400f8141048603cc26c802f0e6623dc04b862900920134022808f0752039404c806a808b004c001800f00de03cc26c8279003e00bc39988f7012e18a441880d9010202ec0ed812501522c5c101804500c5013600784d90c520504121804f009a094a027c00f09b218a433b86b90d7a04b4030808f07520394035846f03090126009806f001e000c04b802f106213640988047027e023c04081da803f03cc024800f00de007c7e584d901c2035c01b81b9080e02ac46684108097003c07984d9012e18a406b8035016e3f2c02580f50129012e009800f00de09e4399883103b6049402a8b17271d0126001801300de003c13c802f0e6620c401680d701e6136447b80970c5201240678031028601a428b8fcb00fe023c02580e51d3242dc54e823715924cf41454049802601bc00780971062035c26c8035011e011c09880b71f9605e403b81db163a03d45498174808f004c0378605200a0d1201dc003001e01bc27f81210052076c058401b8a060312009c003001e0352002c8f501e5000e07988f5001e09e407984d90026036c001801b01fe025c314803b008e01240478057009e15bc00282530e2e04e2027c06f00e6003c7e58629023e1cec2078063009e2c7458f8b17164602e40578a931c76029c2aa813301c6365c1aa887f05fe088c14a857f0121015e01d87dd01c205946bb4049801e01bc0238fcb007603cc26c80ff012e18a402489610036047c13c801301b61cec0018057028205cc2b7808d019e145c3d591bf02b210a40778adb06a22c5c946934f010e018c21083ca80af024c01d4047801e012401d847b019e03cc26c80ff012e18a400d811f04f2004c06d873b00ce023c08e80e500da052c0a080570add00ee007807301e6136407f80970c52012400d811f04f2004c06d873b000600bc01d8fcb020a0284023808f023a039405a8353013e2c745498a371c7603ac31b8f852562365c1f184e503d102d6007806f016305e47e540a1801e01cc26c8fcb0c52047c13c80db0e76000c0a0879f028a090c04f8b1d153628dc56b80a7173a589c6c7878506a60d4427280b10602118c1ca409f80ee01ba01dc00f00de01cc01780f309b203fc04b862900921c0c00d811f04f2004c06d873b0006229c033808f023a03940a5856f013e033c3ce851702de3a641a9842906a22a745638b1714de2b8c274806306161084211803a813f012407989610036185c33b86b9282604e4819891903c21cc423b95c72435019e007806f01e6136407f80970c52012400d811f04f2004c06d873b0006027c092856f162e4d02024c00f00de006c08f80f30026000c06d84d904f2229c09880490e8a03fc04b82a50c52528454e8abb256e033c03380a31f9601dc1f993cb0ab22c742bf8a9303663b6a033c00f054a04c477a808e809301bc007807301e6136409882790026036c39d8003114e00bc03b8b1d163e2c84549855515820c2c0248fcb0c46491c07f80970a4e4f2c0758a8a809301bc039800f01e6004c00184d904f2036c098801b00ee2c7c2aa830b16422b0458b8a59163a2b5c71d802f023e1cec45380ff012e0a9408d813f12264adc2bd857f06a20d4c04780cf05a6066c1b181410f3e090200dc00f01e6004c26c827912c6012408b8141003603fc04b862900ce02840ed818901ea060423781a104a65d3c0ce816b1f4a02d415b40a1801e09e402481170282006c07980ff012e136431480670026036c177818b146a0282033c00f018211ec047806d019d006e00780490e8a120c07980130006036c26c88a701fe019c00d80c7031203d40c0846f0342)) (q (ReplayFast.packedGroup 6 0x1bc00380e1000600247e580f309b2188c03b8b1d1526003406481610a6e05b2006c06f002601cc00780f30006002c03b8b1d0002033c08f8279011e08d47c640038006004c00782790002033c3d180091f96001c005811f103a00340a0814501e600e4192824309b21d9c3b2820309b609845028dab1d150036009800300de003c039800709fe207413c8001019e1e8c0048fcb01c21db426d95b301e61364409887111ee025c28b8e8b0b5a2a3c36f8d891c6e3f044ed81e28003000c007806f002601cc0048fcb000e1d14005811f04f214e400084ff01b6003439d8141035e023c08e80f309b2188c0bc807706a60d4458e8b1f16462a4c2aa89a10616032c2bf857b05a60e34088863d27fa0f2c0954001801e004c03780730a7200247e5800b023e09e4008814101b2051412180f309b223dc04b800100ee2c7458f8a3715ae3d5423f821f08be172c00a82a3060e05e40198784802b003c005811f08c6157a000c003001e01cc03780130016075407988f7012e002400084d907c2047c0a08325028a09e406c8fcb103a20e441b80150e06005c00d8283003a00641fd8a8f1406293c94692b31d510076007801300123f2c005811f04f221c443c887b102615d41508021074a2684557401b8026003c037800b023e05041928145017e4a7490540178006003c037801300e6050413c80d9001605140ea83e101e623dc00a8703106e20e404b80090002136408f801700320fec58b8a0300f90066009800f00e609e4121800b023e0c942308019146e2b5c778878700461bfa00cc00f00de01cc009800b023e11845558af5163a22dc05f801a802f003c0098073103a002c07988f7012e002400082790282090c0a280d910e221e443d88130aea005c00c8a3715ae030c1ca88e906a207ec3c24019801e01bc039801301e61364005814500123f2c08f82791556045401083dc802f003c039806f002609e443d8879106e20e4005814501b2050408f846302220a8414289a5017e010c58e8a071d5100560078073002601bc41b8839012e00247e584d90016047c13c8131054a244c0a88287050626a44f080431d5228140ad817b031a03da008c06f001e001c0048fcb0fc602cc0d5881d09b603cc26c807704962c72004c003001e01cc009806f000e002c08f82790012036c00681410052069c067808f01e6136407f8019012d00360378003001e004c06d84ff001600fc08f400980de000c0078013000e002c08f8279001200340a081d501b2051419282430022033c01c81770306017406981552826080c098826115fa3b02008c00300de003c005800d03aa001c0c98171023e028c281808f034601c404b806509b2244ca098130801b003c0048007001603840d3808f0022033c00680f311ee025c00a856f01a206dc01b80d302ee114c8d8806104fe5b4c02c401580e6004c007806f04f2002c08f8235163a4d02006c003001e03cc00684d880231f8c28181aa8013003c0378003000e002c40e800903aa004400a804101a200e40a7817704c6063a008c00f000e002c08f8279026203cc26c8f8d1226005c04780a3019d00260078073002601bc41b8839103a001c005811f04f203840d380b3024e1db4047811d019e1e5c26d80f309b223dc04b862901ca145c11a8e99236e294c55088ad115217cc53a8d59074a482c2a3878704920072003c00300e6003c03780130016047c13c802f001200b4418873309b2007c1f080111f9605e405e807706a60d4427284ed163a2c7c58b82f1000e2b5c7aa855505da296450b8a83088a088c010858310e6171c015402180de188c0be8e6a803308d428540118006004c007806f00e600bc418800b023e09e401280db10e605340a080ff0042002426c80970c521ccc016801928260afc0138ac91b9e0274586801113fd009e001800f002601bc00f8103005e20c413c802501b621cc03c8733005a2bcc028831700ee0b9c0668b1e804b000c009800f0c66007c13c802f0e6600b4005811f01fe00940a08145064a090c0138031040603440a4403180de004c41887551bea0982013c003001e01bc00980730012136404b862904f200bc3998831005a005c152811307e6081c09f80bd17a613141a98366804b000c007801300de01cc00484d901fe025c3148279005e1ccc418802d0016047c12c802100fe023c08e80e5004a033c28b823501f642dc5298b1d08520e249fe8011158e27fc5864025801e03fc010801f0012002c33b807f28260aac081903308060ff448c95c708ea251c8a340218026000c037800f0012136404b8629005e20c4005811f0262050c15281b11e32023a00fc003001e01bc0098073001213640178831005a002c08f82790ade076c48d840f08b641040108b1d163e2c5c06f8a9b15ae3d5451f8d83088a01ec0f782bc80370a140cb819f0b8a022a00ac00f000601bc28180c509fd003647b81428017000c0378013001e09e4079801509fe036c39d887300160034067801b08de0a3c0d08ad505222b8c03a401b801e004c06787a310e61cec26c81db11ee025c31480e8801b01bc0018013001e036c39d84ff09b200ec0a080d905a2007a005c06f001e000c13c801501b61cec27f80f309b200b407f80970c52006c4b2801f0282002c06b800d01ea11bc0d09491006202140ff81b50fdd) (ReplayFast.packedGroup 2 0x500de003c00982790016047c0048fcb0002033c3d18003001a03cc00384d90282051403b8b1d163e2a4c5038f551d5211fc2a08e8a801b003c0378013000609e400080cf0f4600247e580db01e621cc26c862300ee039c58e8a9315ae143477c4007801e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2467552 : (runProg 6 (evenMask 217) (s2467552,get4 s2467552 0) p2467552).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1437 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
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
  intro h27 h44 h58 h63 h64 h110 h123 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u91 := (R u27 Z1322 27)
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2467552 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2707,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z840 u89 89) u113 113),Z3496,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨(R Z1478 u125 125),Z4039,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2034⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z2833,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z996,Z3668,Z996,Z996⟩,⟨(R Z1586 u91 91),Z4118,(R Z1586 u91 91),(R Z1586 u91 91)⟩,Z2265⟩,⟨⟨Z527,(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188),Z527,Z527⟩,⟨(R u71 Z1139 71),Z3835,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1731,Z2434⟩,⟨⟨(R u70 Z670 70),Z3314,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R u27 Z1325 27),Z3964,(R u27 Z1325 27),(R u27 Z1325 27)⟩,(R Z1874 u5 5),(R Z2615 u59 59)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2755,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z876,Z3546,Z876,Z876⟩,⟨Z1496,Z4056,Z1496,Z1496⟩,(R u57 Z2067 57)⟩,⟨⟨Z391,Z2855,Z391,Z391⟩,⟨Z1031,Z3721,Z1031,Z1031⟩,⟨Z1620,Z4134,Z1620,Z1620⟩,(R u110 Z2306 110)⟩,⟨⟨Z565,(R u57 Z3111 57),Z565,Z565⟩,⟨Z1176,Z3878,Z1176,Z1176⟩,Z1768,Z2471⟩,⟨⟨Z709,Z3339,Z709,Z709⟩,⟨(R u27 Z1379 27),Z3980,(R u27 Z1379 27),(R u27 Z1379 27)⟩,(R u6 Z1909 6),Z2652⟩⟩,⟨⟨⟨Z162,Z2777,Z162,Z162⟩,⟨Z905,Z3591,Z905,Z905⟩,⟨Z1519,Z4086,Z1519,Z1519⟩,(R u110 Z2154 110)⟩,⟨⟨Z443,Z2892,Z443,Z443⟩,⟨(R u6 Z1060 6),Z3762,(R u6 Z1060 6),(R u6 Z1060 6)⟩,⟨Z1640,Z4150,Z1640,Z1640⟩,(R u110 Z2371 110)⟩,⟨⟨Z586,(R (R Z3206 u122 122) u125 125),Z586,Z586⟩,⟨Z1212,Z3924,Z1212,Z1212⟩,Z1812,(R u57 Z2505 57)⟩,⟨⟨Z749,Z3388,Z749,Z749⟩,⟨Z1395,Z4003,Z1395,Z1395⟩,(R u110 (R u70 Z1951 70) 110),Z2671⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2796,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z973,Z3632,Z973,Z973⟩,⟨(R u27 Z1539 27),Z4102,(R u27 Z1539 27),(R u27 Z1539 27)⟩,(R u123 Z2216 123)⟩,⟨⟨Z478,(R u57 Z2923 57),Z478,Z478⟩,⟨(R u70 Z1100 70),Z3801,(R u70 Z1100 70),(R u70 Z1100 70)⟩,⟨Z1696,(R Z4166 u63 63),Z1696,Z1696⟩,Z2395⟩,⟨⟨Z622,Z3298,Z622,Z622⟩,⟨Z1281,Z3945,Z1281,Z1281⟩,Z1839,Z2583⟩,⟨⟨Z786,Z3441,Z786,Z786⟩,⟨Z1428,Z4022,Z1428,Z1428⟩,(R u71 Z1997 71),Z2688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2724,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z850,Z3512,Z850,Z850⟩,⟨Z1482,Z4043,Z1482,Z1482⟩,Z2040⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z2837,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1000,Z3690,Z1000,Z1000⟩,⟨Z1595,(R Z4122 u63 63),Z1595,Z1595⟩,Z2269⟩,⟨⟨Z548,(R u123 Z3083 123),Z548,Z548⟩,⟨(R u71 Z1148 71),Z3841,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1742,(R (R Z2457 u44 44) u46 46)⟩,⟨⟨(R u110 (R u70 Z677 70) 110),Z3318,(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,⟨(R u27 Z1333 27),Z3968,(R u27 Z1333 27),(R u27 Z1333 27)⟩,Z1880,(R Z2620 u59 59)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2759,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z884,Z3564,Z884,Z884⟩,⟨Z1502,Z4060,Z1502,Z1502⟩,(R u57 Z2076 57)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z2862,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1037,Z3735,Z1037,Z1037⟩,⟨Z1626,Z4138,Z1626,Z1626⟩,(R u110 Z2357 110)⟩,⟨⟨Z569,(R u57 Z3124 57),Z569,Z569⟩,⟨Z1186,Z3904,Z1186,Z1186⟩,Z1775,(R u110 Z2476 110)⟩,⟨⟨(R u71 Z721 71),Z3353,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R u27 Z1383 27),Z3984,(R u27 Z1383 27),(R u27 Z1383 27)⟩,(R u6 Z1921 6),Z2656⟩⟩,⟨⟨⟨Z188,Z2782,Z188,Z188⟩,⟨(R u27 Z916 27),Z3602,(R u27 Z916 27),(R u27 Z916 27)⟩,⟨Z1525,Z4090,Z1525,Z1525⟩,(R (R Z2167 u105 105) u122 122)⟩,⟨⟨Z453,Z2899,Z453,Z453⟩,⟨(R u6 Z1073 6),Z3776,(R u6 Z1073 6),(R u6 Z1073 6)⟩,⟨(R u1 Z1650 1),Z4154,(R u1 Z1650 1),(R u1 Z1650 1)⟩,(R u110 Z2377 110)⟩,⟨⟨Z599,Z3246,Z599,Z599⟩,⟨(R u57 Z1223 57),Z3928,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R Z1824 u44 44),Z2548⟩,⟨⟨Z758,Z3410,Z758,Z758⟩,⟨Z1415,Z4008,Z1415,Z1415⟩,(R u7 Z1967 7),Z2676⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z2802,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z978,Z3642,Z978,Z978⟩,⟨(R Z1558 u63 63),Z4106,(R Z1558 u63 63),(R Z1558 u63 63)⟩,Z2252⟩,⟨⟨Z487,(R u57 Z2927 57),Z487,Z487⟩,⟨Z1110,Z3808,Z1110,Z1110⟩,Z1705,Z2411⟩,⟨⟨(R Z630 u69 69),Z3302,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R Z1292 u58 58),Z3951,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1846,(R Z2590 u113 113)⟩,⟨⟨Z791,Z3456,Z791,Z791⟩,⟨Z1437,Z4026,Z1437,Z1437⟩,(R u71 Z2003 71),Z2692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2742,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z858,Z3519,Z858,Z858⟩,⟨Z1486,(R Z4047 u63 63),Z1486,Z1486⟩,Z2048⟩,⟨⟨(R u1 Z370 1),Z2841,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1004,Z3708,Z1004,Z1004⟩,⟨(R Z1610 u64 64),Z4126,(R Z1610 u64 64),(R Z1610 u64 64)⟩,Z2273⟩,⟨⟨(R Z553 u44 44),(R u123 Z3087 123),(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R u71 Z1155 71),Z3866,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1748,(R (R (R Z2461 u44 44) u46 46) u64 64)⟩,⟨⟨(R u7 Z691 7),Z3323,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R (R u27 Z1345 27) u59 59),Z3972,(R (R u27 Z1345 27) u59 59),(R (R u27 Z1345 27) u59 59)⟩,Z1886,Z2639⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2764,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z894,Z3570,Z894,Z894⟩,⟨Z1510,Z4078,Z1510,Z1510⟩,(R u57 Z2083 57)⟩,⟨⟨Z427,(R Z2881 u64 64),Z427,Z427⟩,⟨Z1045,Z3752,Z1045,Z1045⟩,⟨Z1631,Z4142,Z1631,Z1631⟩,(R u110 Z2361 110)⟩,⟨⟨Z575,(R (R Z3180 u58 58) u64 64),Z575,Z575⟩,⟨Z1194,Z3913,Z1194,Z1194⟩,Z1795,Z2486⟩,⟨⟨(R u71 Z729 71),Z3375,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1387,Z3992,Z1387,Z1387⟩,(R u70 Z1938 70),Z2660⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2786,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z945 u91 91),Z3615,(R Z945 u91 91),(R Z945 u91 91)⟩,⟨Z1530,Z4094,Z1530,Z1530⟩,Z2185⟩,⟨⟨Z463,Z2904,Z463,Z463⟩,⟨Z1079,Z3783,Z1079,Z1079⟩,⟨Z1661,Z4158,Z1661,Z1661⟩,(R u110 Z2381 110)⟩,⟨⟨Z607,Z3257,Z607,Z607⟩,⟨(R u57 (R u27 Z1231 27) 57),Z3933,(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,Z1830,Z2560⟩,⟨⟨Z769,Z3417,Z769,Z769⟩,⟨Z1419,(R Z4013 u63 63),Z1419,Z1419⟩,(R u7 Z1974 7),Z2680⟩⟩,⟨⟨⟨(R u71 Z308 71),Z2806,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z985,Z3653,Z985,Z985⟩,⟨Z1569,Z4110,Z1569,Z1569⟩,Z2257⟩,⟨⟨Z501,(R u123 (R u121 Z3027 121) 123),Z501,Z501⟩,⟨(R u7 Z1120 7),Z3826,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1716,Z2418⟩,⟨⟨(R u6 Z644 6),Z3306,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1306,Z3955,Z1306,Z1306⟩,Z1850,Z2595⟩,⟨⟨(R u1 Z800 1),Z3472,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨Z1453,Z4030,Z1453,Z1453⟩,Z2016,Z2696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z2751 u113 113) u125 125),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z868,Z3531,Z868,Z868⟩,⟨Z1491,Z4052,Z1491,Z1491⟩,Z2059⟩,⟨⟨(R u1 Z379 1),Z2847,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1022,Z3715,Z1022,Z1022⟩,⟨Z1615,Z4130,Z1615,Z1615⟩,(R Z2299 u46 46)⟩,⟨⟨Z559,Z3097,Z559,Z559⟩,⟨Z1168,Z3874,Z1168,Z1168⟩,Z1757,(R u110 Z2465 110)⟩,⟨⟨(R u7 Z701 7),Z3331,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1375,Z3976,Z1375,Z1375⟩,Z1895,Z2648⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2768,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z899,Z3577,Z899,Z899⟩,⟨Z1514,Z4082,Z1514,Z1514⟩,(R (R (R Z2140 u44 44) u46 46) u58 58)⟩,⟨⟨Z434,(R Z2885 u64 64),Z434,Z434⟩,⟨(R Z1054 u69 69),Z3758,(R Z1054 u69 69),(R Z1054 u69 69)⟩,⟨Z1636,(R Z4146 u63 63),Z1636,Z1636⟩,(R u110 Z2366 110)⟩,⟨⟨Z579,(R (R (R Z3184 u46 46) u58 58) u64 64),Z579,Z579⟩,⟨Z1202,Z3917,Z1202,Z1202⟩,Z1799,(R u57 Z2497 57)⟩,⟨⟨Z739,Z3382,Z739,Z739⟩,⟨Z1391,Z3997,Z1391,Z1391⟩,(R u110 (R u70 Z1946 70) 110),Z2664⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2791,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z951,Z3620,Z951,Z951⟩,⟨Z1534,Z4098,Z1534,Z1534⟩,(R (R Z2194 u44 44) u59 59)⟩,⟨⟨Z472,Z2908,Z472,Z472⟩,⟨(R u70 Z1093 70),Z3789,(R u70 Z1093 70),(R u70 Z1093 70)⟩,⟨(R (R Z1687 u105 105) u113 113),Z4162,(R (R Z1687 u105 105) u113 113),(R (R Z1687 u105 105) u113 113)⟩,Z2386⟩,⟨⟨Z613,Z3293,Z613,Z613⟩,⟨Z1269,(R Z3938 u63 63),Z1269,Z1269⟩,Z1834,(R Z2566 u58 58)⟩,⟨⟨Z777,Z3433,Z777,Z777⟩,⟨(R Z1423 u91 91),Z4018,(R Z1423 u91 91),(R Z1423 u91 91)⟩,(R u71 Z1988 71),Z2684⟩⟩,⟨⟨⟨(R u71 Z312 71),Z2812,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z992,Z3661,Z992,Z992⟩,⟨(R Z1581 u91 91),Z4114,(R Z1581 u91 91),(R Z1581 u91 91)⟩,Z2261⟩,⟨⟨(R Z521 u91 91),(R u123 (R u121 Z3039 121) 123),(R Z521 u91 91),(R Z521 u91 91)⟩,⟨(R u7 Z1127 7),Z3830,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1724,Z2422⟩,⟨⟨(R u70 Z661 70),Z3310,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R (R Z1318 u89 89) u122 122),Z3959,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,Z1858,Z2606⟩,⟨⟨Z814,Z3488,Z814,Z814⟩,⟨Z1468,Z4035,Z1468,Z1468⟩,Z2023,Z2702⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2721,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z845,Z3508,Z845,Z845⟩,⟨(R (R Z1479 u89 89) u125 125),Z4040,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,Z2035⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z2834,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z997,Z3670,Z997,Z997⟩,⟨Z1587,Z4119,Z1587,Z1587⟩,Z2266⟩,⟨⟨Z528,(R (R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64) u188 188),Z528,Z528⟩,⟨(R u71 Z1142 71),Z3837,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1733,Z2435⟩,⟨⟨(R u70 Z673 70),Z3315,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R u27 Z1327 27),Z3965,(R u27 Z1327 27),(R u27 Z1327 27)⟩,(R Z1875 u5 5),(R Z2616 u59 59)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2756,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z878,Z3547,Z878,Z878⟩,⟨Z1497,Z4057,Z1497,Z1497⟩,(R u57 Z2070 57)⟩,⟨⟨(R u65 Z396 65),Z2857,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1032,Z3722,Z1032,Z1032⟩,⟨Z1621,Z4135,Z1621,Z1621⟩,(R u110 Z2311 110)⟩,⟨⟨Z566,(R u57 Z3112 57),Z566,Z566⟩,⟨Z1178,Z3879,Z1178,Z1178⟩,Z1769,(R u110 Z2472 110)⟩,⟨⟨(R u71 Z714 71),Z3341,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R u27 Z1380 27),Z3981,(R u27 Z1380 27),(R u27 Z1380 27)⟩,(R u6 Z1912 6),Z2653⟩⟩,⟨⟨⟨Z163,Z2778,Z163,Z163⟩,⟨(R u27 Z907 27),Z3593,(R u27 Z907 27),(R u27 Z907 27)⟩,⟨Z1520,Z4087,Z1520,Z1520⟩,(R u110 Z2156 110)⟩,⟨⟨Z448,Z2893,Z448,Z448⟩,⟨(R u6 Z1063 6),Z3763,(R u6 Z1063 6),(R u6 Z1063 6)⟩,⟨(R u1 Z1644 1),Z4151,(R u1 Z1644 1),(R u1 Z1644 1)⟩,(R u110 Z2372 110)⟩,⟨⟨Z587,(R u123 Z3242 123),Z587,Z587⟩,⟨Z1213,Z3925,Z1213,Z1213⟩,(R Z1820 u44 44),(R u57 Z2506 57)⟩,⟨⟨Z751,Z3390,Z751,Z751⟩,⟨Z1412,Z4004,Z1412,Z1412⟩,Z1958,Z2673⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2797,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z975,Z3633,Z975,Z975⟩,⟨(R u27 Z1540 27),Z4103,(R u27 Z1540 27),(R u27 Z1540 27)⟩,(R Z2218 u105 105)⟩,⟨⟨Z481,(R u57 Z2924 57),Z481,Z481⟩,⟨(R u70 Z1102 70),Z3803,(R u70 Z1102 70),(R u70 Z1102 70)⟩,⟨Z1698,(R Z4167 u63 63),Z1698,Z1698⟩,(R Z2406 u63 63)⟩,⟨⟨Z625,Z3299,Z625,Z625⟩,⟨Z1283,Z3946,Z1283,Z1283⟩,Z1841,Z2586⟩,⟨⟨Z787,Z3443,Z787,Z787⟩,⟨Z1431,Z4023,Z1431,Z1431⟩,(R u71 Z1999 71),Z2689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2725,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z852,Z3514,Z852,Z852⟩,⟨Z1483,Z4044,Z1483,Z1483⟩,Z2042⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z2838,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1001,Z3691,Z1001,Z1001⟩,⟨Z1599,Z4123,Z1599,Z1599⟩,Z2270⟩,⟨⟨(R Z550 u44 44),(R u123 Z3084 123),(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u71 Z1150 71),Z3854,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1744,(R (R (R Z2458 u44 44) u46 46) u64 64)⟩,⟨⟨(R u110 (R u70 Z679 70) 110),Z3319,(R u110 (R u70 Z679 70) 110),(R u110 (R u70 Z679 70) 110)⟩,⟨(R u27 Z1336 27),Z3969,(R u27 Z1336 27),(R u27 Z1336 27)⟩,Z1881,(R u123 Z2625 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2760,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z886,Z3566,Z886,Z886⟩,⟨Z1505,Z4061,Z1505,Z1505⟩,(R u57 Z2078 57)⟩,⟨⟨Z421,Z2863,Z421,Z421⟩,⟨Z1039,Z3737,Z1039,Z1039⟩,⟨Z1627,(R Z4139 u63 63),Z1627,Z1627⟩,(R u110 Z2358 110)⟩,⟨⟨Z570,(R Z3129 u63 63),Z570,Z570⟩,⟨Z1190,Z3906,Z1190,Z1190⟩,Z1777,Z2479⟩,⟨⟨(R u71 Z723 71),Z3357,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R u27 Z1384 27),Z3989,(R u27 Z1384 27),(R u27 Z1384 27)⟩,(R u6 Z1924 6),Z2657⟩⟩,⟨⟨⟨Z189,Z2783,Z189,Z189⟩,⟨Z925,Z3610,Z925,Z925⟩,⟨Z1526,Z4091,Z1526,Z1526⟩,Z2170⟩,⟨⟨Z457,Z2901,Z457,Z457⟩,⟨(R u6 Z1074 6),Z3778,(R u6 Z1074 6),(R u6 Z1074 6)⟩,⟨(R u1 Z1653 1),Z4155,(R u1 Z1653 1),(R u1 Z1653 1)⟩,(R u110 Z2378 110)⟩,⟨⟨(R Z601 u5 5),Z3247,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u57 Z1225 57),Z3930,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R Z1825 u44 44),Z2553⟩,⟨⟨Z760,Z3412,Z760,Z760⟩,⟨Z1416,Z4009,Z1416,Z1416⟩,(R u7 Z1968 7),Z2677⟩⟩,⟨⟨⟨(R u71 Z301 71),Z2803,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z979,Z3644,Z979,Z979⟩,⟨Z1562,Z4107,Z1562,Z1562⟩,Z2253⟩,⟨⟨(R u27 Z490 27),(R u57 Z2928 57),(R u27 Z490 27),(R u27 Z490 27)⟩,⟨(R u7 Z1113 7),Z3816,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1707,Z2412⟩,⟨⟨Z633,Z3303,Z633,Z633⟩,⟨(R Z1293 u58 58),Z3952,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1847,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z792,Z3467,Z792,Z792⟩,⟨Z1449,Z4027,Z1449,Z1449⟩,(R u71 Z2004 71),Z2693⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z2747 u113 113) u125 125),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z860,Z3521,Z860,Z860⟩,⟨Z1487,Z4049,Z1487,Z1487⟩,Z2049⟩,⟨⟨(R u1 Z373 1),Z2843,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1006,Z3710,Z1006,Z1006⟩,⟨(R Z1612 u64 64),Z4127,(R Z1612 u64 64),(R Z1612 u64 64)⟩,Z2276⟩,⟨⟨Z554,(R u123 Z3088 123),Z554,Z554⟩,⟨(R u71 Z1156 71),Z3867,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1749,(R u110 Z2462 110)⟩,⟨⟨(R u7 Z695 7),Z3325,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R (R u27 Z1346 27) u59 59),Z3973,(R (R u27 Z1346 27) u59 59),(R (R u27 Z1346 27) u59 59)⟩,Z1889,(R u123 Z2640 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2765,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z895,Z3572,Z895,Z895⟩,⟨Z1511,Z4079,Z1511,Z1511⟩,Z2117⟩,⟨⟨Z428,Z2882,Z428,Z428⟩,⟨Z1048,Z3754,Z1048,Z1048⟩,⟨Z1633,Z4143,Z1633,Z1633⟩,(R u110 Z2362 110)⟩,⟨⟨Z576,(R (R (R Z3181 u46 46) u58 58) u64 64),Z576,Z576⟩,⟨Z1196,Z3914,Z1196,Z1196⟩,Z1796,(R u57 Z2490 57)⟩,⟨⟨(R u71 Z730 71),Z3376,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1388,Z3994,Z1388,Z1388⟩,(R u110 (R u70 Z1940 70) 110),Z2661⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2787,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z948 u91 91),Z3616,(R Z948 u91 91),(R Z948 u91 91)⟩,⟨Z1531,Z4095,Z1531,Z1531⟩,Z2188⟩,⟨⟨Z466,Z2905,Z466,Z466⟩,⟨(R u70 Z1086 70),Z3784,(R u70 Z1086 70),(R u70 Z1086 70)⟩,⟨(R u65 Z1670 65),Z4159,(R u65 Z1670 65),(R u65 Z1670 65)⟩,Z2382⟩,⟨⟨Z609,(R Z3261 u125 125),Z609,Z609⟩,⟨(R u57 (R u27 Z1232 27) 57),Z3934,(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,Z1831,(R Z2562 u58 58)⟩,⟨⟨Z771,Z3424,Z771,Z771⟩,⟨Z1420,(R Z4014 u63 63),Z1420,Z1420⟩,(R u7 Z1976 7),Z2681⟩⟩,⟨⟨⟨(R u71 Z309 71),Z2807,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z986,Z3654,Z986,Z986⟩,⟨Z1570,Z4111,Z1570,Z1570⟩,Z2258⟩,⟨⟨Z504,(R u123 (R u121 Z3028 121) 123),Z504,Z504⟩,⟨(R u7 Z1122 7),Z3827,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1720,Z2419⟩,⟨⟨(R u6 Z647 6),Z3307,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1307,Z3956,Z1307,Z1307⟩,Z1851,Z2597⟩,⟨⟨(R u1 Z802 1),Z3475,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1456,(R Z4031 u63 63),Z1456,Z1456⟩,Z2017,Z2697⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z2752 u113 113) u125 125),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z872,Z3539,Z872,Z872⟩,⟨Z1492,Z4053,Z1492,Z1492⟩,Z2060⟩,⟨⟨(R u1 Z382 1),Z2849,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R Z1025 u5 5),Z3716,(R Z1025 u5 5),(R Z1025 u5 5)⟩,⟨Z1616,(R Z4131 u63 63),Z1616,Z1616⟩,(R Z2301 u46 46)⟩,⟨⟨Z560,Z3098,Z560,Z560⟩,⟨Z1170,Z3875,Z1170,Z1170⟩,Z1758,Z2466⟩,⟨⟨(R u7 Z703 7),Z3333,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R u27 Z1376 27),(R Z3977 u63 63),(R u27 Z1376 27),(R u27 Z1376 27)⟩,(R Z1900 u69 69),Z2649⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2770,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u27 Z900 27),Z3578,(R u27 Z900 27),(R u27 Z900 27)⟩,⟨Z1516,Z4083,Z1516,Z1516⟩,(R (R Z2141 u44 44) u58 58)⟩,⟨⟨Z437,Z2886,Z437,Z437⟩,⟨(R Z1055 u69 69),Z3759,(R Z1055 u69 69),(R Z1055 u69 69)⟩,⟨Z1637,Z4147,Z1637,Z1637⟩,(R u110 Z2367 110)⟩,⟨⟨Z580,(R u110 Z3198 110),Z580,Z580⟩,⟨Z1204,Z3918,Z1204,Z1204⟩,Z1800,(R u57 Z2499 57)⟩,⟨⟨Z742,Z3384,Z742,Z742⟩,⟨Z1392,Z4000,Z1392,Z1392⟩,(R u70 Z1947 70),Z2665⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2792,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z955,Z3625,Z955,Z955⟩,⟨(R u27 Z1535 27),Z4099,(R u27 Z1535 27),(R u27 Z1535 27)⟩,(R (R Z2195 u44 44) u59 59)⟩,⟨⟨Z473,Z2909,Z473,Z473⟩,⟨(R u70 Z1095 70),Z3791,(R u70 Z1095 70),(R u70 Z1095 70)⟩,⟨Z1693,Z4163,Z1693,Z1693⟩,Z2387⟩,⟨⟨Z616,Z3294,Z616,Z616⟩,⟨Z1275,Z3942,Z1275,Z1275⟩,Z1836,(R Z2567 u58 58)⟩,⟨⟨Z778,Z3434,Z778,Z778⟩,⟨(R Z1424 u91 91),Z4019,(R Z1424 u91 91),(R Z1424 u91 91)⟩,(R u71 Z1991 71),Z2685⟩⟩,⟨⟨⟨(R u71 Z313 71),Z2813,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z993,Z3663,Z993,Z993⟩,⟨(R Z1582 u91 91),Z4115,(R Z1582 u91 91),(R Z1582 u91 91)⟩,Z2262⟩,⟨⟨(R Z524 u91 91),(R u123 (R Z3050 u91 91) 123),(R Z524 u91 91),(R Z524 u91 91)⟩,⟨(R u7 Z1129 7),Z3831,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1725,Z2424⟩,⟨⟨(R u70 Z664 70),Z3311,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R (R Z1319 u89 89) u122 122),Z3960,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,Z1860,Z2607⟩,⟨⟨(R u65 Z821 65),Z3489,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨(R Z1475 u89 89),Z4036,(R Z1475 u89 89),(R Z1475 u89 89)⟩,Z2025,Z2703⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2722,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z847,Z3509,Z847,Z847⟩,⟨(R (R Z1480 u89 89) u125 125),Z4041,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,Z2038⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z2835,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z998,Z3675,Z998,Z998⟩,⟨Z1589,Z4120,Z1589,Z1589⟩,Z2267⟩,⟨⟨Z533,(R (R (R (R Z3076 u44 44) u58 58) u59 59) u188 188),Z533,Z533⟩,⟨(R u71 Z1144 71),Z3839,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1736,Z2444⟩,⟨⟨(R u110 (R u70 Z674 70) 110),Z3316,(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,⟨(R u27 Z1328 27),Z3966,(R u27 Z1328 27),(R u27 Z1328 27)⟩,(R Z1876 u5 5),(R Z2618 u59 59)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2757,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z880,Z3550,Z880,Z880⟩,⟨Z1499,Z4058,Z1499,Z1499⟩,(R u57 Z2072 57)⟩,⟨⟨(R u65 Z399 65),Z2858,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1034,Z3724,Z1034,Z1034⟩,⟨Z1622,Z4136,Z1622,Z1622⟩,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z567,(R u57 Z3122 57),Z567,Z567⟩,⟨Z1181,Z3881,Z1181,Z1181⟩,Z1773,(R u110 Z2473 110)⟩,⟨⟨(R u71 Z717 71),Z3351,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R u27 Z1381 27),Z3982,(R u27 Z1381 27),(R u27 Z1381 27)⟩,(R u6 Z1915 6),Z2654⟩⟩,⟨⟨⟨Z164,Z2780,Z164,Z164⟩,⟨Z911,Z3596,Z911,Z911⟩,⟨Z1522,Z4088,Z1522,Z1522⟩,Z2158⟩,⟨⟨Z450,Z2896,Z450,Z450⟩,⟨(R u6 Z1069 6),Z3764,(R u6 Z1069 6),(R u6 Z1069 6)⟩,⟨(R u1 Z1647 1),(R Z4152 u63 63),(R u1 Z1647 1),(R u1 Z1647 1)⟩,(R u110 Z2374 110)⟩,⟨⟨Z590,(R u123 Z3243 123),Z590,Z590⟩,⟨Z1214,Z3926,Z1214,Z1214⟩,Z1822,Z2541⟩,⟨⟨Z752,Z3403,Z752,Z752⟩,⟨Z1413,Z4005,Z1413,Z1413⟩,(R u7 Z1962 7),Z2674⟩⟩,⟨⟨⟨(R u7 Z296 7),Z2800,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z976,Z3635,Z976,Z976⟩,⟨(R u27 Z1545 27),Z4104,(R u27 Z1545 27),(R u27 Z1545 27)⟩,Z2250⟩,⟨⟨(R u27 Z484 27),(R u57 Z2925 57),(R u27 Z484 27),(R u27 Z484 27)⟩,⟨(R u70 Z1103 70),Z3805,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1701,Z2409⟩,⟨⟨(R Z627 u69 69),Z3300,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1286,Z3947,Z1286,Z1286⟩,Z1842,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z789,Z3445,Z789,Z789⟩,⟨Z1433,Z4024,Z1433,Z1433⟩,(R u71 Z2000 71),Z2690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2729,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z854,Z3515,Z854,Z854⟩,⟨Z1484,Z4045,Z1484,Z1484⟩,Z2043⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z2839,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1002,Z3696,Z1002,Z1002⟩,⟨Z1608,Z4124,Z1608,Z1608⟩,Z2271⟩,⟨⟨(R Z551 u44 44),(R u123 Z3085 123),(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R u71 Z1152 71),Z3861,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1745,(R (R Z2459 u46 46) u64 64)⟩,⟨⟨Z686,Z3320,Z686,Z686⟩,⟨(R u27 Z1339 27),Z3970,(R u27 Z1339 27),(R u27 Z1339 27)⟩,Z1883,(R u123 Z2637 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2761,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z889,Z3568,Z889,Z889⟩,⟨Z1508,(R Z4062 u63 63),Z1508,Z1508⟩,(R u57 Z2080 57)⟩,⟨⟨Z424,Z2875,Z424,Z424⟩,⟨Z1041,Z3739,Z1041,Z1041⟩,⟨Z1628,Z4140,Z1628,Z1628⟩,(R u110 Z2359 110)⟩,⟨⟨Z572,Z3158,Z572,Z572⟩,⟨Z1191,Z3908,Z1191,Z1191⟩,Z1778,Z2480⟩,⟨⟨(R u71 Z726 71),Z3372,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R u27 Z1385 27),Z3990,(R u27 Z1385 27),(R u27 Z1385 27)⟩,(R Z1926 u46 46),Z2658⟩⟩,⟨⟨⟨Z190,Z2784,Z190,Z190⟩,⟨Z928,Z3613,Z928,Z928⟩,⟨Z1528,Z4092,Z1528,Z1528⟩,Z2181⟩,⟨⟨Z459,Z2902,Z459,Z459⟩,⟨(R u6 Z1076 6),Z3780,(R u6 Z1076 6),(R u6 Z1076 6)⟩,⟨(R u1 Z1656 1),Z4156,(R u1 Z1656 1),(R u1 Z1656 1)⟩,(R u110 Z2379 110)⟩,⟨⟨(R Z602 u5 5),(R u123 Z3255 123),(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u57 Z1226 57),Z3931,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1828,Z2554⟩,⟨⟨Z761,Z3413,Z761,Z761⟩,⟨Z1417,Z4010,Z1417,Z1417⟩,(R u7 Z1971 7),Z2678⟩⟩,⟨⟨⟨(R u71 Z302 71),Z2804,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z981,Z3651,Z981,Z981⟩,⟨Z1563,Z4108,Z1563,Z1563⟩,Z2255⟩,⟨⟨(R u27 Z493 27),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u27 Z493 27),(R u27 Z493 27)⟩,⟨(R u7 Z1116 7),Z3817,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1710,Z2414⟩,⟨⟨(R u6 Z635 6),Z3304,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1294 u58 58),Z3953,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1848,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u1 Z795 1),Z3469,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1450,Z4028,Z1450,Z1450⟩,Z2005,Z2694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z2748 u113 113) u125 125),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z863,Z3522,Z863,Z863⟩,⟨Z1488,Z4050,Z1488,Z1488⟩,Z2051⟩,⟨⟨(R u1 Z376 1),Z2844,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1013,Z3712,Z1013,Z1013⟩,⟨(R Z1613 u64 64),Z4128,(R Z1613 u64 64),(R Z1613 u64 64)⟩,(R Z2297 u46 46)⟩,⟨⟨Z556,Z3095,Z556,Z556⟩,⟨Z1158,Z3868,Z1158,Z1158⟩,Z1752,(R u110 Z2463 110)⟩,⟨⟨(R u7 Z697 7),Z3327,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R (R u27 Z1347 27) u59 59),Z3974,(R (R u27 Z1347 27) u59 59),(R (R u27 Z1347 27) u59 59)⟩,Z1890,(R Z2643 u113 113)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2766,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z896,Z3574,Z896,Z896⟩,⟨Z1512,Z4080,Z1512,Z1512⟩,Z2126⟩,⟨⟨Z431,(R Z2883 u64 64),Z431,Z431⟩,⟨(R Z1051 u69 69),Z3756,(R Z1051 u69 69),(R Z1051 u69 69)⟩,⟨Z1634,Z4144,Z1634,Z1634⟩,(R u110 Z2363 110)⟩,⟨⟨Z577,(R (R Z3182 u46 46) u64 64),Z577,Z577⟩,⟨Z1198,Z3915,Z1198,Z1198⟩,Z1797,(R u57 Z2493 57)⟩,⟨⟨(R u71 Z732 71),Z3378,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1389,Z3995,Z1389,Z1389⟩,(R u70 Z1941 70),Z2662⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2788,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z949 u91 91),Z3618,(R Z949 u91 91),(R Z949 u91 91)⟩,⟨Z1532,Z4096,Z1532,Z1532⟩,(R (R Z2191 u44 44) u59 59)⟩,⟨⟨Z468,Z2906,Z468,Z468⟩,⟨(R u70 Z1089 70),Z3786,(R u70 Z1089 70),(R u70 Z1089 70)⟩,⟨(R u65 Z1673 65),Z4160,(R u65 Z1673 65),(R u65 Z1673 65)⟩,Z2383⟩,⟨⟨Z610,Z3291,Z610,Z610⟩,⟨(R u57 Z1234 57),Z3936,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1832,(R Z2563 u58 58)⟩,⟨⟨Z772,Z3425,Z772,Z772⟩,⟨Z1421,Z4015,Z1421,Z1421⟩,(R u7 Z1977 7),Z2682⟩⟩,⟨⟨⟨(R u71 Z310 71),Z2809,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z988,Z3656,Z988,Z988⟩,⟨Z1575,(R Z4112 u63 63),Z1575,Z1575⟩,Z2259⟩,⟨⟨Z507,(R u123 (R u121 Z3036 121) 123),Z507,Z507⟩,⟨(R u7 Z1124 7),Z3828,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1721,Z2420⟩,⟨⟨(R u6 Z650 6),Z3308,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1312,Z3957,Z1312,Z1312⟩,Z1852,Z2598⟩,⟨⟨(R u1 Z804 1),Z3479,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1457,Z4032,Z1457,Z1457⟩,Z2019,Z2698⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2753,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z873,Z3540,Z873,Z873⟩,⟨Z1493,Z4054,Z1493,Z1493⟩,Z2061⟩,⟨⟨(R u1 Z385 1),Z2853,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R Z1027 u5 5),Z3718,(R Z1027 u5 5),(R Z1027 u5 5)⟩,⟨Z1618,Z4132,Z1618,Z1618⟩,Z2302⟩,⟨⟨Z561,(R Z3104 u122 122),Z561,Z561⟩,⟨Z1172,Z3876,Z1172,Z1172⟩,Z1760,Z2468⟩,⟨⟨(R u7 Z704 7),Z3335,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R u27 Z1377 27),(R Z3978 u63 63),(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R Z1901 u69 69),Z2650⟩⟩,⟨⟨⟨Z141,Z2771,Z141,Z141⟩,⟨Z902,Z3579,Z902,Z902⟩,⟨Z1517,Z4084,Z1517,Z1517⟩,(R (R Z2142 u46 46) u58 58)⟩,⟨⟨Z440,Z2890,Z440,Z440⟩,⟨(R Z1056 u69 69),Z3760,(R Z1056 u69 69),(R Z1056 u69 69)⟩,⟨Z1638,Z4148,Z1638,Z1638⟩,(R u110 Z2368 110)⟩,⟨⟨Z581,(R u110 Z3200 110),Z581,Z581⟩,⟨Z1207,Z3919,Z1207,Z1207⟩,Z1802,(R u57 Z2502 57)⟩,⟨⟨Z743,Z3385,Z743,Z743⟩,⟨Z1393,Z4001,Z1393,Z1393⟩,(R u110 (R u70 Z1949 70) 110),Z2666⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2793,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z963,Z3627,Z963,Z963⟩,⟨Z1536,Z4100,Z1536,Z1536⟩,(R Z2196 u59 59)⟩,⟨⟨Z474,Z2910,Z474,Z474⟩,⟨(R u70 Z1097 70),Z3792,(R u70 Z1097 70),(R u70 Z1097 70)⟩,⟨Z1694,(R Z4164 u63 63),Z1694,Z1694⟩,Z2389⟩,⟨⟨Z618,Z3296,Z618,Z618⟩,⟨Z1277,Z3943,Z1277,Z1277⟩,Z1837,Z2579⟩,⟨⟨Z781,Z3437,Z781,Z781⟩,⟨(R Z1425 u91 91),Z4020,(R Z1425 u91 91),(R Z1425 u91 91)⟩,(R u71 Z1993 71),Z2686⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z2818,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z994,Z3665,Z994,Z994⟩,⟨(R Z1583 u91 91),Z4116,(R Z1583 u91 91),(R Z1583 u91 91)⟩,Z2263⟩,⟨⟨(R Z525 u91 91),Z3052,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨(R u7 Z1130 7),Z3832,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1727,Z2430⟩,⟨⟨(R u70 Z667 70),Z3312,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R (R Z1320 u89 89) u122 122),Z3961,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,Z1866,Z2610⟩,⟨⟨(R u65 Z824 65),Z3491,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨(R (R Z1476 u89 89) u125 125),Z4037,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,Z2028,Z2704⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2723,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z849,Z3510,Z849,Z849⟩,⟨Z1481,Z4042,Z1481,Z1481⟩,Z2039⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z2836,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z999,Z3689,Z999,Z999⟩,⟨Z1590,Z4121,Z1590,Z1590⟩,Z2268⟩,⟨⟨Z538,(R (R (R (R Z3077 u44 44) u59 59) u64 64) u188 188),Z538,Z538⟩,⟨(R u71 Z1146 71),Z3840,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1741,(R (R (R Z2456 u44 44) u46 46) u64 64)⟩,⟨⟨(R u70 Z676 70),Z3317,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R u27 Z1330 27),Z3967,(R u27 Z1330 27),(R u27 Z1330 27)⟩,Z1879,(R Z2619 u59 59)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2758,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z882,Z3563,Z882,Z882⟩,⟨Z1500,Z4059,Z1500,Z1500⟩,(R u57 Z2074 57)⟩,⟨⟨(R u65 Z405 65),Z2859,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1035,Z3733,Z1035,Z1035⟩,⟨Z1624,Z4137,Z1624,Z1624⟩,(R u110 Z2356 110)⟩,⟨⟨Z568,(R u57 Z3123 57),Z568,Z568⟩,⟨Z1184,Z3902,Z1184,Z1184⟩,Z1774,(R u110 Z2475 110)⟩,⟨⟨(R u71 Z720 71),Z3352,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R u27 Z1382 27),Z3983,(R u27 Z1382 27),(R u27 Z1382 27)⟩,(R u6 Z1918 6),Z2655⟩⟩,⟨⟨⟨Z187,Z2781,Z187,Z187⟩,⟨(R u27 Z913 27),Z3598,(R u27 Z913 27),(R u27 Z913 27)⟩,⟨Z1523,(R Z4089 u63 63),Z1523,Z1523⟩,(R u110 Z2161 110)⟩,⟨⟨Z451,Z2898,Z451,Z451⟩,⟨(R u6 Z1071 6),Z3775,(R u6 Z1071 6),(R u6 Z1071 6)⟩,⟨(R u1 Z1649 1),Z4153,(R u1 Z1649 1),(R u1 Z1649 1)⟩,(R u110 Z2376 110)⟩,⟨⟨Z596,(R u123 Z3244 123),Z596,Z596⟩,⟨(R u57 (R u27 Z1220 27) 57),Z3927,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,(R Z1823 u44 44),Z2547⟩,⟨⟨Z755,Z3408,Z755,Z755⟩,⟨Z1414,Z4007,Z1414,Z1414⟩,(R u7 Z1965 7),Z2675⟩⟩,⟨⟨⟨(R u7 Z297 7),Z2801,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z977,Z3641,Z977,Z977⟩,⟨(R u27 Z1546 27),Z4105,(R u27 Z1546 27),(R u27 Z1546 27)⟩,Z2251⟩,⟨⟨(R u27 Z486 27),(R u57 Z2926 57),(R u27 Z486 27),(R u27 Z486 27)⟩,⟨Z1105,Z3806,Z1105,Z1105⟩,Z1704,Z2410⟩,⟨⟨(R Z628 u69 69),Z3301,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1291 u58 58),Z3948,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1843,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z790,Z3446,Z790,Z790⟩,⟨Z1434,Z4025,Z1434,Z1434⟩,(R u71 Z2002 71),Z2691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2736,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z856,Z3517,Z856,Z856⟩,⟨Z1485,Z4046,Z1485,Z1485⟩,Z2045⟩,⟨⟨Z368,Z2840,Z368,Z368⟩,⟨Z1003,Z3707,Z1003,Z1003⟩,⟨(R Z1609 u64 64),Z4125,(R Z1609 u64 64),(R Z1609 u64 64)⟩,Z2272⟩,⟨⟨(R Z552 u44 44),(R u123 Z3086 123),(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R u71 Z1153 71),Z3865,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1746,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u7 Z688 7),Z3321,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R (R u27 Z1344 27) u59 59),Z3971,(R (R u27 Z1344 27) u59 59),(R (R u27 Z1344 27) u59 59)⟩,Z1884,(R u123 Z2638 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2762,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z892,Z3569,Z892,Z892⟩,⟨Z1509,Z4077,Z1509,Z1509⟩,(R u57 Z2081 57)⟩,⟨⟨Z425,(R Z2880 u64 64),Z425,Z425⟩,⟨Z1043,Z3741,Z1043,Z1043⟩,⟨Z1629,Z4141,Z1629,Z1629⟩,(R u110 Z2360 110)⟩,⟨⟨Z574,(R (R (R Z3179 u46 46) u58 58) u64 64),Z574,Z574⟩,⟨Z1193,Z3912,Z1193,Z1193⟩,Z1780,Z2481⟩,⟨⟨(R u71 Z727 71),Z3373,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1386,Z3991,Z1386,Z1386⟩,(R u70 Z1935 70),Z2659⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2785,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z931,Z3614,Z931,Z931⟩,⟨Z1529,Z4093,Z1529,Z1529⟩,Z2183⟩,⟨⟨Z460,Z2903,Z460,Z460⟩,⟨(R u6 Z1077 6),Z3782,(R u6 Z1077 6),(R u6 Z1077 6)⟩,⟨(R u1 Z1659 1),(R Z4157 u63 63),(R u1 Z1659 1),(R u1 Z1659 1)⟩,(R u110 Z2380 110)⟩,⟨⟨(R Z604 u5 5),(R u123 Z3256 123),(R Z604 u5 5),(R Z604 u5 5)⟩,⟨(R u57 (R u27 Z1229 27) 57),Z3932,(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,Z1829,Z2557⟩,⟨⟨Z768,Z3415,Z768,Z768⟩,⟨Z1418,Z4011,Z1418,Z1418⟩,(R u7 Z1973 7),Z2679⟩⟩,⟨⟨⟨(R u71 Z303 71),Z2805,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z982,Z3652,Z982,Z982⟩,⟨Z1564,Z4109,Z1564,Z1564⟩,Z2256⟩,⟨⟨Z496,(R u123 (R u121 Z3026 121) 123),Z496,Z496⟩,⟨(R u7 Z1118 7),Z3823,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1715,Z2416⟩,⟨⟨(R u6 Z638 6),Z3305,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1295 u58 58),Z3954,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1849,Z2594⟩,⟨⟨(R u1 Z798 1),Z3471,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1451,Z4029,Z1451,Z1451⟩,Z2011,Z2695⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z2750 u125 125),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z866,Z3524,Z866,Z866⟩,⟨Z1490,Z4051,Z1490,Z1490⟩,Z2054⟩,⟨⟨(R u1 Z377 1),Z2846,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1019,Z3713,Z1019,Z1019⟩,⟨Z1614,Z4129,Z1614,Z1614⟩,(R Z2298 u46 46)⟩,⟨⟨Z557,Z3096,Z557,Z557⟩,⟨Z1163,Z3873,Z1163,Z1163⟩,Z1754,(R u110 Z2464 110)⟩,⟨⟨(R u7 Z700 7),Z3328,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R (R u27 Z1348 27) u59 59),Z3975,(R (R u27 Z1348 27) u59 59),(R (R u27 Z1348 27) u59 59)⟩,Z1892,Z2647⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2767,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z898,Z3575,Z898,Z898⟩,⟨Z1513,Z4081,Z1513,Z1513⟩,(R (R (R Z2138 u44 44) u46 46) u58 58)⟩,⟨⟨Z433,(R Z2884 u64 64),Z433,Z433⟩,⟨(R Z1053 u69 69),Z3757,(R Z1053 u69 69),(R Z1053 u69 69)⟩,⟨Z1635,Z4145,Z1635,Z1635⟩,(R u110 Z2365 110)⟩,⟨⟨Z578,(R (R Z3183 u46 46) u58 58),Z578,Z578⟩,⟨Z1200,Z3916,Z1200,Z1200⟩,Z1798,(R u57 Z2496 57)⟩,⟨⟨Z735,Z3380,Z735,Z735⟩,⟨Z1390,Z3996,Z1390,Z1390⟩,(R u70 Z1944 70),Z2663⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2790,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z950 u91 91),Z3619,(R Z950 u91 91),(R Z950 u91 91)⟩,⟨Z1533,Z4097,Z1533,Z1533⟩,(R (R Z2193 u44 44) u59 59)⟩,⟨⟨Z469,Z2907,Z469,Z469⟩,⟨(R u70 Z1091 70),Z3787,(R u70 Z1091 70),(R u70 Z1091 70)⟩,⟨(R u65 Z1679 65),(R Z4161 u63 63),(R u65 Z1679 65),(R u65 Z1679 65)⟩,Z2384⟩,⟨⟨Z612,Z3292,Z612,Z612⟩,⟨(R u57 Z1235 57),(R Z3937 u63 63),(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1833,(R Z2565 u58 58)⟩,⟨⟨Z775,Z3432,Z775,Z775⟩,⟨(R Z1422 u91 91),Z4016,(R Z1422 u91 91),(R Z1422 u91 91)⟩,(R u7 Z1978 7),Z2683⟩⟩,⟨⟨⟨(R u71 Z311 71),Z2810,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z990,Z3658,Z990,Z990⟩,⟨Z1576,Z4113,Z1576,Z1576⟩,Z2260⟩,⟨⟨Z513,(R u123 (R u121 Z3037 121) 123),Z513,Z513⟩,⟨(R u7 Z1126 7),Z3829,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1722,Z2421⟩,⟨⟨(R Z656 u46 46),Z3309,(R Z656 u46 46),(R Z656 u46 46)⟩,⟨(R (R Z1317 u89 89) u122 122),Z3958,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,Z1857,Z2604⟩,⟨⟨(R u1 Z811 1),Z3483,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1462,Z4034,Z1462,Z1462⟩,Z2022,Z2700⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2754,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z875,Z3545,Z875,Z875⟩,⟨Z1494,Z4055,Z1494,Z1494⟩,Z2063⟩,⟨⟨(R u1 Z386 1),Z2854,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R Z1028 u5 5),Z3719,(R Z1028 u5 5),(R Z1028 u5 5)⟩,⟨Z1619,Z4133,Z1619,Z1619⟩,(R u110 Z2304 110)⟩,⟨⟨Z563,(R u57 Z3110 57),Z563,Z563⟩,⟨Z1174,Z3877,Z1174,Z1174⟩,Z1763,Z2470⟩,⟨⟨(R u7 Z706 7),Z3337,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R u27 Z1378 27),Z3979,(R u27 Z1378 27),(R u27 Z1378 27)⟩,Z1905,Z2651⟩⟩,⟨⟨⟨Z161,Z2776,Z161,Z161⟩,⟨(R u27 Z903 27),Z3589,(R u27 Z903 27),(R u27 Z903 27)⟩,⟨Z1518,Z4085,Z1518,Z1518⟩,(R (R (R Z2143 u44 44) u46 46) u58 58)⟩,⟨⟨Z442,Z2891,Z442,Z442⟩,⟨Z1057,Z3761,Z1057,Z1057⟩,⟨Z1639,Z4149,Z1639,Z1639⟩,(R u110 Z2369 110)⟩,⟨⟨Z583,(R u110 Z3204 110),Z583,Z583⟩,⟨Z1210,Z3920,Z1210,Z1210⟩,Z1803,(R u57 Z2503 57)⟩,⟨⟨Z745,Z3386,Z745,Z745⟩,⟨Z1394,Z4002,Z1394,Z1394⟩,(R u70 Z1950 70),Z2667⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2794,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z964,Z3629,Z964,Z964⟩,⟨Z1537,(R Z4101 u63 63),Z1537,Z1537⟩,(R u123 Z2206 123)⟩,⟨⟨(R u27 Z477 27),Z2911,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u70 Z1099 70),Z3794,(R u70 Z1099 70),(R u70 Z1099 70)⟩,⟨Z1695,Z4165,Z1695,Z1695⟩,Z2393⟩,⟨⟨Z619,Z3297,Z619,Z619⟩,⟨Z1280,Z3944,Z1280,Z1280⟩,Z1838,Z2580⟩,⟨⟨Z784,Z3439,Z784,Z784⟩,⟨(R Z1426 u91 91),Z4021,(R Z1426 u91 91),(R Z1426 u91 91)⟩,(R u71 Z1994 71),Z2687⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z2819,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z995,Z3666,Z995,Z995⟩,⟨(R Z1585 u91 91),Z4117,(R Z1585 u91 91),(R Z1585 u91 91)⟩,Z2264⟩,⟨⟨(R Z526 u91 91),(R (R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64) u188 188),(R Z526 u91 91),(R Z526 u91 91)⟩,⟨Z1132,Z3833,Z1132,Z1132⟩,Z1730,Z2433⟩,⟨⟨(R u110 (R u70 Z668 70) 110),Z3313,(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,⟨(R Z1321 u122 122),Z3963,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1869,Z2613⟩,⟨⟨(R u65 Z830 65),Z3495,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨(R (R Z1477 u89 89) u125 125),Z4038,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,Z2033,Z2706⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2467552 ok2467552)
